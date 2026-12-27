import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2443930 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13422362629) (lf 155653) (lf 155653)) (lf 10920688686960707141640) (lf 128106595131529) (lf 16040960209)) (node (node (lf 647175) (lf 14362001425) (lf 647175) (lf 647175)) (lf 12819226791) (lf 1794195) (lf 3187075)) (node (node (lf 14429642899) (lf 119860189937736) (lf 14429642899) (lf 14429642899)) (lf 34638710399003) (lf 69825364451359) (lf 3244331)) (node (lf 12819095703) (lf 4765294659) (lf 15638241481) (lf 3424613))) (node (node (node (lf 1089541) (lf 16912449541) (lf 1089541) (lf 1089541)) (lf 32438747504683) (lf 981897982156300482) (lf 2039929)) (node (node (lf 270353) (lf 92369177608216) (lf 270353) (lf 270353)) (lf 1482805) (lf 14967038103) (lf 3178761)) (node (node (lf 7969822186296669536392) (lf 125358687682646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094124077) (lf 663585) (lf 3350935)) (node (lf 6644129827) (lf 55530505183301) (lf 129758144315562) (lf 3285391))) (node (node (node (lf 1368199) (lf 13422362631) (lf 1368199) (lf 1368199)) (lf 7315234859) (lf 5436465223) (lf 8389615675)) (node (node (lf 1220755) (lf 116559507521576) (lf 1220755) (lf 1220755)) (lf 846777897163456660) (lf 1117012018962432152) (lf 3490067)) (node (node (lf 837756402579759250) (lf 139653278580836) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021045) (lf 130307766132933) (lf 3408201)) (node (lf 99517145063587) (lf 1630279) (lf 16980484325) (lf 3539321))) (node (node (node (lf 630829) (lf 16912449543) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 8781650092566125297862) (lf 1720444884832075870)) (node (node (lf 99516339658901) (lf 15704948788) (lf 99516339658901) (lf 99516339658901)) (lf 3825541145) (lf 1024029) (lf 3244315)) (node (lf 2214846491) (lf 12819325103) (lf 130857454854342) (lf 3408215)) (node (lf 10846892702916925472774) (lf 127008023044291) (lf 16040943791) (lf 57349)))) (node (node (node (node (lf 548899) (lf 14362001413) (lf 548899) (lf 548899)) (lf 92919941079177) (lf 8560262142083443769480) (lf 17248919761)) (node (node (lf 1302673) (lf 15301640209) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 186922681532436) (lf 3252619)) (node (node (lf 13745439023113) (lf 136352864600136) (lf 13745439023113) (lf 13745439023113)) (lf 94905178124558541550600218) (lf 140202699612375) (lf 3309873)) (node (lf 1318945) (lf 11880144576919061954627) (lf 128108474212521) (lf 3359079))) (node (node (node (lf 565253) (lf 139271) (lf 565253) (lf 565253)) (lf 102815948431523) (lf 663629) (lf 25233924152)) (node (node (lf 1319057) (lf 116558433779736) (lf 1319057) (lf 1319057)) (lf 11363464596172608782372) (lf 136903762043093) (lf 3178765)) (node (node (lf 50031738724379) (lf 138552827412566) (lf 50031738724379) (lf 50031738724379)) (lf 33539064504349) (lf 6778806307) (lf 3473729)) (node (lf 11476983971) (lf 117111478853827) (lf 68726792429613) (lf 3359091))) (node (node (node (lf 79791760533807327459983364) (lf 14362001415) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094009381) (lf 7449731143) (lf 2072701)) (node (node (lf 1220629) (lf 126455112319016) (lf 1220629) (lf 1220629)) (lf 12752191654) (lf 14967070875) (lf 3277077)) (node (node (lf 1946378261) (lf 139653412798566) (lf 1946378261) (lf 1946378261)) (lf 139100905971869) (lf 129757943210180) (lf 3195211)) (node (lf 99517413531813) (lf 56630151028807) (lf 16980484269) (lf 3391869))) (node (node (node (lf 1679505) (lf 10200743953) (lf 1679505) (lf 1679505)) (lf 7449485359) (lf 12396576851988690042896) (lf 141304358756543)) (node (node (lf 7822122132367603810436) (lf 109963645616186) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12416622761) (lf 1826911) (lf 3178789)) (node (lf 4228112411) (lf 140200551866527) (lf 130857387475110) (lf 3539287)) (node (lf 11745435815) (lf 8486466157489704943750) (lf 17114718415) (lf 139269)))) (node (node (node (node (lf 1597573) (lf 15301640197) (lf 1597573) (lf 1597573)) (lf 101716705222821) (lf 1486237360290627659) (lf 1071986469257216176)) (node (node (lf 1433735) (lf 1916945) (lf 1433735) (lf 1433735)) (lf 11879702697) (lf 1761367) (lf 3326211)) (node (node (lf 10330428896601853558792) (lf 119860995244116) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916399583387) (lf 140202699579599) (lf 3473717)) (node (lf 270365) (lf 13624729795) (lf 136904835670185) (lf 3506535))) (node (node (node (lf 1613957) (lf 10200743943) (lf 1613957) (lf 1613957)) (lf 129204361715875) (lf 14027432139) (lf 136904835801273)) (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608667668) (lf 136903762043033) (lf 3293453)) (node (node (lf 10404368998033204142098) (lf 15705260122) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094074909) (lf 1876069) (lf 3178821)) (node (lf 55528088969251) (lf 117111747322053) (lf 16980484331) (lf 3539315))) (node (node (node (lf 7379382255801213173892) (lf 15301640199) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611234469) (lf 14966989007) (lf 140754468831420)) (node (node (lf 29139004497941) (lf 139649252048936) (lf 29139004497941) (lf 29139004497941)) (lf 12752044182) (lf 745549) (lf 3375385)) (node (node (lf 237589) (lf 138555109113976) (lf 237589) (lf 237589)) (lf 1564735) (lf 1892455) (lf 3342673)) (node (lf 6641602578041397330052) (lf 56630687948871) (lf 1957999) (lf 3539325))) (node (node (node (lf 1417373) (lf 12080021521) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 1761493) (lf 140754602934462)) (node (node (lf 47830836387863) (lf 125356808634426) (lf 47830836387863) (lf 47830836387863)) (lf 16711622825) (lf 8523604055) (lf 3211559)) (node (lf 6375858207) (lf 4228358177) (lf 128108608659625) (lf 3375457)) (node (lf 15503515811) (lf 1477224663142154248) (lf 131407411994799) (lf 10200743941)))) (node (node (node (node (lf 1335443) (lf 1916933) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 129207314784459) (lf 1007715)) (node (node (lf 1695919) (lf 16912449553) (lf 1695919) (lf 1695919)) (lf 3557187619) (lf 188022797295638) (lf 3482023)) (node (node (lf 101715094446217) (lf 136353669906516) (lf 101715094446217) (lf 101715094446217)) (lf 103366643761306) (lf 1144036915530088606) (lf 3391803)) (node (lf 1335331) (lf 55530236715075) (lf 131407411765419) (lf 3309933))) (node (node (node (lf 319495) (lf 12080021511) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 15906513101) (lf 136904768684216)) (node (node (lf 3422740499) (lf 139648178307096) (lf 3422740499) (lf 3422740499)) (lf 103366442524836) (lf 136903761928345) (lf 3244303)) (node (node (lf 102815008776339) (lf 126459138850916) (lf 102815008776339) (lf 102815008776339)) (lf 68723570810925) (lf 1603340847750594596) (lf 3227975)) (node (lf 55528894308389) (lf 7822338331541218279556) (lf 130307900350669) (lf 3424633))) (node (node (node (lf 630801) (lf 1916935) (lf 630801) (lf 630801)) (lf 15906250925) (lf 16040714443) (lf 2089087)) (node (node (lf 83418980732527781374738436) (lf 117659824472116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8120639541) (lf 696397) (lf 3490073)) (node (lf 10805813397) (lf 8523341871) (lf 1612349146651181094) (lf 3473749)) (node (lf 1368103) (lf 118211393167559) (lf 1648386740299874350) (lf 3441023))) (node (node (node (lf 253969) (lf 13422362641) (lf 253969) (lf 253969)) (lf 16040468655) (lf 1794263) (lf 17249067257)) (node (node (lf 10256777031044682629126) (lf 138550948364346) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 136901614280857) (lf 52232909938767) (lf 3457321)) (node (lf 14966595743) (lf 1441185969646010400) (lf 136904835915977) (lf 3514795)) (node (lf 22542605918217) (lf 119311039013063) (lf 140203773452463) (lf 12080021509))))) (node (node (node (node (node (lf 155655) (lf 13422862408) (lf 155655) (lf 155655)) (lf 10920724715757726105608) (lf 7969930299079227113608) (lf 17248936169)) (node (node (lf 385055) (lf 14362484822) (lf 385055) (lf 385055)) (lf 16040452263) (lf 981902380739608722) (lf 3195139)) (node (node (lf 14429708439) (lf 125357748158536) (lf 14429708439) (lf 14429708439)) (lf 67624059232283) (lf 69825364418639) (lf 3260715)) (node (lf 14966579351) (lf 6644342851) (lf 15638241449) (lf 3457381))) (node (node (node (lf 73733) (lf 16912523388) (lf 73733) (lf 73733)) (lf 1342097980676988962) (lf 1053955576194228418) (lf 3080313)) (node (node (lf 401425) (lf 98966247473176) (lf 401425) (lf 401425)) (lf 29140480991253) (lf 14430036119) (lf 3211529)) (node (node (lf 7969822190145161576584) (lf 126458199326806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094124061) (lf 193520355377184) (lf 3375425)) (node (lf 87650737709102135901454371) (lf 55531042054213) (lf 130857655943338) (lf 3309935))) (node (node (node (lf 1630343) (lf 13422878792) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 6376005711) (lf 8523833435)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 12819308711) (lf 1794139) (lf 3178773)) (node (node (lf 981871590655615122) (lf 15705358438) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021037) (lf 130307766132901) (lf 3424585)) (node (lf 125905424130211) (lf 47833655337027) (lf 15906676941) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 16912539772) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719403) (lf 1712209) (lf 1720444884832075838)) (node (node (lf 117108525703317) (lf 136351522422836) (lf 117108525703317) (lf 117108525703317)) (lf 8120639529) (lf 8389304397) (lf 3277083)) (node (lf 4228128799) (lf 12819325087) (lf 130857454854310) (lf 3424599)) (node (lf 10847144907794593103878) (lf 127008023109831) (lf 17114718439) (lf 1105925)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362386518) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402149) (lf 8560262142083443753096) (lf 17248886993)) (node (node (lf 1433745) (lf 15302008932) (lf 1433745) (lf 1433745)) (lf 3288719401) (lf 14564368533) (lf 3260675)) (node (node (lf 31337759301653) (lf 138551887888456) (lf 31337759301653) (lf 31337759301653)) (lf 94905178115550791936065562) (lf 122610245099679) (lf 3375413)) (node (lf 2214846489) (lf 13356277955) (lf 16712016073) (lf 3408231))) (node (node (node (lf 1122437) (lf 1187847) (lf 1122437) (lf 1122437)) (lf 129204227498147) (lf 630853) (lf 25233924152)) (node (node (lf 1450129) (lf 117657945423896) (lf 1450129) (lf 1450129)) (lf 11363464596172608782356) (lf 119311441764505) (lf 3195149)) (node (node (lf 50031738740763) (lf 139652339056726) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860085) (lf 6913024067) (lf 3522881)) (node (lf 93469629776035) (lf 125907571876035) (lf 1639370194458083372) (lf 3391859))) (node (node (node (lf 79791760605864921497911300) (lf 14362402902) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315234853) (lf 7449862223) (lf 1711436586065690684)) (node (node (lf 29138736029715) (lf 15704850472) (lf 29138736029715) (lf 29138736029715)) (lf 12752191638) (lf 14698504347) (lf 3211543)) (node (node (lf 237595) (lf 16644915320) (lf 237595) (lf 237595)) (lf 851282596235411612) (lf 129757943210148) (lf 3342667)) (node (lf 125905692598437) (lf 56630687899719) (lf 139104127590605) (lf 3416479))) (node (node (node (lf 1286277) (lf 10201735192) (lf 1286277) (lf 1286277)) (lf 4228243499) (lf 14027448521) (lf 140203773386943)) (node (node (lf 7822230220957683957892) (lf 116560715481146) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12416622745) (lf 6376087639) (lf 3195173)) (node (lf 6375596059) (lf 17114325167) (lf 15638257893) (lf 3391835)) (node (lf 15503532199) (lf 1646665) (lf 17114718383) (lf 1187845)))) (node (node (node (node (lf 1204359) (lf 15301910628) (lf 1204359) (lf 1204359)) (lf 101716705222793) (lf 120410416455883) (lf 1153052362329948336)) (node (node (lf 1695879) (lf 1917073) (lf 1695879) (lf 1695879)) (lf 11879686313) (lf 52232641372183) (lf 3350935)) (node (node (lf 10330428900450345598984) (lf 125358553464916) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105015911211163) (lf 140202699579551) (lf 3506485)) (node (lf 270361) (lf 1630403) (lf 9150634525732254580904) (lf 3539303))) (node (node (node (lf 1105927) (lf 10201653272) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 13758980293) (lf 140754200363224)) (node (node (lf 1812111379) (lf 15704719384) (lf 1812111379) (lf 1812111379)) (lf 103916265447589) (lf 136903762026697) (lf 3326221)) (node (node (lf 102815008792731) (lf 136354072559706) (lf 102815008792731) (lf 102815008792731)) (lf 8389107765) (lf 59930162520101) (lf 3227973)) (node (lf 55528894275619) (lf 125907840344261) (lf 15906726093) (lf 3252619))) (node (node (node (lf 7379454313395251101828) (lf 15301927012) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992683) (lf 16040730831) (lf 17181941948)) (node (node (lf 46731190542357) (lf 102266661453876) (lf 46731190542357) (lf 46731190542357)) (lf 1515577) (lf 1024091) (lf 3408153)) (node (node (lf 499741) (lf 139654620758136) (lf 499741) (lf 499741)) (lf 4228341807) (lf 61029808365639) (lf 3375445)) (node (lf 8412490009117514285188) (lf 98530627489893313900199942) (lf 69826438291535) (lf 3359103))) (node (node (node (lf 1679517) (lf 12080783412) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 1794261) (lf 140203706269886)) (node (node (lf 47830836371475) (lf 126456320278586) (lf 47830836371475) (lf 47830836371475)) (lf 16711622809) (lf 6376054815) (lf 3227943)) (node (lf 86441664369572614550798358) (lf 4228259873) (lf 16712016103) (lf 3408225)) (node (lf 15503581351) (lf 1477224663142137864) (lf 140203773485263) (lf 10201636888)))) (node (node (node (node (lf 1597587) (lf 1917061) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 129206509461699) (lf 1007667)) (node (node (lf 927837191354318982) (lf 16912621692) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187603) (lf 188022327394326) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 138552693194836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466155389082) (lf 1144036915261587614) (lf 3440955)) (node (lf 2617548835) (lf 55530505150531) (lf 130857723322570) (lf 3342701))) (node (node (node (lf 581639) (lf 12080701492) (lf 581639) (lf 581639)) (lf 1417261) (lf 15906480325) (lf 1153058409375531192)) (node (node (lf 10109040946669330530323) (lf 98967321215016) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 103366442524820) (lf 1117012018962530504) (lf 3260687)) (node (node (lf 120407194820755) (lf 15705342052) (lf 120407194820755) (lf 120407194820755)) (lf 95509714816837451367415836) (lf 1603336999258325028) (lf 3260743)) (node (lf 55528894341157) (lf 8412670170696942895236) (lf 130307900350637) (lf 3449251))) (node (node (node (lf 237573) (lf 1917063) (lf 237573) (lf 237573)) (lf 12684992677) (lf 14966972615) (lf 69827243663455)) (node (node (lf 83418980840616371454885892) (lf 119858847760436) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 31339638497305) (lf 1024085) (lf 3522841)) (node (lf 12684894365) (lf 8523341855) (lf 1612345298024710182) (lf 3490133)) (node (lf 56627600613411) (lf 127007486189767) (lf 16040943847) (lf 3473791))) (node (node (node (lf 385041) (lf 13422960712) (lf 385041) (lf 385041)) (lf 11745452199) (lf 1761475) (lf 17249050873)) (node (node (lf 10268893331) (lf 139650460008506) (lf 10268893331) (lf 10268893331)) (lf 136901614182553) (lf 69825364451415) (lf 3522857)) (node (lf 10671579287) (lf 1441185969645944864) (lf 136904835915945) (lf 3309923)) (node (lf 26940786647049) (lf 119311039013061) (lf 9372022478413690945710) (lf 12080685108))))) (node (node (node (node (node (lf 286739) (lf 14227767301) (lf 286739) (lf 286739)) (lf 10920724719606218145800) (lf 8560226109437932765320) (lf 16040927441)) (node (node (lf 647215) (lf 14630469649) (lf 647215) (lf 647215)) (lf 16040583343) (lf 1744981) (lf 3219847)) (node (node (lf 7895918115861830975622) (lf 126457259802696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 94905178124558541550665770) (lf 69825364418591) (lf 3309867)) (node (lf 14966841503) (lf 5033746499) (lf 136904835899593) (lf 3506533))) (node (node (node (lf 172037) (lf 17046683653) (lf 172037) (lf 172037)) (lf 1342104577880981547) (lf 1679437) (lf 25233924152)) (node (node (lf 663569) (lf 102264782405656) (lf 663569) (lf 663569)) (lf 31339638464533) (lf 122609976533143) (lf 3227913)) (node (node (lf 7969822190145161560200) (lf 15705227350) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8389107771) (lf 6913040483) (lf 3408193)) (node (lf 11208532131) (lf 55531042086981) (lf 1941613) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 14227767303) (lf 40134926082057) (lf 40134926082057)) (lf 4094042157) (lf 7449747535) (lf 8523833403)) (node (node (lf 1237139) (lf 119858042454056) (lf 1237139) (lf 1237139)) (lf 12416508055) (lf 12765696389844702937114) (lf 3195157)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 128108474179749) (lf 3457353)) (node (lf 125905692565667) (lf 56629748359235) (lf 15906676909) (lf 3219847))) (node (node (node (lf 1286289) (lf 17046683655) (lf 1286289) (lf 1286289)) (lf 3288719399) (lf 5436465225) (lf 1720444884831944766)) (node (node (lf 117110136316053) (lf 138550545711156) (lf 117110136316053) (lf 117110136316053)) (lf 8120639513) (lf 8389304349) (lf 3408159)) (node (lf 6375612447) (lf 17114325179) (lf 127558852591782) (lf 3473751)) (node (lf 11342766243) (lf 7896134315035445444742) (lf 16040911055) (lf 1089543)))) (node (node (node (node (lf 1204357) (lf 14630469637) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 1663051) (lf 1153052362330144976)) (node (node (lf 1695889) (lf 15435874321) (lf 1695889) (lf 1695889)) (lf 3288703017) (lf 14295802005) (lf 3285391)) (node (node (lf 84626873552489231146975240) (lf 139651399532616) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 105016045559979) (lf 140202699612367) (lf 3391797)) (node (lf 270367) (lf 13624713411) (lf 16712016041) (lf 3424615))) (node (node (node (lf 1220741) (lf 1105937) (lf 1220741) (lf 1220741)) (lf 129205167038635) (lf 7315497029) (lf 141303956185273)) (node (node (lf 1712273) (lf 119856968712216) (lf 1712273) (lf 1712273)) (lf 11363446580124630417428) (lf 136903762043081) (lf 3244301)) (node (node (lf 50031738707987) (lf 125358956118106) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860077) (lf 6913024035) (lf 3547567)) (node (lf 1351717) (lf 125907840311491) (lf 1639378441399271468) (lf 3424627))) (node (node (node (lf 110512261243017) (lf 14630469639) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 14027448523) (lf 141304224653501)) (node (node (lf 46730922074131) (lf 136350717116456) (lf 46730922074131) (lf 46730922074131)) (lf 12349390998) (lf 122060489179290) (lf 3227927)) (node (node (lf 270365) (lf 16913350780) (lf 270365) (lf 270365)) (lf 1135011022429847708) (lf 127558718357668) (lf 3178833)) (node (lf 125906229469349) (lf 47834057990211) (lf 139104127590573) (lf 3441021))) (node (node (node (lf 1417349) (lf 11274616849) (lf 1417349) (lf 1417349)) (lf 7449468971) (lf 14027432137) (lf 140754603065566)) (node (node (lf 1237015) (lf 117660227125306) (lf 1237015) (lf 1237015)) (lf 16711622837) (lf 8523604059) (lf 3227941)) (node (lf 4228112407) (lf 17114325151) (lf 136904835916005) (lf 3342685)) (node (lf 11745419427) (lf 1477224663142154308) (lf 140203773485287) (lf 1089553)))) (node (node (node (node (lf 1335431) (lf 15435874309) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 129206509478091) (lf 1153052362061512880)) (node (node (lf 1433759) (lf 16643981329) (lf 1433759) (lf 1433759)) (lf 797232803100295312) (lf 188022797295686) (lf 3416479)) (node (node (lf 10330428900450345582600) (lf 126458065109076) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 104466222637226) (lf 1144036915530088654) (lf 3522869)) (node (lf 88521357631641) (lf 1663171) (lf 131407546245323) (lf 3178861))) (node (node (node (lf 73735) (lf 11274616839) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 15906480331) (lf 140754200363192)) (node (node (lf 3422724115) (lf 136349643374616) (lf 3422724115) (lf 3422724115)) (lf 103916265447573) (lf 119311307448473) (lf 3162383)) (node (node (lf 102814874558611) (lf 138553095848026) (lf 102814874558611) (lf 102814874558611)) (lf 8389107757) (lf 55531981545509) (lf 3260741)) (node (lf 29140078370853) (lf 125908377215173) (lf 15906726061) (lf 3375481))) (node (node (node (lf 237585) (lf 15435874311) (lf 237585) (lf 237585)) (lf 15906218155) (lf 13893198023) (lf 16980476092)) (node (node (lf 46732801155093) (lf 109963242962996) (lf 46732801155093) (lf 46732801155093)) (lf 3825639465) (lf 745501) (lf 3424537)) (node (node (lf 10537361557) (lf 139654889193596) (lf 10537361557) (lf 10537361557)) (lf 4228341791) (lf 61029808136231) (lf 3391829)) (node (lf 8412526040113556504708) (lf 98531217785703672605851654) (lf 69826438291503) (lf 3383707))) (node (node (node (lf 1679533) (lf 12482723857) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 1745091) (lf 141304359002361)) (node (node (lf 10256524826167014998022) (lf 15704997946) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 101716973658265) (lf 8523604047) (lf 3375401)) (node (lf 10805829783) (lf 11806195463340117327904) (lf 15638257865) (lf 3440993)) (node (lf 8486285992611741450374) (lf 114912455614661) (lf 140203773485231) (lf 11274616837)))) (node (node (node (node (lf 1597603) (lf 16643981317) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 129207314800843) (lf 811059)) (node (node (lf 1187857) (lf 17046683665) (lf 1187857) (lf 1187857)) (lf 3959840803) (lf 1540282755446259734) (lf 3547567)) (node (node (lf 7969714099905612644488) (lf 139652204838996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548349) (lf 778321) (lf 3178813)) (node (lf 2885984291) (lf 55531042021443) (lf 130857723322538) (lf 3162479))) (node (node (node (lf 1122439) (lf 12482723847) (lf 1122439) (lf 1122439)) (lf 3288703019) (lf 1062963875027697860) (lf 8523849851)) (node (node (lf 10134659219) (lf 102265856147496) (lf 10134659219) (lf 10134659219)) (lf 101167217803412) (lf 977398781112287384) (lf 3293455)) (node (node (lf 120409073901723) (lf 136354743648356) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665325) (lf 13134568224772871192612) (lf 3342663)) (node (lf 88253503491431971867082756) (lf 8412670172895966150788) (lf 139104127639757) (lf 3473785))) (node (node (node (lf 368645) (lf 16643981319) (lf 368645) (lf 368645)) (lf 15906218149) (lf 16040714439) (lf 69827243663423)) (node (node (lf 86321931657363) (lf 125356405981236) (lf 86321931657363) (lf 86321931657363)) (lf 66524279119913) (lf 696349) (lf 3162395)) (node (lf 12684861589) (lf 69823216705583) (lf 1612349146650951718) (lf 3539285)) (node (lf 56628003282983) (lf 127008023060679) (lf 17114718443) (lf 3506559))) (node (node (node (lf 647185) (lf 14227767313) (lf 647185) (lf 647185)) (lf 12819226795) (lf 1761427) (lf 141304291885304)) (node (node (lf 10671562903) (lf 116561655005256) (lf 10671562903) (lf 10671562903)) (lf 1116994424494424216) (lf 52232909938719) (lf 3162411)) (node (lf 12819095707) (lf 1441185969377509408) (lf 128108608430249) (lf 3375461)) (node (lf 89462576903014139050622984) (lf 128107132035269) (lf 16040960233) (lf 12482723845))))) (node (node (node (node (node (lf 548883) (lf 14228168788) (lf 548883) (lf 548883)) (lf 10920724719606218129416) (lf 8560262138234951729288) (lf 17248919785)) (node (node (lf 9961593105864873607174) (lf 14630920282) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 5704818709) (lf 3227907)) (node (node (lf 1253401) (lf 15705112648) (lf 1253401) (lf 1253401)) (lf 94905178124558541550665754) (lf 122610245099727) (lf 3211569)) (node (lf 8191210140627843104918) (lf 6644359235) (lf 136904835899561) (lf 3539301))) (node (node (node (lf 303109) (lf 17046741118) (lf 303109) (lf 303109)) (lf 129204361732267) (lf 7315497035) (lf 25233924152)) (node (node (lf 1187977) (lf 109961363914776) (lf 1187977) (lf 1187977)) (lf 33538661720085) (lf 119311441764553) (lf 3326217)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 33539064504365) (lf 6778806339) (lf 3440961)) (node (lf 11476967587) (lf 97926090784102505085681668) (lf 68726792429645) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 14228185172) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315267629) (lf 6375989319) (lf 8255135803)) (node (node (lf 1269907) (lf 125355600674856) (lf 1269907) (lf 1269907)) (lf 12819161239) (lf 14967070923) (lf 3227925)) (node (node (lf 2214830107) (lf 138553901154406) (lf 2214830107) (lf 2214830107)) (lf 139100905971885) (lf 130307497435301) (lf 3490121)) (node (lf 125906229436579) (lf 47834058006599) (lf 16980484301) (lf 3375485))) (node (node (node (lf 1417361) (lf 17046757502) (lf 1417361) (lf 1417361)) (lf 4228259887) (lf 5436448841) (lf 1720444884026638398)) (node (node (lf 117110136348821) (lf 139650057355316) (lf 117110136348821) (lf 117110136348821)) (lf 66524279021593) (lf 12839492371139302883356) (lf 3359011)) (node (lf 2080595991) (lf 140200551866543) (lf 1071984270166769830) (lf 3490135)) (node (lf 127004935774371) (lf 8486466154191170060422) (lf 16040911023) (lf 1106053)))) (node (node (node (node (lf 1335429) (lf 14630821978) (lf 1335429) (lf 1335429)) (lf 128105521160359) (lf 1486230763086635074) (lf 1153052362330144944)) (node (node (lf 1302663) (lf 15436226662) (lf 1302663) (lf 1302663)) (lf 11215841098488869093392) (lf 118761551593620) (lf 3293443)) (node (node (lf 10330428900450345598996) (lf 117661971955796) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 105016045559963) (lf 140202699612319) (lf 3424565)) (node (lf 2214830105) (lf 1614019) (lf 15638012073) (lf 3457383))) (node (node (node (lf 1351813) (lf 1187975) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 893005) (lf 141303956054201)) (node (node (lf 1204243) (lf 125354526933016) (lf 1204243) (lf 1204243)) (lf 11363464594523139899412) (lf 119311441666201) (lf 3260685)) (node (node (lf 10404224882845128286226) (lf 126458467762266) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094074925) (lf 13060754226330580041762) (lf 3490115)) (node (lf 29139809902627) (lf 125908377182403) (lf 15906726117) (lf 3506547))) (node (node (node (lf 6198790635083801870468) (lf 14630838362) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686315) (lf 14027448519) (lf 17181941996)) (node (node (lf 46732801122323) (lf 138549740404776) (lf 46732801122323) (lf 46732801122323)) (lf 104465954029718) (lf 745557) (lf 3277079)) (node (node (lf 4093878293) (lf 17047568510) (lf 4093878293) (lf 4093878293)) (lf 1135011022027194524) (lf 129757741613220) (lf 3211601)) (node (lf 125906229502117) (lf 56630687883331) (lf 9298226494919463764140) (lf 3506557))) (node (node (node (lf 1679493) (lf 11275477032) (lf 1679493) (lf 1679493)) (lf 4228243495) (lf 941365585509941392) (lf 140754603065534)) (node (node (lf 47830433718291) (lf 119859250413626) (lf 47830433718291) (lf 47830433718291)) (lf 12416524441) (lf 6376054863) (lf 3162407)) (node (lf 6375596055) (lf 1144019321196232862) (lf 128108608659657) (lf 3318163)) (node (lf 127005338427555) (lf 1477220814650114056) (lf 131407411994831) (lf 1187973)))) (node (node (node (node (lf 1597575) (lf 15436128358) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 129206375243971) (lf 1153051262549885104)) (node (node (lf 1695903) (lf 16644186232) (lf 1695903) (lf 1695903)) (lf 3959857203) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 119307817394327) (lf 15705210964) (lf 119307817394327) (lf 119307817394327)) (lf 104466222637210) (lf 1004422578034032798) (lf 3359035)) (node (lf 88521290514576) (lf 1613893) (lf 131407546245291) (lf 3195245))) (node (node (node (lf 188423) (lf 11275395112) (lf 188423) (lf 188423)) (lf 837765199746654370) (lf 14027432133) (lf 140754200232120)) (node (node (lf 1812127763) (lf 138548666662936) (lf 1812127763) (lf 1812127763)) (lf 846777897163456660) (lf 136903762026649) (lf 3211535)) (node (node (lf 120409073885339) (lf 139652607492186) (lf 120409073885339) (lf 120409073885339)) (lf 8389107741) (lf 1603340847750594628) (lf 3342661)) (node (lf 55528357437477) (lf 125908377247941) (lf 139104127639781) (lf 3408249))) (node (node (node (lf 368657) (lf 15436144742) (lf 368657) (lf 368657)) (lf 11879686309) (lf 14966972619) (lf 140754468831420)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (lf 3825639449) (lf 8389353557) (lf 3473689)) (node (lf 12684861595) (lf 8523341883) (lf 1612349146651181126) (lf 3424597)) (node (lf 8412526040113757855876) (lf 127007083520195) (lf 1648378493358686254) (lf 3408255))) (node (node (node (lf 918828892453732484) (lf 12483436602) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819243183) (lf 1745043) (lf 17249067261)) (node (node (lf 10256777027746147745798) (lf 136351925076026) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 136901614280873) (lf 8523603999) (lf 3424553)) (node (lf 12819112095) (lf 1441185969646010416) (lf 15638257833) (lf 3490145)) (node (lf 1384489) (lf 128106595147973) (lf 140203773452495) (lf 11275378728)))) (node (node (node (node (lf 873787397950718084) (lf 16644087928) (lf 873787397950718084) (lf 873787397950718084)) (lf 25841543503907) (lf 129207314768067) (lf 203417839222834)) (node (node (lf 139273) (lf 17046839422) (lf 139273) (lf 139273)) (lf 3959840787) (lf 14564384919) (lf 3383707)) (node (node (lf 7969822190145161576596) (lf 119861129461846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094124085) (lf 778273) (lf 3277117)) (node (lf 6644080675) (lf 46734412161093) (lf 1071986469458493610) (lf 3211631))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (lf 3020251173) (lf 1695823) (lf 8389615707)) (node (node (lf 10403094675) (lf 109962437656616) (lf 10403094675) (lf 10403094675)) (lf 103366241058964) (lf 1117012018962530456) (lf 3326223)) (node (node (lf 120409073868947) (lf 138553766936676) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665309) (lf 1603340847750348836) (lf 3375433)) (node (lf 88255274378863047984037892) (lf 8412670172896167501956) (lf 139104127639725) (lf 3506553))) (node (node (node (lf 368669) (lf 16644104312) (lf 368669) (lf 368669)) (lf 15906349229) (lf 16040845519) (lf 69826438225983)) (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (lf 66524279119897) (lf 1024077) (lf 3195163)) (node (lf 1302559) (lf 69823216705567) (lf 128108608413863) (lf 3359063)) (node (lf 56628003266595) (lf 127007486173379) (lf 16040943823) (lf 3539327))) (node (node (node (lf 385031) (lf 14228267092) (lf 385031) (lf 385031)) (lf 16040452267) (lf 1794243) (lf 3162371)) (node (node (lf 14429659287) (lf 117661166649416) (lf 14429659287) (lf 14429659287)) (lf 1531963) (lf 69825364451407) (lf 3195179)) (node (lf 14966579355) (lf 1441184869865881632) (lf 16712016101) (lf 3391845)) (node (lf 10920724719606218145828) (lf 128107668906181) (lf 17248936173) (lf 12483338298))))))
set_option maxRecDepth 524288 in
private def p2443930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26940ec82e10fea07ac40a8a6706a21d4c3fe832509b620142598801079626ac34f87170f120c1c30e855a935700a4011873f07dd1d4e1a8802900460d944128a610fa61a7c39f875313fa26ac40246d78dae26de16b87f88daf0b4c31c89a50dae0b843fa46d78052008c512857b100226dc40a420b81da27241058193004a008c08a86d70d321be43a28a110ff2294453c831d14c929e61998a508417082c31781930046009408a86d50d2e1c9c368869f0fa60b2c1a8837914c2209433a836510420c943fe420b8326008c01281150dae1a6437c86d50d2e1c9c10587f914a20ccc533420b804e008c50789a505da0d440ec863906f20c7410182b904161fd253bc6950da61bda53ac81514662042539c6950eaa1222524c6990dae1bda4efc3510595272640486fb139220124e5c2ed0c7127262678a488df711c440446f78326045236fc3410ca91b762e180768d0b1a7437d43038ba61982180c7bb0ded016e07680250046059c0c983010d0a016c4ef881c80b7272436e86810e3a016c16b8a6f0ff20176507805d104a0d9433a89ca80bb18f4533405b824e186c02e805b004e009401181150da61b5434a86970e1a1c9c15687f9141e0d441bc831d06061ff419d89810c7a2092342c1670602272436f86850d9600043f080f894ab278c4ce4a4988f22032180c1930602295440e4a338052009c4e84a1f876a152250ec5c71465277e1728a308603064c07689df06a2283c3fc8351024e0b5c528831d060228724efca490326059c0768a1f13be209433c8a6f85a600a401182d705c21fe43fa89a503d618d440a8591100226de53783cb136e1e42535c4d30261277e07681670326292450f89df14d529c6292855694df07640f585910b0e20544008811079629b6292855a935712cc4d54a6b85a60b843fa858d0c69277e50f82d705c21fe43fa89a514c21fe453381eb13be2052534c9fd1009277e3ec86970ec613c42c689df09b620142598a5f1001299e33d882094bf0f2c24a4a1f804a008c08a86d10daa1b5c34f86970d321f4c39386f90e8a287c50887f914a2297c5338824942707ac2b14a118052009c01189a505da076431a8a13040628444004a67824e0c744c087fd064a2996329882094bf008c01281150da21a7c3e986d50d2e1c9c52f837c94c72094530c4f10cc9287e093837906fa297c41286751042287c19283650ff9297e02d87e900021f8433286630a0613ec13486b694ab0b9452a4a5d8fa6296e34f87b50c45296628885f70cd9295e1ee856094ab00940118a3094a707ac4f24a51804e009401181150562293e51c86d293e719bc4f986709493016c0b380010fc203e436586850dbe04c45248808949b0a0404d4a4b8d2e1dd2524c471099e2012523c5730c6529161768636948728e43924a418db228fe34d87bf0c4d28f627a8523147711143304a13804e008c2c88a1294731f2c3864a3793d6198251ac7cb0efd28ce2e480769463189c08a87bf145f1de436c4a2d8b1618ca515c6970f7128a63e186dc944f1ee43dd8726944b16444ef4a238cca112c3314a21863a194a50fc31d064a287618b87fc8d6f021c09886b714371f1436f49c980b600044e44a17942e1c2a4edc62713b6199250cc4950892198250bc69f0fa6199250ac341062d284e10187f494230fbc3fa83cb03d62052507c2ed0595283634c86f89417173403b4a098bc619ba503c7b7140b1f2c3e44a03895218e2500c4a90c6d27fe0f582cc93fb00a4012848893f713b433249f98fea009c01189b5040527364e686f893ef261415447158d3a1c524fac3450ca927ce28985eb013527be4f7875493e3279c3fc49ef8d2a27b63db862693d7276c31349e98cca20924f3c6290f6e1f2c38682ac93cb0ba416649e389121e0c3d387588eb71d6c3bc871293c31f2c3aa49df85ee18e24eec97f0e21276e3da89d98faa1f4a4eac52513a9275e4cf87b493ab00a4013853b13a7261c314468d8d1a04c24e8c5250a75273e3a289cd8f4e1ef237ec6810dfa088a4e5c7fd0c822082379c7b30de5272609786470261271e18289c58d3e1c5a4e1c7eb0fc60d8c1b0809a93831a7c4dfc7b50c5126f614b89bb804e009415649b5936a1be24dcc3b5081526de1f787478d361d1a4dac6990f7a18a24d9c5b70ca126c61e884950896155a4d7c7630f761f624d6c3dd0ac91ce63d98738935720044d4c3cb07dd13e627c83d10929269e2f18614930b18a4381c9850e191a36371868d0e06088a4d2c2ed0599268e3d0870293430a5c19582a8933f1f543c4499d874614ea4cdc5250a7126662a6854b0876171403b49978a9a152c21d83b8932311744c84995846a168a4c9c5db0b452646142809a931f19e4336498d886a193a4c5c36906ce026a4c4c5e90cee19b24c3c77f130b1f2c3db478f8f4e1e3a4c1c1ad0a9d26061b2831692ff1a643c1497d86ca19ca4bdc50f0a1a026a4bcc69f0ebe12524bbc1d905a116fe00581bb0b7d25d61a285bc92e716742d1825f086a01da4b8c365062925be35b86ab80c61a14355496d8d02033c4b5c67f001525a600585bf80c619fc3e186a88b7b16fc2de807692cf0ccc32549658016021c34187c50d6d258e35b808692c31a5c3e6495f871a166a4aec47b08fa007a4adc1eb0ac9256623a847701ca007c4abc1c10579) (ReplayFast.packedGroup 6 0x2bee2598afa8eaf1eec3ab47818f761e0236ac7bb0da92c3658687da8e871eec3a14b0f88f2220a586c78f0aad2c2e14b831f156d2c262f6866c960f19dc2f1866c960b0f2c581c4950aae2c063c78764938302b4053882f011a102420583a907d11e264e08788956b02b40558ab495ff04744354ad9815a02ac2d28ad90c212bf61a882c895f716144dc4a3f947e12524dcc0ad014e26e257cc2e30c552bde1e0849495eb04944354af38ade287a578c08d00d200740d384210b412bbe2c08a1e95db170405680ab0cf615fc30b4ac989da190c5644aeb839a15c42a64ae986ae198a573c3cb14e12b962db889295c72afc2b044838032007424146b98d72021a570c3cb09352b7e503862295bb15ac2a446bb810e1aec3d086cf01e92ad62e88ab50c252b6e5608ad98bb6224a207c385081d2b5e16f862695330b9c54c886e8eef1de43bb4ad5880621ea569c0a9014e0be425b8acc95a30d943374acf8ea61dc2566c0e502492b2e33e8612959329743304ac786a219ba562c67714952b0e0dc899a94cb12c45324ac1815a02ac33d85730c292afe2e88660957b169429b47b98f72188a55dc0d505592ae63ec878d8f761e3255bc1b9055227744ce4ab58b62224a559c2e50c4d2a963b087cb0f55292e55288928f73292c3dc4ab183720ac2557c1b913a12ab63a987b480cb022403280c702852aae044882f018a0412554c499147f28fc3b34aa785d60492552c0ad015617742d88612954703b45074aa18156029c1788808953f0c7432a4a9d85ee18d254dc9a90a712a6605580a705a6202254bc9870a712a560f88568952707c42b24a918cee1942547c357151b064c1bc472b8cee193a34ec69d0e552a2e27886609513064c087496192c21e02543c2ed057129de05580a714ed2a162ac888e95070e641e183ee950315cc33d863494ff0d4416846838f8a1a0a4b7c96f010d29f6124824306fd29de178821a94df03441554a6381aa12224fcc2d913e30a5c18f82a8934f02b40558677134d27be3548062936f0e8c29b496b85361a06340896a8f47035415546bd810e175c35e876f0f4526364ee853892bb0e3421983bc858b069416282bc901307ac10c4801887210dc2a4477f8bce07bc2b14755931a108234fc3e30d3d1c362f386148df30b6c02281148d3324ac254891c8d2b116422686148a7b17a4235861481ef0f6c2b0400181ee1fd436b80010d321fe41718029004e009431387b70d2a1c343bf82b1055a0c74199861d104219442d285c10a791a6653786d701ee1fd417186988d7f15d42b1469981ee1fd436b80ed004e008c31287bd0d320b3437c81d9040503de02d87f105de1b5c35f88010eaa202407680f713fe20523aac9b701da257235fc6d700b61fc43aa86be93d30b6431349a9930e188a35fc9a90ff226dc02d87f1009a03b4091812102b21b5c16c87eb032e025c35f49b780b60bbc3f849a98dae016c3f889a90eab12d43aa49a98dae016c3f882f5009a03b409080e50ea925763f1802112ba1f4e0f282cc80031b5c0008755900a27f43aa86950d2f1edc311400180021b5c3e9869692b3297433247458f4e1d123e9c6d70002256416c87f881ef1f4c07b495985a6016c3f887e3004225623e9c7450d321ef4311469785c61fd2000c6d7004e009400087f90d2e186c4f346978dae1a5c4f7469f8bca158234bc6970dae00043fc80ed08e2202431387b50f6e1a7c34a87d30e1a26f43fe82cb06a20d9453146bf930a03b44db46978dae00043fc805b0fe2009c01282ef0fea11c440486270f6e1a5438682b10666208433b882509e21b5c0768027004618943da87b70f7a1a7c34a86990fa61c3437c89bd04061ff40ec82d106a20d944f446898b4a1522000c6d70052009400086270f6e1a543aa8489100a1afc4128677104218fc4f8400194ee29bc36b805b0fe2000431387b70f7a1a5434c87550e8a27f440284b5100203dc40a86d701da0b340ec81eb13f103de01480231351000602d87f101da00043f088090956201407b82cb0d9a0d4434486b90dae1fa43f086270f6a1ee434f86970fa61c9c26d88210cee20943318665089605bc28f808714f709a41be4a7993c21eda53bca6f0dae016c3f880ed05960d4431387b70f721a5434b87550e4e27f440280e5023e0aec0c4831d06f127be40289ef13f929be02d82eb0fe1299e179863694cb0be431b4a5193b21f1a524c4b10c71272636c855a8daf20744e4805b0fe20bcc31a863714921d6434c87830dad292625b8a68942317744c749c9903a272433d8a1094771a7c3e98a609423208426989f188e620324e4c8050cf6136c41049c383b20b324dbc9bd0ffa270c16549ab89e229844cfc9af09291d8e3dd87628ea71f543af46d9933e1df236bc5730afe29d235fc61b0c32009c01286450c7a1ff4410881913e200a401383410c4e1edc34a877f0caa16942db853d8a7a204234dc1cd0b06152a349c3cb0aad110e0e685830b5e152a02dc05b103a0b9401280230c4e1efc34d86d90ded082e2218a3a80bb021c34986be80b703b44e4805b00ba1fe416b805d0ff2186c01380250046082a02ec05d14de00940118a490df21d14508405d8c36009c012802300ba1fe416b820b855a29dc386405b9392016c076820b0dae29ba38bc32b060d1b5e4db86d7141e)) (q (ReplayFast.packedGroup 6 0x14e0158052809f00ac027405180560142024c09f0091011e04f80468097027c0254049806a0122023c035008d012e01a804a81371f9c04d4017802e026a00ac0150135004e009809a803f212c00f47c3908e007a3ddc863003d1ece42f801e8f63219c00f47af90b6007a3d6c843003d1eae41d801e8f5320cc00f47a190ae007a3cbc853003d1dee41b801e8ef320fc00f476f909e007a3b5c82f003d1d9e416801e8123024400f408f811e007a021c043003d0106020801e807b00f400f40338066007a390c7e3003d024e049801e807f00fc00f40638e42018a005c72100151a9e39086a68d1f1dbc34746918f421a42345c7a10d151cee3d0873a8e6b1e8439a46878f661a1a376c7b30dd91b363d986cc8d8f1ecc36346a58f661a923a4c7c50f2d1cbe3e287488dff1f1437f46eb8f8a1baa362c7c50d891bbe3e186ee8d671eec359472d8f961eaa38cc7cb0ed51b9e3e587188d5f1f5435741a38faa068a36dc72d0db50e263bc838881771de405d46e58ef21d9a30fc7b10c3d1b063d7861e8d671eb430f46af8f52187a297c77b0a5d0e26397838883471b9c0d141738dca05ca05dc6c10175018e35980628d5b1ab403146918d5e018a005c69100151a3e347800a8d171a2c00546878d0e002a599c043166519fe013867e93e714944f949c189662702598c04316612d4617d8b50851f028c14740d9804a036206dc02501b506f601381bc837f009c0df40f9806e03e207ac03701e9078601c81e083c700e40f143d380760f4a1eac03b07a90e9e01483a68093008c02440478046011a234c0a508d1012e011804a96ff18f44b34b7d8c7a198a3c1c0ad0f052a862bd8aa087d3010c1f443e580860f921f3c04307cd0eee01883ba80a700f4029446f815a11ba074c02d01d103ae01680ea852b02ac14a404f807a013a028c03d00a126460218990820b00fc08243b980620ee20ebc02f03ad065e054819683eb01040fa43bd80620ef21dfc031077d075601781d483a700bc0e941d1805e0742591c43316452576018895c8dd3161c31c467f8a4a14ac296800b037e19fc3e186e896f7064c16b837896f301d41a74b77883a166a5bac45f08a21852229c60f08a6185a5b9c41d0bde166a5b6cb6d0c4d2dc64f58a8a8e1f1eec3874b6f8b72166c219854896db1f243db4b6b82fe0c5a5b4c5b30b6a01da35ac22d0629021e35a808696cf095411c4b6588c6148a5b1c4f70cc91ac6031876f0d612d8627d849496bf16942a74b5d8c7a192a5adc52512251a0e341800a8e671ecc3994b59809a046a5abc1a906292d5611c831496a717441e0856096a3013425c81228f931f2c3e4864a969f094418a4b4d8bda19ca3afc75f0c4518ee2c884ad0c752d2e11a8314969314243394b478b0e18d25a2c5910c711d7e3da87d50ebe12625a1c3b30a9125ce18d831502ae25ca36ec5b70b3917162e286dc968324542f68916967f14e429f8527074d2cf60f582c8967707c41684b3987b6159259bc623155a127259ac5050cc92cce1f2844f08ba1842598c36313212cbe30d89f6888313bc291844109292cb603980750695293e0bb82ca949706141b749f38c4a275c2ad4997857a0ae40ae80e88f4f265c018854c8f0710e423746d98db21e0c01f8041134a20ea3c1c783149619e44f9836b0f4d1eae3d5861e8f4f292c3c187a6949b070c2a546d988f21b623d3c36d01351b663d386d89317010452647a78f06292c33c85b10bba2a443378a4f061a262c2cf80170ea91b663c1867914961b643d38b2b8bd60d9c33747a790b61e9a58ec58d05e218d23c1c51113111b6633c8a2d0db22a442d88a4b16522c74338898906da1e0a594c5eb164f0dac3374b1d8a2614443c14a2d895a28b23c1c85b01351b6633c8a4b149e17a42f587830e5617042fe863309621b623c1c297164d1b6631086490db217743c1893a949f0c7452586790cda19bc2888513165218d431984a9096212b417882d306d62c7404d8297108620dc4238833008a064c06a8115149e0aaa594c679149619bc33685110a260c742b9857f0b1616341b58b1d01360a5c42b884310a620dc29282d5156e11c44234a4b8cf2292a593cb1d0f4e00fc0208b168f4f026c4c587a6963b20fc04d897b86da1e9e28986708f0719dc39585fd0c6a0b4c2d285e30bba2c7c18e897b07462adc29b87830f4e1c4415580d505e222824bdc72b0b8e17ac2f485dd1006210c50e815712f62c6e26789008db32c6c36c8b1d0e562c9c2fe86330952177449249dd837227745614b2788e2249a592c85f01352c762ee89168db3177458e86d9122d25ee4bd8423899a0e5421146d98bc6177458f84730db12c7e29289428db317442f185dd0e562c7c36c848f1286252c2598931120e0f2c2758b028db317442f185dd0e5617f42d2831d16360e5c0188a1d068a2c9436c8b270c66252a35ac7c30d692c9e48384b312952c961cb894511e618d414b82d305e223240dc853713bb277415446d987961b62591c38d08452c8649984b312011b662ab86d90a6d2c7e016815d14392c762ee893a954b187c5528494963719dc33c89508d53018c2eb86a90f3b1f0c3ce4a5b94b61d7a58cc29705512c5e1b282d0962b19d43364b138cf218ca4e0c58b13812a2e31e8a8a95ab02b405383c107962b52588c5af1125) (ReplayFast.packedGroup 6 0x1acc34e838706ae0c7c1bc8b1905562dec0c6819f01622fea611c68b0d9d304e267891494771c045f08a3b1826239449489550afe18cc25b8357063e22dc610ca6116f6307e34e87de9827304c60ec94f183716dc3274c13975a2f8460988bb11b623641ab8a610fb21f7c3b1869d092a126460d887110721fe43198635096e12cc16988a311aa064c07883c706fa0de426a84d1048a0a2c4b74c1b8ada161446f83cb11a930662bf854a98272eb45f08c1317661f7c34e8357063e2dec45584b70afe18ca609c297090a2f8460988c506ae0b5418f8a61182f1f643eb87df0e1e1b9c34e816185560c1c5bd8379028e02cc0b08c158262036436386e098270a5c60987f5106a0d5c18f8a610fb21f5c3ef87630d661b9c34e849509320c141838b7b070e0684095812d17f5304e14b848506ae0b5418f8a610fb21f5c3ef870f0ec61acc373869d16320aac24a8499060e2dec01381af016200ec1c3812917f9304622e83e497b715b42b04a3b8e022eb45f08a3b11ca25444678bb512a928ee5f08bdb11ce238c51d88d897b714c45d68be1052e2f6c4a9882510ca234449582dd0c4e1edc3da8a390e5a1d4c24a8499070e0c7c4fc82ab035a06bc058868f129e14bc2db83cb0a9e0ed44864bdb975a2f845ed88cd181f29745d94bdb975a2f845f487d914562f6c605893297b71f7c34e8bdb0dce28e414b848506ae0b5418f8b7b05560c1c1828b1906ee04a4096819d036a301e1458bf781b21bf43614be997c22eca34bc72d0d2d2d06227846e8e032eb428a8be105fe2d0438088dd12822fa449e8bb30fbe1a741ab831f16f622bc25b883b0c6d2fa64638bb5976a302a380c51505fe2d045d68be10e022fdc5d68be117d2301c6014c0d86be0d744b74c0b85ba189a603cbad17c2301c4a988d11813208c38189e8980f285c4668a3b976e189c1ab8a3b0f691c065d68be10e022fa649588c3142e2362380cbe10e022fa449b4bfd81b21a2c36448438ae618d2380cbe110861c045fbc8e517ee233a380cc0306a20a5c38086af0e5a1c2c3eb866510462342380c70117fa2342380c5290a4e0a5c1a88a17104a219441182d5063e1c2c51c89c50e4a0c1c1828377025a0a2c14686870e02088a5e9c4b714cd210e5f08bd311ce22ec3fc883910e20d5c53087d90fba1f7c3b187770d3a126407682cb05a6210c07881930a4611041bc837d06420a2c043842902a627ba602c0ed0595300e5e388e0980304b44b44bd397c20a5c5e988d117fa2ffe3968bda97fb20d43fa8297090a149c2948357063e29843ec87d70fbe1c3c373869d060e2dec094812d11421a0425b86c30c6e036416982aa97f71a0c36580f497f31b1c3564bd397c22f4c5fbca1712a92f4e5f08bd297eb12cc5f9c5790c652f9e05280a10a452f4e50b8bd1929e2f1e2d8864e96832f9c5e88b41178d2eee49084eb12592d065a08647125a231446d8935126206e45dd893305ba0c7c5974bbb962a0a142f9836d110f221c00b8013002a1dba5a0cbd317be2eec46088d712320a5c16e86270f6e1cb45a0866c97772eec2678bf1901a213444288c5126606e416e8627179a1eda5e9cbd317bf2f7c4894bd397e2230446b891b052e2c545e98b418a4a2d025f8c4cf118a236c49a8297162a2f4c292892f17df17b44984bed852e1cb25f5c4cf123d2fa64628a1711b52f9e3388bd197a22f1a097cbbf025d2f9634386e097c70bcc31a4bd197c22f445de4be18c8a191c49b4bd1975a2f4448e8913142e23025e8cbd117bf133c4964bdd8dca1f745d94bd1899e2f425edc7d717652f6639687d697af2f3c29f4bd5852e2f4e30f871510452f465d68937142e23125e7c5a50c9d2f3614b8a390e5a0ab458c85270a52035c06783270d0213644f74bcb8a4a1cb25e4c8db09d623625e3c8eb178b133c4774bc3923a2f062678936942f0d5c50b8822977f286c4b14bbd91ae2eee26788da977328f426c896e976f0b8c16c88ba976b1ed44ec8bb386ae1992411c31f10452ec6322864311dd2eb65d68baf89da13c448f4bad925613ac49b4bab89a624ca5d4c5110a26005a5d3c45108b610225d2c23512e52e8e0bf81429743134c49b4b9f8b8a01dc5cec3b70a9d2e6e0f78568973308d45b4859c972f2da42cd4b958132115c2d18255046d2e4e32088f49723116c1f44b8f8c7e24c25c6c4d312612e2e46588b303260b841bc4b89812a146a28cc02f005a0af228ac519012e14525c3c093011e146a5c2c6030c0e166a5c1c6410c7a23ea5c0c1830209014e053805290cf134c496486389a6247a3e5c85b0f96192c195885f89a6236a42dc63f0c8223ba42bc24f0b39214e072811e909f134c3b74837803220da425c043008215a2423c59d0a9e1f560d387d490870bcc451483f8372268241dc2f3115d20de06f8833857a0aec12d81d2905f12cc416c5790c71208e14b82d5101f06e415447ef89661f9e2c2863884ab166c12a85a28fc7064c170837e8fab09440e847cb89a623ba3e2c1b71335007e405801e8f87201c3e147bb90461eea3d9c81f0f651ec641387b08f5f206c3d747ad90061eb23d5c7fb0f551ea63f987a88f43205c3d0479790261e5a3bdc7f70ef51de63ff87788edf203c3b7409b8fde026a3b5c7ef0ed51d9e3f68766807b00ac01e40338fca00ca390c0210e41))) (q (q (ReplayFast.packedGroup 6 0xc140d78be718bf1ac462f46fb89e21bec6398c7588e22202639c4f109c21c6c637c4711091317e62f870518dd1a363e687c70e1e27144ec8b19064e0aac18383050cc619940d780b304da13dc3464c6f8106088a5fcc2d5108a21f440284c317f213846378c7189ea13dc14b832b0e361f343e3870f138a27641558307060a198c06586b68e3713d427b82970656192c26f89c70d561ac44b187990e36198c3ec87d70e1e1b9c62f83068e370a5c195826d060a16ac38d870f107d271e14b89c697f321f4402829706562f0c2788a610fb21c3c3b183270556138463584df17f20362637c1610cc908fe14b832b0f6e1ed451c86e713b21384183866509be13dc62f419d833a08fc1114c6d89e211c44614c6b81621262634c4650a45319e01280230ded3196313889498c703fc0904c61816e126262fc297064e0aac34880b30dc604c262ec98517e1316e26d8262938f0c9c12089c70e1528662818a1898b3112424a4c038a06267c181426384c6300a62bc47311ad300e60188e498a30e944b74bd187460fba52bc57514ad2ef629485270d051b5e278849884c70a5c36b8bbd04c6233c4aa8bd1116e0b6c1ab8c1c8a431c4c51787110e8a035402283a30df214841f94c41835208da5e8c8cf05aa2f42611c68702ce1b840984bd18c8a233c2618bd112a20d5c533892914c21f643eb87df0dce1a746238c5097a3191444c88610c4e1edc51c835707070e0c4fc4263977a1b5c131864517a12f5e5e789dc879b035c06789ef0d5a1a0435281db0092080a131c26311a20b5414b83cd17ae22e460ec31f18950f3646883cd12a622744328825052e308c4958bd71172035418f835306aa064c155870b0e2628e43a987770e4a11043f184dd09b2021c14689ee97af23441e6895305e618dc31a84b9121a2f5c0dc8c1d12812f5e18f8b190e2225fc2bf894107462f5a611c297063e299c45c80d503260aac3898a2f0df228b448643cd913a209414b84c305ba189c3db87c114721b9c34e8c3f064e0c7c15580cf18820f346238131060d0f3616e86270f6e28e414b889d10ca209418f82ab01aa033c4fc81af064e1ed43a9835306aa11e4621892b09de126424a80f5079a308a62ac3a30911314e04f80a3040d14be134827103fd0e0e31387b513b2199427a84f70cc61edc51c8c3f0dce27840da81af0372009c14b84d917e61ac44b1872d0baa09b42978383060a0a9c2444c4397e6258a4d1c479124d098e62182d51886098c6298c550cbe268c3938653063a147c1bc4c559886314c4d187d91765314e4f881b9176613c4629864e86970d2c3294c53989216dc62a4c4988f224824f8c9f106be31224f8c4c318a5098e13189f115d1315623c892493e31f644d1c70f13e1098e5748c4318aa13d427b83570fb21c3c61f81b90986268c3ef869d063e0de405082630b8221424d1c7d90e1e30fc3eb86e7036a06bc14b84c30ca20c741558307060a033c09886e313461f7c34e83770516088a62ac6610fbe1a7462a835f188d1bf626c86fd13dd31562618c430cc2314e3ec87d70dce1f7c34e8c518e1e30fc14b8357063e0ddc58c82ab060e0c14145828d035e033c3464c4f89e2313623c88c2989703545bd8a43055508ae115859c98931f7c34e8c47863e31160c683789887193c2d888ca98831b8c26c8690987f0a5c1948bbf81ae0aaa131c7df0d3a1f5c37387d90e1e0a5c1ab831f060e0c141558377016604c41318bbe977b1b5c5de864517b930f600b8013008130de2d7856b0a9530c60dc8525158617546184c358c4e305e3db87c114721b9c34e8147852e0d5c18f8146982b06e44c28b1897d306e429f4bbd977a1b5a0b0c7df0d3a1f5c37387d90e1e0a5c1ab831f02c12ef65de8bdd88e624725dec47311822ef45e6c4f1178711e448746b784da1ada0a3c2ab060e0ddc5bd83790166051c14580d90d8e1ae25dec29709860d5c18f82d5182e1992380c0b318291b5e38086d717792ed62ed85608daf1c045e187010dae2f8461a8bcd176a13b4488893517d22f725f9c4dd09b21aaa5f8c2dd064f0a5c1934be98c422fc25dacbb518692f365c58be1186e2fa4276891112662f74276851f187a06e4442884d101a0a5c16d80d5179a0ab4369870b0df21abc4808525095a2fcc4974c3d94ce22b261bcc371877246461cc4cf126530de3ec8c3709da244461c892d0afe1b5431984b1095a22b448080d50a3e1be261cc7d90e1e208a61bcc37142e2f765ee892c986f1f7c34e87d70dce1f64387829706ae0c7c16a830716320de41828377137604a40d781b501420a2c111870509a21ac261ac8c1099e2312533c4b114cd30ce1ab82e313b530c629d8963085a1aaa3cdc5ad00c61e6a41dc357063e2dec41d4c2f976e1892616c4a90c6530ae446885512dd30a60c98112984f07740ed8964984b118c3094c13900211ba5fdc0ff05950c9e1938a3b836a0aa2380c4710daf1c0451d86d71717246c26789348daf2f0c5f08bad0dae2e2a5f5c9790f692e2e5c58bdd983624c25c5cbb30fb228ac31184cf12311b5e60e86d717d6243a36bc57f1836238460d893118362eb45f086d717ba241c31984b906ae0c7c5308c1f17152f761e58bdd09291b5e5d68be117ba304c31a82d3052e188424a849900760f0436b8bdb0ba219843ec87df0e1e) (ReplayFast.packedGroup 6 0x14860dc85210559339e2d887ae8eb706e41d1875b05592abe008800f001a15cc2c687a1155e1dea672ccc10ef5318e016802b18c5338e16b87a882eb04940908175032d33862d8859a99bf026c2fa881a99bb0e941ce896899b705e40cb4cd9832e046a2ddc5bb0b7201da66bc0e50575173e03980710b9d335614582730a5e0dd40d68cd3863a0afa668c49b16032c042ad444f8b16102a1f4c393089e0fa2667c3cf07a22592666c347069201da664c25b1991332e1c583e89993055c1a74cc7862e094c18d4cc5862e0c6413e8b66998707342a54cc186660b540dc8cbf8f021c3c65ec539197718741544cb985da269416480bd06c6041265bc52905321aca2dfc1b30b7d32d619c85a90c9532ce29482990e5932c617682c8995f07ac1788216995b032c655c29b055532a600a8017007d13fe27f8302982b0b7460a4ca78bb6158a652c02d0062123a651c3b715b91c0e2d8894a833b067418241bf81aa2b5c38182aa833f067c0df4ca1819e1a1a64fc113193b1b6c3b44c9b885e326635885aa8f470b5c3d1475b8eb6122264bc3970192122264ac035007221440dc82029417172c5054c9398a606e4444439f873e0fb2648c5b7005e00c42a74c8f807600dc24d496d92da27ba194c823125908fe194823f09b6134c46b847311b532362b9863899170b8462d4c8189c2137c4f74c1d8496192a3d2c7a50bad08fe194823f11ca19ec60e4c6f85c2064c1be4c1d8652238c5db832911c6239c31387b513b20d5c322866514c213b446c847911b5305e29681db0ab12fde2768c328653000c5fb832897fb136c48e4bf789b6247457ec47317410ca6001823f12aa19ec19446fb83b22bf2194c00311a2254c60587b714720ca441189408653000c4aa88d112a60ca460587b7147208fc4fc81ad0b820bfc37d8b2d129e153c2a586030b02257c1dc4329980e000c4688953090a2194412832908e611c45f0893712560c7c16e829713d21edc3da86af14721d4c4fc82ab09aa12540d78c6b070e2ff23f3c3c309290ca616e831f113a2194412829715ae064c3db87b50f7e1f0451c8753145e1ddc34e89f90556148c1bc87e3019610a41a9835503f60ca408986cb12c6110407c46fb90be253a111c1a10445058625c87e68007000c0b086fb1787136c4604af795ee158237dc1610006134c60b416180061bec1ab84db0c8a134c16a816114c21c023e8c58b0c711c065e189108df7000c1958645052e12145fb84ed09ee0d5c3e882d509c21bec3e687c70e1e27141558701060d1f46276864505b61f4437d4c0788e211cc5d647d185b61f4434e871a97ef1214322835709a631bc3324b0d8ba60f2458683028b571e642d546fd85ae3072193c121024605640cb4003864e08fc001867b119d0c9e001823f180e19ec48d832709da2fdc49a432785aa0d5c18f88211132191414b86650fb21f5c3ef870f0dce1a741938c3f16320c141bb81af05161bf2416c4b9105931d63228bb2980f191414b848508e631d449a84ed06ae0c7c16a86650fb21f5c3ef870f0dce1a7458c82ab064e0c141838c8506ee06bc094812d180d0ca616d8329064e1aaa63ac23f0cf6000a61cc47112512fde27884791251051e2d785488007000c52e88cd05aa051a4f8c7d50b41051e0a3800314ba246461c8003028e297446689190c8a27c20a3c00318ea32044668933190e0b54322889510ba12143ef869d0fae1b9c3ec870f052e0c9c1ab831f188e051c183830516320aac0428129025a06bc5fb4c898ad617042a54c878fbe1a74642c35719070c7c5bd4c8194ba000a63ac00314ba121426188cd18df191416a8160800719140018bb298db01141f74c5d8852148a626c1f30ad126f60f682c88007000c27689bd08e624ca60bc473118926f600184f118da31d42788c6f05ba302c27a84f7090a191460b46b78a52149c217896887070a5c1558307060a033c0b586b6800719140018bb309da213444288c5122224cc1ab8382800719140018bb290bf16dc32a400389e2000c6264263885e1aaa001c4f509ee191442f84f11346000c23c88808007136426e84f70986191414b82dd04c6302c3db8a390dce26f44f78a2906ae0e0c001813118af0c7c183438385ba302c3db8a390c8a0e0a61ac1af055929be2db854e86530a5c1948a6e983b0a5c60e485f90fa211448c82dd1869098e16e8c5c847f098c11f885f047e098c26d8c5698ff0cb43258241060931c61af835d12c5317e2d487c498b70d5c38d47cb886211ba38dc32515191a364398013002e00543d5423f84c61a345d0868d04c61c6c16a868d04c608fc38dc4d3118908fe34682ff04c62e0c1ab84e109a620344268885047e189c49987cb0e161c544ec87d10e3619923e5c4d3110a213440684e117ba0a5c19582ff16320c9c0d78c5b115a31c433287d7140a1b9c3e58307060a10bc62f4c5b89a6316c3e389d914c2299c48f4c5b89a61bea5eec4d309b62442346cc5b0d1a2f720b3c167016e04c263ec465078e0fc263dc17109de258a135c26b044531e64c282aa8d1b316c13183570d1a11cc4604c77896e18da639c0150ef51a3617f8b8305aa1a325fcc0b301b1271e00a87b28d1b2fe426182970656138434686fb89c20a5c195864b09be271c37d86650fb21f5c3ee870f0dce1ddc4dd8b19060e)) (q (ReplayFast.packedGroup 6 0xbc39882b70f56045c00f82a70f5a3344510846b07b21012668c011001e00341a587b302ea201c1528cd905961efc5178ce494430d8c1b0809a854f011c008800f001a0d2c3d98175100e0a946488813005600bc1d1862b0f6e1f0451a89e114721a7451087f7042e07ac10d87a1051214944ce8a7301aa0a9c3f98cf119a1045e398800f001a0044017802d056e1eac023834b0f6605d440382a50056189c3db87b5146a278451c8753022e200c51087f7042e07ac3d083cb19cd045e0ba8011001e00341a587b3054a189c3da8753008e045c1e0849b19ce03b440b82cb059a07cc1ed83630135045e2488031005a00ac202840708d612fc08b811b01da03f467786d7013613a441385eb06c219ca673c2a51922204c24d89f3138703b44e14731863a1cc4673882706ca19dc165866f0ce2060c6754ce7801e00340088d2119ce1eaa67dc4fb0931339e0ba8807054a0044007800d06961ecc31387c10d3a1efc51787b50ea6339c0768ce51a91339e035802d00560b2c1a8836316f6065c67d4ce58022003c00680ed01fe34cc3d44731805a00bc036806b057a0d3a023c02d005e011c69d43c581fa026a023c2a50022003c006834b0f6618ac3de8745141a1edc51c89e1146a32444098175100e1cc43fb858f0aee200c3d083a30a4a14dc4ce824b036629cc06780d501ae10bc3f687e500421aac4f786a30d02011c1e283ee8e63324440987ed0fca00440078021001a06e451087ad0aea1e8456189d1074a0e74631829b05321a0434383cd05620cbc19886ac879b3244409839d074a06e43f687e50042035439883cd048e081a631cc91102606e43f687e500420ab451d80d507992886648881303721fb43f28021074626745f4861d0a52149c2178489177e28ec4b645979a8233921a5c00f001a00440ba88071442209c6a2851900da01ac33a834b0cea0d942cb4aaf86a20d9437e87fe9443003c00680110a321eac0ba880719ce1eec6a686370c6a2abc3d48c6305960b341a88a210f5a16442bc8d369443064c06a8a210df216343fb4a218daa1c9c5108b7a98c7064c06a82a50022003c00680ed021e1b443a986d7093e007a557c00d001e00446a686350c6e14643d58c91102605d4403802d0056318c25c81171016200c08d83a301da1b5c3b08a35155d3536006800f0022339c33d87ba9a9711e43b74ce782ea136c40341758022003c006817519ce19ec6984ce78022003c006884f19ce1eea4efc35b12dd12ae32184fb0cc905d6008800d001e1ecc0ba87a90a321eac15280310056064c25584711016189c3da87bf0ea61ddc4ef87bb08e61dbc27584950a460f042318ca509820b2c20283511a220c746a3c6550c0e194a4efc2a50666277c68844ab801a004400784ab1a7b11c400f4ce38cee19c266cc2a50c5512ae076800f001a004415286270f6a1d4c66c4175801e003400885190f5600b401581750956202c4f487b50ea6045c08d80ed19b3293c239876e949f13ac24c411780d6045c527819682eb01ac016802b02e90a96008800f001a0b4c15287c319b21ecc28c82d90f5533661698011001e003428c87ab19c601ac016802b096e05d2152c2d30022003c00685190f56338c66c8827054a1d8469e881f1a8e3532631c4b118c5351e007800d00220b4c28c87ab00d600b401582d50fee351c6a54d4d85a60b2c07680ff1a931b5c4054cd9801e003400882d31a7a207c28c87ab05aa0b5c3fb87f31a821e8466c8d4919a216443d64cd980d600b4015836d1a960b1c66c4d4b805600bc2c6821699a33244409852505960b2407680ff03b2202c1e58cd09a8f0b1c08d8177032d0a96007800d00220b4c28c87ab054a0b543bd42a59a7a207c15282d31a8d352616986790c69351e008800f001a18d433d8d4589b61eea152cc9110260044006800f1a821e8429289e1146a0b4c2c888030746267428c87ab054a12226a1c4dd13dd3506015802f195f15ec6574d3d85a600b40178d3c9a7f05946824cf1805a00ac1a882c719e20dea69ec2d91a770af43fd41658be61434339416382c605943324d398ce6180c3384d37850207d269ac011001e003461480450f5a12cc4038d33832603540874d31909e1eea697c06b001a13245d14d2d863a0d445464d2b85361cb2694c0ff05f9349e17482bc9a4b09bc132837699230044006800f109e1eec648881a9a471fec016802f19a5339e673864e9a4300b40178d1f86820afa66fc67b148d165e337867108be337c036800f012a05fc18d864f0b2e08e251dc32f1475347619782a90487090c1bb4d1b84660c6a68cc4470aad345e13d859c9a2b08cc1b3831a9a270ccc1bb4bbf86622efa688c627144e0de2687c503078e1252686caad14bd1ade3f687e5004214fc35b853a9a1715ec31c4c6989de31a2290c0d50a411cc639886a1009203541d34d09955a126a427c011001e0034684884e8e3f1a4438f4d098022003c00684db1a0f11cc3e14d058466026a681c31d16d9311e1aa8c4699df03b407f8cee9a0319141af8b62837f0b7c0df4cff829a0de267ec5d10ccd33ee08d87f299f306ec67bc32f055133d6119859c95d319145744a578bb6295a679c6270f652a5e0dc8a970c4933c60c4811a99df12644054ced83260de43938a2b156533ae2f585e9013533a629385290d01) (ReplayFast.packedGroup 6 0x3c01587c301a6205c15284f308e61dbc313881f1a8211c43bd880b051a293c084820681a30034008800f00561f0c08380d3102e0a9408b87bb06961e0436a83010e8628ac679800d0022003c3e181931922204c008800f001a35043bd81b908e2202c3f687e5004215cc66f84b31a6a200c07880450df20adc63e8203040e03441d0826512dd0d2e40d872706960f3428c82d106a22dea28cc00d001e0044083802b0f86045c3dd82a101a6205c023806d03d607cc17e82950b62176c2b9867b0c1d0f360068011001e00ac3e180d3102e041c08b87bb08e211cc0378105012e10842d885db0b350d2e0068011001e00ac3e180d3102e041c08b87bb08e2202c3ec84730ede0a84023831d063e1de41a582fd03d60f34168831707bb05ec08243cd86a20d94255882686970034008800f0f86011c652862f0ca5045e15080d3102e011c008800f001a045c1e687cd06961eba1e6c04701a6205c1508117054a0044007800d145633cc64888130022003c0068596869701b403582a10c920d3c008800f001a259c5bf863f0c82209c3b7877906ca26044b88165027a341208bc011001e00342d287af0bb6045c0c7c5771425045e2ed806d00220bf42388573176a158c0f982950c222ccc1fc8ca4805703546488813054a0044007800d00560cbc2798a390e4a1edc1e6877b051a1f8a015c0d51922204c15287ed0042063c0dc802b0eb21d744bf8715055a0ac430e83310a32324429d881280570354015848880630e8c4f1834a80570a9406a8c911026063c0dc86f70da6011c150810703ee0bf406988170fda1f94008800f004200341d283a3073a1eb408b82ad0e2225fc015880b09ba27bc018862f109e064c3dd810f01de1a0432785290b4a14e2018c18f01a6205c02382a1020e07dc17e8011001a003c26d8cdf0f7500ae2bc803100560f742568406822f1fb401081171a851bde64888130fda00844f08a39055a0ac419884890a330e9428c418f854a1fdc1e687b70f7e28bc0c743cd8022003c006804705e233643d9418f81aa324440987ed0042278451c818f177e1bdc53940d3801a0044007804701a60ba43d582f10f660bbc3d483cd100e324440982a503ee188c3db89e10f7e28bc51c80d509e6063c5df8a731922204c3f680210def0e941d186ab0d46012c37b418f81aa324440987ed004212241d283a3073a045c35089ef0096063c08a44f3865e06ec15843cd8022003c006804701a60bc43d986230f6a1d4c239876f079a200c238880b09270f2c213c4eb09290f36008800f001a34f40068011001e11cc3b7804701a60bbc3d4819305e21ecc31187bf0eee1ed43a98031005613ac24a85230782118c2c7840481a70034008800f079a1f0c239876f01a61d6c4058031005613ac213849514be0f043d684b30b16101a213c00d0022003c1e687c308e61dbc02380d305da1eac3bd8c9110261d8451a8ac30b4a134c65287bb0c5e193a1e6c011001a003c02380d305e61ea417687ab0eb6202c64888130ef6149415280d519ca1b4c3a087610ee61e2c63181930f5a043c673849309d213c42ab88270ba22abc33941fb81da0b42069cc9110260044007800d0ef614943ad880b0f66188c3de878f0f6a1d4c4d887c10d3a1efc5178a0d0f6e28d402382a5005a00bc5b284eb09e61dbc2398807079a1ea417e8193084e0afc249831d021e044c3f180d3019a07ea5b2cc9110260044007800d0a4a1d6c40587b30c461ef43c787b50ea626c43e0869d141a011c152849514be12641e787ad16ca1f0c239876f19aa1fcc25a8ca499ab32444098011001e00343bd85250fda1f940168021020e064c07880ef05fa13542688c270ab21adc66a896e96cb0044006800f0f66188c3da87530eb6202c52f87ad092a0f043df87770f7a28343db8a35006200ac24283cd0f5212fc0c98b650805339e02380310056125429183c108c6100c318840498a303c427e8498879b32444098011001e00343bd8525008e0a9417982eb0f661eac3118a9703721edc4e8899d14720f3235bc28d036e07fa0fdcc9110261fb43f28021051a0a2c0fd8c510d6d109e3ad880b1922204c008800f001a1dec29286230f7a1e3c3da875313621edc51a87bf054a1fb43f28021093627cc07880ef03ba309c4b1839d07121cbc29b84270821318e1e583a318d90f36672842d073a0f3408b8c6299cb324440981b9146a28e456189d105620ab412683310e611d6e23c875a99a30c7c6914bf78c8e2fda4eec31f052e27723adc00d0022003c3b78471099e201a398cc9110261fb4010842d0a330e7408b89ee8a07040c16843db81de333a1ecc50306050f160fa82831a2d0d2e0dc875b0c3a267215bcc91102606e4008800f001a2fa44e885a5102e1ebc2ed8bb50ac60f040ec83ed03fe0a9e23182890c2105d61cc85270a75045e3f2802105360a643404047822e1ffc007800d002214643d5831f052e0d2c3d98c91102605d440382a5054e1eb415b804719b20b2c16487b71472208c15587f701aa07a41e287f2808f1ffc007800d002214643d5831f008e0d2c3d98c9110260a94015802f06a2189c60a87c10fee1a7410d828906ed0ade0238011001e00341a587b3054a00c4015846b080a0f041ec83db10161e843138aad19cd045e0238031005a00ac008800f001a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a9e57289b90712223c54c80ed0fda189c3da89d90f7a28343db89e10922022c044808d0a920e5c553868d155621fc1d783e5011602240468473110e190c27d8ae2955702a405384890192035457f4aa78a9606b42a4839701da1fb443d80a9014e01a466181c710de2a9c43f83b909120e2c064811d10d6011410181d90ac92a9e1d78a1c8fdb02a405387ec953313c43af49b9871226e42ba888e943b11dc3b549b9871226e4278888f015a029c034840908160f041c583bd147e02ac05480a70116022404682d3153221ac0918125017a03943b581f10d1a086416e886e93730e2444780ad0152029c2b789b90812102c43f83c1072e28743b086e513c21efc244862701920b4c54c8af4943b13c424a47ed85a6048c54c886a871302b405384f10c461ed43a98389091a21ec24a83c10b021022246c75314bd0e2627886230f6a1d4c50e886b144202a405387ed14be126456a887b01da12341c44a7982da1ae250ec6230f6a1d4c50e8a2094e711a42914a2180d2125456a838f0779287631187b50ea62764415809d011602243f5808d08ee11cc23a87ed09321dac44380f101de06642558ac904e6333a1edca1d10d62884415809d011602243f5808d08ee11cc23a88870ed613ec2558cfb033212541ad835907b52886248808b01120234447847708e611d455588870ed612ac1a88b3a943b02a40538aa694271024665840a94170e442cd49e383722634411499986820c524cbc2cd1a6e0b2a4bac01b01d1213e11a85a082bb0af415c815d109d25ce15c896d867a0cfc03b4969857a0ae42a5854d02ba10ec427c25f00ed04be2628169029604ba425c6530c9e0d142de48278a5e0d24329481f8a3e344240dc6631446058c1348962902f00a4013853e90271fc443486b09017158c2b083d703e2010a403c5331975200e06f80e7028503160628b808fff21ac00a801700261ea23fdc2c9059a060408243e988160fa420347f7857a03042df40d1837603423f9c38109291fb60458089011a11cc24a84eb110d1f9632a831d06fd00360068ccc8ee70034654475d801a282a2ddc00d0b751d6e0068c3c8eb300345cf4741801a2e62398c00d1749024600680908df300345c346f7801a2e5a047c00d011d00fe006803e812700340494041801a0102021c00d00851b4e006884a8b8b00342e246a3801a25ca317c00d16d116fe00689968b7b003450e4597801a266203bc00d00ed14be00685bc8a3300344ba4411813a1fac1e6c0d5032613cc08a8bf30d46012a1d2c64309f619821c4c4b502390d2e2198420856f0b9467642a582ae0502132c5d10ad1061e128823681a70034020803f1349026e1d2839d0b7d01be4d883cf08220e22036c525008e00c4035806c8063266c3e2803080db309c4b181ff048e1aaa035c1dd0a5e1562023c1b7006306c44b4402f891206e4010839d055a0ac430e829b02a614e4343824d0d5900ae0068041007e0a5c58b8778804306cc14c82ac802329e4244400f81aa00c2006c81b005e209c0068011001e3244409804700561fcc17587ab05de1dec0dc82f30f660a9431587b7147227e43bc8a0501a6205c01082c3144217bc2b4845504c900860068011001e3244409804700561fcc17587ab05de1dec0dc82f30f660a9431587b7147227e43bc8a3501a6205c036806b00de16945b980b50136008468340b58be233d2010c02b0fe60044006800f054a011c17987b31922204c177877b0c561edc51c82eb0f5600bc41381b913f21de43df87770f6a27643de8a0d0fda1f94010815f01fa04f41688317030e076418e81890d6e07fc59782b10516035c5dc406f9922204c0dc87ed0fca008429c853f0c3a14a4293847314760aa4156880706620e944b6406b801a00440078c911026011c01587f305d61eac177877b03720bcc3d982a50c561edc51c89f90ef2034c40b802f104e2814035806f016a0c5c0a180970842176c132c59b0b4a16c45bf87ba816b0034008800f0ede00bc413831d09da32444098011001e0034023802b0fe60bcc3d982eb0f5600bc41382ef0ef60a940dc862b0f6e28e4154861d152e169415880b50ede190c4fc87b513b21c643f687e500de1994330835b06b217442cd840d0842131421f8151025d01b60068011001e3244409804700561fcc17587ab05de1dec0dc82f30f660a9431587b7147227e43bc802f104e1ed44ec806b00de13a4036876f1746190c18b8661063a1744154861d152e16942cd8457084101b62748011001e0034023802b0fe60bcc3d98c9110260bac3d582ef0ef606e4152862b0f6e28e44fc87790f6a1d4c3de8a0d146a01b418e82b1055211cc30e8807152e14ec67780d70e620b440ec86b680db34bc18b402f801a00440078c911026011c01587f305d61eac177877b03720bcc3d982a50c561edc51c89f90ef2034c40b806d00d60d942f18a090ce619dc1a7897113022e8c0bf881b06ca34fa015c193005500b62f6866e8057011c01587fb04ca34843ff8cd1054a0044007800d05da1ecc31587c10d3a0de41ab882704ca00ac3fd802d005e0afc1528011001e003402382ed0f6618ac3e0869d01a6205c2f18d2d0cee19ba132c011001e003469841178c96186429c402b80560d2a068ccb506722cba015ca2b0ec61c3c1808c91102603440dd800d0022) (ReplayFast.packedGroup 6 0xaf2571c32b0c952b6e25b8ad385f618e2562c57f0c712b0e0d381d28e3f1c7c19d4ac1846a167255ac1e505912a865568a4e94f328d451c8cbc94ef0bbc10d49c185da18d2017c02f1382226c0458089011a11cc4e4c4d3110d099e1bc837f04ce0a3a017c02f113e2b1441549c1805e2b1444f482b974a226a3f5c89b0ed7022c044808d09b6134c561887e8e470ba415c46bf88fa11ec3b5419b8a52066c29c45798bc61afa04ec5d516fa09bc542406589e21d4c4ec882b013a1fac30d829b053229843308a1909321a1c1398a78805f2b6c01780650ba22b4c435857910f62704437872310fe27244478ac1187927262788b86938315e443d8065005e174405680ab014e2a84178888f0a4a0f2c2c68a770c2208640d685a503b2272429c472380ca15e443d8ad310d613c4248802f0ba221bc17089c1111e2ad41e58893113625e43918c5b17312706046857315c515e62488065005e174464689c10af211dc4054c8d805e019443f84db156a226a62cc4cf176b2ed44434c3d89b6226a569c02f0ba20194569888f05e630f20f1c6f103c52e665cc8876987b2b0444d84db10fe2ece25b8c8c95a7019417984f1005e2ad444d8ad3174b136c43f4ad38aa2124405480a70116022404684b715a6270431c812502461a3443d858d019203b419983cb10de127416a81b90ec228e41584065912e019444786230f7e1ddc3da87530f7a283432c802f0ba2224c5d285d50ba620ac04e8c59110613c40848bb31922148c61e810709820fac234874d16e6021a61ecc59110613c444b8065111e188c3df8777005e174c2ea86590ba2224c5d287bd141a1ed43a9810917663244291809d0fd621ac24a8a5f0aaa21ec23484b50b1e1d3c43f886f187a2fca648c82b013a1fac0c8818d010e27bc24a8555079621ec2c7886f187b0b8c35b4bb38c461efc3bb87b50ea631740c9886b092a0f2c43d84b509b221fa57bc247049a0dfa56cc4cf15ed01960328ada88230d6c6214065912e0424248802f0ba219640328575097613c401785d10c461ed44ec8ad5176621dc5cc889280cb2e94449402f88220d4401788970c461ef43c787b513b20192542c5250ab101960458089011a2b640458089011a13c43af8661159203b430c888705a22ed40ec8b3b150900be208835710ee0d44415809d011602243f5808d00ca21fc61e87d90f021d5c387876315b61b5c0768a0f05961a3416982f305e221ac43780d509b200ba61ec08b011202346488ad9910630f423c8ad89923022c044808d09e22a2c330889b0c86221c4498bb5046a0c6c26585b10b412b6e62c888280cb11c40324ad9910e2886276866080cb0224239847708ea01943b5831b03520b2416882f30209104656c888f0a4a2b6c44b8c59110613c433387d90f021b54180870f0ec61e3452f85570ab20f441e781d910f6220c4478411138221fa208c87b09e214c4415809d011602243f5808d090a1b5c07684dd1442269425c868d10d60b5c5b980ef09b201b42084c5981160224046847908e2221c267887e987b022c044808d0c862bda56dc08b0112023456d4ad9811602240468ad910de2a8444b8adb8c461ed44ec8c3c95b314c403381f718b21f643eb8a2b140a2be444b8adb113618f456c89670c96136c439831d064a21fc1768c8d05720aec43b8ad30952074c0d28cb895b315cc56c4c63834a074a56dcc590fb228ac57c8adb112d31660458089011a30f633186670c8613c461acb0f110d2ad633d8ab4977316c432a4bb5890211fc3b54ba5815a02ac30a86110b6219f25d1c5a513052e7e27d8a5e97330234034847308ee11d421089950ed52e5e332816d09312c46588888a970f318c1e589790e7d2e060d4831a96e703c4282849896d3112c62c4a198ea6276450c4b65838e0afa57ac6610ba2224c2ce841f15e92bfe32083250c95256e2b8895a872b0e5421084810ed52bde23c888695eb08d43b54ae587462a9a55cc24b0f3502f615e80bd0b7d2abe26788869557091c1bb420f85a2083c1654aa78c46261c29d4a999a1a188a50ec74f08d126e63c787db15150f6e55c866287132f6425541098fda0e24447856b02110f0e23a8a1c82170a6461a41098712223c44586230f6a276427889b90f6e28d443d8a9913c21ef450687450ea6042443f8ad50cca198413985d102da28e4415809d011602243f5808d1a1e125435c83c10786042c2b4868d03d632cc437868705ba06e4058829b0559042e1c4888f1116188c3da89d909e226e43db8a3510f62a644f087bd141a1d143a9810910fe2b5433283510f7e28bc07682d1059607640f582d305d621bc43583db008a081406483730229042607680a9014e0e8c6878489155603240a88873023a21ac08580f102120fcc2148aa70c3218f4322899d113621dc0d68d1e954f20ac04e87eb0cca19841a8827305a2258c0ec81eb0d561adc43747ed937221ec1c4888f153203b43f686270f6a27643a987bd0e8a28343db89e109220234553888b09e22abc43f8ad50cc21744571c56108ea0f9256ac08b011202343218ac388e6221a557c0ed105602a4053809d0fd60e8c24a848907820f0c064815118d60474435810907e610a42b281d903d621bc0238202954f0e244478a9901da1fb431387b513b21d4c553889b0c7a13c433085d115ed)) (q (ReplayFast.packedGroup 6 0x348e0d681c113f22362690c5f90cdd2e76690834706922e72690cd0d0eba195268bc3610029343607382be90c7218c4944d078caa34161a2834300ed33be329864f068a1d725cec0770eba2e72555ccef15561ed44ec8471125611cc48f864308ee11d400f8bad13f619841a885d10e622492677c47119de339c4944cf3863633c60bd82d099df11c4676c47310c533ae1cb848e99cf19dc4254aab8c4e11c455582d911b12aae169847108ee11d400f8ce7059a1fec0728cd51555339e0f28aab85c6230a35ec66314461af2121c24d155505761248242805f00bc0ae4973805e25ca425c02f109525a60178968801b00bc0064773805e1dca3aec02f0eb916ee01785ba8eb300bc3ac4741805e1d02398c02f0e611bde01786f6802b00bc00a4013805e004a00bc02f002d171601785c4966300bc59846a3805e1a8a317c02f0c5d16f601785bc8b2f00bc2cb404f805e013a028c02f00a12646017899080ef00bc03b452f805e14ba28cc02f0a31339615482ad0a76053c21686ac99bf06ec4cd824d05512ce62ba8b3899b300bc0348013002e0054021856699ab11d423b82bd038200fa668c15b19ad333e1778bfa999b0b5c65649c7805e005c4e34b25805e14342878b2499971a0c35582990ebd32e6337888b05a132a601781cd1986153421d815c92db00bc4b64c73805e0d141a1830f00ee10642664b6b805e005c639488f805e0b342b2888f0ac511960c28b6a87930f2423283f09947325c4aa863f126d325e31e8643126932462d0859b04fe08da63fc02f002a004c00b877898b31b143654c41805e177437b4c3584fa08da413c02f104e193a615c4f114bd309e22a83910841106e00e841b047126b62be89ac981704041684bb5803604125d4c5f90ce528ee0bd8a3a972b14944db4b118ad6158a1f6c3a307d92c3e2b7856295f704dc18c4af586da0dac3464af18bd219b2109c02f0426013a576c44d0f952b8e127829495b307cc2b14ad584b60c52528caff14a231d254bc8f1037222f251dc0c30281285e01780130ee5277626d89149387149429b49a781aa0b5c544498b8bba253244fc2f1063606a40fa489786d6225a44dc5110be619b244bc5f50cdd10260178015002e004c3dd4407880e102421b83bc91271bf445b488f83022642445c28300d300bc0344883805e144c5d480150026010401f82d08a430b6c29040038542000a43fc02f02aa01da43dc645142d011e01380468137009c04d48778076333a437c64118fd000e32c800290d700e4613482b85ba2a5a3f6c81518551dae16a89dc8ebf0b5451d475b8b86328a35fc45f1729151e3208ae289ff190c27f43dd8bda15a2111c24104450f0e13d8c40830f069c0c340f7805e005400980170f4102b607b808c8157030c1ee408d805e004c00b80150da5022e017898a80d300543ad406592aa1b5c494402f805e222c032887b0b0201a2044c1d10a9d01a6046808b011201a434680ab05b20b5c44b83c310d502ae017888b0ed6226c0558aed112d02ae2a3861b0c4e1ed44ec876b113602b4055808b0112023458886170c2219dc2e8889f0cc213c42768c348a8f1afc3b5889b005e222c58885490c4e1edc51c808d01160224034868d005e222c0d6854710dd0f0e032887b005e222c10dc2f302c1042630c8660814f28e458c406980d221dc44b80a7192102a6076875e814f01a4169806510f600bc44580ab014e07342c4821a80d301a4017888b00ca21ec1da8b110786153a034c82b005e222c032887b0b0221fc0458089011a01a456c888280d321dc44b849100ca21ec05680a7011a01a417584bf0fda102c204889f134e332a034c87f112e189c3db89e10f6a1d4c032887b005e222c05680a9014e01a444781c70212125424c83c101da101464b811a911f00bc445854d192e0af2034c87f005e01a44454877805e222c032887b15f60bb443f816100d301a43f5c019038e16fa034c08b0112023462c40678daa0c0408989c3040501963f58b1100ca1cac44f4065805e222c57688971622019c1f580690c461ed44ec80650caa0d0443b83570c8a29844494065805e222c576889700ce0fac0458089011a01a434682d900ca15ac4478ca91127220c1c7847107710196017888b15da225c58880ad0156022c044808d0a9618440d685d11592221c587802f11162bb444b82d90c461ed43a987b714722c4427887e700ca21be54f82a88d7f00bc4458b110a95150e15482b1053603621cac04505c2081a033c067005e222c588854880cf00bc44580670afe225a084c08b011202342758bb480cf1afc44183eb005e222c045808900ce02343108cb90ae221bc666854311260e5444f84f1021212ec1e1868d03a2302c00180190f6a21dc4ec884f15e22b5457a43c3805e222c0e383c2872b023403485ed0b3a166c0d38394999b00bc44588930a9e00bc44585b70fd532f61b282c899732c44017888b0b061afc441888f192232a444f876b0e56226a652c4eb194932a62788ca59a1a18aa648c2e310dd316e24e8873935e298235fcc5b0d7e21ca646c0ff05d60b3235fc02f11162c442a781c70d7d316e588802f1116160c150802f1116019c2a781d108f22bc44494b11805e2c4205ec5bf017a00644cb4c3d8b0e2b6a5d2c4f5060514761f6851d14bd2e660728b8785ea) (ReplayFast.packedGroup 6 0xd0c1a2830d00ee10cc2d042c78cd60b1c1a8895f062612046b0858507561ec43dd863d1bc9358618981851b9219ac6dd895f058e0d446f1859b08be358400b84090c7a15fc6f643139b9219ac6f483130b02378a6d9c96d057d19ae239866a92bf0d946f4466b9bd23724163835112ba36cc240831312be166c3358d6108be005c6f385a1061a19526f3c4e907761eec31e858b1bcd257e142895f01210c4e26683130b4137b60098de49bd311cc6e48de9058e11fc2c08deb9bc637ac1dc4de9858e3724239895d1b6637a46e2895d002e0ef46f5c075192137a6142859a9bcb1ec42748de49bcf1ecc4ac87b09bcb199452e87b298cf252c31187bd0e8a241c4658943124a319c4594de388660e341dc4de191ee254c00188e29bbf23dc4718297060d319e1e58c6c8fe3319c3f84ddd88fe376e2408dd98f76375e26d87c298af0a5c62b4d9b9b3623826eac23f11f5374e591838d01252a5e54b88d29917322c63a4dd187160f926e7c7531b9b241c6d7cdaf1285372e01f89969b930b1c240847f0f5d371e6cb894f0cca1f6451586251295371623f84810125370e00b8dc180261eba6d5c94f0c8a23d238bc0bf0e2d2e4e5c9894c87fb11fc2408090877f0ff421b83be9b4b13a44ac434d80e601d41a643f787ee0e2c1dd4c8b983e322a187c0670fb10b1e23982c7003a36ac18785451b82005409e8185099a2c8c20c8da49b830a046dfc22f035536de1b3836900290c3e6d582c7003a0e5c4ae83bb07ee0c3c0c28d16861f213c266813d06260054045828503562e6c0d6858b061d365e6cb8db69b732be44684dab858e36ac2c08db89b7b2e0c32288f89b770a1413e859c9b730b1c00e83bd12ba36cc03980190282133469784790a3536de20089549b5700741dd83b90a8a10cc6d58db3830a05f42664dab802a022c13e81aa9a5f0db46974d9b800623d238bc15502810b1e23982c688270a5c38b42c7803a366c16384131b4900460088622990723cc46f8c8311610b1e1638099012e36ac1b74db1847e23d26d7ca5f124936ae6cd82c7012e007400c855f028201cc6d2c5810771366e1638099012e007400c83bd12ba01cc0a0855f06dd361e26d89128abf143426642c788e60b1a214c53b11c206e446544018c7a2532187cd9912762a9c4a542c7803a0b1c2c5857f07750b1e00e801906a210042c085450b060ee40398075086610dc4278d87061e141c22f855f0dbe1954075831d061a06ac16382c3085236ac6c4cc2f1295157e04c8aca861f10046c3801d0b020ee4219884f00e615ac2a2801906a2362423c84cd0abe0c4c18785d10356368c0ec8d911b661e3c6cd8db49b232ff44aa4d878b0214342f484790abd100604c801d077a25741dd807300ea10dc42783ff0802163c6d88d8708be36440eb86df1595364622f80991b4a0d4418e830d03560b1c1618cdb1596048c36f8d911b571f0434e88e116f622ca6c3c01d12ba36c41cb83bd00e60eec2ba884f1b320d446c484cd1b0e0c4c18785d11b6e06b46d58daf1b2e198c3ec8781145614ec311893c9b6f366400c83511b4606ac0ec894f1b661e3c2ac8db593ba251a6d9c7bd0fb636cc4a889e911c936ce6cb86629b6314342f48d869b5f25446d6caa7127d36ae4a98da9954e25026d3c945119224e40dc8aa69b4b1954565c2951595368e15c82bf05d603a26d0c95509e224a26cfc4f11241367627889229b37157448383cb1249366658f893a9b2f18f44a74d9589e224926c9c4f1124d3646311894a9b1f07940d54d8d929a362e26d89168f0f1a743c34d899b12104c6834d89899a0c3c32a455f8a8a00741dc8433086e1334230831307ce157c0d54d8788e60ef41dd843707ee11826c2c34500ed360e21b83b89b0301dc6bfc4190ded2bee2ce85b30c5e25b457d4d7d830205ec18d4d7b83720b5410147898f122a126afc0151abd093e309860d04ea093c2c182949af3160c6544d77853e1aba600c5710ac504a60948c009ae7144c6b94d758cee34d26b9c51100d135c607d82fc9adf1204047450382fe0c6c2328253047112960f982d10a0612945cd4d6d83260ccc1334d6b83661a02605c36b06da005a281c50305a2302c6a28d63007d140e1b685029ad30ccc1bc4d6787c62cc41b08363011935866ae8d609acb222c2b24d6387c215a26b0c18508be0a146afc013002e1ec26aec45f030a0a1400a4d5b8be217bc50b42598c2a183412c82948ddb1bb43564d59883e32426abc2e9167935562f687ae9aa7005c0098015003d354603881d29a9f158c0f980ac96670a545994d4d838e0af26a4c1f306d60b226a2c5f70bf2285a214c053097604821cfc429073d342668486229a272cac33785e9142d098e1a086df057603842de414d866618f439387cd0fb2344c1bc8b7f048e206c0a682628f4311fc24087a09a870bcc178804e8d6b0d0c35a4d418b2212cc69fc2f10c7100be174802e9a7b0b944594d3b8ff607940204d378386153269ac6530c9e34ce2e3800c9a63158c608856499db071c2a74aab88e22aac67689289a5f0dac00a4d2d846200524c2c2d9130a27e2555c471155616c44924d239a5a1f62555c47108e6247c55588ed0c8e11dc23a801f0e5624ac1ab89fb0fb21c3c5158af91186348c69688d90c4e0b4c17282bd01ca22aa696ca2b13d1))) (q (q (ReplayFast.packedGroup 6 0x2b86240877882df33d42c1816f1bc1211e0a88c9a82df33d421b85af0b02160c2a08dbd1ade08fc0b743d986560a5c182416f8ffa21d447c88e911e622f446988ed108e0b7431287b513b20f643a987bd0f1e0f2c3498ae1146e157430e852b02de21ac058833318f135be11f84711c05211e2e88846886f253c4a58581128611e421b45418a8200f268bc2db022133d60ed85af1b45336e4858cc189b623f2633c50d15e1257648583cb1251076e01e81db12ba153c36f8c2b8c9e160c30187d50b392b561b18d1692bb253c4a5858303b61b7c2c08479185e25743da49c783a2096c3ea831492bb36546e747a989021ec2264c4810f65076e01e858303b6132423084cb1abe271c23084cb0f52357a264c1db099611842c1803d099215144ae89c78a9e071c38b495d88c2132c2a287a98a9e04f43ea87a903a20d8c6d947a984b60c622a2c013138d13260ed8581007a13242a781c708f2151438bc47f1add1516265846101ee005c0098d530f5a188c3da8753185513260ed84cb08c216042c1803d08f2188c2a787d50b3a17441f3835103da13221f3c7b513b21ef43c7866316fa18641f344c98faa005426444cb8bc233d2264cad503a1118620e85df0b3510de31187b507ef1d4c4838c2b1249076e23983f6835f06bc14c81db03450fde2c1858108f20fdc01e84810a9e11fc0e387ae87ef25345fe83f7129a252c61787b513b237ac545865f06990ffe50c87ec87ef252c5db86251456253c470889110b220640a6894c87cf24a44858693128d0efe66087cc807b11fc01e43bb91c22fa446542c58a1a08a400b42a5854a0b121dcc8d7037223021a6c90714b636ba163c45108be184a114c679165507b609e831a8283116c54a413b88b6117c2b4411d9b7e07bc00a403d88e600f470c857f007b1204239814104520b1c01e83bd07760efc4ae83f700ea047432787170b1e180c0eb87af03da04f418d81a9027507b64a584790c461ed40f6846109920c6c0d481fb09950476239803d12ba12040a08e1f1b4503ae6f788ce807b00f41ff847308f212ea01ec56b007a12042398dd908e600f41a68de31c46050201ec473045212041a683b900e603ac1cb83e70f6600f43e187ab007e023c00880d5032e04743d443e788f211cc0a0864f045212041a683b900e603ac21b8de30a8a0e5c42785830c06014c1f38cdb18ce047407684cb0f6a3622265c4e90ea6126449243e788f20f9c2668461027a07b21a6c47302820ecc6838141058e12046ec8e23069a1cc46c6434d869a132c6d9c23506352d3e4b68b4f1b6508a62398228970f07045c34e259b0e24fa711c84f1b1937a66f4894a9c4302744b74e1f909e3762114c141058e08a436f8d8d109e37726dfcdbf002907b600a822f03da06aa6e9c5dd1b0108a6219895d12da151418a83171b6604fc43f822d0452374a70ec67b0c9d2e2604c8b889c3724e4464882311bd1476316866e828311cc0a0851d1c33162c1dd4e1789b625326f5cdad125114762bf814082cb136c4a34141828215ac6f5894b02ca37ac0a08dab0b020e5c28e8dc788f2371a28ec949121a11e431187b50ea61ef43a2892b0796147270ac4911555384e1ab88e89bff12046ff40c3818600fa708c35711e5383e6c989529bd711cc6f54e0d849e16726e4cae91b9223e26f5c1410b020b1c6f18deb0b3616840d485df1a5a04ee09d82d103061332705c4f111d9382616c88e69c0f2544702c4db1231380e47c84db11d53806185830502d204c20b2c72b02c937fe16880691bee01020b2cdff02c909ae185826b060d37fe28782c71a7137f64dd87f882cb11cc16384811b1a05946fd85f51ae20ff26fdc0151bf3375c2044df783da0b426dcc915121e297c47e4dad89b6243a5cdc15100211b4e0468b9b0da536a62cd827f0b41298e48d88e514c622da6d1c4731b192c8e0e482b8869b1164591414182820d3438bc473178e25745c2434d82820e5c2398481077a0eec4ae80750aea163c2cd85a1192217740d3871700e60d346d14d719a5a167209dc17b02760b440d4808e965b0b441648d71007d1c5e11f88f711e22a5c4798bb70c4a261c4e842c58e2e0afa15bc929128e297c4854141858e0e5c6d68dab08e611e424083bd07760efc4ae8073084a15d42c78d99058a195418e8b2d028213342748df9056d28ee16882c905d6031215bc89d10ca250447d89531292234448e892b1b7236a43db87b50e5a13743a9829f1bee011a0a0c1411476057c04781991b560b4416581d905a60bac15b8df99296371e31187b513b217ee4928ded14c10ade44e88251282254c4a4891d125622e43c489f300220adc066827310ed0b1603a80730bf6253c27486f91b62371c16582c5059117ee2668141012e02542fd8aca9bef0f3c24a4abf93b22afa3b9c0130ee601a416842c5922e0b140648011129537d66f686649b8f0b4c6f68dc69be70d5c4784df186ae23e26f6c35711e936b6163839708e611e469c83bb0e5615d42c78ded07fa36644de81ed05a2362c062893f12a2233c1758dac9bdf06e44724ded8a1a143c4af4dad91ca06e46d64287852207a41434de995f2232a6f3c5dd0b3937960c08a169b932a2c4764d6185d60af24afc017002a3702335c09906dd0c4e17188ca858f37246f4866b062611cc163431390be) (ReplayFast.packedGroup 6 0x5bc2c9803d12d61a941b0836308c21512606c4731819305e2e983d10aad303602f8e0692c30d8c1b085448f3311e4707479598be25846e3444791a620ac45e44298fc603620dbc7b70f7a1ed45028d9f0f1e27646e3809d188901ae05080a306f9017e239842902de164c02f806b111a215440a88c9127224546da86490b6200f44b586230f6e1ed451c89d9036e199430c84d9048e237c0dc82dd1056369c597839d049a111a0dbc3510f2a08fc35288f280d7017c0b784290b2606dc2d8803d12d601ac31187b513b21e6432288f1179b34145dc47998f3219924fac23f11e11e661a886a51be501ae2d8803d12d60fac03588c10c461ed43df89d90eee27d430d84d9048e1e6445d47f580262daa3ccc6230f6e28e451a886d106a1fd42d8864909ba0b6466f86b10f3216b44e1899b0136033c54f82aa93eb21b441a87f50cc20c0c2ea84d909ba2b2c650823f047622f44fa807680d716c401e896b0c92303430d806b10fa201412388d70772149441582e315f21edc51a8a3905521d7c4e88331085a1e6a123c5b1159501ae2d886230f7e1ddc5f386230f7a1e3c0ee85251b121edc26c8a351466191432482e300d613741238351179930364b58c0d15f230cc3da88eb13b219941a886a4981b149457c87b70f7a1ed43df8a350f1e27643bb8a331b122f9c606496b8b6225aa606c66506a214942d88649186601ac4b58bcd9596234c352c6a50d6a3612565c00d0ca906de0b78e25036e373a4fbc7b917cd21fe2708c0c83a71d3423441b78a4a017c0b784290b262be43db87bd0f6a1efc51a8a050f1e27643bb8a33193636240ee8be7036e246c31e8dc71b3e0c0c332835b10fd06de57c87bd0f1e07742928d890f6e28d451982e3036e18f403588e509ba136412381d30b6625ae20c87e588da10f2123c7b513b231d43e0869d0cce27dc2e98c30836f19f457c82e3146e06dc2e880750b6610642368acb0c2609d42cf41b78a4a1ef43c78d890f6e28d451987b513b219941238c5f036d1f164b686a5862e0c5409b8dae848f1ef43c781dd0a4a36243db8a3514661ed44ec83030cca043c0dbc1d300d62392087cd9f182d017e0b784290b2635bc3528de1189e0b8c3128bcd0f821a742d8805f0142018605187e480bf1ef43c781dd0a4a36243db8a3514661efc5178a0d07d625ac02f80610f8a06dc12389d1040e0e7427884f509ee01b404386b90d421ce402483d3019a155c32d851f0e5a02e408746a58d4a378623c8d9c8d4b1a946e7c8c109b6233a6e3c5a9066a2d72352c6231ade05bc2c982e30d4925ae3de878f03ba14946c487b7146a28cc27a896a8d4b1ef43c781dd0a4a36243db8a3514661f0434e8a0d07d6371c44c891b09ea1a944fb896a9b8f371c26d887c9b8f1edc51a8c5f1b3e1ef43c781dd0a4a36245198c4589ea13dc43fcc4512c507760ee85d51509074e1a88df112da0c545a58317045a074c43f82be93ef1f0434e87b7146a27da6d8c42f0a6d36be1168076866f1f0434e833719fd367e51a85a70856270a6c4c03b0072156a6b7c16f19eb11e46cf4ce58baa0d643314ba3883210f2214c16f0b2610a449d88cb174637a43da89d919ca34d43038c750dbe23d2672c7b513b2365c4a689430cc21754181881910b222441f587b70f7e28d43bb8c5f09c2137c650c0630d561d444b1846902c6148a64dc397157a00f2622c4e10d5530c6355871f188a258a615c2511585305e27289de9747232c4a1816f1276206442c88910b260fac31187bd0f6a1f04506878f13b225fc34e84f109ea13dc171892508e2245c3528c170cb62a140ee8ba2982f0b8c27b84f50d4a198c2ea8ba3988627de12187c48d4b0b8c27b84f506b225ac35c87c5036e091c12686a5040e1f8c024496b89ee310a3cac3511c22285409b85bd0dbd10a60b78d99085219244488859103224ec4a188e1119611cc0358916888f0b742d687950f321ac406b810b12d60ab2035c1b905ba18943db8a350a760e74415842d0f7a1e3c506806b0f821a743da89d91472111c2e98ba306b6090c4fb85ad0c361e645df86b097470b7404387950b5a017c66f829b00d927de12185ad0f2a1e6404386b102c60cc41bc444783720b7431287b7146a14ec1ce87bd0f1e28e44158c17088e186c3af8ce519420ab2223c2dd0c4a1ef43c785570ab21ed44ec87b7146e198c22381711a5621aa4c2c331056110a64a6816f1b32164c1f58d8b090a224440c893b11c2232c41582dd0b52169c31287b70f6a28d43a9842908f2249427884e100c61fcc39bc737074d10de2e98c3083b70b8c17288a082df27dc4a9816f0a8210dc2db81db0a9e23ec0d68ae1130a239a570c85f04b616dc0e3800d083232424fbc16f0a8217040ed89f715c2153c0e781c71922217c20c800c95c3252c0b785c103b636ac6e349f782de17040ed85830a8236c42e08c2b0a9d1ea607682cc81f703ec01f44c98a56155a1f3ca39140a151c5d189a082df33d42a084370b5e05bc1f3854f039e071c648841f0f510f9e4aa88fb0b0616bc2a088e7052e0cac2a7895311a2239c16e81ad13ed05be21b85af19ea15040b7854f039e071c648841f099215040b784370b5e153c0e78cf5038e324420f85810b062b841f384810ef50f9e17184790b5e071c312835707ce17442ce83fd030d)) (q (ReplayFast.packedGroup 6 0x1cc6e94445803e0d9469c422b803e1cac115801e846f11cc11b433d8026005c6a9844501ed08de00f899b0bba08dc30385b5067a182c4efc66f18ce34ba4d4c64b0c82380a305cddb083e168c61a866e88071424336433d935218ba11bc01f0bba0cf44ef859d0806182c11b801903820ba42df460b81c22e1c11bc07107fa08da201c01f0bba1674230833d13be01c462f803d0c16100c627850f1a5e34e2201c04f0b2601c461a84028c17277c038801f0bba167456180e11ac1100e00f8d390cde2d245c8860b0805277e00f8dd3133608ae2ee822b0b36107c6ed433d803e0cf44d4c33f026e260219ec01f134608b419e89709347177403b84190b35266e33b88268f970da46db80170f8b004c3e144bf88323102201c4bf08051ece17582ba8f63033c04d45378a4a14da28cc5190ca514de4cd809b0a6d1e863228bec8f3b149454d47498a5e195232bc2d911bd0a4e23c82928c0b08d46c74411854614ea149c47f090234ea0d5c235035505660ac815b057506de30987cb0b3d01be037868082df35dc340409d8b661c0a00fc01f02de25044a48525013a104430288fb063a254c0db88e7182a23442398e090c4a1edc2c7890d146a1924412889d052624720dbc09d003e06dc4a746058822027400f8d050b8e11fc24087b10e06253a208cd470139094e0ec8788839308d4627813d06c60c6a04ec473003e364202fc2750c25007e00f894b003e05bc49d801f128602740b7805f003e3664239858f120e188c3db8a35146619244488749122d06de2d8803d1596209c3058ba2803f017c2c7801f12122514129809d036e10443ec87630391104663a88f6836f16c423f84810f3a1eca00fc253013a017c0b7801f036e2e542d8803d179a01cc03a8ba30c0a36020dbc58f036e2414208887f11e5104640a888d0c92188c3db87b5146a276432b84110d6b11cc48a44118c320a4e26c87c4836f11cc29286490b1e0a4c20886450ffa21d447488eb0c460e8c57287b7173628d40db89b68823163c14986230f6a27642088c7511d50a4e31187b70f6a1efc51a89d90ea61ddc5f3829308f236e2149ca330a4a192426c87c50f42199c1a882930c062f1a149c6a50d6a0a4a3d0c5d10f4201cc6bf47a18b621a942cd8185083e313c3d047c5936e267426e8ab88f4312043d646578b6200f433283510d4a106421e860b0c9d043e6828656803f094c04e805f0b1e05bc00f810f1271007e00f86230f6a27643d08c7511e51e862d887a10f3b193c11a86030b39007e2c784730c92149431187b70f6a1efc51a87530eee28cc5f3879d0c8a007c474874911d5007e2c785b10c9e19543018c73003d1e7631187b50ea627643db85250b62198433285d106a2007c23c859b0caa36e439684191c26003452f83a315ca23643ccc2a30021104631187b513b2199433085d506061efc3bb85250f7a1e3c6c487b7146a28cc63a88e9136e2b941258410803f11fc240873108f2007c222ca5f0f5910465f3841111d5094e12984791b25094e0b7809d00be33d423984791b3a188c3de878f0e8a1edc51a86490b1e1494519844507da094c32d8ae7121e1d261d18ae50f8a26da129c5250c461edc2d8864f0caa1cb43018b850b3a10641298acb00ee0d1427888ed052e2362222c4f111fd06de2178ab8813b02744a5809d036e05bc49d894302de365c4a68d9914ba198433283030baa224442c88190c461edc50284450b522a6c1248b5c813b11cc04e45d798ea234a222cc8106b6021a1f6c0a5013e22041e583f0813b027470341c994be268a04ec1b702de017c2c781c9013a223440a8905127224544a388df0c7a188c3db87bd0f6a28143a289d9196a1394330866504e6138c4f7879d0bae112422283ec813b163c04e810f9206188c3da875314be312204ec58f0a4a027441088991216246c4d488e507462b940dd8ca0813b14942c7863d0c461edc3de87b50f7e28d45028d9f0f1e27643bb8a33013a3624181866517ce336c08788d709c232d44ef410f8c7a27643328303146a149457289b70496043a2d6c2a3091107260db816f00be163c0e48dbd0f32218444c8947127e242c48d89a911f214945868ae50c46092c3da89d90cca31c43a484d90b591e660e481b702de2e543cc8db4972b23c443fc6230f6a276463a4799839236f40db8525172a2c3431187b70f7a1ed43df8a35140a367c3c789d90eee28cc04e8d890cca2f9c3cc88eb065b0cb443f47998cca28d42928799136d2e5602f858f19b507260b7805f0b1e07244108899128e24fc485891b135214941d18ae50f8b092c65041c980be07240db863d0c461ed44ec86610cca17441a882930f891e662d4810e84df2a141378662836f06dc3cc41c98b6a0722196c5a9065a2d724d4c9a9172906de23981b702de38920dbc05f0b1e11cc0db891b1216251c2928ae50c461edc51a8b9504960e8c44c8821194313645cd879a836f06dc3114c9b996a27ba0dbc4db122a211443e8805036d313e2308c4f0029317e00e8d58989f17846b84c31863a2a32606c5e100292e564a3890b172a246a381c419109d0a4e0398d8084c3132c00a41c9867a0a4c11681c904c1017e02f8c310e063032619c4731c0d30c602f894b00be05bc2c98c0d0f3200f44b588cd127a30c447b887b1596238a618c05f181a) (q (ReplayFast.packedGroup 6 0x2dc33d8bc7016e084c23c803c842719ec391403d816e19ec01e8be304250ef630b845308dd084e33d864f0ca616f42e3847f02ae18d431983bd099a108c25e869508aa113410984048e47170432740b788f202da0e5c1cd0e4505de0e3896881d303a44a64161839603a62d785490a96378c4f840b782ee02dc01e81610f4102de074891b128e218441088f90986239414b8b8712aa36846de8df118ea1f643eb87630d661b9c26e80650a5614b462b80b718452e1e0748a1112991e9e2d785490a96378c0e781c71921072e2d785490a96378c0e581c319211e861768ca9090211fc5c387a681d3136c0748177007a1e84240847f0f862cae0e387a68f4303a40bb803d122e235c475864108fe1e9c3d087cd12ce16942a48de3162b36a40c385a08f4306b438789a105aa23040e184810f850bee17d863481d300f43d08b150f420bb40744b1589720be431c47a19c061e8401e823f15be12e45694adf9706136c528c90f123a235c4548357190a307c530416185da058407447fb91be23244588905001f0b6c007428f88f203a20bbc28f0cf2319c4c78177051e1e865088d8a851f11e41478db50ff623e449f89551b42149463a87d70f420bb447247fb85da136c528428f88f236d43fd828f11f224fc4aa8da111ca149455bcc750f421f5a528cbfd170623ac489890f11ae0a5c1ab852517b22982042c8eb1226243c19284f109c2137c52885a901091fee6da847909860a3c47c882110c2226448d893f12aa24a46d08df10a4a36f463a87d90fae1d8c35986e709b2019424a829d053e137407683cf07a2283c4d2868b0d0e0a0437186ad06de059c190815f0612088435c428f807a380c6f58d8709b6138426f891d09e20c9452885a90c720216402887d00c61d443588709123a37ac2788c750fbe1a743ee87770fb21d8c1ab8db907d612e43bd88a903ee064c291837b08d2021414740e9890211fc3fd8adf0b7d02fe05f815501d1224e4aa8df111251dee48d891d1182243c59588a88bfb368415b403d88e600f42bf85fd0b1a00f22fecba3158600f460a8b150cea19c4142858b045617f44c48a91063a366457a836d181634bc50b8c7f00261f0c4cb82970f2e1eb43bd82d3156d30ce08089968a43239c48688d10a4222e260ac03d0b1a30525eac52517a9305601e8ac30cf62e8c11f8bcd978e23d25d1c03d172a2b0a5cdc6d712492e5633d8d349723136c46b46fd9be21bf25c3c1c71b952dde1d1890c897f004c25f4b6b835a032415e4ac388e636d4239803d1b4628445618d909693136c4aa4ac3958600f42c5890b1b4628446de8df108f226e44944ac388e62b0a595c4f119152b9e46188d905aa0a5c55b4a5587460aec15c80c9035a295256fc1a500812ae62c58dbd1572380a561c03d0b1611e47018da3142236f455cccc106ae36b44dcc3cb1355268e4dc86928b270db46978c0b1b8115060e68d26898f0dac33944458d1a27e463f434d885636c219ec5f316ed098600a825580263762113c41d04a905de33882850b25043e0bb8181024500f601e801f0e5630cc01e8581003e043c11384e90a1a143c28486230f6a1d4c6e685810b5e268c130833c844f1114087c01f0a8200f42c0850909d20d3431187b50ea637342ee85af021e089c706434d803e150401e85810a1213a43038603069a131c2cd4541807a007c2a0872b8b821caa2a0c01f1a72007c01e8ac30a822ae41b6836b18ce257a55cc5dd0b5e2ae2561c473007a15043038603157236321ecc64107b12ae66dd859d030e153a4d1c4cb0c0e2caa01ec03d003e268c4d4c677178e252a115c6770455268e01e8c3293370b7441f488d911a0fb61f6887892d70d946898cb8897f005400b8796807b12fc239801f007a339c6c6460b9336240a25fc01f0c1600f425f858f0c461edc51c896b11ea24ec47088cb037227e225fc6230f6a1d4c01e8479097e13a46e6499b9272297c490496b8e5634cc6a3480f91e623b452f88e8897f007c25f860b0cda17f4395460b807a368a2c9c36d081112fe01e801f0cee368a11bcadf0a8d00f600f803d0c0e08dc59585dd0b6211cc336850d0a1e120400b8dfa888f0d9c3988090846f00f400f85dd0c0e100c2d885a5046e188c3db8a0518ce19b4274850f0b26163c2238aff097d111e47888f30a4a111a2c9c6230f6a1d4c15b87b7140a2bfc47487b50ea623cc52f88ec897f225c204403d88e600f2113c22b0a1a11ba087c073097d00f600f872b003e1774087803d0b1e08ac286850f189e11fc6ec80130522184c0db846f044e182a115c5dd0cd9043e087803d0b1e08dc00f86770c461edc3da87bf140a28e43a9877719b608ac69c84e90a1e14245f38c4f1bd61f9c24c8037000211fc6ec80af0b26380c6c38325135216a426d88d705b226846b58c808b27297c4a3422b803e08ac1b68c4e8457007c33b8ddc821f007c395801f0bba043c398859d046634e4286850f0902266a087c369189e377201ec01f0e56007c01e822b18be12046ec8c4f0a1e0db469c403d8b2600f400f880f0cee25ac087480f846e30bc3db8a390456007c2ee89a3026e2b4400f8ac3088a1204287850d176e177455c831d0b3a08cc00b868d16d61e5c015880e9587313c1b48db29573007c222850d0a1e120433483150466266e00b8df88c17) (ReplayFast.packedGroup 6 0x7242408dd687fb0ff42e889170b5e1c8c265859b0b3a182c08fc481023d0ff6130891d0426246c1998a8b0fae1f7c502869d16fe138426f83fd11821d8c278887d100a14c452f8c9911fa0a3410d87e311510ff6109891b04c2247454587d7140a2dfc2bf85a508fe12042a581c30f850986114867918ce0984305850f0ce10ece0c68522873f269c64e8498858b0b1409f8d1486f704f46d98716861312e42c88ad2858b17d4119841b083e168a11ec41d0be608f2130c3670f950376310803d01ba059e33d884a81bb188401e80dd02ce0984470416781ba059c310803d0902253420e85df08fe26540494261883a177c11ec9951b890886165889f05a1037606e85c711ad037606e8621007a059c4aa893f047a100423f84810f762b5439882211b6508f648d8da109ba251c4aa8621007a120411e87d9129a072423f87ba847b120448d84d90a4a24a444c886110421d5c3878763196e1acc0328495053603b41e7868113de11fc3dd8ad505960b4c17984f3090e298a0b3c4db02cd088609e8c0c8393199433083510ba21cc20b3c0dd17fa18f4310803d121e245c23f81670fae28144b385a5090207246eb41678c7a298454583510ba2120439887c282c312e43e840dd8c4200f4114867918ce037428782c504c1047e20f8235011d037633c82290ce228446db83691b850216320864512a900f601e816111c623dc4a28919010a007c06e852509b624f44a5844d12a1037649389531c1e251448c864506ae31d43eb87d90ec6125436b84dd0fbe1a7426183cf0dce246442e8895103a1364396829f053a1a0434389ef0dc20c840b38309047a08841bd818d10ed021601e816111c602146ba8950810b381401ec03d09d20584042892311e6237c06e8b891292292c63a87d90ec62a8c36b40dd922a237c26d89470cea209c4a1408582c202144698b951c0502160b08085007a037408f81b7972a0e7a08fcb891496171c50780ed09b624a44aa8df100ca191443940dd807a143c28680dd13be285c03489a481bb1a3457a87c4810b058446b81b7172a00f404289130afe245c3d385af0e4615242a58cc30a360ecc1d581c7039e1dec0c18179011e01dc17c84b901ba047a042c91b123a14c404282ed157218e20dbc03d0a1e143430582ed06d626f41fe416182c2246447b84c30542229c26d89a912a106863d188ae82c31e8427484c3036e186430e816110aa245440a892311e61e0c18f87ad1292384463a84dd0fb21f5c3b186e70dae12541838305070e31840b381a117c91eb6286850f0cea03dc3d68939156e250a3d6c897163d1e0e6da81618a4a058447882131c0505863c185250c320a840b082130cf62c744fa41618542294411f858d11261eb471281611c2d224e1508adf11252946475890f123a08fc52883570f5a26e447e4ab78b6e17d46dd866e8f072adc287850d16a22b1a30ac6150f06183a5a8c67904262b9e5e38d98958f277c55ec4db08112ade287850d0a4a245c489860b07921f120dbc7a1036e23cc2748abd156e252255ec50f0a1a245426d89470cea03dc44b894293bf0dac3e2460b8026005c30547c58cf217ac337429385e20a4a3d6c4b9009a16445d3851b030605e45a8476b8026005c00a87ac8c1700543e141b78f421f140db88f90cf62f321e4c5af1b7506de3d089df0f8a13a415081b7047e16341e4860b0cf62f8a305cab712a90f261508893073f08fc17dc67b163906de3d089df0f8a14342878679036e15fc109863505e62b1a0dbc7a10f8a19e4287850d13be0a5c27482a1179e2c4c0db82fb073e248447f831f15cd0e7e27487c5052e277c286850f0cf206dc14b831f0ed6214430589031022222446384dd0ec21d943b483cb05aa28e43a2878f0d3a0aa43af839f0ab6311c4f78d2503f20f24043476b8cf21daa0dbc929081224fc48585eb07960e8c52f866f154a1d8413b827d172628d455e81b6979f19e4287850d158e19e45c3876b178e24ea3b5c64f178e16943b588ca97470c7c14b87a3104622825c3c67916392b1e14b88b708120c7c5c385eb158d278e1448c2493bf1f1448d82130cf6244c4ef82fb11822f3c4f142fb8cf6163417d4b138b1612e458949df8cf60c7c14b88a905ae2c745eb88c08f8b192470187c509b6190414b84e917fe24723e2cd8b0a1a143c26d86790bba19bc2ee889713be302c3e247a1807a246426d803d05422544261803d11ee229c11587a08713190c1c44a59803230ca252c36b0949140e0c28502880717b4201802d14b219b4289808b0ad2023413e85a31b7610d461343cd85ae0f321c1c44b0705205e16b8d6c8063205c018481b8146206a5c3c2d718952cfe40b8b3e969f0f4460144a58bf21292281c0950a05220e288888295c301d45a749fb88fe37fa223c64313f5106e2fa8446835f14b40d744138c82104a085c2dd02150e3604c841a818b1284062434b871a0d2a4f8c355031a34423d8c0a101460dfa3a5c5b70a9501be06784d919be06cc3d8806313de1d2c037496986b21754333487f89e221fa453c81d10ba251448c892711c6254c7078297063e19141ab8c750fb21f5c3b186b30dce1b5c295852d1bbe13740b38c6117c91e8601e894a8e4716bc2304695816609aa2e3c4db11c9148646a8c85114d11362db8ae10a9502de2908940807b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114e2a484530c2e0fee1fd8c128be311cc04e450f8ca617fc32a433d807a007c238809c854b24745bb894084fb16d442b860e84ab0a2453b423d942e01a43c1408d969a0dac04642378ae2330a115c0170be1089e1c883e4837f1b9c62b403d88f200f2037c56b0ac100f60df84730a1e08f4037803d0bda19b4113850f047a06fc239806f007a09f4046406f847a143c239827d037e130c11582550be619b43918227067a0a942d28deb00de136c475823711ad01be48d8899104221844a388f9127e239431187b50ea61ef43c787b7147228d43df852505b20a5c18f806e844f10744c98227170a0f0c2b14255837e09f428784730456157c23f8d2f06da09522afc5dd0ce501be26e806f13f10a9620e85f3012e168c2408187054a157a115c50f037e08aa046cb4d0bda0db4046423d847a143a37cc1310615182e1b68c0b0b27004c01f450f88e6363413e81bf19c626242c9425184a208e2277c3d109dd14360f58c008a1303f43e9449b807600dc24d884889df13bc24a44c7807600dc6848848858b0e8c008427d898e06fe239850d0a1e09f437c80690026005402181bf0f4e02720dfc50f0a1a09f4239860b157a09f4286850f058a03dc59280150df2004c3b38721006614246a984730c1613a408f8c7f1aea1a3414b89e905b20c7c3db87b50f8227c40df8a390ea61a741558499092a033c1e886bb01ea0d4c3658d1d17e51e0e34689e50fe90b1613e82c48e1b01a41ee895e858b1be4287850d002600543c14281806e1aea13ec4730a121c346f584730a1209f414082c5114e00f2386c3f9050109f628482810bea143c286889303e609f42b143f98cee2f1a140c50d08e617ac4c3809d0f8a19e42b9828104ee291c2b3861507f21c324c3c94b0a122494453c50f0a1a13a431187b50ea61264076836b13f501be0378c78913f044c43444c78bd6131a449c1f30af1222e1b58df683d30bbc02681e890e721c4649886c908717d4263482d809a284a2c4c5891a6d09762b7825c8ff7087470047d385d60b2a3e5c053023507160e2854a8f5f188c4c389c287e7273c1f9441b927e239441588ce81170db4045427d8bda09f420f83e507ba022c13d802d0c0e167213ec41b170a09f401647ad976e27b23d5c67910851e8605582d08e2f0b5445046f98a1a143c00b46d789662892316cacf0a4517e670d88f28be30f9436b451d83d60bc4211c88f1679106e2f885a283db02740f6851d012e143c1b4813d08362d3433a8423027a0da437c451d83da027428e84810bf114761b28b3b03e2351465e851d0ac517e60f68365013a17e43d0850d023e35243168d208bf307b404e87170a1a047c2fc8ad88f4f0f743d747a385f220b23d0c481013a07b43bf8dc5002e1e0e6aa808c8eff0d9c5d4471783da0274374877f0e2e2ea400b477f8bee0f7c2b046f9812a04220f6c1ed013a15cc38186f90efe00540c2818316751c0e22d845f0ac11be623c848108fe1be40f6410982120c6a369c27b04fe158a0f6c09d0ae61c0c36981ec8ef701cc5bc41ed83da02742b983630e2d1d5e23f84810dd11c5e36b808b1322158a0f6c481013a15cc0f685e508ba15841ef81f1012507b60b3809d0ae61c0c3bf81ed002a176c09e8423998e0c5c18d81a90e2e01cc211471799620d3a381c481013a15cc23f86e98082010c2b246e188b2115454a46d383e211720f7cd650da507b62b181ef035207b466c46d78aca222c2b046a588b211542b0445d8ac611742b246a186d20d9c08f425f84be0c52327c7fb127109762a6825d0a9117f61b286708b23206442c889112dd0a464088851111225ba0f4c29103d2086228cc6170c1a09e414a44cb951e228a05bc8fb123a239c14b80b6889b0bc45a3440185e218ea04ec4790139097e12f834e86f703fc3e940dd8a32193a01fc03f00820b32069c52514a9027604e891701ba2e5470b809d8c4200f406e80d3046a0dec57d85df002a04f418c809d12d90dee2f0823315f508f6162823d06f61c5c08f437b858a00546db837a81a70374240847f01a50ff62e18b42873f071c0d541cf80e2073c2cb426188da1012074c96d12e60aec0e780e100ed037606e85911bd5037606e80e9042636d208fc069142e2c5a074c26109b6188401e80dd01d2084c2e8894d0b5e1c8c265859b0b3a047c2044109998e08e2074c0e90c4200f41b2867918ce19c4287896a81d303a43ec80dd0c4200f408488e709e22a2c33388e511c20d442db84810d4a11fc38187aa8213037413080e90fb20e7c109810916910e7e13080e901ba188401e85910fb20ff45a484f1151619843338401116e0d442d7872309960e7c20480ed0dad0ff61fe8a8b0899164610980dc89930bc4374410989e20424582444d8436242a1fec21b121906d61e784c880931a844f78049036a081a149c39707dd03a613080e901ba17f413080dd09b6084c3ab8a630afe1642074c621007a1134310803d01ba0ff414982610dc2136c2bf8b1301d11b86310803d01ba09841fe86d509b622dc1148679134e319c076840906ca1b5e09e822085272e1c06e8261052617f6109876309b6086c2fe4591872e051c4a6444d845219e4633868d0837143c1b4867084c30374310803d04c224521fec67519dd098646b82131236098448e863d09e20ff43ec891708fe) (ReplayFast.packedGroup 6 0x1e042298cbf152e06cc0dd81b907760a5c183852101ee20d41d0839902511ece33781850cd917ae00985170bd6263a096c12d11d6114c5e2812d91c20a5c09647a396ea26223cbc8fb052e239a29ecb290bc62c1c29e8013030a19ba229c8f50c8e24c213cc45304f2152a1fec58107f91de66028a4e8ee713ec63a476f9136225c4bd80128ed723645e484f1007a239a3aec01d16551d5e0c285168e27161c54e427984f2095c14a470d81c21eca34dc8010a310fd61fa8d828d1b117c28b467f89e203b462d466b8b5e306232dc45b0306004a211c1eb0aee108a318c01d1a61179e1c9894e8bcb2bf44aa45cd846a15242b8834b109d036e08981150162036a2c9c5df0bc2004a2c4c53b12fe1ef424286291126254a1cdc68307361aaa2b8c59d08b21682258c47b08f210d62ce85a3086a108223ec47d096115161b08d1a89fb025c33544c18a26004a25fc5b1126112c623d808e893f12c431884a90fd615b424f8996863308d418c44818baa0d74331444588ee11d404783b50b11024e21a8c2708890246240847f011f023c0498091002511162ca85608863123c23884c0881310c42cd439383d615dc65343298bce179400942a789f624d2132c8ab118623fc487800f124108f61758bfa83df170434d41bf895626bc67d41a189f6267c255418b8cc209cc332417386da004a096c6af0e1601a6150831f055201a45d183b881ef0ca446240698342244a00fc67b003d010e67e859a803f0d0432940179a620e4c2b2401589da31d2009c01f1abe005400b8013008600ac38680f6803f07bc2a2801f0fea0b8c09687b513b201a40b9818a80d3005400b8013005603dc034804304c904b60f786270a8900ae50b806914fe005c00980150056357c09686430ede06fc23c8d52837f005400b8013092200ac6af812d0c8a1de4321876f0c7a1eec4af8a1700d2145c16885b118e61952096c1ef0a8a007c3fa82e30056357c31587b513b21e8a015c1ef0a8a04b4314802b0f6d04b600f87f503de0b8c2a2402b837e005c00a8013025a1e5c292803d110e08f4346802b0e5a191c153423d8b26007c3fa81ef0a8a2be43e0869d0aa2005400f8a17132e0bac3ff806905a20d440f785450fea0b8c6188a90825b005400b8013025a1f0c01e8aae825b04b40dfc409007a2722096c01f0fea07bc2a282e30c561ed43a987d30ed600f4443803389262aaa00fc015002e004c0218069047a12fc2b880f7025a06fc27e801f1abe005c00a8013005607bc2a286270f821a743db8a391a3a1b9c150803d110e07dc019811f0ef21114323831f18ae1cb415580b30cfd15c62b8856489fb07dc0f7880b0a8908f600f8d5f007a221c0fb81ef0a8a005c00a801309fa1024311823d0f6e28e4502863f05b200ac1998967100e1cb22c9c5b112bd13f600f8d5f0cee20da207c75d0b9a16dc1a28b54854f047c3bc41bf86a21dca0a6c4fb025e103c24a412d83ee08f201fc2d90299007e0f785450c4606fc4af8013002a005c321876f025a19740f786590b2613f43e0869d0f7e1ddc2e8804300d215a400f85b1007e0b4c17787ff03260df41538522837f1ed44ec81bf0b2704b43da89d90cb6164a27ec7b513b2102431e84fd0b27197c3d144fd8c7a1ed44ec81bf942e01a453f8664825b05cc0c587d9145604b20c5ca1700d229fc3334173802e005400984f109da1d5a096c1ef0c461512095c6470256062c1aa84fd01e206fc0b940bb852e04b407780cb195a02ec38941ef83de11c428b85931422257a2c9c5930ffe064c0098015002e07bc2388d53142e01a44d2868d05ae357c4d489910f760b44425836e932318f44c849a99abe164c3ff819303de285c03489a50d1a0b5c33d840908e218f46a9899185a20d445308c1f1ad107be00b801500261f0c0f7867b157907be00a80170026010c4c8857303dd264604e8887002a005c00987c309ae1eec41bcbc712bd164e1798017002a164a405c2d904791e8e00b80150026298422387579a96354a30ac58d0c710f8630a83e104b11ba6027840a8c2f221401e889c87c311bc03a8294875707c4147c88f05910106147847305da065414787a7106e15cc4e584a917662a043d58ca3175a218c30b83ab111e07c423a804087570bb46588a0f03e203b441980c907561b444ec87530cc22d4c24e43ab87c2134c45b83ab119d0f8645688c507570b84544428f85da2a042b989cb0f8a0a3c25887a308fe1d5c0f88d30851f0bb4540828f0f8908ae48583a3127d07ce26b8916832b06542b982ed02ed06562b986e9003626a44e582ed0a3a0eac5ed8b1110160f841c583df03e612f40298549045606542e243ab93221ba42ff83aa935311d437449918ae62702374c573138219ec2b986e908ee12043e243ad81320a521d5c5730a92179c2f28cc3039e0eac1d6801700a601dc4e582ed02b226a423d8990935303f44d4419581fa06544d4c0e10235264623a83ab0979261e3218930914f2c8c03b4893813a2f0242bc1eb13591f4e2e08aee8f8b2f745c547a78af614723c1cb6b09111cf60c185168d77017439e8499092a1aec00383d48a37188c4eb8a6c8a2f145c01e851a8ecf188c4a847238382079410b472185160d4c6374617926e1836269895487f7039c17c84b719a2049213cc4530a92026413c83fb0c19)) (q (ReplayFast.packedGroup 6 0x176c37b40df8bda166a047c0df011d04d609a808e827304e404741018202023a09fc13f011d031e063808e8183030404740af815e023a00dc01b0285006600c8142820b006408240b78a26144405b45678132025428b88428a7b24d42758928899312a426444cb832622da25cc3650e6111de52f8900877711dc1dd44b195fe380a042c085170623e2246cdb31aba2652233c41d15a90fbe62e8a72877711d4047439581ca35821bac4b70c71043e16581230242043c071819685f712cc3e842db85b612cc02884a90af60bea187c3290acd0c1e3d3809c85f70bc40f58caf101218c412b81d485b70bc4685426583d6159a109c2f712ad07e623981ec83c70da400941b7971e25320bac987129d059e0a087171145050616b82e1117504ae664831a8253144457840f788f202ee23887c4816f11f469684b080d317cc2fa8012805b03242a0401f805a17b458481850a2e050435f400f801e099405b858b0ae6163433d806909221b6453380bb003e0bb45228a5909521a642df88fd1222230447588a90fea190c0d68357008a0b840c9830f0cc902ee0b38069001e099405b85730b1a084c238878111d501a633d884b001e099405b85730b1a084c33d8069017623c443a87fd117a23bc47988eb11da14945e988a5008a0b845ca88d3152e03dc26581290ca617ac18e843f09d6064c24980d30ec21da451a8a390db605d466687c281ef01141e584fb160a25e447a85d10dea1cfc2d8839513c60fc205dc00f04ca02dc2b9858d042602ec4888647172a0bea05dc06904ca02dc2b9858d04262e5405d892d118a24bc46d891f01ee1c2c5ea875317c2114c52f84e9142102ee3238069172a19ec5e980b70ae6163410984b90256205449c8855119222c470d88df008a06e416d87110e2a0c7c14b8a0d0c3e02ec6bd83950a522ef414581e28257084c05b858d0ae6191c0348b95097219ec5e9858b079606dc329831d025217ac21f85e9131219bc274835114be1d843b287690dca28e43a2878f0db61a7444681f9060e2374463804505b604ac0c984d507e20dd4233828b051a0a42183c3cb0a4a29b418388bb0ff2011417081931506045408980b10f750c1e14b86c083f322bc4508823114504a61e587b306da17442ee8ce31b3213a458140d387962c0452f406984ca02dc2c585730b1a084c33d890111d2191c69a83ba801f003c05b867b165201a469c898902e501a6007867b02ce07e406986d9090a099405b858b0ae6163410984e9097a2914034812883f3003c33d830701a6003c36c8265016e15cc2c682130cf62e5417983ef1c3a16c422981f909710fbe05b8573042619ec57341f996520fbc1e5848d0ba219b42748aa503f2237414b88f0891b2c142748d39131234bc30543ef91be24e446488f305aa2c2a069c00f04ca02dc2c585730b1a084c48080d307de23a43238b9507750fbe33d83078bfa0bcc1b282cb0306344a069c00f0db2121433d884b016e15cc2c5826512021634109867b11d2191c1f783ba801f02dc2c582651636121413280b70ae619ec007801f060e133c497893707422ec40698a651372247a069c265003e23bc49b80b70ae624bc2c688c50746121445682e105da02f406981ad063a27443c38a8e87df12f45224307803e099405b8573042619ec4968939128237cc321830714ce26e449043078426007c4788265125a02dc2c688c70ae622bc02288c7115e0b8417680bd035a2002007c48504ca084c5ef867b060e299c13280b70b1a133c46288db001e22b2183c48504ca02dc2c585730b1a084c1f7830711ce25044688949054a06e416a85250b110fbe496891f118a24bc46d83a3037227443be8bad09190c1e33d884b0c8602dc2b982650b1a084c33d84b909f627d40fc88df0f462322034c64f090a297c3b08a3903f2237447888af052e0b5c03441f994be1d943c787450ec228d41e583a30a4a14f453683ef133a07e41834801802a064c18747ff8b6216723fac4ed12211f0e08987bb81e221aa3d1c87b11e51e06488864705f514f629283cb154a2f1c22944cb91ce250447d88d112922f845ea44b9924223b446c88c317aa248a1ddc90311aa23a445f8bd512090bee48988eb118224545ea88d684cb02dc2b985f0825b208c5218c848253099446c40b78cf638742d8884b1a6a0bec6cd82fb0cf634d431a8e1d0c6602dc25c812905a6212c2e485b10426253c01e8b2908a60a5429e8d99025902de094867b0c6618d417d8d3510960eec17984bd04261b6405b43bb8cf634d417d8e1d0b62212c6cd4307917a0a5c45d41298cf618cc31a82fb1c3a194c18e8d35109616c42d2821308e612a425984b7060e37b409443a186ae23ba183c2fb0cf618d470e8633096612a423982d30b9216c42d28213060e2eec490894112062ca414a87a307c217442f18d99160a24e2183c473060e0e8446288d1117e230c2758b29052a1e8c1f085d10bc62c1446443a188e634d41d088e711b22f2446a8b29052a1e8c1f085d10bc62c1446f43a188e6194c18e884b03720e844c68b18874323ec47688ef11d22ca429c82950efa1e8c3a983e10926178c47943079b32253c59485e3160e1c0c1f041298cb22eb409484530cc904a616987d90fae1f7c36a86e70d3a1fc41838129107623c2183c4cb11a504a618088730e1e) (ReplayFast.packedGroup 6 0x1c9c180887311220ccc16a87b10e4e0c0433581ad18a504ae03e807b00f2016402a8057025616420fec56f17ea20042ff8af282d30c743d8412b848201040958169186e22220b4c87104d622640b48ca703b207f41998a0d0e520b543d841fd8372028c04f8200825707dc3ea81ad04d6226443881690146027c050833305aa09f41bf88950e4e1c94180814b03fa21d40ec856308ba15944048b3102550a462d786d284fb0b7431289cd18a509d63a585b70a922c542198aca84d7003c120c89505c605a4051809f0c4a1ef4506820503b2329a111c59d0c1e09f413a829482d3088c1718169044715cc44a416980ae016403c807b00fa01542b5829103ee18943de8a0d10e6314c0d6819f02d20afa0cfc31d0c4a289c3d841698192027c05086290f6e1efc4f08a2f022a21a4072887d18aa15d443c40838ad2356c16640058b5e152c0e183ba8007052c16b800312a6020c51c832b052e224c155800511a22fc44cd8027112e28144238546810713840fb83090009000e2708a050a8e19042178005004e225c14b800303ee067a002ca39052e0cac1578025112e28142a3842f02a200142988c9909b628e414b832b055e19043738a050a8e090418580b310de05a40a88b1901060b7c06c86c3145229aa041ca0502960a5c373886f05ae0d5c4a9400594720a5c19582af140a19040a88547085e009458c814b112e1cb400282df0196217449e8ce91935001632082970e5a28142a386e514720cac1578151085e009458c82d70296225c37382a1000a24f44288941193209044378bb707260c2c49c80b30a5a14ac345868f0dc61b24382822309ae0362002ca050c820cac0a88547085e009444b86e7052e32d465986910d621b8c3648705000a09ac26b80828613009c50285470c820c22041ca050c8213942a386e7052e033c396813102d2020a111c35d06be088c37c408387b2104c0418222861310bc44b8297033f067c39642d789a600f40a58bab05b22814320803d09c22034324832b0f8a0b5c43384850a8e10bc2d288970dce28e414b89a10556092c35886ad13de1c143638a291262001465683e7076e0ebc3fd882285af00f40a588970dce28e4502864106560a5c2698933101a266c2708547196a10bc26d86ab0d621ab438387050d8e0b6415580050c4a289c40b414b829628142a386e50dce0b5c2d28166833f092c376819e82cf19e450885dd0cde0d440c283d9043a167c22b84710bd5052e0b3814b17410b5e5ee8167829600f441b4083810604c20a5c6e7140a190414b8b7f06ae16941ec821d02ce1b9426d86d302962f2c48a414b88e628145bf85a50dce0d5c1ec821d02ce1b94369814b0a6228e4320829705420bfc5e585f88297052c2c686d88297163414b8a0516fe1694373835707b208740b386e50da6104c0a5842f10de196444b8a350c82192415082ff175a218c63a87d90fbe1d8c3c6869d0f763504641852107962e7c2928271093a2c34519884d115a03c44b74167940a1b9c1ab841302962dfc217829710de225c51c8167137632620b3c2a105a60b5426d82d71182059c46384b715890b5e5028b7f0b4a136c16b82d30dce0d5c209814b085e0a5c43786490b1a16ac524830906ea244c3e2856d013916ae40985aa8adb256c286856d0716304244bc4db10fa134c23988848a67273c446419f8a66067a449c83711a20b744a943db8a520a74357409b89ba121c655809a83bb07742ea835907b5221e65181ed010921ee0c38099069520ee1b18012906f20ec41b48438da6252241dc00f0bc920de0078d909017064c17081128cf711d41dd8235104615c440540c185da19ec06048238b3a168422c842090171dec404c31506c60d84009480781e203bc4b2480190022c3a3bfc099012a145c3bf4801876a0eec0d2854c8ff300f43e247f5990e00523e1c5bf135e2dca3ddc2f306e91ece64f8cfa8f0728d44f087830a751e8e26789168f03368c3c0478785f20fea3c0cb8d129915b62b685488ecb12a43e24757895211e45ee46d38bb6167234ac39d0a750ce619c8c1d1975001606c80050d2917de3698ae30c21172e2b482d10bee05ca044c0750b960222338c23f03da114a142c2851bc9156e3d98b270025030641987f7018235444ba41e38bd2078c338455786b62d8a138c55b04e2155a288c2eb19ad08860bf8220898314442604717896e291a38acb3b08f91bee54a847c84cb15dc13246f786c60c3a372cd8b09a611cc49846d9895234fa360c2ef01fe27fa282c505172d0fee07284b707f5030e061817b0031030e061817b0035140618185d31a31100e280835b0cc9007e201801e8d7f115c3ab43fb82420fec56680fd032d1a6617682c9134a06045da467b85da07c416489a5020b060408244538cf6114c47541d1834a074233dc485001e380a1d9c4f70765114e00788f909a6114a329c7cd1b8e1f6464085bf010d193e4dc86fb01a51856178861488a711cc47743bf877e259a126c24d08a518e647c8085007a216a30fc6190699182e0f582d08897112c13480868bfb2e740e383ba8be7367c71045bf86b62cd2126c03d1b55042e16e810b055a0ac466e861d049a20aa2c4c2dd17d214ec3cd824d100d15ee14d80cf0559144e0f883ba81a714940694383987e0e0a258c6490961120632284808287))) (q (q (ReplayFast.packedGroup 6 0xb40668551007200d408888390e2620d40cf8203035a02f653282ed140202f20cfc0cd01422124016871305a618d424f863682231e445178111108a00b406680a1109200d401b8a67089a20c441a80d51a2d044601680cd014221242bf8c2c811700d401b8193011500b642e80a1109200b423e819f022220d20cfc2ef06f504461718110805b20c4016883505ce04460668039006a00ec31487bd141a1d143c7820514da1574144885910a217442d7860f0c261604420846307e100b6418802d10720b7c01c8035006e00ec4f98ad710a21ef43df8745145e044442c80d50b0616bc4228aef10820a4c0a3402d8c461efc51782e5007200d401b803b13e604440168850819b067c41c824110c20334428826b107a0d0442f885884d70334428819f10720284424824110c20bfc42c827508fa180c0e3826a819b033442e80390076146a120c0a110920904422847909ae2132120c0cd10ba0284555419f833e219401e884d01422124238884509ae19dc43041bd8c4621720cfc0cd10ba02840cf8aab1089067e32c80cd007600e442e82d913e6214433e82a10142212401b86270f7a1efc3c78a2f134e21644188133047e20f42ae85d1027311f411a86dc82670bbc0cf40cd819a04cc428800f10c202844248039006a00ec53687930d0a35ec3ab861510690336066813310a200e401d883910b229b4007886110ca028442485510f1e1f6c09c883d18ea0054274884d0eae2b0c4e54139801e218431e80a1109211f423c81c909da213209ac78d14d9033601e8675019a2132099c13502660284424857f10b216bc0a3866b0faa16742d085df08f20d2a09ac135001e218209ac0a11092154426984db109a211419e80a1109212a44e5413381422124264812b908a003c086c4db10c10296269884c8143029442680a1019b134c43040a18142003c42e40a5806e00ec01e8865014a21742788b36814b15442f840a39af620d2050ca5b191d027e3148aad191d01f624a891e80f7216c323893480f308d411681390266105c03b406b85a20b2c17783c480c3003c4994059854e24a2004c009112a016403c8885013a01ac440806110da0c245f387750e863504446407980f2134c44c40798012003c44a406b88e20164004824111290166030886d00121e9c44a405788fa06942a54055826a01da004c00910e201ac030886d0146027c050862713ee1efc3e08309145e1a74440837d06a2333c434811501aa11c443e4009801201ac14a80a3014202943df87c10eee1a7429187b106fa0c741a88511047a21f444084cf055d0026030886d00d6027c0508869025621a4150806b013e01e40508055001221e4086827d092218a43df8a2f022a044c06d80b118b203e2004c86900c221b4174806b013e01f403d807900b2028402a805707d6033419587ed0c5200243db87bd0f7e220451a878f145e045408980b103790cae030886d06170ba40f58d570afa223a004c2a100d6018404f807b00b2028402a86290a4a1edc3de87bf146a1e3c517811501b6032436186c9057a1bbc39a81ad0a760e9c00483cf03c229b2066c86900d6027c05082950f6e1ef43df8a350f1e28bc3bb8115022603340de888117ce0c2627582af89e2185a0dec07900f6015c03e805500b2018443680ed14a61fb415088290fd2124407c89e50d961b3c0ec86eb177a1cec53683d300120e040de853a852b01ac313427d80d6027c05283a307e618a2095c8890a820324518410d90d201ac030886d013e02840958a5301da022e520811280d7043444e803d05b221c4172886900d6220411e8c8d06d6022c6b98989017501ae086861701420294275806a821b0284052827d021a220213ec06110da0b9443482d3033f0dec23e4169973207041dd412b8a66188a086c4f100d71ee4291406180d62254171806b112a028c0508061113218943e0869d021a174444887b106fa0c941a888750e6204ac23e8880825705a403c807b00ae01f402a805902561fb403588950c4a1f0434e810d0142028c1be865f013e1ef450682050aaa28fa086c06b112a05a4030889916e205a4035889500c2226431287b513b22df41a880a3013e1ef4506820503b21f0434e8881021a067c434410d991a0434438419f8146027c03588950c4a1ef4506820503b21efc51780a103f6044a030c06b112a26d4035889500c221c40cf809f00d6225462981ad01420ae415f82eb019228c4434406183ee0284150827d0f7a1f04506869d10e61704030427d80d631920b4c06b112a0b8c312829500d62254171889d04fa22640fb87bd0f82283434e88730b8205a45484295913a09f46ba889884fb01ac44a862300d62254171827d10e21f0434e87bf145e1ef450680a3013e028410281d906fa0d4416482d105d603b444f427d8f821a74035889505ba0432135c5af14de217c2cd84330019090643e809d099e2212100c0530f0d01ae035800f1131043619987b080d704ac0fb820110e201ac16982e110d2058402983fb10fa027426b888480d70804438812b03ee04343d8806b063a0c941a88875150e32c40d281f5013209ec404410d84021c9c3a183010daa21c403c807b00ae01f402a805902561fb4051809f0142314c10281ad03b20bb44d282bd01da0324086886902c232341f6420183ee0a8416a83330f62) (ReplayFast.packedGroup 6 0x236c089892d001e24d403086790bba19bc0b0836508a5058616a8641107e0efc3858bdd0b4a27140b34067808224bc089892d001e24d40308679011e231440681610b1624040f18453148a0bb412088ad00ce1d9448f406783260b8419284df09c2019c393877506f20dfc3908c6906aa0a3404d4067879601140c982e10a4a1b543a1878d00ce202c63e8a8304e206c41c14241811e05842c58053001e1e1c3e241e38082018433c82ff0442078a0b0c0610cf2270209ac1570a890186310813500c2328a09ac08f026a114c11f845f1222023c12088ad05f20582120c837022624b43108061126a0104497813508a6023c462880d19161e540ee821389ea13dc26f84e1013504d6498862100c204d422f8213122108a639883ba8427023c46288db022624b449a83bf0b4a19ea09ac83708be2444020893105da0bec2388c070776247c0e489af0789023e31080610f8a023c456858d15b5023e58e827911b6010413c88db011e084c1dd408f925e09e446d81070dae014417b822908e2247c12089350796044c4968525101a163433c8723106e2eb4651808f13462c3434c85d5026909e60838113054209e416d892e84f311c448f8113125a1494406800f0cf224d441b8bad19460ccc61082f106a20d6411482c907962c3409ac1d9026a0d7a114c62112022c845a241138452044c33c8836822711dc2bf87bb0afe11dc08981fd002d044e23b800f0cb222b413c8113047e114c49884978b5e19ea089c57f032609e446282e1125e231432c862105da272c5018177132e2c8448f8bad01da01141e5811312f21b42226c44d122109e613c84779222117e007844d89b624d213cc587001e24d432c8ca3187a22b4178836b1406236c48f833318420d4455a83ba8483188403042298452003c49a4229889a15fc5f189c1115a236c2bf86330c6a0b4c462845f106e188440684db12222c84616891f175a08a45bf85a504f108a631e83330326138426f87cd0f8e1f3c387876313b21ddc65687e70316155c63482410179078e229822903c619b222fc477126108861b2866f08be277c4b58183044111de2d7876f1422177433786bf0b3511be1b280348133026404a851688bb029437981e087d32d0412c43e1876a0fa2100c679131e0f84228825882c305841004119876a1fbc2c283e9091e111408c444b86ca1e844c0443781ca0bac6a683ba877b17bc2d1412181ca0bd425a804d19aa048200bc3bb08e207c400b43ad8a320ef41d6846e886b10d41dd41198232013a21ac1e70c61104e1e0806e8803160c1b5c2e9195105ce1b5817287f733b41dd43f391a2005445e43f18d3e0ca456c801287db175c47343e7896a123a1f1c8db133223ba1ecca9b12750f4e4a989410f1225221e6c9271c1e13ac01e8932878b11dc49743a7866233fa1d1cb5b12290e6e066808a8137021c045400980123262016c02d0012026a1c1c02d0012201a1bdc0090b11042e004802d02150dd6004802d08950d7e004802d0ca50d76004802d0be50cf6004802d073500fe004802d007d0536004802d02990cb601680090d750cae016800919b90a060048280861300243cd4049801201220b7c02d02dd0b7e004802d06590abe004802d0a6d0a9e00483cc852b00240168c448527002401686bc84fb00b4674426b80121c7a120c009005a332a097c02d001204ba108c02d1035011e0168009008d01b6004802d00d900c6004802d00610816004887683f300245f941bd801200b41c1419f801200b421b414b805a0024621412b805a002463d400b805a002a088c02d0d1504360168682820b00b434340cd805a1a0205ec02d0012258a052c02d00121ae2043c009005a021a02ec02d00120172051c0090d61018e004806281430024356409f80121aaa045c00913dd0206004886a80ff0b3408282c880f7168c22b8434807723dc51f88ec806b01ec31c402d805a00ec42e803505c60b641728835107205a44184035805a00ec42e809f155500b601d885d005a20c4172808a805b020401a8835005a21543da87530d82126a01cc3291a9d00d601d885d098e00ec42e82e3006900de52e8446806b00ec42e8625108a00b442a8039006a1ef45068203035a00dc41c8c951912043201bc0a310ca00dc41e86450f6a27641ab866509da028201bc0350f7e28bc01b80a5047a01fa052c02d10aa0d841b1801307c60ca437d40a3908a00f4267884c810300ec0de407f901620c201dc12b014621240168855006a00dc01d807f10ca00f433c87ab109a1c5c16984eb1062125c3b486db185101fe00480a3109200b442a800f10c2020403f80370fc200ec278863d093a1d843b18a050fb2137c54580a510a201042708839196a1aa2052c00f10c200b442a81951072052c22981f90149028e05084cf08e22112050c479109900b601680cd007200ec050852510b221442d781110aba17442bf866b0c1e18d4319821104f1028601c80351b121e4c342811110a202f40518d89022221443c88747005a0334050884905e218ec42080a1109200b406680350076067a05ecd89022221443c887470142212401680cd006a00ec41c80bd08020bdc420819f94022f4442240bd805a20e46c4811110a21e2c51a80cd014221242a882ed148a02f450084ad035a21144ce884082231e4c34280a11092)) (q (ReplayFast.packedGroup 6 0xedc1fd417797de25f202ec05d0f4905ce1758a15017e347a0b5c279063501e66d7882280ab08cc1168079002610541c6805482cb10e42044163826204a20aec5a7013d04c6033893302620b8c462413197ba04c4033893305ca05a445641498a4a14041ae413180ce24cc16c88da81ef0c5418d8345018502ce13c831480b30c7c14b82ff00ce24cc16c80f7126e09041d08d2315d231d4511805906f20ddc0b183750d8605043db8a390dce0aac0de8c570322064c5fc4059863e0a5c39387250e1e1b9c155830518ae09b40b580b30292016207bc2ff026213a407b414180ce27a4499413180ce24cc16c86270f6e000c095893481ef019c49982d901ee189a096c857125d03de47787b70f6a000c4ec893518ea24dc33b80f70cde177449840f78cee03dc69a88da81ef05cc1a88067126619dc47782d9063e27a43e0869d06ee0a2425f80f68257338c4c4817281b30d942f4868d0e7a05fc06c412980ce189c499411789122442071c12901c615bc2228117025604b425982fc825b0ed4247412b81c60ed41f340e3888a0ed412e856f0a9a045c0e88b0f143e122c1da85c50c02038c37441298ade144c1474117876a0eec0e3854c822b16942dd8b6d01ce334a085c52514da09c422e40f7858e2622078c36906ce004c2f485b11312115c2cf830d0ca103662818b8105a1009e14885db0bed008e0118027040d032606480cb81e22512064c1f70542032451c87ac819307dc065842f0b4a24e40dc82d5054220542fc862501921edc3da8947146a27643a980d9122a15ec0dc84dd06f6121c08540d9902a339c32a8949063a0aa465d861b05320a6c29d855708e624bc5558c07159212645b4818b0fe60e0c14040c9885e0b5431287c10d3a1ed43a987b7147228d40dc8815066616a41548cbb05620a6414d853b019205441958397067a028448a848f0d8e041406c839907022414253892316f61f8c24a828b025503c6007894709a6019c0b286b4819724e40dc82d503ee0a840658cbf0f9a03dc3888a3912fe1edc08b8c2f01e103de0dc82d5055232ec30d882b077e03c64a2800f128d032e49c831d0666251c007894510562ee46cc40c189a6251a057c24302ba1e7204ec40309fe021a041c6a5044d02062ce8ae30c25018625284c080b304c450d80bc809f100c0c580bc808b013c02287c4809f011409483070ce20bb4022809d0252221c0308955129a1e9c23c8091125203040f882c9134a0d4407e89ab0782020a022c12912aa04b461c80cb128e018449f804f0966242c094895509e21494586849112ba016402888b710420114467858d015e076404040af85e2124403f8179042e07544d28cb106a219fa040c0cb128e018449f804f0966242c094895509e2034a022c19309e20b8402289790ee21bd4368873f18ba0b7408a8a8301de03c40a88081008e080a027c12912aa13c42488061127e032c4a3852500b222dc41084cb0c2a233c0ee82e101ee013c3ba877106021e344ec8979182e29842df866112ba15544a680bd0b161adc37f89cb11ca37c44ec82ff039211d40578225035e0812027c059116e04a430a88cf05c2032c4a384cb12aa13c4248852308c6013c485895d008a25e4368873f022a0864636404f80b2013c065894700c224fc2c5844f13960e5c07589d081ef13c43be878513b225e43bb85bf07960502065c0f70196233a07bc05900c2010416d40cb88e204a44aa8059025a132c6d080f707d6032c3be878513b21ddc0c585570283148c62e8184825b11cc64b40cb9042018449f8059116e07dc027812912aa132c02088e5028203ac6d0892901ee12cc24281770196276409688f9129a06560e483ba830b082c08c40cb8ee21c2c2918c5d0ebe0aa415684630662032c227808b072e09f429d417787d6186c30e87c302ee14ec29c8397085a113c0f184630c5a1fca0bbc77d0f0a276450c87770316148c62e8119810e074a07bc573002d016623980f705e61eec23881291946251c030893f12aa24a402c858b0c9e242a07bc5730f7501860c28473025201840ca84cb01ee22dc4948119121615fc4aa81fd06d60bb40bb8041119e265c170804501da1eca0fec12900c225540ca88b711ca1fd447c8185092e25320c2c0f7032a22dc2bf8119097a272c47281850f890656094857f0f760654020851d040107b60f687c4816302c41404185825225540c2891a832b02743e241198232065423c87c4832b11c408cc11903fa065417682f10252080611f87c503da23e20cac1290232086c45b8955105e246c0ca88e50f8a06160f686fd08a5046608c84b3013a2e2a08cc5850fa2350c1f0809d0f8a12cc08c4129840204a44a68679145a28442ee866f013206142f5846b170e0962110c1a503e908062c58129970e04a44ef898b040104a64858129125200f429e86790b1a15fc2b988cf127e251c15b852512ba034c3b48b0303b21b6c2e8898f0442114c01a8bd511ca0bb44d280ed05ba22dc63b87c485bb01144054129931619e4094855a817700f405d427982ae030a12bc0cf01ae0e6a120cbe1176223ea10cc0c919d5078e30e8299053614ec005873683630b740dc89e682f3085c12b821882472e9c39e851702f2048a0b3c4ed175e0586238891082270cd457b8b6c811f019c311893280cf24c404788c500ce) (q (ReplayFast.packedGroup 6 0x544553842d061104e604480ab11b605043db8cb301e219645d68067126600ac49780890156236c0a087b513b2155c6728ba5014a1bcc05e87c10d3a1ef43c787b7147228d416c880d01aa03e41d38663033e078207cc1d90156236c0a087b513b2019c078802b125e33945d2855706a2117416882c903ee34a206ac52505b2337c05781bb0536197c553810d070229c2044c0f10156236c0a087b513b2023c4778659125a02245d680d50cc60d4449885b708f611f403487310b9a213c301875481ab03c449680890cb22eb404788ef0ba204e449840898156236c0a087b513b2023c47780f10cca19841a885d1126207242d8859d19c2015418b8d0508662dbc2c18088805702ac46d81410f6a1d4c4ec808f11de03c432c815306a203e45d686610ba20354496850d0056120c03e89c7078231342b08931081e15bc5378de30b350356078865901f22eb448f815306b2019c49980ab11b605043da89d90aae1edc51c89e105b220340b08aa9143232cc04380a5035e1b3406780d501e903e60a9835101f222b407f871481f31244078815306b202ac46d81410f6a27642ab87bf0eee28bc3db8a39101a064c51e80bd014a1b3407c81618056244207cc9a703f203e41978ccc82a703c405588db02821ed44ec85570f821a7404788ef14c2198c511891f0ba20584456802b00ce24cc40681531221058607f847d1676359c54a415385b2064c5bd837d065e09a40a540ab80ce24cc0b088ad05ca26fc0b088ad0326019c49982e501e220344ec855702a60d6405589350c4e1efc3e087770d3a28f40898177810e084c2708c5d011502ae07889d902a60d440b0808f11de28540bb86610ba205ec0558351011e23bc50a82a107c60d040b082d116ae09ec0e18a1515c208e402a8ce082f7054c1a8808f11de285415083e302c2070c0bd8d1e838700ac05f417793b2054c1a8808f11de285415083e3068203c40b0865902ee070c015817283872eb40bdc1a708f905de15d82cb017e05ec401415381e2155c0b088ad011e1994331817702a624d20bbc19300ce24cc17280f1101a189c40f87c1066a1a741be82690425054e0c9806712660b9415086490c4e1f0434e837d06f20dd4122871d02a60cea0b0c02b089a0bac047826311dd023e078865900ce24cc0b082e305ca2314456808f0f6a276463a8133175905c6006870d114d059e0f8847c82c3019c49980f106ae276c033893302ce0c841ab8659101a2eb427b84f50a3e189c3da87c113b21a74574837d04d202f40fc816082cf0d5c4f5881f18e9058e01587c4802314d400841319aea24d2078c02b1222136c49a80f111b635d449b4115831a05c41bc41059262016406e88ee81ef137415740f1926201ec49a805911de24dc06ec5dd0cee03c4337407b97ba00ae015893080f30a6c082402b80560eea034c47d046a15c2030c97112fa08cc260402b80d200ac030807911b501860308d7500d101e602c836511dd0186034802b00ce24cc49a81310c4e11bc3e0869d0f6a1d4c49a813100ce24cc015835100c224bc555807b125a149403c869711de0a5c46d83250e360de440f88ad031212641e284b505d603b4429407b8f821a743db8935026201a4015835100f623bc16b88db038e0e5438d88ac80f708d46db85af0ae101e60348365005501a6015835100c224bc0338933101a24dc034823500f224d465181630f6e1ef43da8a050f1e27645be81c91446174427b87410b3a05142d285af16ba24b41ae82490f3901e6034823500560d8c2c987fe80d3019c4998a5d00560d4449b824100ce24cc5308aaa805700ac2af8067126601a44968061125e01e449a81310c4a1ed44ec87b7140a203449b8ca31b3e2e945558c0714c2072416f88ee80f301e4603808f00f601e449b8061125e01a449687bd0f6a1e3c4ec85b10b3a31d42e888ef150a03dc4bb407b80f208d40d388ef126e1214033893300b2236c03d82d305ca0af407288ac80f7019c49986250f6a27640b38c7480f319dc06e882703a223ba034c02b00ce24cc03d806911de016446d81c700f224d401a8131022a023669c854a80f316dc046406980f6018400e8731046a2d2c6d985f500d2055c6be85bb00f20edc2a781c304420b4203dc01d00f623bc3988b4b1b66055c2dd807900ea0edc0bc81470c0633bc1a7407b926e2f8403d89350b5e0744046c1c715960edc537407b8262019c49982ff0c4a1ed44ec8471123e0e84530401982ae0062015c02b0bba0232015c01d00f6069c39888ef0056115c2cd808d0cde05dc297864d1a1a07420bbc5a511de019c4998935006a04c41928b6c811b11c428a402b803a01ec0d4823100c224bc015818305a10186030808d06a2019c499893702ee189c3da89d90ea62aac60384950cce0f042e88a9482ef019c49982d3027707c4054c2cd1556301c054408d967607c407682c905a6019c4998aab180e2aa2030c1d30f8a01844778365126217b41144061811a0bfc0bb81d3011a01840948b3b03e204ec39e41d383a619dc50441d3811a0d940bbc669003e24c2046cb07011a07c4094c3bb0f8902360bb88ef160e24d409881290f6e281457f89310b4a02341ee845501bd00be0e68aeb046e10ec017417182da05c424c41d180b2236a0d7c4f3091210ac1ce808b020a0a6c5df417992da) (ReplayFast.packedGroup 6 0x2cec1dd803d020a07cc4a6405786ca0214168805716ae25c44c0827b16ce04b42a7838f018d0266228861080af0d9404282d100ae06a413d83110211006e0ab801b018d0236381897c80af0d9418d8157010a0b444a685c50186023404c84c11a72015a04cc085111611f2046c36505a202340668283013225f2046c36506360b4401e81a5003205fc04640cd83ea178c037856b12fa116c2818cd881870d9416881e5077600f45ee408586ca00f4042816b062902160428365007a01c413f897d09420262038c109047201c4061408586ca00f4044822f010902266be8018810b2534042897d0112040c2f48012811300f41b28139197a0b4c07c86270f6a1d4c49280ed007a293c0824085801e00f41b28139197a0b4c07684e909822eac01e86270f6a1d4c24c886280330c5400c831a806b00d40db803d1b2d00d60428ca30bba00d2035c00f0ba2254416582d105a6094a01ac00f010a00ac31f89510c46003c3db8a39011202146518035019a05942ce82330982166c22b8517082e0e44015863f023e24fc4a8861b00d6251c2b08465063a25b447282d90aee03ac154406b811203340428ca3006a167411984c1005618fc2cd84570a2e0da439e81310aa20b44035804b03e90596066859b010a328c01a80cd0112066c015863f1a2a1304494813108ae0d2c21085170e7a05941b48465033e1ed43a98175001e00ac21383c10ac20b2c3bd82eb0aea0ad421887c4833f003c042802b0c7e1d9a0cdc085019a04c401a80558b3a01542cd417585960b440fa820f041a1842044c085011200d208fc085006a328c4be8085194600d4066859d046613042cd84570a2e0da41a5802b0c7e04c402a8317063a047c47281790f89047e007802b0c7e254416c8983165d03362d7800f0b6618bc042802b0c7e16940988951006a328c30c836512fa19bc303811f02f60334441804b0c460bbc3da82cb0ea603b40ba417b801e254420d896d130225c4030815504660aec0fa82eb0895047e0078085194600d44be802b0c7e254430c8ad9031e1c0c20d811f12da11920baca4f125104c604280350972328a042c03d010a04c423f813f046a05d42d184670d4505d601e8085026204f42c94131826200f40428091132a119c6d94131807a0214098841d0b32165418d8dbb107504c6266803d010a123404840db801e25444948da114b61252066c23306c20a1a047c4cb07dd012e007895103ee22dc1728929104200f408284cb0a7a189c3da87bf0f82135426884cf0ea628bc3bb869d18a2126422084270a4603bc1e08131128e297c1e7808f08d229f43a6874f0ea2021c06686c50d4e14b40ef821f0346012c14c80da8263178c13240f9801e252a022c62700c5010601e84cf0209003e02280f908a6010411f87a7001e04c20b1c03d02090106007804082c300f4269810482a7134c0a0c4730055010602081318be204c2055c4790155011601e8105001e0112096c1a704a103e607c8473025904e60d4816b16ad04c6015804589a60112096c12d001e0112096c4d3005503e600781ec809f13fc02740ab899e00aa03dc3970879019e22988f680c720dc4a940598c4e1ed44ec81b907e601643da89d90d5e14944a48e11088d01663da89d90726179c6f68446805700ac082817500ce24cc05588db00b223bc031892d01f208d403d893502821edc51c82d90c3604b418e8d0505520ff41dd81ad0e9629bc6f18b8519dd04b6015810502ea018c496807b10be24d207cc07b126a00ac08281750b6e02ac46d81410f6e28e4033893305b2186c2d0859d08b20d2c5378549035a0aa418e86031365018e03389330056186c05588db02821edc51c80a300c613640b040a385b233e2031c1311202019c499802b0156236c16c807b02821edc51c87bf0eee041449b80f9145e1ed43a98619101a0c2404580a300c620ac384876d118a04e40b188ad02a604b41ad8371010e04cc220891e82c70a9c273412d80ce24cc01580ab11b60b640a087b714721efc3bb8105126e03e4406808b1202054c096808f0766021a096c105126e02ac46d81410f6a1d4c4ec84f50cce2da42e9812d123d054e015810502ea24dc05588db02821ed44ec8393026624bc5d68968827323142c780ab11b605043e0869d0f6e28e4033893305b200ac30d82a904ce06b40c988ad009a04e412a83768273064c456818d005604140ba89370156236c0a087bd0f1e18641ac83930266021c4978c17123d03e630d80f8826300ac03d80ab11b605043db8a3500ce24cc4068161022f186426e84d9136e2b941258308820b01ec49a80ab020a236a07cc15106620aaa078c34d011502ae03d8935005602ac12081750b621b7a055c07b0261023e04f8a1c811325f4651402b8056058a03ec5af0b3a2bbc2cd8aed049d00ae03389330156236c16c808f01e205043db87b5146a28e44ec8557005624bc5d28ce5017a1bfc044852500fa03e414c81b30346337c11240f981e2019c49980ab11b605043da807d101a1edc4ec8557005624bc67280890a4a0b644f980f9123e2e9405e89e1146a1abc14d810d070214ec23882a3022d03e6695820480fb019c499802b125e022407880ab11b605043da89d90ea61edc51c8a350c92203409c86650cc2155401080f900f9008629282d9053200840d9819b19be))))) (q (q (q (ReplayFast.packedGroup 6 0x5520cdc0bb00ff11c41dd816903ca01fa0aac15508e2024a073c65501ce16f20c0c1e5156a0b3410a818104ee0dba0aac06305a605040df835106ae019c1a08317057605543a480f8831f0a840318c7905622ac43cb81ad0c0a23420c6c1f100fd018640c8060830f047c2d0415982b21712091c13102461d04015418382fa025a091c1230b3501de2cd811f00ed05fe00d80f882f70c6404841759a0a0c5a056c56b0652063c0378ad9015a37441ef8b3281d30bac07441718ad60fc20b6c47d1526128c59d416b875e15220b3c56b002d04ae2ab8a23017902fe1a08999142a02fc15d82bf05d230aa094c12b0252004a0b2c1671919026e04d837882b70d04288409b8322063404d4089899e02220abc01b0f0105364948a3f0131051616182b8827f0f0454a413d83260a0209cc01b11c1009e2b58026826f09342fd40559582015209ac4c3084100ae09f802a826304dc015412d827a00aa095c50b005504a6283802a8247107c015411f883200aa048c09100550126321814c8047008c024407180e20262013c5af004d044630c8338821f09346fa404f8c86013a084c4c30f890276321809c820b106c04c4025804a095a02dc05b070503fe3218402805300a419540fd85d605c207dc471086903d6704806281bf34f407c40dd93aa02da06cc38b07e901ae16c806a812f1334015406b812e2364035876b05a6188c3da87530f52126204bc2e5114604cc5db406b89221dac5db81eb0cae01ac54c88d480d72edc0f582e511460b4c5db80d901be03f4026858f02661dac46c80dd01ea188c3da875311c216c407f88d7020a01ac20580970bbe0ea41938ac101f504162368d0681ff1214267849500560f0423f840681eb03d447040dd8266037207ec58f009a04cc091812a81bf12d446b80df0082239a06fc8e1095e236425a88d70ed62edc2c781e905a6037c31184cf0f6a00ac3a9849901da16c4230801306c60b2a07ac5b107fa341a06fc659095e03763b58a5d07d9036606c84db11ae02140a040d991ca0b6404c40cd8c8a1992007c00f07a5031e00783cc8077003c01d40c5801e2582061c00f1659030600784ba8177003c46640b7801e2072059c00f0cf902660078950812b003c4844093801e249a044c00f1231020e00788e280af003c45a404b801e24f201ec4ed006311e4015401f801e381a00dc03d07f21f140078083003e0fe400d803d020a030402580570c461edc51a8a75007a041443181610061012e1fc8083011205840254089801e00f41fc8057007a04141fc801f0106030431187b50ea6218c0b08071149e013425a80ed05de043a042c4d311c901c64ae808880db0f3c03881b48063188c3da875309f21f0434e87bd0f1e28343db8a35006a24fc46784d509a2109c527852505c60f3c34b80b900da00c40b6806184860c22023c00f12a223e449f8c09119d007e00f85dd0b3a0fe401e8047035204a2023c01f01be0fe42bc83dd0722115405d83e4803f00f42da8061008e007c3038093194e0f0c4c9404780c218bc0a285a507f2006c01a803d020a020c042809509a623e449f89290a7a251c02585250c461ebc467879d0d2e1ed4268829f0ea61fcc0234095801e015a042c00f007a041400d83f90b4a0184041862f010a015a046c0f5079e0444367408589a6051401a88f9127e24a429e89470c461ebc29287b50f3a1a5c3a981ad052e0a7c52787f3056e10ac47280ed008e0bac07088cf16b2056c160408387f202ea030c62f0bba0184042808307f200f4082809509a60fe42d280830bba25f425c8567011a2b4430486070b6618bc00d893f128e1ebc292895d072e05ec202804d009502562698088811b0d9401a865b08b60b44165801303ea0b4c17784651a06012a042c0830b6616941fc801b006a17743bf8085011a1a8466c867302fe060c4c0839305960c744b682d3185e2db43db893f11ca03ac53c408d8bba021404640899252296c21340858bba181c5684083801e0fe4041406192fa018409a84c080e309c42ec406b8b1e20b200dc5dd0b5e006c56083bb003603743fc401b8bba16bc2cd806b007a006c2c0854b10f6051a00dc5dd0b5e166c042807115da006c035824f0cee022431187b50ea600f408284d3056d022601e810509a614f2042c5dd010a19cc1b285dd010a19cc1e485af0b3601ac0c3854b0a9e16042388de2810b177405b401b801e00f4042801b187502162ee85af0b362bb4042806b0b5e177433b824e810b003c041c03d00ad01c6037856b010501ae2d78de680af2eac4a8401b8b5e2bba00cc365007a006404a808505a2222c13d831500360c6a00cc0f9007a0d9400c8057027232f403580ed020a01c417580c512fa17a4009810309062aac37288cf15422be2038c00f007a0d9400c8057027232f4169808900d6069c07682fd01fa03fc6df8483155618942f487b512fa1d4c274849880d70d9455a82ef018a25f401e81390112069c03581030dca012a035c5e91b7d015e08480710165006600c836500ae0b2c17482d103ca030c106820f00d6140c26080d90132145a061c5cf16ce097a035c36505a207ac02b803d020a25f4269893f00d6251a00cc00f06ca0b2c16982d103b2015c01e8105018607d40d48019063605fc4be85d11296366431287bd0f1e156406040c386ca) (ReplayFast.packedGroup 6 0x250c4b488190f7e1ddc26e87530f6e28e451a8649124a2e6c2778a5f09b2016430d806111c2028c184859101e603da030c001012a00cc6cc87b70f6a27643df8777122e043c4a189690ea62e6c49284ef14be136402c80ed09ba31d43e0869d0f7a1e3c0308667150a0d440ec80bf05d60b3a030c2a11286192432e806105a6098c06f406189de2064057859104d6045202cc5570e5a061405c813d0a4500ce49d862300b200c404a84dd0f6a1d4c4ec87b71472278451a85510c9227f449281371736125407684d9078200cc47080610c32186c08b80a3120e0c242ba882b119607ac37b860a80c32764330818b0aae286402e40338f6e249426c87b50ea600045cd80ed13b204dc26e87c10d3a28d43248a5300660d04465835106c20d8c1718a6100c2004c30c89b70a72241c0d68145167100ce1a08032812b13b40188d9480ff36cc04840799056078203bc5b70b3a166c3ea8de314dd01d614b831f033a27e2003c0a5017a1c6451c8a350c8632cc05180d50216001c02b40598002245a006c52f001a01d45654045837a2ba2019c9991aae30ac0b982b8802f28d44f0872d0b5a2672006c52f00ed0006000872b00021f4c0198063001a020c00080450b6e306c00b8067052e0c7c3228357028200543eb86e7060a08742d0859d0ae2180c0b58549076e04d200bc4710066018c022814109da190c0008017019616dc04a800d01260f2c24981a10ec60d443ec8a210caa0724053404581f200ce019872b000100ce00085c115de01640228001002e00340a0803311f637542c186230f6e28e403c89f88067003403589bf13b21d4c00a88f3006623a203cc1ad0e96253a02cc0010b822bbc0a08017001a01ac00084710366189c3da89d90ea601e403f80590b82190c3328a210caa07241a880a78ba20d0c68283450eb22dbc2c189c680ff01e431387b513b206cc4a48643032901e631387b50ea606cc6e64059921a124c4954057853201e2022c001001a170400b806b0282011457788d4808b237c31587b50ea600ca00bc00101c6059a000c00102fe0034000801700d6011400d824d1b32189c3db88f517da04e2022c00d00d6000431387b50ea60eec5558163084e293c1e080ed111607c42e5401799ce000600680570002239c03180f50f2e23ec4a080450f6e28e44fc80590281000602b801707d600340a0847107760004041804b00ce03e40498357052e08fc1c48525019615f40f38ca6800305043218c07077601ac55580010c4e08fc3da89d90ea6199424c835103ca07ea02bc00d028211c41dd8c070332015c4738063104a03d44a0892b13d21edc3da87c114721d4c34e8427129e16c432a8ac1063a17442ed8593031e003c4a4815f18d634941024057980e0eec0a0864300ae072411a87d70b621c644278571081a2b5426281271b65015e006801707d60bfc60380f90003050432183bb033201ac55586270f6e1ed438c89d90ea628640c586650cc214145b08499017a02940038001021a1ce405c83d50aa61cb2003c007070a04ba00bc00d0282005c03f88e700c603d43cb88fb00ae250203fc4710282190c03f80950126019c1ab823f1372032c2bb80fa80ff050432183bb00d62aac31387b513b21d4c510844716c2174470983c107962a54708401788e2301c1dd800d002e239c031890d125627a43da894f0ea608d42d88a5f1085005e03f8471012602541dd8c070282212c05387d90ec62d8452f83c10196005c3018a94814f050432183bb039203e203fc4710776301c0a08643001a01ac31387b513b20724223835115561d4c67d80ed16c20f0451085d105a22a540ec81e511c206bc48388cb01a6032202cc64700b1015e4f4831f0c8e1edc02c80a68093048c0968592801b01fc02b80e7068e0d242fe804901ca00340b1862b0f6a1d4c1ca82eb01de03b45278aaa81df0b2c166836d18c6065c104811a801b039c0068057009238540ad80e506820c7403f82eb0c4e1ed43e089d90ea61a7408c814101de111c1bc890d125606242498a4f129203b41c987ca823301fc02b80e70092385431387b50ea6276417583410282066c077c35103661de44958c7511d901266ba814101ce00340dc847107d610941a0831d00ae01fc31387b70f6a1efc0db871913b21d4c3bb80ef009223ec495835313e206cc0c984410232148a0dcc47101ce00342128341063a015c03f83bb0332050431387b50ea627643db8719036e03bc0dc80498c8628841ab804908922d8447641b991f62434495835309d6109c52787e7078e016a0dbc7b50f82276434e8a8d01df22ac4528773117101261ad835906ae02f4476872f19f603bc02440e79772039a0dac9d30a7d055637083bc81cf039c2fe80570caa143c6a385a50b920afc15d81ad05d2318c2b18154836713ac276892a835f240c49084931271066e3da89d9088e253a0aacd9907b1015e03f8155063a0d0402b415b81ca066a02bcd7500ce018c1ab864508e2024c0638a610fb21f7c3b1869d151e015c1ca82eb077612640d287a882ab2ee407c407f85a605540ad807f03b506060e0818082b70b4c03f81551c2a056c6ba81a303530b8c461887f1179068e17188d083370ec41f341558bfa0b4c0aa80ed03360e54288825b033e318c166419b85a6015c170819a833f0b4c03f41559aea)) (q (ReplayFast.packedGroup 6 0x25544a38ce50aae01d2010c6270f6e28e4502803b001a154401d83eb0042008c42b80448043189c3df87770f6e1ed41f5861d09b2010c000800f12aa1d4c4ec8da1125201940c58a1900b100360688029001a003c01040298c4e1edc30e8028801b14a400640458002003c4aa86270f6a1d4c4ec87b71b4224a4032814d031632cc3968a190a0a0e1c02d832c801b149c271800c8047000400786270f6e28e46fe87bd141a233c0758cb303620aa43968abb0af6035c29384d904fa008c12280248087295c000861d0c4e1edc014894c807700042e34035801e17541374029801e28d44f08a0519661cb465a84e5053600a420884888067006c4a6402d826218bc0244017801e005a010c6290f6e32cc00786230f6e281465a84e50d2e0a6c0148799154d00564f6800311e9004e2ba8ca703e20242008c0011299003e0008034801713c451f862707821ed455f8560800f10cc09a400180160004003801b122d003601280110559002e02080078002002c044800b0002003c000800d00d6189c3da89d9001600cc2d88643000e13b4223866106a217440098015099e018200ac05502e9004e1fe8b6f0b0601da003c06b09a2135431387b513b2005426788eb1226235c40280ff0c8613b4330818b088e1f0434e87bd0f1e1edc51c8013122a0e8c27f804f0d2e1b1404f829b09e60cbc003828d0851004e1a886270f7e1ddc3da89d90f7a28342a88393016a017446083b9087e286451e8013121e0dcc081897703fd003600580010112002c000800d001f133c48e400d801600cc00084cf0b62188c3da89d9002a1b7c475400b8066002c064800d004208fc0078066804316c404a400f800200cc00580c9001a01ac01886270f821a743da875313b21edc51c85b111f6234c70588ed01de02fc479896911d6137447987fd11da00ec40784d909de0f3c2c080bd014a015c3a5809f035a33da006c5b1104e09d40698b84801700cc006804b0016020c00780c900ce0a5c03183570c8a008406580cd0a4a2f62007c00d001d008606480d500cd002e00680330192019c025806300e6032c292800f004210940188357019a1f743bb87d90196191405b80930d6626ac4dc8b4f053e0a741e7800b0ea211a41d98523032603343ec87630196191405b80930d6626ac24c829f053a0232010c2470065003e01880c6801b00cc06480010c920084412891d128223ec06a862312921edc51a8a39001a01ac3cb88e701462efc18f82ab019e0abc26c8308801b00840008033019223ec06a804500860d44016800d0ba21784007812903b228ea006c5b1001900b62d8802c808b00844a08033019223ec06a89490a4a188c0d182e5009a22e427480ed01f9010e4a086230f821a743db8a351292032447d80ad015e250441285b10c922b2c212811f0612270c1cb87e5054900b6078800f03b216c45658045001a047c0c18592804300cc06480010c9200b41ab8df306b20d6c3fe88eb008601ac469862701de1edc4798a351472149426e80750c36197430f80a30f12027c184802100f101d629286270f6a27643de878f0f6e28d428080a7014a052c02b81bb0d29010e064835711d616c403988f30a4a188c3db87b50ea6010c16982e305ca22f445280fd0062047c705880f0f0611b403d404386ae032403988f306a216c407380430cba1e240ec8045001a17840948a3a808b16c4565800d023e164c6788096808716c40788a36805b00cc06485b101be0114021806b0c461edc3da87c114721b9c4ec869d005a19146808481015a288c09586ff00ea237404dc0af01b900b631187c10d3a1ed44ec87b7147228d432488f111a61ff405783a70136187c016409b9446155c672814a8087011406f803301360b8c1728043006616c431187b513b203ca021c0c90b6222f4452862301fa1ed408f80ed13b213a4021409b819216c432486270f6a276404d80f395d203c62e8800c81bb021c31387b7146a037429280f081371f0434e87b513b21edc51a82a111e21ff405780f30c3e039c4b4866709ba174c135809a81e71ed44ec866501cf00c4705404581be00cc06480e700d6189c3db87b514721b9c4ec80ef11be23cc18f8645008a31d2077c0c90bb6035401880911c1604fc01d40e78066032403988f30c8a039c17182e5119222c407e8da501db047c2d8800d012e164c0be850881cf189c3da89d918ea00c46ce40738b62176c006cacb00e6003206fc03301920004475864512b213c438040d58b62176c1c9859b047e034e08f8aca819316c402480c9023e213c04840c99a0a05ea056c19106460de2053c5250d2d01e63788078805b0c244e1879d153e00b2019c03301f1018647584ed181d00ce0308033129e029c0568031026d02b63ec8d231456238431381ef0625029e0188001122e253c40c80330b82249405684f112861b7c03588e10c4e28fc3db87b50f820f441e78a3913b21d4c34e8969017e029c05288cb00ae1d7c0a540ad8b8202b464440bf953e045205cc5d1082502b656e856b012207c40e281a71526158c0568b3119e5029e2e080958b062934048403381f200cc4a7404d8f6a1d4c3db8001123a250416981a305ca22e407e803112561e0c24a8397054a0f042c7804d04c100ce019806180021e8a019c623127600c43da89d9012a00cc0008d99122e) (ReplayFast.packedGroup 6 0x8c258402587260012010c1cf000100561858000801f0004071812101ca0bac1d58832801b00041da80e507cd0016002801b0022058400240099af20002002c00d0012013c01f8005000210045fb8044801b002401f8005009e00340008443002100360228af90f6a276463a80310109002626980090126017c00480050062000431387b70f6a28144ec84b100fe16942e88137088616742cd8223049e16045764009800a00344a4800111f610044688af90f6e1ed43e08a050ea61a7457f80311256169427084df104a14c40048aef0166243428f8a5e801b001402f80310c4e1ed44ec807f0ba201f409b4005800a003401f804f0c4a1ed44ec808518e90036002800d1292209449588fb1282149431287b70f7a1ed451a8a050f1e1d4c1a68aff004a054c48e80af09ca26c4010808b0f3e01b4044400d801a189c6f9881111e21edc3e08015140a1a7457f8243085e0022006c00d102a23cc70883250c4e344401987b50f82005401089d90d3a01d41bb400d8c4a1ed44ec85250f7a1e3c3db8a35140a009453a800d001d00561ab8336801f18943da89d90a4a1ef43c787b7146a28140128a75000a23b404c8042800b001402a803f009e012431187b50f82276434e84811a02028c03d80ad0135001623886250f6e28d453a89dd1b0e024c3db8a050962000e2d487b513b21ef43c7800d0101000600a80830006003c16a80bb000a0002007c015001d018e042804b00aa2a64026401580d6000a006c4e11a020032001c003003603e4001801b0022000c09c801b0032005200bc04b074a02e45b040038006017426980030017050400040038016000c05a4013899e015a001c00b002e000c00980e30eb6002c02f856b09da189c3da89d900c617442868ad907d201ba005c1410126004c001856b0016004c0a08627011a017c001856b17221edc50280730b4a362c2ed8222811b050404981410006004c2b5808d001700c4005804a811b0e4c6c54087813e019e01880588027004c00080130126000c009853100ce136c02a86270f6e1ed44ec87530f7e1ddc04f80ab00b3028c025808500ca125452f806309b2154c02c40678c4e1f0434e87b513b21edc51c8a0511ae015c402891500e613840518333013e028426f808700121b0c059824b0326150a009c0030026001411f806700be03e402e807d0bbe0314269802d1b660eea002c00501f1004e0018013011a252402788e711a22be43db87bd09c2137c5028a390f1e11c4495894f009e01cc2d2882500be14c403e800915de1744088869312190236009823f000602dc23886270f6e1ed450289d9011a00444a183f7076a1604470868900e502361dd8c07011902de0a9803e8027000c0a98011000b160c00240038006003e009805c8017003c0054059801e016200fc00f12b10006000801e80e30004038401980020062047c001011d02d600081088167003c08940af801e0f6a053c00112b9029600785008147003c5d240a1801e155a04fc00f19c9026600785be812f00042654095801e062a049c0011b21023600781c88113003c0b7408580023682040c0011c0501fe0008dc880f700046f84079801e0a4a032c00100c901de0078a1880eb003c1084073801e259a031c00f0cc10186007866280bf0004059405d8002026202dc001116d015e000891a80ab00044a3404f80022552026c0011215012e00089288093000449f4047801e192a022c001119d00fe00088f8804316a40ae40038002000c49f801389a60082001c00102ae00040098003128e237c4a4803f0002251c01dc4d30061000e0008013000618943db8a3514ea1794000800f0c4a1ed44ec87bd0f1e1edc5028a350a4a00ec47280250aae010e270800c807718943da89d90f7a1e3c01a87530f6e010c238803a8087138400786250f6e28142928a35004a1ed44ec87bd0f1e155c006403f801e367449186270f6e1ed450289d909c2137c65a818b001e1d4c4ec850507fd00ee00785250e5a32cc14d8001001e2554410892901b61414102403393da003c3e44029800200ca012c00f0b52192c1248538802700940b08012804b000401980128047169437285db0b3a166c111857515da017c0404013802600860a080028027008400983930dc90086009800107262532009c0130002134c49f40138026005e000860c8027134c0008021002e154400184851042233c07581050c4a06d430e87b70f6a06c451a8a3914f2053c21580a301421ccc59f8013155500862698001002e03ac31280470f6e1ef43e08a39141a1a7421780250042008a012c001119e169411d82430d6e075c4a6835103b206ac2ed85691416030a011c00110420c22010c1511309005e001814100020212009c00f0ea6276425583a50a0a343c139805c801b003c0a440038002007c000800f001a235c48d86230f6e000c4758a051456201448b801b123a259c269803f0b4a0d44024807e801b01ac0008e25002600ec0068001001e189c3db8a39121608ac65982c509b2005c30e852701460092006c6270f6e28e4502800c802701ac000800f0042246c48988d7100a189c48b87b70f6a28ac00d8a0513b2247406884df09c2027c2698557007e0d640098295017a0c0c48a40218002389400081570c4e1edc51c8a05007600840068001001e189c3da89d91042))) (q (q (ReplayFast.packedGroup 5 0x11e0098010808b00f40088013028200f400d804f0092001402d80550a4a0b9431287bd0f6a1efc3c789d90eee00d4052809d0e9a006c02a8141009e0014276808f07d611c40384013800611c400283bb046a07c40c681550356004c404403389a600ca015c12d0aea2ce4187811d07ae00aa021c1411b1500066768000807f072c000403b8fee000201cc75d000100de1cf8000805f1fac000402592da0002010c9730001005619f800080270acc000400d838e0002004c1cd00010016001800500360062002c039000a00240178015001a01542b58021006e00942d78010801b004c0068471009a32940254015800600140048015007e00ec2b58021004900ee00180050072005401d403989a600e201fc0010b5e171419f813101c22d9466240398002000c00280e90b8600e400f8d8a807300040bc85108013000417a8008806f0014001801580020ff40744005802a0014024802f0c4a1ed401b8039016a013c4ec80a100ae01343a981070062012c0428065058a01dc04a80b08073001401b8057002a00bc31287bf0eee1ed43a989d90f6e013c001803900aa004c043403980720002002c4d3000900de00a800101ca0bac1ca8833034a02a2002c037002a0004072800305d620cc00286e4807b134c01e40398aea00e41b18508807b050401bcd8b0067000c00fc005012100560008033009e005417a801f006e0d4459e823d00c5007e00f803389a6005600a801f006600ee0188062803f00040908057009e00cc0998055010a188c00f87b70f6a1efc1ac89d90ea61ddc02c403380020bd40194005800200b400240158076362c0018091000207043024005846a0c644b685b3030d000e00a8003000a0b9402d40038006001400a802e8007000c0b180b5007705a4000401582c2000a007c623140e011a001c0010006001416980150846076c01e856b0042003c02980250b8a05640708125086e0302007c56b005e076c007803a807b000400282d30006108c01781db0076039409d883280770b8c5e140338aee07ac4478d56802b00040018005002a05940ed4015800200546ab8a53007a13f41424029808a0b9c02d4003800a000c014802f85c60112014c0050006068c01d81a90009000e001804f00f600bc001800505ca04cc02d400389a600a401880010c461ed44ec89dd17fa000c6c38443026d000e31187b7140a12c44f08a69000500a6000819f000b00cc0028028807b000417481eb14a604cc6b1805103020402019c005007e18943da89d9009e31d401e8084805f021400f402580be1a6c1d64023805e0002002c6e509a6001401286250f6e28140a0816300be) (ReplayFast.packedGroup 3 0x362b58091001a07c401c8a930b2e00ac2b1801516620c5a003c02d000e004c011856b0bb6009c0a380d90ac1004e0098006800300140018471000216e423e8025005e00dc1618b4a800f001c019894e800f00cc4a180050c4a1efc51787f10f821a743bb87b513b222cc04f80a3032602840598176800300c423e8069003a0004003884e805b00f40228057008200f40088003007a011402b800500b62acc3e0869d0f6a2764172804f012e133c050802d006a01540248351062e009400a811f028501260308a7b00f100d601e804f008a015c002805b15661efc3bb87b513b2133c3a987bd0f1e1edc024803500cd)) (q (ReplayFast.packedGroup 2 0x2acc3da89d9013e1efc3bb87530f6e000402b8059009d00260038047000e00440048007005a0154027800500b616bc0008aef0096029c55984fb17d500260018007003e0042003c00f000e00b400281db05a6002401d400f800e0b4c01680050006076c004803f00420c741db8b5f001d001e26980070085) (q (ReplayFast.packedGroup 1 0xc00c801b000300040028007001200b401180290c521ed44ec8753009e000c00680170ad605c41b1816c8003001c016800900220154027800500b6) (ReplayFast.packedGroup 0 0x109a6000a000c0010015000e02e80018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2443930 : (runProg 6 (evenMask 217) (s2443930,get4 s2443930 0) p2443930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h53 h58 h59 h64 h91 h96 h105 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2443930 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3915,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z974 u52 52),Z1841,(R u120 Z2888 120)⟩,⟨⟨(R u7 Z294 7),Z3995,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1153 71),(R u121 (R u105 Z2109 105) 121),Z3318⟩,⟨⟨(R u91 Z516 91),Z4104,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1431,Z2398,Z3521⟩,⟨(R u71 Z729 71),(R u1 Z1644 1),(R u120 Z2685 120),Z3778⟩⟩,⟨⟨⟨Z35,Z3935,Z35,Z35⟩,Z1006,(R Z1900 u69 69),Z3052⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4015,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1269,(R u105 Z2209 105),Z3351⟩,⟨⟨Z577,Z4125,Z577,Z577⟩,(R u32 Z1483 32),(R u48 (R u46 Z2450 46) 48),Z3613⟩,⟨(R u1 Z811 1),Z1705,(R (R Z2751 u113 113) u125 125),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3955,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1067 6),(R u7 Z1965 7),(R u57 Z3112 57)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z4037,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R Z1321 u122 122),(R Z2274 u112 112),Z3408⟩,⟨⟨(R Z627 u69 69),Z4152,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1514,Z2579,Z3653⟩,⟨Z873,Z1746,(R u120 Z2790 120),Z3864⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3975,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,Z2005,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z459,(R Z4058 u53 53),Z459,Z459⟩,(R u32 Z1392 32),(R u48 (R u46 Z2345 46) 48),Z3445⟩,⟨(R u7 Z688 7),(R u91 Z1571 91),(R (R Z2641 u113 113) u123 123),Z3718⟩,⟨(R Z919 u27 27),Z1786,(R u120 Z2836 120),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3919,(R u1 Z17 1),(R u1 Z17 1)⟩,Z980,Z1850,(R u120 Z2899 120)⟩,⟨⟨(R u71 Z301 71),Z4001,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3322⟩,⟨⟨Z529,Z4110,Z529,Z529⟩,Z1452,Z2420,Z3550⟩,⟨Z739,(R Z1661 u41 41),Z2689,Z3784⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3939,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,(R u46 (R u6 Z1920 6) 46),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4021,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1291 u58 58),Z2252,Z3372⟩,⟨⟨Z590,Z4130,Z590,Z590⟩,Z1487,(R u57 Z2497 57),Z3617⟩,⟨(R u65 Z830 65),Z1721,Z2771,Z3833⟩⟩,⟨⟨⟨Z163,Z3959,Z163,Z163⟩,(R u6 Z1074 6),(R u7 Z1977 7),Z3158⟩,⟨⟨Z421,Z4042,Z421,Z421⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u105 Z2315 105),Z3417⟩,⟨⟨(R u6 Z638 6),Z4157,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1526,(R (R Z2588 u113 113) u122 122),Z3663⟩,⟨Z882,Z1752,(R u120 Z2794 120),Z3874⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3979,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1120 7),(R Z2034 u56 56),Z3247⟩,⟨⟨Z469,Z4078,Z469,Z469⟩,(R u91 Z1403 91),Z2382,Z3488⟩,⟨(R u7 Z700 7),Z1576,(R (R Z2646 u113 113) u123 123),Z3724⟩,⟨(R u91 Z929 91),Z1798,(R u120 Z2840 120),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3925,(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,(R (R Z1876 u5 5) u53 53),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z309 71),(R Z4005 u53 53),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u120 Z1196 120),Z2170,Z3327⟩,⟨⟨(R Z551 u44 44),Z4114,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1462,Z2425,Z3568⟩,⟨(R u48 (R u32 Z755 32) 48),(R u65 Z1679 65),Z2693,Z3791⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3943,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1043,(R u70 Z1935 70),Z3098⟩,⟨⟨(R u1 Z370 1),Z4026,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1295 u58 58),Z2259,Z3378⟩,⟨⟨(R Z602 u5 5),(R Z4135 u53 53),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1493 32),Z2541,Z3632⟩,⟨Z849,Z1730,(R u120 Z2781 120),Z3841⟩⟩,⟨⟨⟨Z189,Z3965,Z189,Z189⟩,(R u70 Z1089 70),(R u71 Z1993 71),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z433,Z4047,Z433,Z433⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u48 (R u46 Z2331 46) 48),Z3432⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4165,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1534,Z2594,Z3696⟩,⟨Z892,Z1763,Z2806,Z3879⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3983,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R u121 (R u105 Z2093 105) 121),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z481,Z4083,Z481,Z481⟩,(R u91 Z1410 91),(R u48 Z2388 48),Z3500⟩,⟨(R u7 Z706 7),(R u32 Z1590 32),Z2677,Z3758⟩,⟨(R u91 Z939 91),(R (R Z1824 u44 44) u52 52),Z2845,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3929 u53 53),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,Z1886,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z313 71),Z4011,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1225 57),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3335⟩,⟨⟨Z567,Z4120,Z567,Z567⟩,(R (R Z1479 u89 89) u125 125),(R Z2431 u112 112),Z3591⟩,⟨Z792,Z1696,Z2742,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1053 u69 69),(R u70 Z1947 70),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z382 1),Z4031,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1317 u89 89) u122 122),Z2269,Z3385⟩,⟨⟨Z618,Z4147,Z618,Z618⟩,Z1499,(R (R Z2563 u52 52) u58 58),Z3645⟩,⟨Z860,Z1741,Z2785,Z3860⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3969 u53 53),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1099 70),(R u71 Z2000 71),Z3211⟩,⟨⟨Z443,Z4053,Z443,Z443⟩,(R u32 Z1388 32),(R u48 (R u46 Z2340 46) 48),Z3437⟩,⟨(R u70 Z670 70),(R u32 Z1543 32),(R (R Z2616 u52 52) u59 59),Z3712⟩,⟨Z898,Z1777,(R (R Z2830 u53 53) u56 56),Z3883⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3991,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1146 71),(R u121 (R u105 Z2102 105) 121),(R u120 Z3295 120)⟩,⟨⟨(R Z500 u27 27),Z4088,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1417,Z2393,Z3512⟩,⟨(R u71 Z721 71),(R (R u32 Z1610 32) u64 64),Z2681,Z3763⟩,⟨Z954,Z1830,Z2850,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3916,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z975 u52 52),Z1847,(R u120 Z2890 120)⟩,⟨⟨(R u7 Z295 7),Z3996,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1155 71),(R u105 Z2112 105),Z3319⟩,⟨⟨(R u91 Z519 91),Z4106,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1438,Z2399,Z3522⟩,⟨(R u71 Z730 71),(R u1 Z1650 1),(R u120 Z2686 120),Z3780⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3936,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z1027 u5 5) u53 53),(R Z1901 u69 69),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4016,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1277,(R u105 Z2211 105),Z3352⟩,⟨⟨Z578,Z4126,Z578,Z578⟩,(R u32 Z1484 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3614⟩,⟨Z814,Z1707,(R (R Z2752 u113 113) u125 125),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3956,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1069 6),(R u7 Z1967 7),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z405 65),Z4038,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1353 91),Z2276,Z3412⟩,⟨⟨(R Z628 u69 69),(R Z4153 u53 53),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1516,Z2580,Z3654⟩,⟨Z875,Z1748,(R u120 Z2791 120),Z3866⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3976,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1113 7),Z2011,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z460,Z4060,Z460,Z460⟩,(R u32 Z1393 32),(R u46 Z2346 46),Z3446⟩,⟨(R u7 Z694 7),(R u91 Z1572 91),(R (R Z2642 u113 113) u123 123),Z3719⟩,⟨(R Z924 u27 27),Z1789,(R u120 Z2837 120),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3920,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,Z1851,(R u120 Z2902 120)⟩,⟨⟨(R u71 Z302 71),Z4002,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1168 32),(R u105 Z2147 105),Z3323⟩,⟨⟨Z530,Z4111,Z530,Z530⟩,Z1453,Z2421,Z3563⟩,⟨(R u32 Z745 32),(R u65 Z1670 65),(R u120 Z2690 120),Z3786⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3940,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1037,(R u46 (R u6 Z1923 6) 46),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4022,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1292 u58 58),Z2253,Z3373⟩,⟨⟨Z596,Z4131,Z596,Z596⟩,Z1488,(R u57 Z2502 57),Z3619⟩,⟨(R (R Z840 u89 89) u113 113),Z1722,(R (R Z2776 u53 53) u56 56),Z3835⟩⟩,⟨⟨⟨Z164,Z3960,Z164,Z164⟩,(R u6 Z1076 6),(R u7 Z1978 7),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z424,(R Z4043 u53 53),Z424,Z424⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u105 Z2320 105),Z3424⟩,⟨⟨(R u46 (R u6 Z642 6) 46),(R Z4159 u53 53),(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R Z1528 u96 96),(R (R Z2589 u113 113) u122 122),Z3670⟩,⟨Z884,Z1754,Z2796,Z3875⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3980,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1124 7),(R u120 Z2043 120),Z3257⟩,⟨⟨Z472,Z4079,Z472,Z472⟩,(R u91 Z1404 91),(R u48 Z2383 48),Z3489⟩,⟨(R u7 Z701 7),(R u91 Z1578 91),(R u120 Z2674 120),Z3735⟩,⟨(R u91 Z933 91),Z1799,(R u120 Z2841 120),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,Z994,Z1880,(R u120 Z2909 120)⟩,⟨⟨(R u71 Z310 71),(R Z4006 u53 53),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u120 Z1202 120),Z2188,Z3328⟩,⟨⟨(R Z552 u44 44),Z4116,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1468,Z2427,Z3569⟩,⟨(R u48 (R u32 Z758 32) 48),(R u105 (R u65 Z1681 65) 105),Z2697,Z3792⟩⟩,⟨⟨⟨Z88,Z3944,Z88,Z88⟩,Z1045,(R u70 Z1938 70),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z373 1),(R Z4027 u53 53),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1306,Z2263,Z3380⟩,⟨⟨Z609,Z4137,Z609,Z609⟩,(R u32 Z1494 32),Z2548,Z3635⟩,⟨Z854,Z1731,(R u120 Z2782 120),Z3854⟩⟩,⟨⟨⟨Z190,Z3966,Z190,Z190⟩,(R u70 Z1091 70),(R u71 Z1994 71),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z434,Z4049,Z434,Z434⟩,Z1375,(R u48 (R u46 Z2332 46) 48),Z3433⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4166,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u32 Z1536 32),Z2606,Z3707⟩,⟨Z894,Z1768,Z2823,Z3880⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3984,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R u121 (R u105 Z2096 105) 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z487,Z4084,Z487,Z487⟩,(R u91 Z1411 91),(R u48 Z2389 48),Z3501⟩,⟨Z709,(R u32 Z1595 32),(R u120 Z2678 120),Z3759⟩,⟨(R u91 Z942 91),(R (R Z1825 u44 44) u52 52),Z2846,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3930 u53 53),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,Z1890,(R u57 Z2925 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4012,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1226 57),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3337⟩,⟨⟨Z574,Z4121,Z574,Z574⟩,(R (R Z1480 u89 89) u125 125),(R Z2433 u112 112),Z3593⟩,⟨(R u1 Z795 1),Z1699,(R (R Z2747 u113 113) u125 125),Z3817⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3948,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1057,(R u70 Z1950 70),(R Z3103 u123 123)⟩,⟨⟨(R Z391 u41 41),Z4032,(R Z391 u41 41),(R Z391 u41 41)⟩,(R (R Z1318 u89 89) u122 122),(R Z2270 u112 112),Z3386⟩,⟨⟨Z619,(R Z4148 u53 53),Z619,Z619⟩,Z1506,(R (R Z2565 u52 52) u58 58),Z3647⟩,⟨Z863,Z1743,Z2786,Z3861⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3970 u53 53),(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1100 70),(R u71 Z2002 71),Z3225⟩,⟨⟨Z446,Z4054,Z446,Z446⟩,Z1389,(R u48 (R u46 Z2341 46) 48),Z3439⟩,⟨(R u70 Z673 70),(R u32 Z1544 32),(R (R Z2618 u52 52) u59 59),Z3713⟩,⟨Z902,Z1778,(R u120 Z2833 120),Z3884⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3992,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1148 71),(R u121 (R u105 Z2104 105) 121),(R u120 Z3301 120)⟩,⟨⟨(R u91 Z503 91),Z4089,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1421,Z2394,Z3515⟩,⟨(R u71 Z723 71),(R (R u32 Z1611 32) u64 64),Z2682,Z3773⟩,⟨Z963,Z1836,Z2858,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3917,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z976 u52 52),Z1848,(R u120 Z2891 120)⟩,⟨⟨(R u7 Z297 7),Z3997,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1156 71),Z2117,Z3320⟩,⟨⟨Z522,Z4107,Z522,Z522⟩,Z1450,Z2401,Z3524⟩,⟨(R u71 Z732 71),(R u1 Z1653 1),Z2687,Z3782⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3937,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1028 u5 5) u53 53),Z1905,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4018,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1283,Z2214,Z3353⟩,⟨⟨Z579,(R Z4127 u53 53),Z579,Z579⟩,(R u32 Z1485 32),(R u57 Z2490 57),Z3615⟩,⟨(R u65 Z821 65),Z1710,Z2753,Z3825⟩⟩,⟨⟨⟨Z161,Z3957,Z161,Z161⟩,(R u6 Z1071 6),(R u7 Z1968 7),(R u57 Z3118 57)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z4039,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u91 Z1356 91),(R Z2302 u41 41),Z3413⟩,⟨⟨Z633,Z4155,Z633,Z633⟩,Z1517,Z2583,Z3656⟩,⟨Z878,Z1749,(R u120 Z2792 120),Z3868⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3977,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1116 7),(R u48 Z2016 48),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z463,Z4061,Z463,Z463⟩,(R u32 Z1394 32),(R u46 Z2348 46),Z3462⟩,⟨(R u7 Z695 7),(R u91 Z1573 91),(R (R Z2644 u113 113) u123 123),Z3721⟩,⟨(R u91 Z926 91),Z1794,(R u120 Z2838 120),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,Z1852,(R u120 Z2906 120)⟩,⟨⟨(R u71 Z303 71),Z4003,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1174 32),(R u105 Z2152 105),Z3324⟩,⟨⟨Z548,Z4112,Z548,Z548⟩,Z1456,Z2422,Z3564⟩,⟨(R u48 (R u32 Z749 32) 48),(R u65 Z1673 65),(R u120 Z2691 120),Z3787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3941,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1039,(R u6 Z1924 6),Z3096⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4023,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1293 u58 58),Z2257,Z3375⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,Z1490,(R u57 Z2503 57),Z3620⟩,⟨Z845,Z1725,(R (R Z2777 u53 53) u56 56),Z3837⟩⟩,⟨⟨⟨Z187,Z3961,Z187,Z187⟩,(R u6 Z1077 6),(R u71 Z1988 71),Z3199⟩,⟨⟨Z425,Z4045,Z425,Z425⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2326 u110 110) u125 125),Z3425⟩,⟨⟨(R u46 (R u6 Z648 6) 46),(R Z4160 u53 53),(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1531 u96 96),(R (R Z2591 u113 113) u122 122),Z3689⟩,⟨Z886,Z1757,Z2797,Z3876⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3981,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1126 7),(R u120 Z2049 120),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z474,Z4080,Z474,Z474⟩,(R u91 Z1405 91),(R u48 Z2385 48),Z3491⟩,⟨(R u7 Z703 7),(R u91 Z1579 91),Z2675,Z3749⟩,⟨(R u91 Z935 91),(R (R Z1820 u44 44) u52 52),Z2843,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,Z998,Z1881,(R u120 Z2910 120)⟩,⟨⟨(R u71 Z311 71),Z4009,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1210 u96 96),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3331⟩,⟨⟨(R Z553 u44 44),Z4117,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1476 u89 89) u125 125),(R Z2429 u112 112),Z3570⟩,⟨Z766,(R u105 (R u65 Z1684 65) 105),Z2729,Z3810⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3945,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1048,(R u70 Z1941 70),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z376 1),Z4029,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1307,Z2264,Z3382⟩,⟨⟨Z612,Z4138,Z612,Z612⟩,(R u32 Z1496 32),Z2551,Z3637⟩,⟨Z856,Z1733,(R u120 Z2783 120),Z3858⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3967,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),(R u71 Z1997 71),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z437,Z4051,Z437,Z437⟩,(R u32 Z1386 32),(R u48 (R u46 Z2333 46) 48),Z3434⟩,⟨⟨(R u70 Z664 70),Z4167,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1537 32),Z2613,Z3708⟩,⟨Z896,Z1769,Z2824,Z3881⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3987,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),(R u121 (R u105 Z2098 105) 121),Z3291⟩,⟨⟨(R Z495 u27 27),(R Z4085 u53 53),(R Z495 u27 27),(R Z495 u27 27)⟩,Z1415,(R u48 Z2390 48),Z3508⟩,⟨(R u71 Z717 71),(R u32 Z1608 32),(R u120 Z2679 120),Z3760⟩,⟨Z947,Z1826,Z2847,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3933,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,Z1892,(R u57 Z2927 57)⟩,⟨⟨Z315,Z4013,Z315,Z315⟩,(R u57 Z1234 57),(R (R Z2195 u44 44) u59 59),Z3339⟩,⟨⟨Z575,Z4122,Z575,Z575⟩,Z1481,(R u48 (R u46 Z2437 46) 48),Z3598⟩,⟨(R u1 Z798 1),Z1701,(R (R Z2748 u113 113) u125 125),Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3951,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1060 6),(R Z1952 u110 110),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z396 65),Z4034,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1319 u89 89) u122 122),(R Z2271 u112 112),Z3388⟩,⟨⟨Z622,Z4150,Z622,Z622⟩,Z1512,(R Z2566 u58 58),Z3651⟩,⟨Z866,Z1744,Z2787,Z3862⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3973,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1102 70),(R u71 Z2003 71),Z3226⟩,⟨⟨Z448,Z4056,Z448,Z448⟩,Z1390,(R u48 (R u46 Z2342 46) 48),Z3441⟩,⟨(R u70 Z676 70),Z1549,(R (R Z2619 u52 52) u59 59),Z3715⟩,⟨Z905,Z1780,(R u120 Z2834 120),Z3885⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3993,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1150 71),(R u121 (R u105 Z2106 105) 121),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u91 Z506 91),Z4102,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1427 u96 96),Z2395,Z3517⟩,⟨(R u71 Z726 71),(R (R u32 Z1612 32) u64 64),Z2683,Z3775⟩,⟨Z972,Z1837,(R u120 Z2886 120),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3918,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z977 u52 52),Z1849,(R u120 Z2896 120)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3998,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,(R u46 Z2135 46),Z3321⟩,⟨⟨Z527,(R Z4108 u53 53),Z527,Z527⟩,Z1451,Z2419,Z3546⟩,⟨Z735,(R u1 Z1656 1),Z2688,Z3783⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3938,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1034,(R u6 Z1915 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4020,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1286,Z2251,Z3359⟩,⟨⟨Z580,Z4129,Z580,Z580⟩,Z1486,(R u57 Z2496 57),Z3616⟩,⟨(R u65 Z824 65),Z1715,Z2770,Z3830⟩⟩,⟨⟨⟨Z162,Z3958,Z162,Z162⟩,(R u6 Z1073 6),(R u7 Z1976 7),(R u57 Z3124 57)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z4041,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u91 Z1365 91),(R u105 Z2313 105),Z3415⟩,⟨⟨(R u6 Z635 6),Z4156,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1525,Z2586,Z3658⟩,⟨Z880,Z1751,(R u120 Z2793 120),Z3873⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3978,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1118 7),(R u48 Z2022 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z466,Z4062,Z466,Z466⟩,Z1395,(R u46 Z2354 46),Z3477⟩,⟨(R u7 Z697 7),Z1575,(R Z2645 u123 123),Z3722⟩,⟨Z928,Z1796,(R u120 Z2839 120),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,Z986,(R (R Z1875 u5 5) u53 53),(R u120 Z2907 120)⟩,⟨⟨(R u71 Z308 71),Z4004,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1186 u56 56),(R (R Z2169 u110 110) u122 122),Z3325⟩,⟨⟨(R Z550 u44 44),Z4113,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1457,Z2424,Z3566⟩,⟨(R u32 Z751 32),(R u105 (R u65 Z1675 65) 105),(R u120 Z2692 120),Z3789⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3942,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,(R u46 (R u6 Z1925 6) 46),Z3097⟩,⟨⟨Z368,Z4025,Z368,Z368⟩,(R Z1294 u58 58),Z2258,Z3376⟩,⟨⟨(R Z601 u5 5),Z4134,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1492 32),(R Z2511 u53 53),Z3629⟩,⟨Z847,Z1727,(R u120 Z2780 120),Z3840⟩⟩,⟨⟨⟨Z188,Z3962,Z188,Z188⟩,(R u70 Z1086 70),(R u71 Z1991 71),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z431,Z4046,Z431,Z431⟩,(R (R u91 Z1373 91) u123 123),(R u48 (R u46 Z2330 46) 48),Z3427⟩,⟨⟨(R u6 Z650 6),(R Z4161 u53 53),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1533 u96 96),(R (R Z2592 u113 113) u122 122),Z3690⟩,⟨Z889,Z1760,Z2804,Z3878⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3982,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1127 7),(R Z2059 u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z478,Z4081,Z478,Z478⟩,(R u91 Z1409 91),(R u48 Z2387 48),Z3498⟩,⟨(R u7 Z704 7),(R Z1584 u96 96),Z2676,Z3756⟩,⟨Z937,(R (R Z1823 u44 44) u52 52),Z2844,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3928,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,Z1884,(R u120 Z2911 120)⟩,⟨⟨(R u71 Z312 71),Z4010,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1223 57),(R (R Z2192 u41 41) u44 44),Z3333⟩,⟨⟨Z560,(R Z4118 u53 53),Z560,Z560⟩,(R (R Z1477 u89 89) u125 125),(R Z2430 u112 112),Z3589⟩,⟨(R (R Z789 u96 96) u112 112),Z1693,Z2730,Z3811⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3946,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1051 u69 69),(R u70 Z1944 70),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z379 1),Z4030,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1316 u89 89),Z2265,Z3384⟩,⟨⟨Z616,Z4139,Z616,Z616⟩,(R u32 Z1497 32),(R (R Z2562 u52 52) u58 58),Z3641⟩,⟨Z858,Z1736,Z2784,Z3859⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3968,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R u71 Z1999 71),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z440,Z4052,Z440,Z440⟩,(R u32 Z1387 32),(R u46 Z2335 46),Z3436⟩,⟨(R u70 Z667 70),(R u32 Z1538 32),(R (R Z2615 u52 52) u59 59),Z3710⟩,⟨Z897,Z1775,(R (R Z2829 u53 53) u56 56),Z3882⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3988,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1144 71),(R u121 (R u105 Z2100 105) 121),(R u120 Z3292 120)⟩,⟨⟨(R Z498 u27 27),Z4087,(R Z498 u27 27),(R Z498 u27 27)⟩,Z1416,(R u48 Z2392 48),Z3510⟩,⟨(R u71 Z720 71),(R (R u32 Z1609 32) u64 64),(R u120 Z2680 120),Z3762⟩,⟨Z951,Z1828,Z2849,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3934,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1005,Z1895,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4014,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1235 57),(R u105 Z2200 105),Z3341⟩,⟨⟨Z576,Z4123,Z576,Z576⟩,(R u32 Z1482 32),(R u48 (R u46 Z2439 46) 48),Z3602⟩,⟨(R u1 Z802 1),Z1704,(R Z2750 u125 125),Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3952,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1063 6),Z1958,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z399 65),Z4036,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1320 u89 89) u122 122),(R Z2272 u112 112),Z3390⟩,⟨⟨Z625,Z4151,Z625,Z625⟩,Z1513,(R (R Z2567 u52 52) u58 58),Z3652⟩,⟨Z868,Z1745,Z2788,Z3863⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3974,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1103 70),(R u71 Z2004 71),Z3231⟩,⟨⟨Z457,Z4057,Z457,Z457⟩,Z1391,(R u48 (R u46 Z2343 46) 48),Z3443⟩,⟨Z686,Z1550,Z2630,Z3716⟩,⟨Z911,Z1784,(R u120 Z2835 120),Z3886⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3994,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1152 71),(R u121 (R u105 Z2107 105) 121),Z3317⟩,⟨⟨(R u91 Z510 91),Z4103,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1428,Z2396,Z3519⟩,⟨(R u71 Z727 71),(R (R u32 Z1613 32) u64 64),(R u120 Z2684 120),Z3776⟩,⟨(R Z973 u52 52),Z1839,(R u120 Z2887 120),Z3912⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2443930 ok2443930)
