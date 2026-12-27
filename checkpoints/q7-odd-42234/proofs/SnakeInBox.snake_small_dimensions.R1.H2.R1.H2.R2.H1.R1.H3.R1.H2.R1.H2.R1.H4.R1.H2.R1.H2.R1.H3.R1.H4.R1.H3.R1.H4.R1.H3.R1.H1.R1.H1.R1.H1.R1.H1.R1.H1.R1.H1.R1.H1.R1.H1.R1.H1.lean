import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2307645 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1957999) (lf 286739) (lf 286739)) (node (lf 1324087980348203042) (lf 3408225) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 140200686117051) (lf 1540282755446358038)) (node (node (lf 85772108734610) (lf 136904768684216) (lf 85772108734610) (lf 85772108734610)) (node (lf 11879686315) (lf 105563317338136) (lf 11879686315) (lf 11879686315)) (lf 46734412128323) (lf 68725718605853)) (node (node (lf 50031738740763) (lf 3277077) (lf 50031738740763) (lf 50031738740763)) (node (lf 417827) (lf 136352327729216) (lf 417827) (lf 417827)) (lf 128107668971721) (lf 123710025113761)) (node (node (lf 53330676293663) (lf 3244349) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399648923) (lf 138554572243056) (lf 103916399648923) (lf 103916399648923)) (lf 13893198023) (lf 59930565173291))) (node (node (node (lf 13423149193) (lf 140203773485231) (lf 13423149193) (lf 13423149193)) (node (lf 101716168335525) (lf 3441003) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751483038) (lf 123709622509769)) (node (node (lf 100615582834835) (lf 69826438225983) (lf 100615582834835) (lf 100615582834835)) (node (lf 3154468903) (lf 109962437656616) (lf 3154468903) (lf 3154468903)) (lf 117111747322053) (lf 53332690034719)) (node (node (lf 981871590655615122) (lf 3277083) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4093943829) (lf 123159530176596) (lf 4093943829) (lf 4093943829)) (lf 12175328513094859710530) (lf 15369789635)) (node (node (lf 123708011454617) (lf 3195205) (lf 123708011454617) (lf 123708011454617)) (lf 4094124077) (lf 62128917192777) (lf 131407411962027))) (node (node (node (lf 13825851550) (lf 132507192107241) (lf 13825851550) (lf 13825851550)) (node (lf 1400875) (lf 3391859) (lf 1400875) (lf 1400875)) (lf 106115691323553) (lf 9150593986187843240136)) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1468220762757849154) (lf 140202833862875)) (node (node (lf 10537361557) (lf 3375401) (lf 10537361557) (lf 10537361557)) (node (lf 828762948696850582) (lf 139652339056726) (lf 828762948696850582) (lf 828762948696850582)) (lf 6241755211) (lf 128108474425541)) (node (node (lf 12013838499) (lf 3342667) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 5839167571) (lf 68726792478797))) (node (node (node (lf 12013723795) (lf 811091) (lf 12013723795) (lf 12013723795)) (node (lf 837765199746654370) (lf 3391869) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 12765561280206010400794)) (node (node (lf 101715631349909) (lf 3195149) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849709) (lf 125356808634426) (lf 132503030849709) (lf 132503030849709)) (lf 1477220814650114056) (lf 9371954918371161194654)) (node (node (lf 6375858207) (lf 3391797) (lf 6375858207) (lf 6375858207)) (node (lf 1116994424628641944) (lf 1867876) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 1695823) (lf 128108474212521)) (node (node (lf 6778363941) (lf 3408215) (lf 6778363941) (lf 6778363941)) (lf 69823350956087) (lf 1531274456545771540) (lf 130307900350637)))) (node (node (node (node (lf 1335443) (lf 69826572574799) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 3514795) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117039) (lf 122610110881991)) (node (node (lf 1237015) (lf 208915598770268) (lf 1237015) (lf 1237015)) (node (lf 11879686309) (lf 119856968712216) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 68725987057741)) (node (node (lf 10404369013426501156891) (lf 3227927) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3691405331) (lf 117661166649416) (lf 3691405331) (lf 3691405331)) (lf 8560226109437932765320) (lf 123709958062240)) (node (node (lf 53330676293657) (lf 3211583) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911211163) (lf 139654889193596) (lf 105015911211163) (lf 105015911211163)) (lf 16040714439) (lf 13355938164705535475786))) (node (node (node (lf 147339658756124) (lf 1144046262788145326) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521160359) (lf 3162479) (lf 128105521160359) (lf 128105521160359)) (lf 35738356260897) (lf 119311441666201)) (node (node (lf 118209782161559) (lf 1720444884026638398) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468967) (lf 123156577386536) (lf 7449468967) (lf 7449468967)) (lf 954875284611965122) (lf 69825498701903)) (node (node (lf 1286173) (lf 3211553) (lf 1286173) (lf 1286173)) (node (lf 1387141673934684180) (lf 131955623329876) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 129206375243971) (lf 1053967672365564066)) (node (node (lf 1008911880453079192) (lf 3211591) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723570860061) (lf 123709085573321) (lf 1071986469458690218))) (node (node (node (lf 3422724115) (lf 132507192074417) (lf 3422724115) (lf 3422724115)) (node (lf 58827831861283) (lf 3539315) (lf 58827831861283) (lf 58827831861283)) (lf 106115288670369) (lf 9150593986187708924056)) (node (node (lf 1261021641035644936) (lf 3326211) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 62125695688745) (lf 1490998) (lf 62125695688745) (lf 62125695688745)) (lf 118211393151171) (lf 123710025162911)) (node (node (lf 12684861589) (lf 3522857) (lf 12684861589) (lf 12684861589)) (node (lf 106115288719513) (lf 128657491050586) (lf 106115288719513) (lf 106115288719513)) (lf 7315529805) (lf 130307766132933)) (node (node (lf 15235080355) (lf 3178833) (lf 15235080355) (lf 15235080355)) (lf 864795044787617948) (lf 6107619411) (lf 62129722662957))) (node (node (node (lf 1677893651) (lf 1859763) (lf 1677893651) (lf 1677893651)) (node (lf 1053944579064422562) (lf 3506557) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97322144410151951708749891) (lf 14899962010)) (node (node (lf 119309428007061) (lf 3326221) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751766697) (lf 136351925076026) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125765) (lf 1843297)) (node (node (lf 12819112095) (lf 3522869) (lf 12819112095) (lf 12819112095)) (node (lf 34638710399003) (lf 138553766936676) (lf 34638710399003) (lf 34638710399003)) (lf 7449747535) (lf 136904835670185)) (node (node (lf 125905692565667) (lf 3359067) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 119311307415701) (lf 132507057823949)))) (node (node (node (node (lf 1122313) (lf 13503521126143666798638) (lf 1122313) (lf 1122313)) (node (lf 100067236438178) (lf 3375461) (lf 100067236438178) (lf 100067236438178)) (lf 140200551866551) (lf 999917878962077846)) (node (node (lf 47830836387863) (lf 1711436585126035516) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218149) (lf 128653061865496) (lf 15906218149) (lf 15906218149)) (lf 11953940561512800755778) (lf 105180088500219139439820828)) (node (node (lf 102814874558611) (lf 3408153) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388643) (lf 1638472) (lf 12282388643) (lf 12282388643)) (lf 1663051) (lf 1859683)) (node (node (lf 88521357631641) (lf 3408193) (lf 88521357631641) (lf 88521357631641)) (lf 855787295844155546) (lf 53331750412365) (lf 13355938164155175485482))) (node (node (node (lf 13691617436) (lf 62129856946225) (lf 13691617436) (lf 13691617436)) (node (lf 128105521225897) (lf 3342703) (lf 128105521225897) (lf 128105521225897)) (lf 1441187619047702576) (lf 123709622493337)) (node (node (lf 118209782210711) (lf 17114710238) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819243183) (lf 131952670539816) (lf 12819243183) (lf 12819243183)) (lf 1026937276964864197) (lf 52232909938719)) (node (node (lf 6241361947) (lf 3178789) (lf 6241361947) (lf 6241361947)) (node (lf 1396149973036711958) (lf 119861129461846) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 129207314800843) (lf 55531981545509)) (node (node (lf 2885984291) (lf 3408201) (lf 2885984291) (lf 2885984291)) (lf 68723839311917) (lf 132505178579145) (lf 1941613))) (node (node (node (lf 5570224147) (lf 132507057660081) (lf 5570224147) (lf 5570224147)) (node (lf 129204361732267) (lf 3424633) (lf 129204361732267) (lf 129204361732267)) (lf 869299194305052832) (lf 52233044189211)) (node (node (lf 101715094462613) (lf 3482023) (lf 101715094462613) (lf 101715094462613)) (node (lf 62126769446957) (lf 138550679928886) (lf 62126769446957) (lf 62126769446957)) (lf 117661570228418) (lf 140202699612375)) (node (node (lf 2214846487) (lf 3260715) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297241) (lf 139652607492186) (lf 136901614297241) (lf 136901614297241)) (lf 100344827939109294114947140) (lf 1044961022799544484)) (node (node (lf 1351717) (lf 3277139) (lf 1351717) (lf 1351717)) (lf 1135012671898615964) (lf 6107586579) (lf 68726792429613))) (node (node (node (lf 46731190542357) (lf 3080313) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234859) (lf 3408255) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 53332555817045)) (node (node (lf 7969714099905612644488) (lf 3260687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 864788446912544936) (lf 116561118134336) (lf 864788446912544936) (lf 864788446912544936)) (lf 119310502125705) (lf 53332555735073)) (node (node (lf 14966579355) (lf 3506487) (lf 14966579355) (lf 14966579355)) (node (lf 34638576115739) (lf 2031736) (lf 34638576115739) (lf 34638576115739)) (lf 6375989319) (lf 1117020815994978472)) (node (node (lf 125355869642914) (lf 3178845) (lf 125355869642914) (lf 125355869642914)) (lf 69823216672815) (lf 118761551593620) (lf 139104127590605)))) (node (node (node (node (lf 145140367032329) (lf 132507192090799) (lf 145140367032329) (lf 145140367032329)) (node (lf 1333091880732508196) (lf 3506533) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 140200551833759) (lf 123709622509781)) (node (node (lf 47832447049751) (lf 2072764) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719403) (lf 139648178307096) (lf 3288719403) (lf 3288719403)) (lf 125907571876035) (lf 1826911)) (node (node (lf 120407194820755) (lf 3522841) (lf 120407194820755) (lf 120407194820755)) (node (lf 837769598262853778) (lf 138551887888456) (lf 837769598262853778) (lf 837769598262853778)) (lf 50033081278531) (lf 7181459523)) (node (node (lf 123708011454623) (lf 3522881) (lf 123708011454623) (lf 123708011454623)) (lf 4362575931) (lf 62128917192783) (lf 130307900334283))) (node (node (node (lf 148439304618014) (lf 1657386792662171696) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560081976655523119240) (lf 3457393) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421881) (lf 136904298930377)) (node (node (lf 963870386419859607) (lf 140203706269886) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16040452267) (lf 102266795671606) (lf 16040452267) (lf 16040452267)) (lf 47834058006599) (lf 69825364418591)) (node (node (lf 4093878293) (lf 3162407) (lf 4093878293) (lf 4093878293)) (node (lf 105015642841255) (lf 128657222615126) (lf 105015642841255) (lf 105015642841255)) (lf 1053962173398221003) (lf 1603336999258325028)) (node (node (lf 6644097059) (lf 3162443) (lf 6644097059) (lf 6644097059)) (lf 95509714830349899919622172) (lf 1080978823360118984) (lf 62129722712109))) (node (node (node (lf 10134659219) (lf 8892402629997261095088) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 3539321) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 50033349713947)) (node (node (lf 101715094462601) (lf 3178761) (lf 101715094462601) (lf 101715094462601)) (node (lf 11216124835161333678124) (lf 116560715481146) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 44535120453641) (lf 140202699579599)) (node (node (lf 4228112411) (lf 3211569) (lf 4228112411) (lf 4228112411)) (node (lf 136901614182553) (lf 131956428636256) (lf 136901614182553) (lf 136901614182553)) (lf 14027432133) (lf 132506789388489)) (node (node (lf 6778298403) (lf 3473749) (lf 6778298403) (lf 6778298403)) (lf 35738356244511) (lf 51132995624981) (lf 132507057873101))) (node (node (node (lf 86321931657363) (lf 136904835801273) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009381) (lf 3539327) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 51133398294605)) (node (node (lf 7969822190145161560200) (lf 3522835) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1080969475564863656) (lf 125357211287616) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 114912455598217) (lf 1585320401457250336)) (node (node (lf 8191210140627843104918) (lf 3440955) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834533905444192282) (lf 136355146301546) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14027448523) (lf 61030211084387)) (node (node (lf 30239321546787) (lf 3277151) (lf 30239321546787) (lf 30239321546787)) (lf 96114251522628260181950494) (lf 52232641470487) (lf 8855504637150434525356))))) (node (node (node (node (node (lf 548883) (lf 69826572574827) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 3440993) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372719) (lf 1540278906820018198)) (node (node (lf 116558434312338) (lf 136904768684216) (lf 116558434312338) (lf 116558434312338)) (node (lf 11611234469) (lf 109961363914776) (lf 11611234469) (lf 11611234469)) (lf 55530505150531) (lf 53332555767885)) (node (node (lf 50031738707987) (lf 3293461) (lf 50031738707987) (lf 50031738707987)) (node (lf 417811) (lf 138551351017536) (lf 417811) (lf 417811)) (lf 128107132035209) (lf 123709622460577)) (node (node (lf 35736342732825) (lf 3277117) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399583387) (lf 139654083887216) (lf 103916399583387) (lf 103916399583387)) (lf 14966972619) (lf 59930564976683))) (node (node (node (lf 368669) (lf 1144046262788374734) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 3457387) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588483047582) (lf 136904298930391)) (node (node (lf 118207768879251) (lf 210015244632158) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243499) (lf 116559507521576) (lf 4228243499) (lf 4228243499)) (lf 125907840344261) (lf 53332690001999)) (node (node (lf 981886983952629915) (lf 3408159) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 169328817618980) (lf 125358553464916) (lf 169328817618980) (lf 169328817618980)) (lf 120410416455883) (lf 15369789603)) (node (node (lf 864779649745649816) (lf 3227973) (lf 864779649745649816) (lf 864779649745649816)) (lf 4094124061) (lf 12396644407632502292552) (lf 131407411765419))) (node (node (node (lf 1204243) (lf 132507192107217) (lf 1204243) (lf 1204243)) (node (lf 58827831877675) (lf 3424627) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171377) (lf 8265118743802991411352)) (node (node (lf 18143619768329) (lf 3227907) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (lf 113812943986883) (lf 123710025195679)) (node (node (lf 12684861595) (lf 3408169) (lf 12684861595) (lf 12684861595)) (node (lf 855785096552431766) (lf 123159932829786) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315497035) (lf 130307497681093)) (node (node (lf 15235063971) (lf 3375437) (lf 15235063971) (lf 15235063971)) (lf 139100906021021) (lf 6107603027) (lf 68726792478765))) (node (node (node (lf 12013756563) (lf 811059) (lf 12013756563) (lf 12013756563)) (node (lf 1053937981860438178) (lf 3416479) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570617411) (lf 12765570287405265141786)) (node (node (lf 119307817394325) (lf 3244301) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751783081) (lf 1523770) (lf 106114751783081) (lf 106114751783081)) (lf 1477224663142154248) (lf 9371954918371161129118)) (node (node (lf 86441664369572614550798358) (lf 3424565) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1116998273120665752) (lf 128658162139236) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 5436465227) (lf 136905372803273)) (node (node (lf 10773348923201055662114) (lf 3424599) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823350956079) (lf 1531270608053633044) (lf 139104127639757)))) (node (node (node (node (lf 1597587) (lf 69826572574767) (lf 1597587) (lf 1597587)) (node (lf 95668787273890) (lf 3539297) (lf 95668787273890) (lf 95668787273890)) (lf 140200686117023) (lf 122610110881943)) (node (node (lf 30238247673875) (lf 208915598770236) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685025453) (lf 123155503644696) (lf 12685025453) (lf 12685025453)) (lf 55531042054213) (lf 68725987057693)) (node (node (lf 87421711769747) (lf 3277079) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959840803) (lf 119860189937736) (lf 3959840803) (lf 3959840803)) (lf 8560262138234951729288) (lf 123709957996704)) (node (node (lf 10625612834976808796184) (lf 3277119) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 102816351084699) (lf 16040845519) (lf 13355938164705535475754))) (node (node (node (lf 1417373) (lf 1144045712696787118) (lf 1417373) (lf 1417373)) (node (lf 128104447402121) (lf 3211631) (lf 128104447402121) (lf 128104447402121)) (lf 35738356162593) (lf 136903762043033)) (node (node (lf 100615985488019) (lf 1720444884026638398) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449600047) (lf 125355600674856) (lf 7449600047) (lf 7449600047)) (lf 1026932878649893058) (lf 69825498701855)) (node (node (lf 2214830107) (lf 3244321) (lf 2214830107) (lf 2214830107)) (node (lf 169328817504276) (lf 136353669906516) (lf 169328817504276) (lf 169328817504276)) (lf 129207314784459) (lf 1876069)) (node (node (lf 1008911880453062808) (lf 3227975) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 4362575917) (lf 132505178595529) (lf 1071986469458493610))) (node (node (node (lf 5570207763) (lf 132507191877809) (lf 5570207763) (lf 5570207763)) (node (lf 10994520702001000833058) (lf 3252619) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7121298999747529801888) (lf 1794139)) (node (node (lf 1261025489527685128) (lf 3350935) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 62126769446959) (lf 128655075131446) (lf 62126769446959) (lf 62126769446959)) (lf 113263121064130) (lf 140202833862863)) (node (node (lf 846764701413228692) (lf 3162411) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 136902151184567) (lf 131956025983066) (lf 136902151184567) (lf 136902151184567)) (lf 6241755205) (lf 128108474179749)) (node (node (lf 12013887651) (lf 3211601) (lf 12013887651) (lf 12013887651)) (lf 1135012671898730668) (lf 5839151171) (lf 68727060930637))) (node (node (node (lf 46730922074131) (lf 1851570) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 3539325) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 122060489179290)) (node (node (lf 101715631349897) (lf 3162383) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030833321) (lf 138550948364346) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147973) (lf 53332690051153)) (node (node (lf 14966595743) (lf 3359031) (lf 14966595743) (lf 14966595743)) (node (lf 33539064487979) (lf 139653278580836) (lf 33539064487979) (lf 33539064487979)) (lf 5302214727) (lf 1117024664621449416)) (node (node (lf 125905692598437) (lf 3391835) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 14497259716) (lf 132507057823917)))) (node (node (node (node (lf 40134926082057) (lf 13503584176538449985582) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 3391845) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 122060287959190)) (node (node (lf 47832447000599) (lf 1711436585126035516) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906349229) (lf 131951596797976) (lf 15906349229) (lf 15906349229)) (lf 11953940565911115702338) (lf 105181121531399715726917660)) (node (node (lf 120407060603027) (lf 3424537) (lf 120407060603027) (lf 120407060603027)) (node (lf 12282388627) (lf 128656283091016) (lf 12282388627) (lf 12282388627)) (lf 50032947060803) (lf 7181475939)) (node (node (lf 106113677910173) (lf 3440961) (lf 106113677910173) (lf 106113677910173)) (lf 846779546229620890) (lf 62127843434573) (lf 131407546245347))) (node (node (node (lf 385055) (lf 62129856716849) (lf 385055) (lf 385055)) (node (lf 128104984289417) (lf 3375473) (lf 128104984289417) (lf 128104984289417)) (lf 1441187619047702560) (lf 136903762026697)) (node (node (lf 819742003801809042) (lf 17114710206) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16040468655) (lf 136350717116456) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 69825364451407)) (node (node (lf 2214830101) (lf 3195173) (lf 2214830101) (lf 2214830101)) (node (lf 1396146124410372118) (lf 123159664394326) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 129207314768067) (lf 59930162274341)) (node (node (lf 6644080675) (lf 3424585) (lf 6644080675) (lf 6644080675)) (lf 68723839311901) (lf 132506252353741) (lf 62129722712165))) (node (node (node (lf 3422773267) (lf 132506789224625) (lf 3422773267) (lf 3422773267)) (node (lf 102815948431523) (lf 3449251) (lf 102815948431523) (lf 102815948431523)) (lf 869299194036617376) (lf 51133398278171)) (node (node (lf 119307280507029) (lf 3514795) (lf 119307280507029) (lf 119307280507029)) (node (lf 62126769446953) (lf 139650191573046) (lf 62126769446953) (lf 62126769446953)) (lf 1646665) (lf 122610245099679)) (node (node (lf 4228128799) (lf 3309867) (lf 4228128799) (lf 4228128799)) (node (lf 106115288604825) (lf 125359358771296) (lf 106115288604825) (lf 106115288604825)) (lf 14027432139) (lf 1062975421309026468)) (node (node (lf 2751766563) (lf 3375445) (lf 2751766563) (lf 2751766563)) (lf 1564735) (lf 102157552558725185994768402) (lf 110016382146554406048989228))) (node (node (node (lf 5704458261) (lf 3080313) (lf 5704458261) (lf 5704458261)) (node (lf 3288703013) (lf 3441023) (lf 3288703013) (lf 3288703013)) (lf 15235342531) (lf 53332555817037)) (node (node (lf 7969822190145161576596) (lf 3293455) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1080961229026328744) (lf 117660629778496) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 128106595147913) (lf 1585320401457348688)) (node (node (lf 12819095703) (lf 3522871) (lf 12819095703) (lf 12819095703)) (node (lf 11584834534455804051498) (lf 2064508) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 7449731143) (lf 1117024664621220008)) (node (node (lf 125355869667493) (lf 3195229) (lf 125355869667493) (lf 125355869667493)) (lf 69823216672799) (lf 14295793812) (lf 139104127590573)))) (node (node (node (node (lf 110512261243017) (lf 140203907735759) (lf 110512261243017) (lf 110512261243017)) (node (lf 1333088032240467976) (lf 3539301) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 7084410014100092207262) (lf 119311441764553)) (node (node (lf 10256632915856673923090) (lf 16980476092) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 3288719399) (lf 100066832859176) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 53332690034775)) (node (node (lf 120409073901723) (lf 3162395) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094058533) (lf 139651399532616) (lf 4094058533) (lf 4094058533)) (lf 58829979639883) (lf 7181459491)) (node (node (lf 106113677893785) (lf 3547567) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 53331750395977) (lf 130307900334251))) (node (node (node (lf 1433759) (lf 13577312605488510795824) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 3482023) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421857) (lf 123709622395033)) (node (node (lf 963870386419851410) (lf 3162371) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819226791) (lf 105565330604086) (lf 12819226791) (lf 12819226791)) (lf 47834057990211) (lf 105784551419033653416149022)) (node (node (lf 6241361941) (lf 3211559) (lf 6241361941) (lf 6241361941)) (node (lf 105015642742935) (lf 131955757547606) (lf 105015642742935) (lf 105015642742935)) (lf 1679437) (lf 13134568224772871192612)) (node (node (lf 6644129827) (lf 3195211) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 1080987069898670284) (lf 68726792478821))) (node (node (node (lf 10403094675) (lf 1085498367919390896) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 3187075) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 12765570287955625001034)) (node (node (lf 119307280507017) (lf 3211529) (lf 119307280507017) (lf 119307280507017)) (node (lf 11216124835161333661736) (lf 117660227125306) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 44535120437257) (lf 140202699579551)) (node (node (lf 6375596059) (lf 3244337) (lf 6375596059) (lf 6375596059)) (node (lf 864792845495894168) (lf 136354475212896) (lf 864792845495894168) (lf 864792845495894168)) (lf 15906513101) (lf 132506789388457)) (node (node (lf 3020234789) (lf 3490133) (lf 3020234789) (lf 3020234789)) (lf 69823350956091) (lf 46734814781461) (lf 132507057873069))) (node (node (node (lf 117108257235091) (lf 16712007896) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234853) (lf 92369177608216) (lf 7315234853) (lf 7315234853)) (lf 42336097181763) (lf 68725718605909)) (node (node (lf 1269787) (lf 3178773) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 1572928) (lf 1466419) (lf 1466419)) (lf 128107668906181) (lf 1585320401323032608)) (node (node (lf 1318945) (lf 3506491) (lf 1318945) (lf 1318945)) (node (lf 105016045559979) (lf 138554169589866) (lf 105016045559979) (lf 105016045559979)) (lf 14027448519) (lf 61030211084363)) (node (node (lf 30239724216359) (lf 3318163) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 47834326425623) (lf 9298240007368015970476))))) (node (node (node (node (node (lf 548899) (lf 62129856929871) (lf 548899) (lf 548899)) (node (lf 100616656707747) (lf 3473761) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372703) (lf 1540282755446259734)) (node (node (lf 116558702747794) (lf 2072701) (lf 116558702747794) (lf 116558702747794)) (node (lf 12684992683) (lf 116558433779736) (lf 12684992683) (lf 12684992683)) (lf 55531042021443) (lf 68725987057749)) (node (node (lf 10404224882845128286226) (lf 3162391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959873587) (lf 139650862661696) (lf 3959873587) (lf 3959873587)) (lf 8560262142083443769540) (lf 123709958062288)) (node (node (lf 53328528777241) (lf 3309885) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911276715) (lf 138555109113976) (lf 105015911276715) (lf 105015911276715)) (lf 16040714443) (lf 61030076801099))) (node (node (node (lf 630813) (lf 1144046262788374702) (lf 630813) (lf 630813)) (node (lf 97318121824393) (lf 3309933) (lf 97318121824393) (lf 97318121824393)) (lf 9371806279240076607646) (lf 123709622509721)) (node (node (lf 100615985504407) (lf 210015244632126) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468971) (lf 117659019165736) (lf 7449468971) (lf 7449468971)) (lf 125908377215173) (lf 69825498701911)) (node (node (lf 981886983818403986) (lf 3522847) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 169328817618964) (lf 1736788) (lf 169328817618964) (lf 169328817618964)) (lf 129206509478091) (lf 15772442819)) (node (node (lf 1008894837821505688) (lf 3342661) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 8389107771) (lf 12396716465226540220488) (lf 129207851638955))) (node (node (node (lf 1543675923) (lf 132507192107185) (lf 1543675923) (lf 1543675923)) (node (lf 32438747488291) (lf 3473779) (lf 32438747488291) (lf 32438747488291)) (lf 106115557171361) (lf 9150562459341049888920)) (node (node (lf 18143619751945) (lf 3260675) (lf 18143619751945) (lf 18143619751945)) (node (lf 26941189365801) (lf 123157516910646) (lf 26941189365801) (lf 26941189365801)) (lf 118210990497987) (lf 123710025162959)) (node (node (lf 10805813397) (lf 3424553) (lf 10805813397) (lf 10805813397)) (node (lf 855784546461073558) (lf 125358956118106) (lf 855784546461073558) (lf 855784546461073558)) (lf 5436448837) (lf 130307497681061)) (node (node (lf 11476983971) (lf 3457359) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 5704933443) (lf 68727060930661))) (node (node (node (lf 801725406134829203) (lf 679987) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1053944579064430763) (lf 3441021) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644359235) (lf 122610245001371)) (node (node (lf 101715094446217) (lf 3260685) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030849705) (lf 128655343566906) (lf 132503030849705) (lf 132503030849705)) (lf 1477224663142137864) (lf 9371954918370892693662)) (node (node (lf 10805829787) (lf 3473717) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 131956697071716) (lf 1531963) (lf 1531963)) (lf 5436465223) (lf 136905372803241)) (node (node (lf 95119098552483) (lf 3490135) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956063) (lf 12544200348022960848916) (lf 139104127639725)))) (node (node (node (node (lf 1597603) (lf 69826438324303) (lf 1597603) (lf 1597603)) (node (lf 100066833784994) (lf 3195235) (lf 100066833784994) (lf 100066833784994)) (lf 105015911309487) (lf 122609976533143)) (node (node (lf 47830433718291) (lf 208915598639164) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906250925) (lf 125354526933016) (lf 15906250925) (lf 15906250925)) (lf 55531042086981) (lf 68725718556749)) (node (node (lf 102815008792731) (lf 3326231) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840787) (lf 123158724870216) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443769480) (lf 1013431976446263456)) (node (node (lf 10625756950164884652056) (lf 3350935) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 855787295844221098) (lf 8781650092566125297862) (lf 13355938164705535279146))) (node (node (node (lf 1679517) (lf 1974385) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 3285391) (lf 128104984289445) (lf 128104984289445)) (lf 35738221944865) (lf 123709622493385)) (node (node (lf 118208171532435) (lf 1720444884026638398) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702699) (lf 1376296) (lf 11879702699) (lf 11879702699)) (lf 1026937276696404162) (lf 52232909938767)) (node (node (lf 1946378261) (lf 3277089) (lf 1946378261) (lf 1946378261)) (node (lf 1499191) (lf 138552693194836) (lf 1499191) (lf 1499191)) (lf 120410416439491) (lf 59930162520133)) (node (node (lf 1335331) (lf 3342663) (lf 1335331) (lf 1335331)) (lf 4362575901) (lf 132506252353743) (lf 1062978719843958954))) (node (node (node (lf 1812127763) (lf 132507057856721) (lf 1812127763) (lf 1812127763)) (node (lf 10994736874783114616866) (lf 3375481) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 869299194305118384) (lf 52233044189267)) (node (node (lf 1261025489527668744) (lf 3416479) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 35737416605737) (lf 131953610063926) (lf 35737416605737) (lf 35737416605737)) (lf 117661167575234) (lf 140202833862815)) (node (node (lf 1302559) (lf 3195179) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 136354072559706) (lf 101717107875993) (lf 101717107875993)) (lf 7315497029) (lf 1062977070778040516)) (node (node (lf 15235113123) (lf 3342673) (lf 15235113123) (lf 15235113123)) (lf 1135012671898730652) (lf 5839151123) (lf 68727060930605))) (node (node (node (lf 5704425491) (lf 2039929) (lf 5704425491) (lf 5704425491)) (node (lf 3020251173) (lf 3359103) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 14698496154)) (node (node (lf 119309428072601) (lf 3211535) (lf 119309428072601) (lf 119309428072601)) (node (lf 132504104607917) (lf 139650460008506) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013063) (lf 53332690051105)) (node (node (lf 10671579287) (lf 3408183) (lf 10671579287) (lf 10671579287)) (node (lf 33539064487963) (lf 1917034) (lf 33539064487963) (lf 33539064487963)) (lf 6375989323) (lf 1117024664621449384)) (node (node (lf 94569275629730) (lf 3440987) (lf 94569275629730) (lf 94569275629730)) (lf 69823216705583) (lf 118761551593620) (lf 139104396091597)))) (node (node (node (node (lf 145138219417609) (lf 140203907735787) (lf 145138219417609) (lf 145138219417609)) (node (lf 26940786663461) (lf 3424613) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866527) (lf 118761685827734)) (node (node (lf 47830836371475) (lf 2072812) (lf 47830836371475) (lf 47830836371475)) (node (lf 8707709976289488486564) (lf 136349643374616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 112713432342723) (lf 105181121517887267174711324)) (node (node (lf 120409073885339) (lf 3473689) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824099) (lf 131954818023496) (lf 12550824099) (lf 12550824099)) (lf 58829040083011) (lf 6778806339)) (node (node (lf 106113677910169) (lf 3473729) (lf 106113677910169) (lf 106113677910169)) (lf 855786745484361882) (lf 53331750412361) (lf 131407546245323))) (node (node (node (lf 647199) (lf 62129722499121) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 3408241) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1441187619047604256) (lf 119311307448473)) (node (node (lf 963857191877664914) (lf 17114579134) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11745452199) (lf 138549740404776) (lf 11745452199) (lf 11745452199)) (lf 43435608825923) (lf 69825364451359)) (node (node (lf 4093911069) (lf 3227941) (lf 4093911069) (lf 4093911069)) (node (lf 1396149973036613654) (lf 125358687682646) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 981897982156300482) (lf 1603340847750594628)) (node (node (lf 2886000675) (lf 3457353) (lf 2886000675) (lf 2886000675)) (lf 8389107757) (lf 132506252353737) (lf 68727060930667))) (node (node (node (lf 5570256915) (lf 1085498367919587536) (lf 5570256915) (lf 5570256915)) (node (lf 129204227498147) (lf 3473785) (lf 129204227498147) (lf 129204227498147)) (lf 869298094524989600) (lf 52232909905995)) (node (node (lf 101715631349911) (lf 3547567) (lf 101715631349911) (lf 101715631349911)) (node (lf 11215908654132681343016) (lf 105565599039546) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 44535120453701) (lf 140202699612367)) (node (node (lf 6375612447) (lf 3522861) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184553) (lf 1835104) (lf 136902151184553) (lf 136902151184553)) (lf 13758980293) (lf 1062977070777794724)) (node (node (lf 55528088969251) (lf 3391829) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244535) (lf 1744981) (lf 132507057873125))) (node (node (node (lf 5704491029) (lf 3080313) (lf 5704491029) (lf 5704491029)) (node (lf 4094042157) (lf 3473791) (lf 4094042157) (lf 4094042157)) (lf 15235375299) (lf 68725987057755)) (node (node (lf 7969822186296669536392) (lf 3326223) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1080969475564880044) (lf 119859653066816) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 119311039013061) (lf 1585320401457348640)) (node (node (lf 14966579351) (lf 3359035) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455804051482) (lf 2080894) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 7449862223) (lf 9150666052578913616040)) (node (node (lf 1368103) (lf 3277149) (lf 1368103) (lf 1368103)) (lf 96111964126363120197550110) (lf 118761551593620) (lf 9298240007368016167116)))) (node (node (node (node (lf 11275534473) (lf 140203907735727) (lf 11275534473) (lf 11275534473)) (node (lf 1333091880732508168) (lf 3359083) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 9371810785588751548590) (lf 136903762043093)) (node (node (lf 10256777031044749778962) (lf 16980476092) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 53332690034767)) (node (node (lf 120409073868947) (lf 3195163) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094058517) (lf 117661971955796) (lf 4094058517) (lf 4094058517)) (lf 58829979607107) (lf 13060772240729089523746)) (node (node (lf 123705863938201) (lf 3391811) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026781) (lf 62127843418185) (lf 130307900137643))) (node (node (node (lf 1695903) (lf 1657386792661942320) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 3506545) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389105) (lf 136904298930329)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (lf 1468216364308684866) (lf 123710025195735)) (node (node (lf 6241624093) (lf 3227943) (lf 6241624093) (lf 6241624093)) (node (lf 855785096552530086) (lf 136353804124246) (lf 855785096552530086) (lf 855785096552530086)) (lf 5436448843) (lf 1603340847750348836)) (node (node (lf 11208532131) (lf 3244363) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 1080987069898670280) (lf 59930565189709))) (node (node (node (lf 12013707411) (lf 1085498367650955440) (lf 12013707411) (lf 12013707411)) (node (lf 129205167055019) (lf 3219847) (lf 129205167055019) (lf 129205167055019)) (lf 5570601027) (lf 12765570287955625000986)) (node (node (lf 119309428007063) (lf 3227913) (lf 119309428007063) (lf 119309428007063)) (node (lf 97318524526761) (lf 119859250413626) (lf 97318524526761) (lf 97318524526761)) (lf 1477224663142154308) (lf 9371954918371161194702)) (node (node (lf 4228112407) (lf 3309873) (lf 4228112407) (lf 4228112407)) (node (lf 1116998273120780456) (lf 138553498501216) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 15906480325) (lf 136904835899593)) (node (node (lf 55528357437477) (lf 3539285) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211759) (lf 51132995510293) (lf 139104127639781))) (node (node (node (lf 117108525670547) (lf 16712007864) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315365933) (lf 100065759117336) (lf 7315365933) (lf 7315365933)) (lf 46734143692867) (lf 51133398294557)) (node (node (lf 50029859676187) (lf 3195157) (lf 50029859676187) (lf 50029859676187)) (node (lf 450611) (lf 128655746220096) (lf 450611) (lf 450611)) (lf 119310502109321) (lf 123710025179345)) (node (node (lf 35736342749209) (lf 3522875) (lf 35736342749209) (lf 35736342749209)) (node (lf 105016045559963) (lf 139653681234026) (lf 105016045559963) (lf 105016045559963)) (lf 14966989007) (lf 61030211084331)) (node (node (lf 30239724199971) (lf 3342687) (lf 30239724199971) (lf 30239724199971)) (lf 106115691405487) (lf 52232641372183) (lf 9298226494919463764140))))) (node (node (node (node (node (lf 141841429446674) (lf 62129856929839) (lf 141841429446674) (lf 141841429446674)) (node (lf 100617059377319) (lf 3490145) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117047) (lf 12617996332616565440534)) (node (node (lf 116558702772373) (lf 68726792364093) (lf 116558702772373) (lf 116558702772373)) (node (lf 15906218155) (lf 117657945423896) (lf 15906218155) (lf 15906218155)) (lf 46734412161093) (lf 53332555767837)) (node (node (lf 10404368998033204142098) (lf 3211543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691405347) (lf 116561655005256) (lf 3691405347) (lf 3691405347)) (lf 7969930299079227113608) (lf 1013431976446263456)) (node (node (lf 53330676293661) (lf 3162431) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911276699) (lf 139654620758136) (lf 105015911276699) (lf 105015911276699)) (lf 14966972615) (lf 61030076801067))) (node (node (node (lf 630829) (lf 1080995317913600174) (lf 630829) (lf 630829)) (node (lf 128104984289447) (lf 3342701) (lf 128104984289447) (lf 128104984289447)) (lf 1581121) (lf 136903762043081)) (node (node (lf 118208171548823) (lf 210015244501054) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243495) (lf 119858042454056) (lf 4228243495) (lf 4228243495)) (lf 125908377247941) (lf 53332690001951)) (node (node (lf 981886983952621714) (lf 3178785) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 169328146415636) (lf 128657088397396) (lf 169328146415636) (lf 169328146415636)) (lf 120410282221763) (lf 15772442787)) (node (node (lf 1008911880453079196) (lf 3162439) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860077) (lf 114912858317001) (lf 1071986469458690250))) (node (node (node (lf 1812111379) (lf 132507192074449) (lf 1812111379) (lf 1812111379)) (node (lf 58827831894059) (lf 3506547) (lf 58827831894059) (lf 58827831894059)) (lf 106115557105825) (lf 9150593986187843141784)) (node (node (lf 1261025489527685140) (lf 3293443) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35737416622121) (lf 125356540198966) (lf 35737416622121) (lf 35737416622121)) (lf 118211393167559) (lf 140202833862871)) (node (node (lf 12684894365) (lf 3457321) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719529) (lf 1785946) (lf 106115288719529) (lf 106115288719529)) (lf 6241787981) (lf 125909316706469)) (node (node (lf 12013854883) (lf 3539279) (lf 12013854883) (lf 12013854883)) (lf 139101174472861) (lf 5704933395) (lf 62129722662989))) (node (node (node (lf 1220629) (lf 203416228479026) (lf 1220629) (lf 1220629)) (node (lf 1053944578930204834) (lf 3473789) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644392003) (lf 14899962058)) (node (node (lf 119307280490633) (lf 3293453) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607919) (lf 131953878499386) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614661) (lf 9371950412022486253726)) (node (node (lf 10805829783) (lf 3506485) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399019) (lf 136354743648356) (lf 34638710399019) (lf 34638710399019)) (lf 6376005711) (lf 132506789159081)) (node (node (lf 125905424130211) (lf 3539287) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148527) (lf 1531274456545656852) (lf 139104396091621)))) (node (node (node (node (lf 13020446866) (lf 69826438324271) (lf 13020446866) (lf 13020446866)) (node (lf 100067236446375) (lf 3228003) (lf 100067236446375) (lf 100067236446375)) (lf 105015911309471) (lf 122060287959238)) (node (node (lf 30238650343447) (lf 1711436585126035516) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992677) (lf 1245208) (lf 12684992677) (lf 12684992677)) (lf 11953868503918762827842) (lf 68725718556701)) (node (node (lf 120407194837147) (lf 3375385) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550856883) (lf 125357748158536) (lf 12550856883) (lf 12550856883)) (lf 8560262142083443753096) (lf 123709555343520)) (node (node (lf 10625756967207516225564) (lf 3375425) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 855787295844221082) (lf 1712209) (lf 13355929156955920744490))) (node (node (node (lf 1679533) (lf 62129856946257) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 3309935) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238779502624) (lf 136904298930389)) (node (node (lf 118209782145171) (lf 140203773386943) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702695) (lf 128654135607336) (lf 11879702695) (lf 11879702695)) (lf 1026937276964839618) (lf 69825364451415)) (node (node (lf 4093878299) (lf 3293473) (lf 4093878299) (lf 4093878299)) (node (lf 1396149973036711974) (lf 139652204838996) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 129206509461699) (lf 59930162520101)) (node (node (lf 2617548835) (lf 3375433) (lf 2617548835) (lf 2617548835)) (lf 8389140541) (lf 123709085556937) (lf 1071985919098699946))) (node (node (node (lf 3422740499) (lf 132507057856689) (lf 3422740499) (lf 3422740499)) (node (lf 102816082665643) (lf 3408249) (lf 102816082665643) (lf 102816082665643)) (lf 869299194305118368) (lf 52233044189259)) (node (node (lf 88520954929301) (lf 3449251) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695672361) (lf 136351656640566) (lf 62125695672361) (lf 62125695672361)) (lf 117661570236615) (lf 122610245099727)) (node (node (lf 2214846491) (lf 3244331) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297257) (lf 138553095848026) (lf 136901614297257) (lf 136901614297257)) (lf 7315628109) (lf 1062977070778040484)) (node (node (lf 8338730055520019054755) (lf 3162451) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022429847708) (lf 6107586627) (lf 68726792429645))) (node (node (node (lf 1946361877) (lf 3080313) (lf 1946361877) (lf 1946361877)) (node (lf 4094009387) (lf 3383707) (lf 4094009387) (lf 4094009387)) (lf 15235326147) (lf 122060489179290)) (node (node (lf 6789122479188201341064) (lf 3244303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607913) (lf 109964048269376) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906183) (lf 53332689952801)) (node (node (lf 12819095707) (lf 3424567) (lf 12819095707) (lf 12819095707)) (node (lf 34638576115755) (lf 1966192) (lf 34638576115755) (lf 34638576115755)) (lf 7449731147) (lf 1080992018976014504)) (node (node (lf 125355601207458) (lf 3490139) (lf 125355601207458) (lf 125355601207458)) (lf 69823216705567) (lf 14497259668) (lf 139104396091565)))) (node (node (node (node (lf 145140366901257) (lf 132507192090831) (lf 145140366901257) (lf 145140366901257)) (node (lf 10920688686960707141640) (lf 3457381) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 140200551833775) (lf 122060220711062)) (node (node (lf 47832446984211) (lf 16980476092) (lf 47832446984211) (lf 47832446984211)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 117111478853827) (lf 105181121531399715324264476)) (node (node (lf 102815008776339) (lf 3490073) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824083) (lf 136352864600136) (lf 12550824083) (lf 12550824083)) (lf 58829979623499) (lf 6778806307)) (node (node (lf 123705863954585) (lf 3506497) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 62127843434569) (lf 131407546245291))) (node (node (node (lf 647215) (lf 1657386792662171728) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 3441009) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1441187618913386528) (lf 136903762026649)) (node (node (lf 963870386017198226) (lf 140203706269886) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819226795) (lf 139649252048936) (lf 12819226795) (lf 12819226795)) (lf 47833655337027) (lf 69825364418639)) (node (node (lf 6241394717) (lf 3309861) (lf 6241394717) (lf 6241394717)) (node (lf 101717107957911) (lf 1753174) (lf 101717107957911) (lf 101717107957911)) (lf 1053955576194228418) (lf 1603340847750594596)) (node (node (lf 3422871587) (lf 3490121) (lf 3422871587) (lf 3422871587)) (lf 8389107741) (lf 1008921229322191048) (lf 62129722712141))) (node (node (node (lf 82814444134824463330082835) (lf 1085498367919587504) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167038635) (lf 3506553) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 52232909905947)) (node (node (lf 119307817394327) (lf 3383707) (lf 119307817394327) (lf 119307817394327)) (node (lf 11216124826914795126824) (lf 109963645616186) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 40136939708425) (lf 140202699612319)) (node (node (lf 2080595991) (lf 3178801) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184537) (lf 128657893703776) (lf 136902151184537) (lf 136902151184537)) (lf 15906480331) (lf 136905372803301)) (node (node (lf 3020202019) (lf 3424597) (lf 3020202019) (lf 3020202019)) (lf 35738356244527) (lf 51132995625029) (lf 139104396091627))) (node (node (node (lf 10182981046451145187346) (lf 3080313) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315267629) (lf 3506559) (lf 7315267629) (lf 7315267629)) (lf 1017924579749298371) (lf 53332555816989)) (node (node (lf 7969822190145161576584) (lf 3490067) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1080969475564880040) (lf 123158187999296) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 128107132035269) (lf 12986944728738600452128)) (node (node (lf 14966841503) (lf 3391803) (lf 14966841503) (lf 14966841503)) (node (lf 11584825526706189451290) (lf 131957099724906) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 100949364644900102929465414) (lf 1925227)) (node (node (lf 25841275035683) (lf 3342685) (lf 25841275035683) (lf 25841275035683)) (lf 96114251527134608856825886) (lf 1761367) (lf 9298240007368016167084)))) (node (node (node (node (lf 13423018121) (lf 140203773485263) (lf 13423018121) (lf 13423018121)) (node (lf 1333091880732491784) (lf 3391851) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 9371810785588751548574) (lf 119311441764505)) (node (node (lf 10256777044239291965458) (lf 2089087) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 7449485359) (lf 105564391079976) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 69825498701915)) (node (node (lf 837756402579759250) (lf 3244315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3422855189) (lf 119860995244116) (lf 3422855189) (lf 3422855189)) (lf 12175256455500821782594) (lf 15772459235)) (node (node (lf 123708011454621) (lf 3178821) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311931) (lf 62128917192781) (lf 131407411962059))) (node (node (node (lf 1695919) (lf 1657386792527724592) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 3359091) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389089) (lf 136903761928345)) (node (node (lf 18143619768341) (lf 3195139) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (lf 1468220762757857351) (lf 123710025195727)) (node (node (lf 10805813403) (lf 3309863) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552530070) (lf 138552827412566) (lf 855785096552530070) (lf 855785096552530070)) (lf 5167996997) (lf 130307766132963)) (node (node (lf 11476967587) (lf 3293515) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 1080987069898653896) (lf 59930565189677))) (node (node (node (lf 10403111059) (lf 1085497268139327664) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022243) (lf 3375485) (lf 129205167022243) (lf 129205167022243)) (lf 6644342851) (lf 12765570287955624935450)) (node (node (lf 88520954912905) (lf 3178765) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783085) (lf 123157785346106) (lf 106114751783085) (lf 106114751783085)) (lf 12101424440460528091144) (lf 8265145767599913156766)) (node (node (lf 6375596055) (lf 3375413) (lf 6375596055) (lf 6375596055)) (node (lf 1116998273120780440) (lf 139653010145376) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1062963875027697860) (lf 136904835899561)) (node (node (lf 6778331173) (lf 3359063) (lf 6778331173) (lf 6778331173)) (lf 35738356211743) (lf 1531274456545771588) (lf 130307900350669))) (node (node (node (lf 117108525703317) (lf 16711876792) (lf 117108525703317) (lf 117108525703317)) (node (lf 90673421238059478307651620) (lf 102264782405656) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55530236715075) (lf 68725718605901)) (node (node (lf 50031738724379) (lf 3227925) (lf 50031738724379) (lf 50031738724379)) (node (lf 483379) (lf 131954281152576) (lf 483379) (lf 483379)) (lf 128106595131529) (lf 123710025179297)) (node (node (lf 53328528793625) (lf 3178813) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399648939) (lf 136355548954736) (lf 103916399648939) (lf 103916399648939)) (lf 16040730831) (lf 59930565173323)) (node (node (lf 1324083581899038754) (lf 3375457) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 106115691405471) (lf 1540282755446358086) (lf 9298240007367613317292))))))
set_option maxRecDepth 524288 in
private def p2307645 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x243a6d0c7bb1115367e18288669b3b1c4c6cdc7b30e69135e30184d7019136660c1806f018d365e003893b117f297445f4bd7831210da460c8c1090a2f5a6cac18717872f0c01c4d9385fa0cc26c8c7bb1741363e0c083df086936360378324993701cc64d4d8b873210ca6c4c2ff07320c8a46fc8df0051361e34c870a9b0b0ebc6454b95972a29426c1c5c11b0301cc2f04d7f89161cd26bec5c100e622f662c8734917722f445d4d7b87a60e5c2284d798f7622226bbc86f00e635d652b8c5b0bc135ce1d7888c9ae301cc1924d6f8e6a2e5450a4d6d8f6a35ae4448c6798ce29826b4c039102223cc4fd8a2e9acf090c124865d0cb603fc081851d0a2e2eca6b2cc4d0e6d22a61ed88a89373296c4dc43cd88da155425743cb879a00ac1e54d6391ae29b45d24cef8b6633ba6b0c0610165318e1e38c629abf156c2ac874c9abb0d1c19e4d5b9ab61fc444a4d5b992222526acc19f0e11355e60085349aab22c445a840b1829354e5a986231669353e6a78b0d0c462c226a7c6270c722cca3f9c8950fe21fcc6a74d51912a1fbc3f68d4f806235361e388989a97004c06644ed8c2613b430b4d498b0a15e442e4d47903616ac42e4d21880e22d24b0cd2112c1351630f86149a871b143824d4197ea21ba69fc85f0566215269ec8cd14021bd269dc203047531a663485e2936b28ec4da4d398f621d3269bc69b0de934d625285f49a670fac6724d3198a2293a697c3e1114934b646b89df0bfd34ae4448d29988a297a693c62b1101349640a88b09a471ec441d4d2194c6250a68fc6a51a3b0f844534d1b986a17fa68cca5313c5345e53789de9a2b0b4c10f4d1380720fd4688c8f1145a262a687c71f10d533462b38cd093fb0b8c22548f593fa232e01c88cb11e934361d283749a17168437c4d0990d21ea2683c11d0cdd337666e85e69a0b27545318a009a0721942f14d018de2139267fc2fd064d33f634c88a699f711ac2654cf9823a0e5267bc7e90061252646a8948928b294c4a24cf5988a2842679cceb111933c6252874c99df1fa442f4ced83ea086a663c7ed198d33ae5c9896299d32e4c4eb4ca187f63282673c30f08220e3a672c6a5114d338e62289fe99c3333c4884cdf8576010266ec9d70df6336e4678a0299b319d437a4cd7999e264266ac6a919a71be4668c5691145333e5318960999b1a64665cc611145332635e86129427298c5094cc78fde00c24a0cbaf1281331652b89179412245a661c76310f5330625085ea997f25ac537898e997b233c528491b94b6246a65dca5114a6264a65cc993196f233c5288870996b229c2ba88a499671b640204cb18072041c476891d94ba2472657c30f077e0e3a656cca312bd32ae4398ca9988e229a653c5ff0ae6228a652c8091145328e46b8a6d114d3286187833e993f29b446b8a331071327640d85ad10b5326e2e085e299330e7c446494791a2251a64bc6cf192b14c43374c93893617aa648c7f30061323e1aa887c991b235c53688a2991721d44468c89949e321e5318a60990b188c43d4c838c3a2202640c61d10fd31d63118c7498ff189c43d4c7d975e257a63dc69f114d31e634c861298ef186463ac6c70c2531ce369861698e330b41914c6f91ae29b44524c6d91aa25a2635c81d008131a64ea8c67919a3196527887298c70f140184c61988e21ca62fc875149e298c4b0832698bb178c62dc8d313b531662f18a171476276262bc32718ab276c629ca0912cd314653189d4989f31144d74c4d97c22592625c87718932294623ca4d188b29bc5364c4394a2294c51b4c418cea223261fc62f10f524f6525893c987b0d2c43e4c3b86e625d646b89749873234c4db4c378fba225a61ac9e314a629ca619c8ef1357292c4d54c318b86178a617c61b0c2930b643a8bf397e62582615c92112a328b44a84c2985fe0e941914c2789161ce2612c63d10fd308e2e18866984318743094c1f85fa29b453988d7119e257c4c7896f064a10cc05f8330983b116c29f851f0922306e4dc8a5b133d30663a8874f0aba1fac0184c178ea21d3c2ae84a8982b16246044c1384be1eba608c7130f661e2a607c7130f761e22606c7130f762e843c48c0b94be28765378a1c98130afc0204c078a460102602c557050e00c2601c5570cd930062ab889497ff0e043344bfd849e0e425fdc415082601025fcc72310d52fde40d88b097eb284c5f9ca63149d2fc60398a8a97df0c8c5f6c1d10ea52fae20a86db11712fa61c78be782ee19a25f2c11d0cd12f8e39a8be191a2285a5efc09306612f4e5e989de97bb1b5c5edc6d500812f66466896106492f5e45f800697ab23344ea85e097a7235c4e94bd18ea61d343af81ec9763001c0f08bb0979f0f0c5d54bcd862a2f2e18b800e97931ea43d78293178f155c0184bc59042207c0204bc391da2f060148bbf918223825dec8bd00da22ee45d800697771c9429987ac97731c945dbc727001d2ed603680751767001c5d8c0291176296c46f4baf94de25aa5d6c0390b4623ac52d89c897571f943f18030975314c45d3c6d50ccd2e961f588a497471f145d0c3af11152e7e2458b0c973b130c29684769737001c01c88bf14ba23b25ccc8ed00712e5e0338064972b22245c9c8cf14c92e464338871147e29bc5264b8f88de11b43d34b8d815218525c5c1410061) (ReplayFast.packedGroup 6 0x298c530888a9e5f18fc4404f2d856a0e52795c5570ff53ca612f838c9e4f131430a4f2589321d32791c7b5164d3c861cb844c9cf30c5c73c4f1f82ca04fc0d24f1d83323c6e08d81789e331d9443e4f178ebe21f278ac7691c153c4e3b488809e23172458f4f0f8b6a2172786c8391e17222c784cc8714693c1e251874c99ef02241a14bc9872a0e340a18bc88fef1fac67b47f58fea00bc3fb4f0585aa3c0e01c88eb12ad269e52d89a69e031cdc39e8715091d3bfe18283eb06e93bf65d288a51df70f6c55d4ef9805a00ac3fc4ef791323bd6334866705263bce0a18c010061107e0b981771841107620f803b08393a365328a030d163a344464ef187e63bbe35c88a69ddb0ae41314eeb8d461be42b285fe9dd300b401783c89dcf13cc30a4ee5880a029419f4ee395ca0e7c57e4ee18ab616da76fc3051dbb0f541974edb94c6170c520ca4110cd3b6626a86f29daf079c3a74ed58082308e0b7866893b7170c2ef89db1846282452349699d9e25a47598ed3903a3b4620988b29d9f1b645fb4ecb85ca207442e4cb38db632ca4b4cebf12d222626f3c5c31bcd3afe3138cc29b3f1d5c3aa49699d7e206c40e8d9f0bee225414987e70fda210443d862b0c463b2c4b44ecd883222d2765c6d10cd23aee0a180309b3f0bfc17e8eba92d321b46cf896916c20e5c2458b4716aa2a3c2e1867100e6314c2ef4ec385160f2275fc8b111661b1c36c86db1d7a3afc43e887b0c56189c761834f08360ac442b885d0fda16da761cec906b53afe45988b10db21b6c75e86d10eae1d8c3b28ebf1d863b2620b80409d870e5c20d82b110b61ec43eb8ea71d823b0c763c2ff05fa2ae2761cb611d623b0c5928ec59bfe2c42761ceb115422a9c5f18aa29d8318742f74be389162f8c6114ebf909a225275ec40900813aee75d8eb380822fec7594ebb95723ae602084191d671b6c45a4969912a0e5c40e8d4f1506331c0398143064a3acc4b48b0b1336170c33889dd0bc13ade30e8b369d6b002c0068e709b3f2d846cf8b249d672f743344d9f902a367c758c71316d93abe0a1866c9b3f22547538eaf0be534f66cf8d3d1bd93abe44a87ed10821ec41cb8cc707863aba475ca5b11d52f8e5f18a449d5f11e45b88ae310f621f431982ff0956002c006846f10d60c641a78aad03be1cd462683229d5b19b45a34eab88da14da754cb4d0c662c2a753c149198d3a964338d3d0bfd28a652d8a289d4700e404d88f1145a242a750c2ff06453a7e3e487369d3b02fc6e84e9b85a620fa469c07311a629a274cc7c509163a5e4448e9599d2177a4ebca5313ad28fe2fe84e2919f233c4444a1594a62852489ca53122526de51f89b69d271e943374e9185fa3a2c6b94e8f94ca26ce52989b29d1b04d437a4e8b94ca25bc1984973933625ca744c3e118953a1e53988a49d0b35ec4524e838f4a0e52740c063023d39fe3e288889cfb0c3c4354e7b86a6112a73cc05f071d39de2d08e7583121bea739cc47114539c618c886a9cdf399c4ca4e6d900629b46ec4e6b94ea39a641e8e67947628e2732c5a109b934c64378d310bbd38f671e85fe9cc71d646784e618d3e332a629c9db18a60c9272fc4790bbd39761ed88a49cb71ecc6e44d1b9a36228a72cc0931bda0f846fc83309caf0bfc19248ef91de00e272ac80110b5394e67186f49ca30fac18288a71c9f38041984a079412281a726c7b51111392e605878a9c93125c3b54e478a662eec1c5866e9c8b1ec43a74e43874a2232720c7a710d20e3a71fca4f119b23345308d729c7b345c4ff4e3b919a29844444b9590e21f145ca4e39875e38ca71bc88d03be38d65358c6d064529b641b8a3394da29bc5194e339a522232718c8891c5f34a44514e2d8dea2234715cc87140138a61a880f694a329447034e2785fa0c8a712c0fb0cb9388e1e988b29c43019c70b4e1f87a620e470ec8011165386e0548d449c3310a437a4e1788f217c270acdf710d5384e3d083949c2329cc4514e0f90521e9a706c7b10e6930ce619803894a329444374e0b8c4e2202704c073064d381e2d086f29c0b0f8468e8e03865e3806539896f94a625ba6ffc1df064631346134dfd81520d2407b4d759aea21d26fdc39906e937e64f28a3f941225c246bc8d7147e219a6fbc00900161ca269ec9e114c629024eacd3d13a9336e0c488730dea294666d8a509beb0f4c45348d391a6276c6e84df383be0caa4efc093031218044ef88d713fe1bd26f8c1890de937be68b8a4c9bdb024c3004deb93a6024c46b89df0c01376e6ed83249bd30b4c41c4de78916177a6f2c80110b1378e2e085de9bc316846efc69b0de537760e1886a9bb7345c4af4dd99006228a6e2c7130f6637126ebc34f068137566a08c269ba70e5c44d4dd18b8217826e7c87717ea1cda6e6c5c1172137164018dc51145372e0c48d0a9b931c4c39b4a17985a0caa468c8d1142e1cda6e3cd7f091631624ccc72910d5235646a89989b8b29b446b8dc394221cda6e0c8031b7d233e53288cf142a1cda6dfc6a5114536f62e086850bc233a44484dbb972636826dcc30506612e4e5c98a149b6f168441b4db58b4220fa6d9c4890e6936c62e588ba9b5f1a643334dad812636ae1ea83309b531a144444da788f217ca6d2c7b11135368e2e285c7176525ae38987bd091a1cd2487c96b14de)) (q (ReplayFast.packedGroup 6 0x271c68b905d940e17fc82dd0530de541665538b4d03be21cc8118a4ea0af124482ac0071349414e23285650bbe13542a2903ca0a30bfc4e3504f86ae21fa826d0110209412e18090499186247a823c151009a04ac0825045890a12f2821c35110f9410638b9026a07f225444c83c7175540f6248899f134e12f281dc3ed07b6405281cc5ff0c0215ac26a86f313fe31144538fc3206f0fb47515035921223ba819c311041540c67e1902f938e29c2816c7b11129409638b87150bbe3744245806d204940ae0c59029919224b2813c56b204b12f400389aca0470bfc6288ccf138e0c9c75087150e2e01d403683a11176237c810c683203f12342ef501d96422c7c34d8b1ca0372a2c80a8a88a03322ec0809017924e062a80ac5c30ce21bcc37a8cd111ca24b40c5812b026619742f089d713d9404e1ed8cad1459404648e8b98a01f17243004a2d873228b2806d00d201e2d0c3578b32a01f1a7c3528b30a01b2d7c5a0869b16a1402e182832ea01309443d5500796b619d45a650058afa161c2865003801e11cc30a500187aa0e7c2184fff84be2f220bfc17f1ffb167c2cc8bc29ff72b9457e83d506e93fe627a84fb10b13fde04986049fb33f6454c4ff588da19b27f9cacb0f762b1a7f8c013043d3fbe5af867516a13fb60b581a49fd71fdc01884a70ea53fa615c82bd039d3f9e5678ae91f862e1a7f2c25f1f161ea27f1cf8b0f4d3f8601f85831fbf1ebc4f782609fbb161c2c184769fb705d405c4fd994fe3f0c53e45bd8afa16f27ebc58709a13f565ab867516913f1e77d8fc69fa70f6c1f58aba9df7229c7e18efa9f973f2c7e8cb7d0f762daa7e7cfc3159a37645654fcd82e2047a7e5cb7d1f8a2daa7e4ceb10f761cd27e3cad51a3a2ae27e2c7130e693ede7db8b770f762d927e1c3eb114d3f0601d88289f7f162c41486e180761b9236ec6e1007a1b727dec72510d53eee0ba80b49f7305d405d4fb78f6a1f145b14fb595662ba45298b669f67290c5634fb19512024c5614f37801a072c29a87ae93cb298c4f24caf893e003a537c0af067d298e1d2888a94bb0bcc14682810f51296e236849b148d294e1d287c51486292e675888a949300b408f4a478f4e27bc3ff4a458ea627ae0df89ea9487077c6144a41958e0d445464a3b8a6614ac25585ea93cb27944444a2d85fe077c1914a0f87aa10c2506c3110626003a504c71f093e27ee299847693e71d7444049ef8f4e0a1c3d749eb850607b24f4ccbf0861279656f867515b927464c88a351e6e10da4c6c3fb195d00a64c68028800f2634003490d931a243201cc9fb0071231e4fd88c6937f27ec4df492f93f624ba481c9fb1205239651688e4919328b446448c5945a231247cca4b11f1230e52588c2926b292c49a49099496242247fca4b11fd237652588dc8e3b297438e49cf94ba27ca4ddca5d1375253652e894c9267297449948fd94ba23f247bca5b11ed261e52d89869297296c4a5493994b624e2482ca5b120924965298924938f298c520446994c611a24e2ca6313d525de5318976933729bc4f4427f933609fa0b1c99b02c5015e4cd805692fb266c4be491993362462474ca0911d1270e50489ee933b28244f248f3947623ca433ca4910cd25565238866924b290c4334923948a219a38eca0d0e3923e6507871c8ba727442e948f7939e174a2bbc9c70aed23ce4e285768aa3270c2a84469933a11a213fc95504fd058e492816291e3248c0b1405791f2015a474c8f700ad00e6479803891cb23c401c402991d200a2471c8e3005123264728028800f232400348c7918e001a462c8c5000d230e461800698271c9c6094faf8e262f8a467c7c5119d38560318e149f2b1c7c7ca4f4386b23d0a647c75f191d3cd61ac8f349dcb0d247724fad8eba382a755c5551d553eae3af88809f5306242194fa7805e0f427d2c01b01ed3e8e29886668c8b1c2c38281a10c8928ce51988a49f43162c2be885c9f3f215c2bf885e9f3b14c42c64ce399c61be2511ca3b1445298653088729f37006c07c4f998f3a19b24b1ca5312c53dd65278a1f94c6287a476c13f089d23867bc880d007223b452e88e11eea1f0c3e080289f2f126423b4f958fbe1e9c2aa874c94c329845274f9382e20e3a7c8c5c916393e3e03480c69f1b206440b80409f171f643ed80309f131ec441c4f8784ea09cc1914f8584ae0e327c1c13b111923ae47580389f030a1c1314f7f8d8e22d27bec58f0df13dee27184e508b2124a7bcc68b1eef0edc4464f75911622241db83b50d1200a27b9c2ab05520cba7b8c3f31edf1aac4534f6d80de0edc1924f6b82760c92473c02913f6239a7b4c6af1ecf17242ff4f6590c21cd27b1c7b511153d8633a8b1e9ebf1c0c42f4f5d90ae156c42e4a6d8b4229b46df4f5b858608fa51cca39147628127accc8713c13d5e1df88989eab18ac43f4f0b9e1620da7a9cdd91a5239327a8c6891111344668880389e9f236c45fc8bf000d3d3633a8e4c977f0b540148bbf12b13426684838c9e9700a424788e31347292c4d14f49853a0a6c1974f4780ce0c927a2c8651bd9268652e89a09e871da479749e394a6278c3004f418f662c9a79fc05b0282021279ec01b01dd3cee0e381c507193ce6434871f0e46098c1c64f378de220fa79ac01b0c7e03da799c67511113cc6694888a94c3) (ReplayFast.packedGroup 6 0x44060ef8ccf064643fe1cb8898a1572d8485582ff0d321a7c5a78b4d1692187443f8c21207e022457a83db145a0e644af8ccf175e26441988fa915860d4454450ab96e6404c85550918f7a0bfc5ba89d10baa23e455a8aab154e2abc34f903f153e0f6c1cc88a714e629c453c896312de32f44bb88d506ea0dcc7d480ff020629ec30f909114f60e6417f887f06a210c47508325153609cc7a481d900ee09344a889008f7b1ef45564e6d8f66168473650fd90e2311c7e147bd96ea274447c87bd16e523de30e887a8f7b1ef45b081df0e2623dc4b28be10e7211e45b890fb8c3a17aa47bc2ff064e019c7608b708f7b0bfc2ea85f721f61a7c5a2871303be21c45278a13199e271c39b873906460c9c02587bd0f7e11741d188f711bd43ee4388a4d188a229c6ec83db10e2293c6678a1321f60bfc38981df0e6e0c8c6e9c7b11ba543ee5b28d5115f138865098ccf0e72388419349d193a22d5287cc61f21ef02a430949d193a22dd487ac69f168d43ce38c85cf138d27464e88b74a1e30e6419250398c3e17aa4e8d03913a22dca877c67321db166c37950e582f611424e8d0e521462742875c7510e9a0a440f650e98fce2152873cd5f0b6d274657d8d5113a143961ed90e3a146229a870cab321722dfa86fc0a9067d43761d090db83b60c8a838c6771782076c83850d9843e08740d78200a07323e481c8b72a1af0b4c5eb5039a0722dd486acb4721a71a7c5aa50d18ba2173c0808b9aa07340e45ba50cf85a620f281cc2ff0c3a21ec3ab89d114e6258c81c505f96ee1684589505d9372237a82dc757216a16845b750398c3a21ec76085eb00ce1d246e9832493a3229c1ed90ab1bb22dba47cc9d111f240e281dc5c114e629dc4eb8d1920ba249281cc72b201a40e481d8b8716be2d04597905f16a140ee81c900d20b62c7459e8b311666170c3388873149e293452b8c51138a311450385e10cba229c03981012075416e806903920b5433668285de9a5b34b452650cb940e1bca82dcb4716aa0bfc39590cb0b9229cc53b89d71a3232f44928a070bfe21bc595867120b5432e45383ef07da0f6c2e48b71164a21bc3388a571aee281c80a5039a0722dd284fc97913da359c1b95039966e403481c8b47213e2d52864c3a111bd431e3ee8894a13f403484f50c595024304578509fa13e267453b90c4a13f172439585ff05fe2c94338909f218b229c7e183db159230f457d5039a0722d1a861cc35114540e681c8b54a18301cc33885e0a13f29cc53b89d7124a281c82d50398b921d5c59290b516de19c47038a031402275c68c89c50bc2177c32e865b00e601b4080903891f3274447c909f16e542fe46a8a78a13f2dd484f8b54a17b1d5c3a750bba10a2b0285cc2d3086142de1ab8a8ea16b1d7458850b386ae220a84fd00d166e427c5a350b194e629c453c896312ee2354857c32506ea3ea4219812b008e053c083807711fe247a856c3eb0661427e84f8aaca15329c4451509f8b920bfc2ea909f07b60e646728a7314e229e44b18d19124a25dc46a8ea1064a17fc30083751f52074c022846501fe41ba84fd0ab21522bec84f8d5116dd427e2e48dd9100629cc5388a7514ee258c68c89c51cce281c2ff84b3215e427c5888633094a42b284fc71b0e32172484f50af8e361c642e4875d1622427e2d084b9106e427c3bf81030cc542b6441850b06ae0072854c5c905fe271c53890a92157419c57d50a99bb22dbc831cd5115f523e64e8872b201a418c5a78b5d170a2cfc55a8b890b920bfc4398a4f149a333c4e289c7188a23e2831d06316e9429e58d90a585a636d284fc007117626b425e8e070cee19cc83881db11bd418e59b8aad201a427c83190a394e6426e65e908ca0cb127c23b5063a1362714667872b16e22d1c45383db07da0fbc451886111f22bdc81f8b570e321c6c3c2880d0cc623bc08188c291f3229c1f683ef114621844398a4d1a2e17fc30084650ae6419447781d320c623e2850c5c91721427e17f909b138e42762e48b46a137293c84649d193a22d8284cc2c91079418e461878520c5425e1d1909587de424e1f68bc2a12321bc559508f90d20cfa846c87116e1422e81f8b7893a340344e88b36a11302fc37a49d193a22d1a843c305205d421643f834b06a22a024e8c9d116a9420e31b908186a221fa83fc089067d41ce0818bb293a32744556506d9bb22ac24e8c9d105fe172483688d7138e284453888a720e541b65b9871320fe41b45be8a2d0732333c44a89910fae10c41698b82a0ff077c6728a7320fb258c834507b920e026a83cc637209d41de81f8a9093a3077c17f85c913a2235c4aa89c71d4a28444af899d138629c4300906520e72e240ef9072a0eb23fc4715073a05a1cda832c15d07da228c2b988eb20e2419432e50718cee19cc46f83a11d4127465b989d1199e41aa837c077117623ea836cb7d207e2c12835c1df20d322641cb8ea0a0cf40fc5b6506586d23a82831c04d0cc5274638987170e2a17244f08a0114e217fc300815d13a21bcc2b2906316fa40fc5828a2d07ae257c5cc899b117e013432e506387da228c83080391c0e28bc408506187da228c2b98c3309792746389906116fa40fc44a8899160a1ec43eb839717060b4c4e85061a0263ac481f8afaa0bf0bfc2e0867110e6293c5268a5718a2))) (q (q (ReplayFast.packedGroup 6 0x29c44bb8a7911aa0b344b1911920d229d473381df15f222543d887e715fe3ff441b512d95e62a043159084a257192c55688a314e629c44bb8a7911aa0b344b1911905fe22641cb832506ea01b403981071242246c493818b14ee281c46486830de944a681586f492a329d47338950a24f189c28749518f62331c3f98b65107220dc1648ffc859b258c88c82ff07b60e642188ea1064a0dd41b982c7059a074c0368107123e24844a8824d2246230a892c75710f9448e2e28719124944860398fa919ae0c9288fc72704aa1ea288ec5c10c01446e1cc81810865446617f83a321bb01d41924dc5800e43746e28b72a22f05ac2285115864a04b41ba511380260872888c78b0a861e42886c91d129a09341bb8047020d42de4a68b989def004c2724dc586ca371455b8b2f170e226444a8ef5072e0a4c8878b6b0fe61f7485b83c89b8b3bdc6e250af8f8e167c41b506d83161bda77bd06d112a42bc84586991ded422e8368899072e0d9445383db221a422c88787f3207e35445b18dd916c9443e0ef8c2d1d41422e8458d511bb22dfa886c899112a0a4c3d88b0107923bd40a181490cda17cc2c184791d5621cc3ee8a4f15f2284c885c1df0e7942be44c83970c9629cc8578963196e2c0475087f303be2d9a836cab318c241b27f3c3c718c630042ae866d1fce17ca836cef50d32229c1ed8a9f207e35448368aaea1bb001c86e8b72a15f29e446a8a7112ee29cc4b182ff07b60e6485750f58dea1be42a3802913ee1a5286ec36521ba3abc59750dda1ba37165518dc521d31a6477a4cb1854a32c2858c07711fe23ba77ac8991dea22526e2c2ff0c96371459187f315e20f6c1cc90b1114d37160ef901315e235445948dc5222143761b28eaf913222541498ef71d5e1f743f88031216f050c0a4866d0be6424e2c18eaaa02b09fc1ba4eaf913222541498ef71d5e05240188c010cda3f9e02d8fcc9d5f0a4c2f785f30c661574255803108da3aba47cc7150a411ef62e18873149e293462889c5188a177c32e865b114e228c080853f0ade424a003c00716a9176e4018ba484ff25f453c400796ea0bfc3de88f9155a001c13f869f0d561aa458f8b4f0bb62d144398a4f14aa293452b8c51199e287c4a38c45140e3f9c5cc88ef11d6249c4ab9015138e406c82c8d810bbe178422f807500da2f04461854503661bec6c4818aa0b31a1c3418bc0a0370bfc86e501591ba2c7c17f88610b8a171c46181d31b120c9c750807500e617641d0818b17821bec2c7859b0a7a167c585801716960b643ac8217218e43a40da8b4910021e4213fcb2510e6293452b8c45140e09fc5a345db90e6293c6678a1310da0bfc0ef905906d30c9c162c8610bb61ce213fc8a707b60fb41f783692029001e13f8b2d169e2e1434f8007114e3f0c1ed836915a22c0c54b834b1ea9001e34f86710b860bfc5398a7114ee29e44eb8925138a281c46a8d810cb6197454b80ff02060404315800716d221ec85b875707b60e6421882d3170109fe13f90f505893f9e1f688a5101e431c5a44915936a245262bcc4d064d0b165a388a3114e0f6c1f683ef07a60bfc1b28c5716563f9c58085c30ce20da454a80a906920cfc1a183110626003c80d8629202a2c5c5018a0113ae24944e285df0cb6122c3c282c516cd406e30a861309921b8c01d820a98af228c45383db07da0fbc17f8365164a170c3388c5706d242dc3158a8d2036431c5018a0115223f6649289c50f0a196a1b4c6710b860bfc0398d8113a627744cd8c6d0cba0da41924c5783be315c31586271206406c5418a030916275c2ef4c5790fe240c8428fd906ae3f1a481c07318ae360213fca77140e29c44e28a7313ae0bfc4818b2b169a170c338869f124a360432e865b01fe040c080800716ce09fc162d0c716f109fe2338a71138a29e46b3871b0a2e146c3bf88bf1176237c5cc83a103b60b1413f400788ce404c3898717117e001c49489c103161bdc29e85630a41240e87a8903168d408e2e285c71175290634190ec920729cc4eb90231482240c88585c30ce2360485b862b1522431c54650b7a16e21fa885cb23218e2c9a481ca7911aa29c44e2897714e6258c17f83db07323ea41ba8ea1064a0dcc21880ff0206074c0ed82c7049a254c4a7890311ce01dc33985c30cb6249480cc467118529065209018a18b381c549501994e6275c53882ff21e629dc50389c5164a170c33889250cba360437a871b01fe040c80c4a4194f2235453889c512ee29cc4b7896305fe0f6c1cc8fa906e610c475082d3042a0cbc520862b150a170c3388d66948321ec43f8a410eae2dba811d0132216077c53989631d420e5c8868a7313ae29c4430910f0c5643148119111a07e2c9a887ca7312c60bfc193887f164a01cc85bd0b715f544365398a151b4a1cda885ca7105fe1c4c884c9c7220f170c59250ab815203ca3dec7bd16a9424634c8089184141c687989c713a3174446147bd96ea274447c87bd212242ac8388b69168a2d8c34f903f15f244061ed8caaa0e321c45278ccf145a41c434f8b4f169240fc57a507183be0bfc4388a4f199e28b452b8a07149a311452a8947114e0f4c1f783ed22022d3c581910705fe0c8c1cb861f0c362a5c58c8ff1058611440bd8cd50df21bd45cc88eb0b3641c2883cccf220b0c9c881c0670bdd) (ReplayFast.packedGroup 6 0xe944b18ea103a6406c4a288e5007223bc5cc892d127e257446e8bc103161a2437d8ffd0b360b6400b91bc92f70e944b18ea103a60bfc192901b07b60fb41f78e431ef2222c34491a911be2f04464894b125224040c58077009623ac49286a912160ddc4bd897d140e29e4669490b8f02093210bc64b12f2280c5328a73213625944af896717c2251c48b919f1c861a241d2888b1ef2192c48588a31a2e0e944458e430d123de41f683eb07de192c4708f8f19a215cc40486f9164a2b241ed83ed07d60fbc1d2821703b609dc8a78b370c0a030c10f514f8c3a21fc1a58afa842f0bfc46f88e711c6246c49c895d144a0b643e981df229e2cdc30285ff011a030c2e58107042e230c0da8376a29f18742f58479043246ac39c4f8f87da0fbc4728b991242472a485c3ed07d60fbc17f86a90d4a1bb44728b991242242c5e0827106ee041c8a78f8ea33f192c84d895f14ca390c34483a511163de4539897907b60fb41f791a12392467c45191cb9c861a241d2888b1ef20fb41f782ff1782238413887d106ee041c02a800100061c7446b51c987da0fbc17f83a50d321aa45cc8bc104e245041bb51c7957e2a148c88b1ca13729948db44df89be426c53251c5894a1d528e1c80d0499470616c91bd8402087226fce431ef21a248de89631366346465e84dea37f17bc59544df85fe406c4648901074a0c940338bc114860fb41f7887316562d9c5cc86a90bde17cc23c84a5162e16548df8069002646cc25a84dea37f2cac03b8a950096011430f8601167946f632591b7237731b452c908ca373283443551b794e625e472186891ef20fb41f782ff074a3a8480d91a903a62f0447383771732254c354824d11c2228a8dac4a50bd546ce750901b2363074c5d951af8b9a013430051ad893e17aa8d5c1b9040146a617f901b064a232402391a79242041a8d2c001000a174a8cfca73140624a48cf8b98a34730b480d51a194e6280c490891b11ca249c354919f99a2062c37c5179a2f22dd28cac1530de945e60039179232a2d528cec8e712a609323c3c2ff14ca297c4b1892512ea0dd41b981bb0f0e093401181db020e01b4194518f85fe0e948cc8cb514e629c44b18c8712ee446480d8e4306ea1a348c7919b9236237a8ccc2ff074a239447589212332390c445868d0d1e237c61dd01b04e230ec4af519985fe299452f896312ea463c1ba51978f0e09328cac6851c86297c62288a70d521aac45283a505fe25d41b982a506ea29944b189d70c9646144728b991242041c03a83290bc206c48b4519380ea0ca28c8c62b21ed463e17f9119064a01b408351858b8e01b42f05179800e46148bc8b54994f1adc653518b8ae617fa8bcc3a50d0a390c5328a5f14d2275c4b18d19140e45ec1ed8a9f07d60fb41f782ff1d424464192806d00e629ec622918b03b207848bc518d8b8231e4300518ba3161a942e086f30bfe414c46b518ba17618ac59b512da10a42ec8968fd2a10b421453e50bba26642ea8c2d18515522acc8c4c685230f319c721518587da0fbc325917b16b6460e438918185fe0e945278a4d190e333c4bb8e431116406c7509119064a153c0e9806d0bb2237c47188c311ae246c4a58719020e45fe1268376a2fb1bd445186f302f615a4227845311d60a2c49383cf0252062a8bdc6851c8629a45038a5f188a29944b189d707da0fbc17f83a51d42446480d832503a601b48bcc48120fb1aa483e448191d612045cc4fe7912a22647f38ef4a2ef01c4066448191be120445f51758e2e1c5445f51738d4a4472003c00716a945c66e8916f8a96178a8b6cb5910062d5a003c00716e545ae82c8d8122d317142e388bea29f013404f4d0192ce245c62d8965136a2f8403980130916453c6808d4aa2cf11e43a851658e3e1d3a81bc8eb173223bc46188df20b212026e2c1c504c131e61f79036859b25b45388331114e022463c40079b8a001c1668b74a2c70e6489051618c7e41a28afc5c11681457658283d515a5456e6298dd09b87235c6e151598c5642028abc8cb11de26b4484809b00da12f48aac48b0bc5454e46e8016a2a30cc4567514f8916177c4308c26a29b0a7c1548218a28b21cc5278c512289452e22f89c6a29303ec1ba514791d62e6446f9059091a179a8a2c8eb11de2e6446f90590902230c89ec5c700da35d2240c5c50902177a89dccbd12f140d61988f73206a027283eccd10de52546891824c859b2ab44a882cd20fa225489d88950f6222641cb8ea112ca2f8481f8eb10e6d41f65568951059a0bfc89e8699114241f44bc8899072e450e1ba914181f619a289ecaad059a41f4539913ea1d3122c39e42cd83be44f416690e9227d30ae0838c2b049944fe453912b87b62bea166c1df227a0b341f786ab225544f644a913b9a9a1fcc6a88bab22732d944018b62859b192c53c88d514e225dc53982cd15f544de3898b38a26b0d5c1a58a7ca26301cc24585e6a0d31d7443d4951a1d22ab44518a7312c6406c4a8913120d144ce1ab8f54a2630fbc451912b03be44be3f98b60a257074c0ef8a7911aa446c53989632036446417f8a77140e29c44bb8af9112a1f743f3889915fa2bfc1cb9123064a0dd4036814f1186238c341859f0ded254655688a314e6258c88c912b225e41a445181df112a22641e38950a25f0fb432588a314e6)) (q (ReplayFast.packedGroup 6 0x2a43158e28a4d7119425e52698b4220f2933c311001d49964cd89fea4c7363480d8bc0a4c30f6c92fc399217149761ed88a6a4b7369441c52599f9a19b292bc6990cd144b617f83a12259495631991b4a4a73b0490a8668a4a3160429b5229a452199a927c7d50e99493647f8076a49727ac3d652498d0e01d46e8524789321dca922c31310d5490e4a5824ca45b19dc91652419782237c5cc88bb10121464479523f96f21c4c5b3418b8dea1bcc0a8818b0b3e40a291ec3db24770e647d452398b42381c09b86f8a46f16743db8836a46b0c44919c72710d548c60098d4b019601a404f522f86222fe2916c0ff0cb9150632e85410cc548ae00984e0a45305c433652278dea41f4912c18b2447239449652218026475290fc54b0de548761898311243714cc0075219811a22fc2e589c708ca17fa90bc209067948560a0805b0101484e0a085f2a42325dc4c8520f8226003a906cc631135482e5d5889a9ed70bfc7b54cb185fe0c941ba837300da056c6585203a3ba480c2a38bc0a4130fb41f583ef18a2477463c848111de23945e08005135627e435d85c10c06177c24384bc9ed70e8c7b552079ffa1be2902d0591731480e45091dd106e48062a78bc0a3ff2e648fec94d049947ee2388581099547e61268378a3ef074c19351f58fba1d4a6c6c2ff074636328f9c2ff22c547c61bb91ef84821ea28f6d0f7152947ae4398bf3223147a61d3888b04e20dca84cc80b213147761f783ed17314756668857309c542b618290aca39301f40a551b7914e0fb41f7888d11121bcc83e83a70a922f0a8becbbb001d45ee31a91b4a137154c2db5017873e3ea2807c57318f1001e0038b749ec3144c32d4ea99636381c5c14515990e390a10bc6851ec1001e10b82ff000e0e9428a8aa9154e19d434f91e51c860fbc1f583ed07b6299452f8a6915362a7c4b18d19197a266c6228a071d420c94451887315660d2c7548aa3210621fc53d861d0dea2a9405f900e9d53170c03689250cb606cc8f045158a2a2d524f2c97723a9258633d91868a2b085c003851523ca2d1a28ad17b06ca0fbc1f583ed07b645f4436851512ca31b44da8a6b13ca390c7bc854f0cea2b0c57a908306962a2443f861d1d522cc400989611782477228ad17b22fa0f6c1f683ef05fe0e94750901b064a074c28a86750d3e390c52f8a691336311450391c91c8629a45038a5f188a41f437a88eb0266405a28ac3eb0baa2b0c84d90830a2a2a228bec3db07da0fac1f783d305fe0e944428365236e19d47218a6514be29a44b18cbd133631145038ea120360c940e9887122fa47268e480690d3e41f43798b99178222fc29e85cf0cb545f65808acf0d3e2a541a4917ca3cf0d2486f51b7969a319c6168cb7236d45ee17f83a522f6479458f86851c86297c4ba8c4506e622944538cb5054a1aac8cc51e58cea1a7c72191e39a52229a8bdd17b1649417682e8520a3c315bc2338b9aa3bf055c0268106842f085c5ba51dd9732165425c84e2a3b705740a980caa3b305843518b98a3af05648d451d5808e012c1bb89c70546242a10bc21716a9474e17f83a51c86222c2a78c3b239a04c409d837523a30c944b18978a39f0bfc1d28e431116153c4b091cd026e04ec7b68ce10199473634891cb919227d24b0c1db203609dc4b0821ea38f04ec8bccc2d064944562a7869113ee468c0144217a2f2001c10b91151559470e2018040a22b470c17f83a52229470e32582ff074a470c5328a5f12c625d4622832506ea229c02386ab020e247c47f91c700ed470e32582ff074a390c44586891876470c4538a7314e229dc489896312ee281c750832506ea0dcc5e088df1192074c02391a91396252c4808033006a055c0a78077049a1ed437c80cb0026169288acf7914ca297c4b18975222947267bc8ceb1ed9471e35486ab05fe0e948e18a6514be258c4ba8c45064a0dd41b988a500d232c28e1c6a90d560bfc1d28e4311161a2461d8bc111ce2e6451291c3114a29cc538896312ee46a41ba51c385fe0e9440782a510160dcc3e9897912c6290a61dc2ff187541d683a8076842f085c55651c194d2281c37a50ed8d1243b27e4c7771f91137e30f84dea37b18142ff80510135085e8bc8217000d46ae02285cd0c01453e5e0914f173146863ab8c3ca33f1c7c3a9512d83b60ca24bdc5950df1137e054833f1a8a0c4418985eb08d6003a10bc21709bd1e0e1a5887e842f192c10b897b0a2b0e9417f8963064a01a47b68ea103a6406c4a283ed07de1e0c5338a5f14d2288c4ba8c45140e1454451912d2352237c1bb894b238623aa896c3db07da0fac1f7868920fa1bd43798039018a3ff449f895d238114561f683ef05fe0e9435488a111de2e644618bc1221a14543e087190f111e0e1d282ff12c60c940348f6d00ce290c80d8ea107b60fb41f583ef1c86222c34491a911be239c8d988eb144a1aa43c1837712fa29e445188e110121f4a3c1c9631eda1a2446f88eb0d52252c0e9890b049a249447087830b96118c4518a7511e616546698ec1166d334e55f8af116462c74583834b1f5925ee4b183a505fe0c941ed83eb0c9625ec5348a0719a61a2c09986f50d321a948e3912d0c3a18dc5434cd392f629a45038a5f188a258c80d83db07da0fac1f78cd3229f1aa483e8cd10d123e3e81586f899a7) (q (ReplayFast.packedGroup 6 0x27e6733883686431a640108871149e29545268c51199e26d4622832121161fcc8b78803114a2e941f79203166a2b1c5de8d59161e27e45914d598c3235642f78613015e0202901c871149e287c8878367182145be3f9916e93f3406c374911913f233442b8920909ba004c2458a8d166a2ef4563516fa5fa4b92845c3ed20cf202c4524c918fe23242190c871149e333c80d8a4d188a345c52a8e6714261ba41b286b70d5e1fcc19090671006229491b908b1fce4b7c8b7909789163672845cb45212e443a833c8710fe61abc5278a130dd20d941909067207e2d8c8458b26a2df333c88c86b718a245bc90152df90e2293462288a507a62e945278ccf14262c8c55f910f25be0e5c8abca85225706841a4844ea117443c24583971b4a442a833cfe7207e2d22190c6af10e2293c66782ff06ca2c2c5878fe703be2c1c1938073064141860d086310e11356e61c89668bf7001c5b880211ab640fc2fd4dfd890e13722fdc871149a31144518809114e0fb41f78dd91f86293c52b89171a2e29544da8947084e1ba45898b391f9e2ef45cc88eb11de2a4449389090bf5356e4388a4d188a228c4048dd91a2e293c6ad8dfd10e2293462288a31012229c1f683ef1f86345c5278ccf18a2284c17f8b250b82418488e85ff096e2d8496f91569bfb229c1f683ef05fe333c84592e5207e077c5a483270b922e648d59175138d356e4388a4d188a37649774bbd834218946fe42c5800e0b1489592ec858b419c5b78b7116e621c45278ccf05fe284c0038d5b0fe62d840ef92f5064e0b145de89c69ab74bf45b086991ab62c925dec7150e2e2ef2190c871149e333c80d8a4d188a345c52a8e6724060c8497fc80311490c8635786b70d7221c45278ccf203629346228d1714aa251c733897718a2480c452880b06414bf687f910e9ab718b46ac8d5aa5f7087c10d829b05b1419e5b7906716e54be635e8708a0cf419c5b852f78b4600a44e64bbd85fe406c88c8327177a237a97ac48d0f8e442a833c871149a31146ec9066a5df2db461b83c71ab5418645383ef0b82418296fcd8d05fe406c8ee92df212945be59180731b0617048b79094a5cb40fc5b150618bfe271c2329060a4db4bb4977926d16020f6c972526d90e2296446a926c93f323945cc89f90d76170c5e0848725e719e42ef52f182b647f2977c2ff16fe2bfc1ed839910e2293c5268ccf12ee311480d8d89064a0dd41b98cb5114a074c0ad8047025a0a9401c88e5173222fc4a98921049a43cc08352eda5ce4bae57d92e987b6497c85f88a6a5cf2dfc8808afea46318c433387070a6214ac2dc520999a215c42714a3f9b1a004c80d86b90d6e4824452880b11ca2e644969263031e167451f80caa413228484a859d106e153477b45fb999e0bfc0098d8d24c6063c2ce80cb2462138c90c85fb03a6271c0dc821aa2574824895908d14b223548a9d25f15f50c86477915306414b968708399252b264c4c8898f12c625dc622901b1d420dd494a8372a5c728b45a2520985fe1ba45bf8aff07b60e649048871149e293452c8ccf12ee311446a832506ea0dcc65a88a5086604cc0ad82a5244548265bf8aff0732443c5b282ff10e2293c66783251ae2019c59491f98c5a34d28b8c1b504990c865cc894d123a406c17f85c1223232c446b8bc122e20bfc190806d0436041c0dc91f8a4071abc35b8ccf18a24464901918524114b8631691b4a1c32c041cc90e0a5bf077c3e383270e6e01a48ba4e6b90160b2473552dda5a64b6446f92db8d121f2c44452d98d160ea444652178622485a96bc2cf107d4b565018e8d21da237a969c3a725a31f344454e9d9a32275c74e911ca59f38ac44452cd91d623bc4ab893d25924362965c27b11154b2616c8277074e222a963c3ed07de232c84a8a31074e2044962c7c3111539ae73588a4a587026c30052c1831210d295fc62921ed4af62f592bb88da26862aa84aa83bb26845e081dd1e014ae690a85f2a56f0f6c7d451c1a382390a95ac4b70bfd4ace46e88e2a563062403b52af8b3e153441b52ad81f60dda955c71911854aa625b9286a54f061c09d86f4a54b129495052a380ce17ca950c61b0bd54a7e022809ca53b187c2f75223a4460632485c1bb1215474617f86511d820dd403391d0a537168c41d518d85fe0e946b883eb0d1a1a3c84a912d00da463294cc63f13e5475e4738953074a0bfc8eb527b874a257c6368c4514d6228c721888b10121a34347927aa52f0fb41f791dd212a48dc88644b587da0fbc1d282ff24c63db4614832523ba473447181d300d2165c46184b524814a5665a88a503a6056c15291fd9732200c8fe529385aa20fa8c9c5a115411e1e17f8a5f12ea0dcc152837514ca258c01c88e51732254c49087870b8e45a408381d323254a463a787530eba12a2947cd71251b33ac721528b99d60c92944c685164949de91286f4a3af30a48eb9276a50f172c2ff5285988a0dd41b988a51016200c01c88e512a624849428107004604b412681d306514a160008047225a0932941ca732503258c192527f95822ce459a871f10d60c4c188800f195e29145dd527d8cea2d1a93dc7cd212949e67218e2b0de54676405919c9e8f3d1c2f7527786ee074c12652758c6e2a3a504ca0924e71c7c8dc527186a2349a937c5c10bfd49b69308afa9c53) (ReplayFast.packedGroup 6 0x2a540d0919d02b61ae40af8375167a25e4855896f22a146761d282ff231e46a480a908aa3330e9417f8975188a0dd48458cb502b646628bfc7c5106d3ed6735900f074a0bfc1b28fb522fe257c636897514d6390c44592d30f961ed48ce8b4d0d6646328cecb7907b62c041f58acf07da1a648ce868f2482237c35b894b167a332430786670cd202bc23880fb001e0ddc0d6824ca33b2cac8df8669236a48540d09230a2ff403c1ed8b0107d62b3c4508699074a0bfc3748c29064a074c033917f14ce297c733919d0d661abc8ee8b3d23da2cac6b891eaa3db43e454a85f124c612943e58b170b3a20da8cec97505fe0c94033901b07b62c041f58acf07da0fbc2f78b2b1ae244640368a95034242ac59e86b70b82477446b910d0e3222fa8bfd01b07d62b3c34c83a505fe390c4458f6b0f96232484a89f50d661adc3488b3d1ae247b2807c3a505fe21c45278a4d190e333c4bb8c451c86222c969832321163dac3e587b503a6403c1b9919d1149403e7b582ff074a237c8eb894b0ca245fa735c3a505fe1ba45bf910f10e2468c5278a4d190e333c4bb8c451c86222c7b5854f11ce28943e989e318f30dcc3be88a493c7293c6438e43074a222c2a78ccf1ed60fbc1f690950d66460488a4513858a0e9417f80070dd24b9c80793050a2639aa38ed27b0b820fac4518dd910121c74896806d14ca31e44f14513a60e0e9417f91f118520c940e985130c5a18643188b17167a2a540098e8f1012165c25c88a3189e138a747c3ed07de477423dc47b11dd144e1d282ff1656144c6b88b3d0c4a2a5223dc3a50c5a18c458b8a9500d2498c46187cb0b3a11ec4458e8f1ded4c1e1d28871234647c45278a4d190e3114721888b114e228c8458f6b0f960fbc4048bc2a60b0e945bf910f10e2468c5278a4d190e333c6228e431116229c4518f6b0a9e4254473880d144a1f4a973d2e725d247c45808871149a31144539305114547ae54a81a121551ef61f683ef234621c48f591810cf61ef2807c2c5074a0bfc00386e9201e4c1c735c8a714e629c44a28963190e25dc721888b25a60dcc1ba87cb0f6a04c417f83a518520c940e98bc111be23244e5894b120209340198037059239ac15091a90b46087433d801325c94c26262800ea60f0fb41d282ff23e20c9480d8067260e29cc5388cbd190e25dc4388e4311163dac3e587b523ae19ec8df5307a3e2228c5b893059012406c1d28871149e321c721888b1ed61f2c84a52c38b8201b4961512d9c864b4c920471da3ba0e9417f912d0652074c0ef92411c8629944eb89250bca117c38e52418d1e1a3484a518d8cfe1a0484a4513a31a17242898a7314e232f464388711c8619ec59545139146202461481d320360bfc1d2832514a64774920887116564464036867b212a22fc721851325d7297c4cd865aa483228c40491dd129a37641f683ef05fe0e941928a4f14aa321c4e38e4311161c742328f6b0cfe20bc4f29240a31b0fb480d83a5231a29cc5388cbd190e25dc4388e4311162cac347868d0f6a475a696c8710b8234b28c6c8a3101237641f683ef1852074c80d82ff074a0c948ee92eb13c2293c4388b2b223246348868e43260725f453552eb85fe0e941928c8712ee390c7b5910ca3e30e9417f836512be31b44ba8c4514d6296445388a31bb2390c44592d310e220044048b790f621f2c7da871f212a04c48f852e5820603fc03b500f96fe403c59d9295165230b41d282ff064a35c40338a93034242ac87e8acca1570d2485552c7985a3d1a807c3a505fe4a5459485c110e2293c5268ccf1a2e31141928d71223a46ac2ff88a71f86403c4515295985a0e9417f8f46a50b17244388a4f149a321c68b8c451c8617fc451813b0cfe12e496342c5858a2ab24e7cc5b12a90c861658430858b0b1417f8007252a273c9428b8116060f6c1cc8320a50b1a6417f836516de4b9431e862f0c4618e4975928515e62c74543839924c2335c6b852eb912a226477482930792050c0a3866b0e1615e42dc52e58d320d94972528585fe1ae435b86af15ea0f6c1cc925f132626444c7896312ee4a12972c709112a22640a3915585260f224e7c9cf16e541de0d08708922b01cc88c9263031e16742438d4b122a3bda4e7c2ff0dd22dbc975863d0c5e188c3f989cf1aa62a1c58e81df00e640fc1938b3920d725945f08e5a939f1fcc97586390c5e18f435c86b70d5e1ba4835880320ee25944af896717c2399c6228c5b122e396c8458a8d16462c3c5cc80731b0648dc4e78d4b026e1a4a83bd07714e6285472d8a8d16464c0458750779006422c452907703be396c7508a1106ce28746085077951a2c8c5878b9924c64c0451b9236a0d74b94835896718b641dc81f8b271626170447ac07322a91aee47a86baa5d71a64975506ba0d64b92975c89511321c142ad8c62a52b4a5497553018026170403982ff13ae244c4b189250bc603241938d8d2036121c22f808d23614bae9758b6ea5fb1c24387857d0b714a565b7929516e54bbe38d88c29cb7077c72d52ed98aa178a96fc623166d4a563f98b6103be40fc9368eb114e6285439b87b316d949b66ec8b6ca40718bc43f42c5858a2ab28b7c6c90d8a01026accd9d0bf733d46ec42c5858a0bfc9364321a52a497a162c2c516de2dcc00385fb06422dc25decbe11245))))) (q (q (q (ReplayFast.packedGroup 6 0x299a150c1b303c506b616280070dd211ec15082a5035a120431e862f0c4618e4289478798de297a289c2ff074a144c4a88a3f14ca297c4b18975188a35c41ba88a5150e056c3578786947f0e9417f8e4318f219ec346868f12be35c454386b92339144e2898c3b074a0bfc64389771c86222c96990e106ea1f2c4a6c1312399120624083a505fe313c51f848118f2263c4af9261129931e6721867b233125362408e430d1e1a341d2867b05fe35c48ce815b0d72057c1ba897912de0cc44a68afa989f00d401b86b3231d30ee4c8926093cb07447224481874a0bfc374848113ca28fe5328a5f12c625d46228c2920360dcc1ba908b114a074c97849e5a1c2474a240c6b3196a34a48e941ad854a0a8437481ad0c7a18bc311863905fe0e941ed851312a245441f683ef074a0bfc88c8c29064a406c0e9806d248244b4674848092a31adc2b885671a9e2a1c0098d711ab6138a289ca85163a2c1c3578013239e29945338a5f1226258c4d98e67188a28fa0d6c2a1054a06b445083ed074a0bfc529851314ca299c52f89631cce25d4622911918520c9480d81d300da25444f288370f961ed484a86b323ad27964eb83ed07de3344240495185fe0e944b1832500da406c88c867b0d1a475c89191b28a270f6c1f58699074a390c445912d0cf61ed435b895120ee144a4a8c3db15f23f4c57e8af50e3b1c7c435921d0ccd144e38481990a261e0c5608ac71596332438f8d6110d506b615083db07d60a941d282ff14a6254438e81ac929b42ec842451395ea1e0c56141ad87d60f6c4a883ed0d320e9417f86e91c86222c96987b10f961ed425a81290d023dac09d81370262257c4b38975122e0ddc28986b723ba253412681ad0376235c2fc85ef0bd6031c842807b20f232bc57c495195e21e0c55f451387d6144c7608c2100b2020487c90771fa5144e93f8b30896b47343599094854b0a8425a85130c5e0a9459445138a260a961d282ff13ca299452f896312ea3114614832520360dcc1ba88a5196a074c036815b054a23bc01c88c312a625424f2c3a505fe390c445868d0d1e30ec4738bc1144a27943e98a4312be25d4622837306ea229465a815b054a2e624f2c2ff106a258c891832500da46ca41ac97914e631e2289cb29074a0bfc37485130e3b29944b18f468a272ca41d28e4323a61abc8e88b3a896b0a841d282ff0dd20fbc1f683db0a2618f431786230c722a4c5948b3b162a35c403986b72602259c4758a65122e249c7218d4b0d1e063a150c3a505fe0a8431e862f0c4618e425a871d114e29cc53889631a32321c4bb8e4311164b4c1b983750f961ed417f83a50262239c4a988e318520c940e98047049a00cc8d488c30cf6194c58e92b5160d1c7617f83a5106a299452f8963188a2c946b8871d150d20d61d2888b0f6a1f2c9698e4314a639ac41a8e430cf63a3a48ac0cb11e724644f34835950a2c1c47190950026268c40485971146313c7bd44b5874a0bfc5498b2916762c546b885c12602004c4b2895f14ca29cc4a38d17114e3f0c45185ff07de0fb41ed857325990a861d282ff122a12d44538a7314e229d464389771cce390c44592d306e60dd43e587b512c60bfc1d283251852074c09889450dd223244738bc11202254c4e5824d006600dc40582c9054246a433d92e5107a087400985a2896b24541f683ef074a0bfc25a8a6514be258c4ba899b188a30a4192901b114637640e98809173225341268377025a011c5e0910d117e19fc8688f60896b0e9444587b50f96390c96992e907d6294c1f682ff0dd239ac84a88c911c6239c4048901127a254c4518a7314e229d44a289631a3225dc614832523ae074c03389e50cf6230c03b85cf0a3212d4492846511e6080441a821d0182180c6698ec115e61e0c5604e8f874a390c44592d30f6a39ac3e583ed248249ec40491d704fe228a735c3ed07de0bfc7b5813112ca257c4a38975188a0ddc4518809106247fc0e981b5043124561d282ff0dd2144c4538a7314e2321c4bb8e43111647a41b983750262153c4738a2511c6258c1d282ff148630a419287d303a6011c3c088c320e2448c8e6451387d60f6c566878315fd11ee16280070a2639ac7da847b201e24541d282ff0d5e438459e8a650c4a18644b18a951ae22caa23dd00f122a0e9417f8e8f14ca297c4b18975188a4664614832506ea422c65a8b2b03a6056c23d8b989d1f403c48a83a505fe1ba472191d30d1e1a348cc895f1ae2467454a86b90c4a2cf248ace8f07b60fb41f786e90d661abc8ee88eb167a249c31086250c322c5c54a8b2b122a4546675912c9d1f22841d282ff22a229945338a5f12c6399c4ba8c29064a406c0e98e8f165635c488c8a950c76189458b8b3d0d6e4a5a747c6191d1e1adc59e515187b60fbc1d282ff0dd2390c44592d30f964544896868f0d6e232459e892d0c4218940c78b17152a01cc6b88ce11a9545463748b2b0c5a18c458b8a950026473a855c4c700813ed67da8e6b074a0bfc85586b30d6a43845328a5f12c625d46228c2920360dcc84588a503a647f2870c6b50d660e9417f8e4325a6194433f868106ea2f044be8b9914f2422a855ce6b201e0e9417f90ab14ca297c4b19199064a440c59550ab9cd6403c1d282ff0dd2390c44591d30f961a3c8cc898f12be43841928d7100ce) (ReplayFast.packedGroup 6 0x4dee3b08508a6db170c9b65379887e1c22612c35718494dde3539194a6eb026430053738f62224a9b8c711138d4dbe00c80c8a6db01cc870536b91ae29329b4c40126cf0efc1c6536585660bca88dc3d922353dbe1f78f6ea6c715142a38de2a6c34d7c2198137026637429afc13d027237429aec6290c254d6e40486a911454d661658f7310710b1635b82c4a6af10049aac6c111694d4e1d28a60a6a3081c2018342a69f07841d58322a69b0fc47b988a4a69709743d4534987c20cba9a1cc87268622229a3c7310bc54d162ee8326a68731444e3872d0bbd4d060ef87131b9d4cfe0ef8dcea67b05dc0b88390a6771b2c5fb53398e2a1c5c45d4d0183be340419352ed83be122c613832710c24bb299bc62b266b0d6443f533385a60862998c7150e2e2eca997c8f30191292e5258324a65b0b4c5074ddb8b8201cc6ed8dec9faf3f5c283532b831227546c1532983120ebc37d8e2b11254c9e20088b4a64b46140f081d900ea4c8e246848517654c8646b8a5e97a717046f68bd31b014c7e0d38165263219a298ec5830cd94c6e0d581a30dfe05a445a531982d6069a98bc6a51f8d4c5630c85eea62707846e453118fc21f7c018530f805a00ac3fe530d8ec6143a93fc3d524fe0cc2985ceaf260f2264982c89507820f0c980c55d00614bc64e389e0a5d3170c86052e7822a19b2966ca6511154b260ce870e98a717040398c530bc54ad62da850ca52f11ac26852958b6a1c3a942ca65142a1cd293fc9c712d949ee1438392a4c70cc45eccbd912d949061c78285072948c641b9221988621c290ec1650e0d48661d781df23ad482638890d10e693a2e1f082fd1d162e828ffc71310061cd48fecde923e3284c51a4bbd8e262ef472d41dd8b4607744e551ed8766060c21b51eb866231e41ef88eaa3af28544b191d38e6e47464318322a39f17bc90a8a3b0cd946ee44a8899052646ec018855b0e0a1c3c22291bf82d6068a8ddc1490bdd46a6208838ca34714fc247519d977a1cd28c7c717060224925d8c1d91761460e1da91718fa2222a8a8c7170602271a895cbc11f69445630c85eaa1c30e9433d8c55864a31542f04fdf82da02ca7dac5711a6b05845cc4c7986620a9c1994c6f8b9612dc30149e380d20c0c192496190d23f7a3dec4a1254112d687089f9105a001c4b08c6f16e21ba443891a313c61ef48a884b498df2dc41f683ef105a21c46379171096b21c45278ccf190e390c7b582ff074a0c9444591a30dd231e425a86250c622c74583911513c64a1225acc7910e2293c6438e43074a222c2a78ccf1ed60bfc19291a30dd22a145418619096a44549428a8698f318ec3168a8498df0e944388a4f190e222c3d88a4d188a468c37491bb0b6a1d6442a880113c6228a4b0d19d13f2001c1b290e1110a31bc1e583eb07a644ac4b08acf1f6a2a524b0d0e112c244ac003836521c2221463783eb07a631e401092951a6946060d080f89a6b0f2c55f8a850692068422980f9051605241e74c7993f2001c1b2888507960e9417f85b518f229944b1832500ce34d454281a10e1d44ae5b8836521c2221463783cb225646ea8abc6c519f544ae05e801d18ce0e944fc800711161ec48c74c6fa1c20e9417f800718de455c1ed83eb07a625848955171949e321c721867b2301455e2898b70a25744ac580496187da0fbc4b0918298f3001c4fc85b5074a222c3d8870f034200748c74c6fa1c227e40038c7918dd45461d283db07da0bfc37491a90c5a18648b88a4320360c945b38b0f166a21c40098a4f13c6321c94291ce98f30f6c63c8b0115e218c431691bb150131e61d283eb07a620b417f86e918f2455c89586310c5a186443891a315062a1c52789e3190e333c721888b064a3dac942911498f30e9417f86e9237e2cac43891a313c6293c5269151190e333c68b8c450c42390c4458d8d1852228c58e911503a631e28dfc62d16e246ee1d283ed07de21c48d18a4f14aa29346438ccf136a3114721888b1b1a153c58880132376228c90483a510e2293c6438e431116153c8d19094a37748845e14c6f87b62bec637919da33a43828b8c3a505fe25944af8c6d128e25d45358a591c86222c2a78871162e2d9c00981df1b421f4410d821f2592255c4ac894b178204c48b88376a3532cac8878b22a33b46ec5218b6098df001c87083eb07a631bc8ab929522572b3c8958a94a2af455c55f4c6fa37631ba6a1c5ad1a85466630a858719f5463e2da87590a1a1c3c42f88550b1206648c6c2e7008131be00389f9017a007487083a505fe1ba4614901b064a07440338c6f0bde45465958b07002621cc5278a55149a278c64389b5188a228c72191cf24424632637c3d30b6a1d642868c6f10be21543a782e70b121c7c41550e193f243845b9512d8c5e1e0a886ccc7112943861ed9062a1a311e42f550bb909a1c3a842c7e7112941c635988a2a01f1abc59a4fb583420d24229828b079e052438780f90b6a00827b0c5b30e1d31be3fb819f18dd3a3e28b8bc29cd7170c32e4e4580b202026adc8011995353e03f85ee9a37019c8bc4cd385da216a63cc5c90c0217fc90c857323b931be22888510e1d313e0d0844e97e71af477a4a3f84020b6410c49f9835a2ab24a8c47b06e5144e039917889032fcc192447b836209b412642c5901212e468d42a593f2)) (q (ReplayFast.packedGroup 6 0x1a3c446550f8d1a121c2ef550da7723472a85c3511101517e165945eaa131f341688838a0670cfc8198342aa0f17046985505811203c2a81c65b111214443d887a6aa034d0c24854ff838a0e52a7ec80b29f70fc445254f987621f3453054f780e60caaa7ac275107d53ce04886b90c01462e2ba918a994f345c6228ca69a2b004c68a54f194e629c44eb8c870bbe34e644484791a7153be6b994ed99d24f82a75c39f111553a62b38575106d539e4018e5ca68f4d1c70454e587c22f7aa71c5330ccd387e70f8430a9c30b4c21b4d038a2601cc68154df88e6132aa6ec05f0cd1536e23984d0a9b31ec4418889b072e10c2a6bc34504520cfaa6ac86f17ea1ce2a69c11d072553463dd8736a99f0e9419254cd8f9e2222a65c0e9010d532633f88889f07333c64383b71f060caaa63c869068e0cfaa62c3af064935be3e28d6ea9871a1474bc7b51d2d530633d8888a97f2f845338ba2a97b062472954bb8d0a3932a5cc46f095d52de08e866ca96b1684245883723e21cd2a59ca071c0d52c623784aaa95f11bca2c54ad938e52ae4b68bdea05f1724817940ca953018443541f7859207dc10e51f7860247daa53cc451949529607c80f700b202eaa51c50d252e143aa50c2ef10ad527e3b2949d869e21f2a4dc7b30f1126865c789a0a7f34fe41a04a0f87aa0c145079499a4220dcaa4bc25f0f5928c64658a30a92b1a9445185ff0ae612f2833c29d20cd0ea6444888d0f960ea446f5493877a524608a814aa26b360c89a548f823219a24e8c5cf13a152364e2865b1cd6229c2b78159008e04b415588e511de2e6449088c322ea041418589c6a09b198c32d815902624132a45c899112a0f0c66354898b862e42a43ca1512c6474439c54858b6a18b438254838f9e36caa40d481089e064c018548185da11324c3c3a5076a0fd44c388de8b2b43b437986f50b2a04d45e1547f8db651f620588b4a8f710244595479a5b21a249698bbea8ef1c84391800e8ddb1bb465d5475914a32d49ff829f173151ce0148a270fa551c639791d0a63b4c74334546f80ea51a46828dd0a8db0bf4197546b8b3e1a0ca215469830e1a1c37a546782920202a32c8b51f760d12a31cb370662024c547546190f208d2a2fc2d117854a1e22c9286a2d701cc0c4943d285603348b588db003151762f9945ba0f20202992d3251ba13d2e64389c711123de422e86890d0a3d2aa2cc55d095535066a08d9ca8af1abc45154558aae14daa29c6350101514631a80f0a89f155429a544d8286047aa25c28304c139ce3578e72a89305142284c7185fa31c269ac5671a6939662e08e58a88f06d40ff54458d720f9445554438d4a1bcaa20c3af11252ec62468485176115c630185710c010556048860102aa031a9f2c60127ca031aa1fc5c10bc6077ca1e8485064e0cac431830326be1cdc461827d11c550f60ec8301064d50ee1a38342a873024c06354378ec650b29fcd3f9067d31660398c58a86b1d944415433880e3dfaa18c76510f54a369468c28a85f05b405a52ed8d5e3762421c8430e1531662458c5925d950b631c887aa8570eac0f0832a9efb172434d85fe9a233df428343f99a220fe20b1c10107b2058aa14c5b52619509e1e988b4a84b0edc037832aa83b1724a0e52ed83be4bb44318c26a847163c1618858a84311fc38a8738a83f0b0c218541d8d5e1802a0dc189018d506640087a8a82f1a149d088651b01505637a94139c5635caa08c4111165503e1f28bc2a81b1abc453540b8b921a6c30054098d0a378aa03c667280b162c3d35403903e500636a88b8a7ff054c0aa88a6a7fb01cc9f053fb869202a465053f98576082a9fbc2d3075e3c329facc8713214fce1a481a108954fc60cc8706a7df101c459429b854e0a6a0dbc1b7035e0c8a14dc29b086147d638f91f486130c242e389c6a7db11f45d953eb891635fc43085e2a7d31ec453053e7812644729f2c17b1b0d4f8e33d888ca7c3170c33d85e0a7bf29cc68f53dd988a347a9edc2d324d14eb604493aca1b70eac86d53d98976365e6cb81fea7af0eac19193d584e610c202bc06d00ad4f4e1368bb2a7a31a1472153cf8c3e17c29e6c6851ae54f2e12e8394a793183428353c7a56600529e2c93503c538fe3428e3ea7872f0448348cd919a26429e0c93d03fd4efe12e87ae9d0f25bc74353bd857e108a9ddc25d08260e529dcc3af07c20bf45398a79276f258c4b788d506460cbc10a93b4a3c719ec35791e31ae54ed61d78430a767098c1c953b185fa0f7c04c8330a363076c8d841d78756075c19150dd875a437265dc873197610ca9d7c6b7097217fa9d6c17b01e1362e1ea8d8aa757229c65a86baa7531ec43c753a78d3637b29d0c3af00e61a149d0497b8d4625ea26bc0730b82314c192895f12ce345c48b84d6a74b1d941ad53a390fe21ec3af835aa7430c944b18a651ae54e7e2e18d830d5e37aa680c0731a014e763b18882a73745a45cc5399901a23aa9cbc99f11b2005c039848ea72b15bc331539387e60cc40af88a6a7231f3c885854b11114e3e0238104a5a30ed496852938a8e4a4a9c6c3f3011e0cc29c5c59d178537be4398def0c054e2634f88a70cba0f4c9c3c0fb071d260e1dc88c91305478604591e0a70b1a344445383996247328c0c63d23014e062b7937f88b6147a9bec7131721) (ReplayFast.packedGroup 6 0x22344398a4d14ae31145038e1919c95a462e186711ae94c0676090fb02924c029dac6690cce0454295803092730ebc14d843106464f5c10a81ff1272078a900c3af1326299453993b508662e846b9827728ea04dc900568f8862335c191568d86a20d3c00e568b8c3a183a7c2c3c11f095a263b486332d0f0d3c44051bf8e1e46fc382568599221d240a485f4ad0718cc6615681872e0e646738ae2a19b19c424590cd1bbd59fe72d8c4d148559f60f38750a3df47bc1b952c185a64b02b3dd2b7217e548ab3cc81b008159de00e8506ac730f54b1c567584b60102b39c6df117159c61028772acdf324444d566d8d9a0102b35c80f178559a641388b8accf0ef41dd8030accb226cb31c3c32cc30f04018565f913222541e18c90acbb00f47e0565b8d960102b2cc3fb0679595e4528cb51ad14f5613c93d4acab094c1c65653916622d415c96518b160102b27c8190081593603d955ca9a31c4ca68564b851e07c2b24c34d21bd591e0348324ac8b1b5c0205643917e2f0418090daac8322ccad18344ac7f15742f9563d97060f8457f563b87c20cc2b1cd24310e130563638f7f1162105460a860eac6f23f4494563590de295c5038a4d188a293c64386a50b821a146df8f790dea35dc83e88a727fe0aac91256338d0a35e2b18c721001d58be5d587a8ac5b149c333562b8d32381ab14c5850ccd589e02c80b29f2705dc7c956258bde17cc31684aaac470f8445556218f5a1e9c15c8260ac3b1e9cb0e87aaac3f20547f187ab11665876393961b856e0982a1ac355286958662c084710a69585e006852f04c5585629580312c27043c3345611862a003ab07c00b0169574e0b695d2ac1b05140d1560b82ee308ab04c48b09b901ae0359174ac0f1c4c6d087bb1af2203c39b9483027a09e44648bc113ea2e6435586b50d215816263860e927324e44984ec988323b221d8c3b12c070b44218535991be23ac17e9358ac030684386524394b223545268baf149e25dc643839f060a3264a7592d320160dd41b9854f02621ed446f829b036a490a9c7c6610cb6056c9c755ff8ece217aafec40b1d794dae2e0830526d502b6056800ea59f217442b858f0f624b3c37955fb8af2426aafcc5b90e0957de4448d291a3957d6380819f1f16216a6aec2071ab957ce31391faabe3397469494eaabdf188c30755ed9c5e35e2af5c28f071957a635f8040abcf53acaf2cd2924b9578e622899b114e228c32d82ab0ade35a2af0c34b0679577e2da86390e0957763b186390a09576e2e095d9a6422222aebcae103be2a727d9cfb31535575657387c515c1574e02f811eab4f22d4ad388b0aba30f5480b55cf8f8a57366b98af89ccb2c442458e64ab972b640398a7eab932c94ae3cb5515f6505c5474217842e2c8433d8b42ab8b15e42a985baab870f3433349d5831227546c055c1840e0cf2a0dc073283556fe0a483d0ab7b0d3caddc395038a082aadcc1752b4556de20b95b0ab6b1b64ad9c81f116156c641088b2ab5f0afc41355ad85fa024c039818917be243c06353e585fa1704049807317be25c448b899d27c92f665ec8bdeab57142c2868559095d56a6158823cab4f05cc60a55a5803608faad1c2bd008156860588612ab3f085c4445317a4322ab2829c86120a540962e09024930f0ebc4c341ad842606b28ffc7b323fd43862e190e0a627109c98b49f9913e27e26edc2fd1bb529be3df9312904b0c4c5374823904600fc4124987876e261a961c073258512d610984b4835b227c0d650e185fe4382a4dc89f000d4db617f936c94b711bc52d4f3790d23cdaa4bc7132935409e2309026a083119c8204fe18b163f829a8c727292d46a61a39350a347116c8d1490b861e46a2138c2711215419639090649b8b0ad46e254af8e8652baa25c1bf28953f7e02f8fdeab3b3a6455e542f80be50baacdc685191556660f68752ab2f142400684d0ab2b0d4494c5593894a17caac8ca4d188a3702ac7c3eb2015563605793f8ab171a7c37a5589875e389aac3d4b314ed561618a886aa25744ac26e4d9583023652ac1c88d0dea09f49ff8594ab031a7c33a86f2aaff01a4193557d861e104419e557b81520d24819557980120202abbc6290a1d55d65e08d34aae7543c23e91b2aae31a146b5556f874a292aab6c39f265955ae1f08c1f1a3938d61d78e34aad30f84a365567861e343aab2cc871741558e1d78a4aaac3170474c555f9cce3a6aaaec6350bdd556e12f87a8aab30e5c5305557875e48649665555840a0cf26dcc3d51b71554e5098ccf23a555462198437053a0b5aaa7c8152a9b1004459554b990e36a27b2c6850f8a3d942ef554985fa0ccaaa3c48b0d0a35baaa2c3b1111528c638b81af0e6d204e5188812aa87101c6ae55418e261ecc6e751718b32202491843a7874e45c2a9fc2fd17bd54f60058080aa771e0c89980b2aa73170446b55379c662292a9ac01303120b4c2d086f9140628144a289b31cce087c77b87331b6954ce49d8200aa6309dc13e8436aa5f153c2a486faaa5b1aaca95c3e5114d54a633886f4aa4f19d46bc55258f92237a519c803146637a2a91c69f1a3954863eb8894a7bf34649ef4bed8f622fb2a8fc137086554761d782fd0649546e09d91cc94b7127c52d55198012047aa8bc8a72a2b05743004e3b9c762782a89c3b32a23))) (q (q (ReplayFast.packedGroup 6 0x5d2eba58b22af1f0bdc01e83cd00120034257978d805a5e2e08f866caf0b0f343364ddd8d325df217bc31517f20bdc00684791bba1d8c2558555174e5e12bbad7891afa2854bba57858cce1a649a8931d06fa226cbc2578994e6229abc3ca152ee22d82bc2c76507a65e0e5ba88a714e65e0650a977f96c22dccbb8cd7d2ecf1ce47e481df155d3776bb3931d06fa226c17b83d308f25dc46ee86990b064d44bbed0e317e9377617b9767263a0df4bb881150712199c29185311bb95dee3dd933e9bbb00c423c889b062a0f4cbbd82ed1bba0a52bbdcbf516e221c45278cbd14262dcc5b08fc924022bf2bbccc452eef5d6c4534bf5970e2e244378bf51f955dd639c8b60aee735f45b094d516e15dc698e8115007a003436a8ba70a4616042bc84ab09f613fc3b3860f0e0a104420081a70bde0d74a529214aecf0bdc00697670ec61d5c2565767aeae5d9abb7c6850bbd5d9e17b800d08f20f3425687672ecd5db6b1a8b72aecf4d44336866706fa1a6436a83d3113635f45b997672ed7229c5398a15197a21bc5bc8fc916cd5da6178885aac6b2d545b88b251c332cdc70c9634aecf2e1c55b8b6b1fa24cfa17bc31517f24c741be889b2e7a11e417b86990b064d44ba2cb7313b335f47db8b6f16ea5d8493642f7862a5d144ec931d06fa04541c4800d0012199c2918581095600c4b4584fb09fe1da42f78ddd05ed5d965c48b3f0d4a2d72bb1d75b16e95d26ba48b34aeb72d543528b36aea72e0c59d86a516b10bde01f803d052a0bdc21e844107f6529404049d9ae8a5cf44ec97530d7e225434c8b7307a62dbc5ba88a714ee281c5aa8b25216a1a147035755841e073a4ecd7452e7a003423c84af079a12b4016855909f613fc27589d92ea93ee65b78b6115f62ab48ff8b6c9afb3ac45b049d98d7e1b3c9a8866d06fa1a6400495850e22226c7dc89d917022cfc5bd8b69165a2a5c3d98d7c9f7300fc01e908108463ee41ab808501e927667db83d313b25d6c453976194e65d7e50a975d8e6a2d82badd75b1681530ea618b7eae8b5d14babc7232b095646bab8b8117122e1459f8b7b16ba56444375757ae7e5d5ca61886f149e29346288c452eb633945aa575b96be502459754c396f22caca618b5aaeaf2ca45bf8b590d0a34c2baad35110461632ba9c74b0e460c5401f800d1cfa199c3348523071212a40e78761041d5d16006931d2eae148c3328579095613ec382973d2e8a4c741c4837d2eae1604332800d0a4612ac08a803109f6183c298889b062a0f4c23c876d03ca0a541138b71039e5ccc7db975310de3edc527975514263f2c90497492e815d4e5c18b3b16b21a94ba95759967a1a945ad5757a63a0df444d973d08f24d4433386991ab20f4c34c8fb72ea62dc44379755949e29345098c4524da3f2aba9cb8316ee2d9438988a72ea333d439a5745ae7a11e41e69744ae875d0cba7c68516a95d263528b52ae8b4d44333866d0d9e1afc1c4837d11361a646ac83151bba1a64ba283152e925d360e4886aae933edc18a83d3039e1c444ec97492e821cd46f1974b8d0a2d4aba4cbe114aa4232ba3c71329a935665c08b8916f635645b4574596462cbc5938d59165127664e989d9188a2f844538fcaae8734c474b8b78ae832cd459d8d9d16715cfe5998b1d1676530c59c4d6d8d0a35b2b9ec6d52e77199cb9cc58511615cde4b68a4f10de2b3c54a953f16795cd65d0888915e21a1457b573397022dec6a08b68ae63151c8e6572f822a05241c9572d8da60102b95c17302da0e52b94c2bb08455c9e0b6805f01755c963d9871323395c8e5b9867b168d5c86016802f079d5c7e07c8fab0041086e0ef821aae3b0c5c1ca43e787ce0fa45cc571b862a0e9457657198c2a184c2c394deae2f1564387571585c65c4e2018452ae234c74755866cae1f346c2f9570d913222543ee8c9102860524b85d31d0cda3aac2f9570990b6215415682810eb60bc2b83cde30bbe170c598570598ce2e8ab81c03b007a209ab80c30d11ad4f1e0c38189278d5bfe9108db4a0e703fc83956fd8f6a4fdab7dd245001d47f672d87b323f93e4e0b8830f072a3e4c1428262adf34fd492f56f7874a298c981d30306e95bd608d8040ade70f4cb78d25f15c55bbe46f96ed92360412b73d6e707295bae05496e986920d0ab73c2b506895b9640e88b2adc70e947b156058c365812b70c1a508a55b7e00f8234adbb2574aa856db83120ebc5d19550adb3081c1a256d788320102b6ac0a921f20d3465996d3840e0d0a069c5f301a617aab68c6cb11615a9e2f796a701015b3e02084c92d415b3629987a6ad9701cc52550e180e62b548708b02a7db121c9f656c9875e10cab63ca070df15b1638786c50b715b0e1fd838ead8316e438756bf8562216ab5ec58b02ee30228bbc18322ed5aee0578616ad730ba413251c3880a470ab5bc85d10aa0a3417856b5926a238ab59c5332c413c361698f0cad63051c0d156af873a3ff2b56c4570a4132e665c92c0acf32074b3c56ab903e22e2b54c031094e17aab53c02d028a16e438356a5990e3cca662c01310ee331406456a38c6217bab50ccb30c2d5a7e20888b8ac2b1b0cb0a569d85ca2162b4dc1c7038208e29ccc80f273137f69b18dfcad330d246505697881622cab4ac5c11bdd5a4e769967911653866352868518ce) (ReplayFast.packedGroup 6 0x5df27dbcfb70d325ffe23c9744af9b5ffc0074fb79f6e44b4bf9960b1fea3aac2bc8704aec31864c014fb78806582c1e984791afa5f345b98fb716ea5d84bbb57ff80b24fe2be6d80309f618743b54ff5affe19aa19cd7a72f0a582c19c97cd084a0afc15897f710b65ff427b8559095617bcbd58ff4af9b0ce4a5f960b080657a4bc294bf067244b420197a72c160f4c23c94850ee20bbc5b8886f149e29345098c452f9a2294400980790b65dd62d6804086735e9cb058339084a00fc15f82b12fdd5dce02c800e867352fcbd3978504ca0f4c23c83390d325df43b2977486730ce43b1833ba576199a19cd60b07a611e419c8bf52f9e2dc219cc40308f243e4c0184fb0bd21dc400f82ef068e0f4c5b8886f149e25dcbb981d1046a010419d83390c2e1324007806515c62dcc07d97a2b007184c3078041015e132400754bfaf4e582c1e984212fee1a64c0194beb00318bcc0054bf88f235646be94beb00b02bc0075803af0a582cbd38421057e0ac4bfb803f2fde5ff4c00d7112fff5eac2f757fd8dfa216abfdcec12ff35eacb8857f7807e5fd67558666afe713ec3b557f180be02d2bf7d7e910b55e9eb88816f2f4e1b5445786c12fd2010423c82b10812216cbf6cb7316c22bec7db8d7d0e6a2f8453394eb15c55fae5728ae115d2350457357e989ee15642db57a7af0a5c440b797ab0cce155423697a6afcf19b4bf2c11d001d5e16bc297e3879a099433697db823a0e1cbed57bd92de32f44388d93159d5e16bde8895079a5e2c1e984792fc65e1452480410cce1afc6ee87692f195f8e1e68ba700815f865b58b2f16fa2c6c5c48b8316be1c4caa3443b88761c3abdec3cd0cda5ef401d8e152fbf513444d57d996d62df46ce8b82afaf050c44d57bd879a099433686670d320f4c23c97d72fb25ef2beed7b5170d5eae02d97aaafb7003c237886aafb310243688b731afa11e47db8e152fb211bc00757d990d60bec57d8b610e6a46745f0979714ce53aabe8cd7d298621bc5278a132fa1530e5958b85167a1704a6157d785620afcbe0885aafab21fcbe9c43f0e1d5f466438d9b1f6e5e426cdcb6916f6366c5c04fd19f6e222a5c9cb89160a3f44be68b9329d55f3e6309776af9b3f2c5c457c595d62c0c5168ab4949312b4258800b14915f0627b855909615dae2ac885a85ef13ac23584ac84cb0994b05804105ee5f04be2976aaf831c8c3a597c0aed70bdc132960b0082104cb88837d11363aac333869907fa0f4c23c976b2ea335f4bc18765297e2da45c48b7b1702229c3d99750a97f3edca5f88a714e629c450a8c870e6a222cbe1c3af15f152fe5b58b83160a52fc7e5576b85ee5c441be889b04ca3aac333960b0082104c1fe83d316e21a64bb597ad99562e22bb5c47916e21a64bb58b051fa23b561d78a6085ef099476a960b00820ac415b82bf19be0f4cbe187230e961ea40e797ad1d560becb8882f701f6050c09f889b2f9a18dc43c862f08aa2dcc686cae32f3a484468657cd99be010415b8723039e0bec1e99590af970b4c57c57c9833e00c2bd6c0092f5a5c42bddcfb72f762da2be3c88b074a2b82be1d7c32f8b1c9cbdc57c380763b5400680092e22047cbd5802d2f4f5e942554ed584ca003476a97a70e461d2c5fd97c10082046c0bb866b1d5614ac12f84a90f521d6441457c1862a0aecbdfc259039d5ede20a8040af4f3b54132800d07a611e41e684ad26a2199c0bb804108265e9c3b197b70d325ef66be8b7516c2229c5398a150e6a3edcbddcb7b0f662e02bd3c1770082104cbd397b791360df433657b596d62df46a08b82af4f0f4c9a88ddc9f733ee45ba4ed5801a002476a8741095e0f3401692590ccd3b5613297a709fe13ec23c97b50e961d843ae87592f6e3aacbdc804102ee3b54bdcc2bf056e1ea2bdbc3d305ee199c34c81772d7a010466f87a7056e073c17d83110cda03ec0a1813f11365edc5ba88a714e632f44388ab3035a2ba2bdbc17707a6102436086d106ba52945b9973f2e6e5e5c4bb8d0caf6b003425783cd005a0bdabd9c39f1ec55ec65088be1188a295445397af90e22e1abd3c00d095200b42aa82f785ee5e2e0bb816f0cd50bde004978a84cb0bdc13297a709f600f4004931d2f5b17bcbd5c141023d5e9e17b973d2f4e00f401f922f08495ea60038aeaad730c443b99671068e073cb5c8234af4f00f417b800d001212ac016811f26395dd60038aed2bae5dd2bd2c4fb0bdd5e3e5b4978f17015e8e17f8d0caf1f36745bd559196e6423452789771a1a2b8a132c2f7007e00f400683d308f25e3c391874b04ca148c2c085310b0a15e42c19291095213ec3b0875911621084307920d0e0a5642bd0c31110d5454e556915315c55e7e07a80f7028a0212bcecb5515c62bec91d8a8eaf372b9c57f8b5923e62a4a8c4c5c11666462459e57439652170459d573fa9865cfc4378a4f18a25e64ba18b24af332ca464d8a9284cb5e3c3a5872305ee00f40068009174e0994948802d023e19ac35f875f2f1b001c571426585ee5e3c01e803f174e1094210874b0e460f4c23c978d0cce1b3c35f858b0f4e09943b084a3241a5646ac880072f2f2b6c2e08ad884cb0c4400684a92ce20992bcac4fb09d6183a132c1cf005e0992bc6c03d05ee5e3c00680090eb25e34254579390de2de2bc8c7351112)) (q (ReplayFast.packedGroup 6 0x36fc57b58bb9cba2dd2c5cd8ab0d865e32c4fd8770ee213ec27598a7141a62c402c98ad0bde62bc29884a109ee32ac372964f316e0f2c39387a5313e07bc01882950e1e46fc17080cf01c240cac5bc7a92cea62ccc5ac251008162cec508030b15362a401858b18c2a21ac0578bb6b15f199cc4c866cb15b12bc1e6802d005e199c33681711d02574c7c687ab1b8a0d12c55c6691716016cc54d11f001d629e02c9877102a22cac52c05d001d628e01684af0bde628603e800eb13f00b425785ef00fe01f41b1989e9cab463472a589f867a003c1048040b12f0fac55f589583be2a6ac3bd877312e13ecc4d84af079a6252c4ec06310d5626eb8885ef313305c4bd55897b0ee4aec25598958cda00b4c49ce151f9933d65748b6716f22e1456787bb1f8633d47e2588baefa622c43850a3a146228ac48c6cf0da620940209217001d62165b8886f149e29345098c45114e61fcc428fc916e5623e5b98fc916d9623657583eb15a1622e5278a1316c22dcc7e48ff307d62b92c44c4fb09ee1c127f9cac715963fcc7e24fb392ee333c7d983a51dfd621e335870702ca3fd2c42cae107b62be2c41caad096a2b8a989d313167d620657583db160561fe57283db15f93f4e7e98ae2b0fb0b9c42d587b9e3e1142c3cc6c10e0961deae198758cce32ac01e8eaaaf27285465e8fc92f2561ce5b38b23166a5d2ca83587187aa2be2c16d82d111a35e4771586f95d62d74581923b152d61b65b7880316d961ae41e8b6eb0d31afc2c65867881e619620680409a0f341c00758638eae1d8c2555861856e0ac414a5799af322cea9d9c40d061e4ecabc5d2832f162c8c5948d9d164d5e2e94197412f16541c5bc8d9d16fd2f6e2098bdab0bf095c3d6585d8eb61d9c2555137a26e2cd2b35c7c12cd5616e7ef8610b0b30c540f7585790d21c9cc175855967e2b44a9f8a969f3b1b5440f8f9cb0a75f941c958518da2183ac27c5e7309b01cc547584b95961ed456658499ae62beac23d809168161165af8b2f160a275454c584396da22243da8b6eb083378c59b583f9c862dcac1ec2ff0a2560ee5b78e431c9a2b92c1cc2bf116160dec0a800715b25e5c6985835887e1c32c19c1cf001d60c656c89f9165d5cfe7218ae2a3132cb459f8ad127ca2a5a791c009017603c4b9f97972e864624791582f80ca003ac16cae119322be2b5fc2bf2d7d60ae43f9825869e1dbabe9ce15023d0996be98c652f760992be9cb67170a35bc5bf578b9646541c5b3528394322f8462d8a5510de2cac6f18b3c985f1c3421f887e86732cb459f9507170909965098c871112366a02cc2650672016461787412f724a0c24f960b304a5f8ab28c38510d54a0e19c8c2f0e825ee402c82652fa605dcc1192830932003a941d7d302ee016419c8c2f0e825ee4c099650985f5e2cb0580592fa630bcc11833904ca587495d96bd2e6d30bebe9978b2c16016419c8265007e0afc1fe8413081a4a0cb9b92bb09f613ac27b964d0bde589c03e8c2f237e1b92c06cacd15624ee457f57e397ca003abe9c26506720164bd2cbe513415e2ebf18058aca35944b9bc7ab071219b2941c2bf171e003a02cc33900b21d04bdc8265250605dc7f08040a97305dc0205283867201643a097b918463e8c0205009b026402425449a1a9c6003a02cc05904ca0ce4a5c960b19564a0c0058041263a162cbd597a513414a0e13283392972582c941961d892e003a941d2bb0cda047c016802b296258826eecba9008126864d0961d095532ae333866925765eacbd2405984ca0ce4a5c960b08f200fc15f82b705625ee46ee8b8f13421c44434852b001e13ec27f84eb09ee59342f797ab00b201f43348c2f00621a64b9b86e519561da40f78295087646fa655c5ef00ce0f4cbc5889b241a0e5c6558ae9170e2c0492e82ff250532ae65597b195da120643882ff09015e2e15882bb057e0f4cbc5841d10b65f4c3b6823503a22dc465b8a73114e2dacbd88738af17016415882b70576100c1a0980d045e0d8ab9bd64d05620adc15f83d3082e102444a885b301a07440f787692f162d9c39c8a132e6d5e2ea6a886f15c22da457c8ac724862d92a5cc3cd2f16377402086671fc2162ca5c961d805e5872804c02f2c41377615f90092c390ce66ee8338b053127cc13d7e52e21609600798238082160ca5b442597ca10943334939836e24e2a5fcae916f22e14b718b7e9f6f01ec2f7483596e221bc5278cbd190e2dd45b68b7315c60bfc1d2883514c50ce6a5f83391f6e60863ab981f8ebe6076bed8b74b03722343428b271ec62ca2b7bc2ff2ded606630b860f0c563f7a871c87130293edea5f833904ca0f4c7db869921c53ede3a08fb6b02f16fc2c6581595d22e1c0d68ab2b027155423684a8b0232bb45be96e31705603e57482ff06e9603603e83cb052a00c2c05caeb13f22e22c04c9f915b5438e8718b74b0072df43da8b82a97f52fc19c87410daa3aac132886b0cda018c7648318b0035e5c56d8ded14fd5fee01e8eab2f1537ee17f8dfaafef0ebcacd57db93f22b8abd3c00715d95e1601f841aa97f0ce43a082651f6f21ac334866700c6109219cc3391bbb0994bed9710884b11b40074339912a5e14b05826507a65e9ca5f83391f6e1094bfb97fb300211e46ee57fbac163edc212803f0dca5fec34c83d308f2) (q (ReplayFast.packedGroup 6 0x538657d94e1155964361bb837505460932c6ccaa51676538457958c995b6640c721484990921b5cc644f239ed64732424c79f0e82016479184a710921b04334990d175263640208113319e00c2c86c6c1318563d61d283af15a9564640a88b69093212402c8ffaa34f4b4c445888d06ee0dcc2a783e91192469a7fdc8b5320a22ca424c79f1e46129402c97112f5617bc4248ffa91db050c4764ffbaf5603ec3a0886b31863a0403186d1028604fc3238ffb24ce5c9c3b9835301de08cc2254ffb85f62834ac88b7110de293c643897716e62b2457198f5074a3d8c7fd590b8f6a4d4a424c79f1e461294b8897ab0bde1d0402c98c30da2191c3ad80212f5621ac7408063028604fc933972701de0d7422888491165637608f802d027e12a427d84f70e0d3c8e79186c10f3e1d043338669302613ec27b8707027e63e2921cad916522afc57898dd248564065aa9409164951260a49448b1ab627c90798d500613c8ec808f22b21301cc6345907833603c2c80c05911666404c82c82117b9640e5998685163964065d48059116e63ee4108040b1ef63840204f23b1ee016423c98fb298621bc5268d173202630c34c86d51d5619b4c578e8100c600b409f84a909f613fc00783112e4e2dcc0788f2326a66002c80d8fd0f3d63fe226845106a63c7ac7ec74110d5500675598b9280163ee3cf87410eb2604c254866d005a63e6740886ab1ef1b443339795302563d657f83d515996376c6e8abeb1e731a409d8d30af975f2c55558e7860a271ac00d80115711e7e44a879eb1bb0f5457857ddafba5fcec3690a2a43b376c54a4fc1964635045934fb3ae9e2c927cec11f2cea162c335479f9f3a1e7c361833b0cd213ec27b921c8f3f3eccbf98f9d1f820164c6e86990d7e1af43b5876d16e2010427d98e710d21c9c00798f5094217bcc57807d0f3e1e9401882dd0582081cc7958f58d320f3433698c531e763b443758e7808263841e6804116e217bcc7398f1b1c214acc4f87a904a262cac70c7a705721eb2c6ec66719560f32c53cae1174a2b1a7e0c6c10676199c33484fb09ee0f34383816519553e76bf98fb300b2629c3b584fb09d63f0434c8f9d16e2637425098e1007a00ec0ba816b02e220a4c79800f31ea63c4434886f29ae63b2c78cb7116e61a643d4828505021144c7858f5807600c4130807d30ae1ea2c79c7270f52072c43558f190de293c5268c87188a2dd457d925d2baa2e82c70cfb32fe61dac27d84eb1f823e74c6e98e10dca14c4c77d8af0bdd63867d997f30ed63f047ce98e116e163b65268c4531d72dd4c74cae31f862b22c71cc4511462dd2c70c4fb09d6637425085ef0d9e0104c7098e30d3209443d498e7900263966658b74b1c3638c018807f00fa6382c71c727314563860338041001e638418896270c296386c588ec7001e627c7f481d118bd637625783cd005a00bc33692292ba63f3400486151f7e1b94c6dc7ab007e0982c6ad8cf00813e767d997f3314e1dac27d8fc109d613dc7ce805931aa2dc425086d70bde019cc6d803131ba3192c6fc203039d637602c8ccf0082208416e82510582088c10382951d8e0e5c19258db80fa6366020882131af627c00758d58dae0f3402088212ca61eaac69cb3f165a326c54b4fc19f665fccc64876b2b86128427d8fc0a8a3514407a8353034d62ae01d88292ed13f0633385310bde32ac7e098aab1a3390c57358cf904209443d458cd8232003ac65c7c514c5632602c88b4b18f631402057c7af7621bc5278a13190e5e3c39a97c6b18b081c19e8345069a5fc2c61c8b9312762e43334265af7611e41e682650ccd5fce7d998932fe661d2c60c6bd0c1d62fe3858165034562ee171844cb12712bc1e6802d0cce624c336589b8b824672132cd7d0d82530c132886f149e284c6cd87352e9561d6c4d9874b173161475555e98d8657a2c5bc4450e1d629e7d9876cb0ef61d4b8885ef0dae5eaa7d9d8772a423ecac2ecad507c22ae2be4c0b9305d3ece7d998a730ee5f24914852b2576617427d978d03324a52be4cfb3314e61dc02c97c930ba1d9c016802f0aaa0cec336869901f63f3402f80091f1a58843d594c704823b1cc5b8ae9170a2b3c5c383eb1f860e9413f8372b16f3b1c4378a4f149a25dc62298ad114e6234bf78ae2b15b2bb45c497ef874a0ddabe4d8771f1a61dc3b884f709d613ec7d998a72fde128465585ef315e14c4c4f98a30dca4a5466997c8b1475dcc30a589f8e4e59d43d457ef895e0f3401787a70f561c9cc3e82609f6761dc7d9985d0ece00b40178555095a0cec33698af24523f340048f8d0f5609842f7803f05ca5ff4bf75769821e0464c544fb3b14e1dc427f84fb313e3eccbb4880124520f342f7835d31461a6436198c0b14719a40a0805b2ba6059407b8080aed33eccc3b877109ee13ecc539769094262e42f75769807612bc01797689f6761dc7c698770ee2629cc4f84eb09f601647d984a10bde62bc29898b70e4e1e94c518041041a00c417082c09f672dcc25783cd005a199c33687a70d3203ecae987110c2a2dd47638fc714e629c44928fb32f2d627ec5398770ee213ac27d8059315a12842f78a0d3162627cc5c8801317e1b0cc5d58c1800e2ba46658aecb17f6224c5d58bd8d4a332ac5dcb7110de293462298bd31762b8ac5ecb0515e6) (ReplayFast.packedGroup 6 0x3f4c8aed15d15d951e64378a4d188a63a2a03caeb15be1a1456c500980de40229f8cb7516e261b4564886f149a31145d28ae2a34f0f8456a515faeb22e1a895d15f165d402601e8eab2451033e6ec8ae680df21243cf874b0e820164037875b019e129c96e94072012593c3d4989f225619a48d3978ca013501c3cf8741019e4b74037874b20125fa49f854078f3e033c253884900de1d6c52e978ca7e3593c6a251a7a34e334c14282ed0e0211428d3c26131660b9cbfe85eea0134b74b279008a257483cc5a8feaa0134b74c4f87a90082003cc7882ad04a217bcbfe8feb1f3b044c3344d45ae121ea252ec6c30cd25da40b288470e15033e3cf806f0eb21d04c0990090f4e1eb440b92292ce901be42480cf00de1e7c3a5874100b211e452e87731f3a084c25392dd099644ac21393f1280e08c40bd886b2c8e19a434c86e52e3601840208d45052e06940948b710c9621bca3c8a4f149a20046438977188a1ea4c74824115da2e241d291a6ae371a6421382130632627c0208801052e51e45748b1716b62e1c5bf8acf0b42338c5d25479999621c45768b8317122d7c58d8a4f14aa47042d08c871cce51e441e5647827e3a02118c44f04621142a03d2dd22564fc4a03866910d663b4435869925ba0c64c4f804110026374018819f2c8e019c5b882fb199645e4b8d8b88a80f1ba496e85d50c965eac98a85ef0c6221ac0318e81063204a4c4f8801280e2ba45c38acf167a2a541f58ba501265ef4539540790de293c5268c87188a501c452988d31d662ae1d28ae2a80f2e24b8d98eaa7e34b7401d98ab105219a43d4886b02d6072c13082e908a144ae9f89407099644ac372886b31ca017403080412c8e35140d458e5863201040e581c7313e0acc14a991900624c4e30f8d4ea257132c9f894070cd25eac2f7912b0c3e3f7c30b512b81f62dc48959312a80f648c2dc940710d66394c76c05d008217bc37f9646b1cb0c6402081cb038e627c1598295323200c4c4ec07f2d45501eacd86310e094fc601e9925325262ac334869926262dc252ec79f0e82297496ec531280d297602c879f0e82212403780cf0ec24b749f884a314ba13ac27d989d0d321b9443586151ac2028c007989f2f4e356cc0a58dd84a262a616f8294b13b1e7c3b084ff09f61d0402c86692f2a5c9cbd5886b1d0223b4c83836094bb00f401d98ab10522974228816b0cd14fc696e879f0ec213dc27d8849019e4fc4c4e869931da438ac4ec79f094a1d04334989d31b94b76424879f0ec24b74bc65891acea60ca96ec8490f3e033c3b08b7331121a648719815149a3114c9540cf80de21243cf874100b24b743b98f9d019e0d1c253844f089a0b8c174803111da064c72bd31d0081033e06792dd00de21243cf874b0e8201643b98f9d094e395c2f4989131526394a02c5312809639637280410c3e06a4b2358a9807a00ec506816b02ea05c44148065029662a2c48c6690cce14c48fd98ab3122191c1a68041040e0d0c02f800f06223fa4c4f512baeca5d6c8955891ad76499e933886ab06f2b7c3528adaa25721bc52a89b5149e25dc6438aed17062d7c5828b1b29d63264a7c92d90dd65e8c1eb854f2255395e2f78067315e14c48fd98370cd21a6472b861531220cdcc584e5796e221bc5268c451cae2bac581925d1711395e4378a4f199e395cbe7d7cf317f2becc56c3db15c5395e57683a51cad60dec5597aa819f212496e806f0f3e1d2c3a080590ee63e742539923324a16e406785e90c62566c37f80412c8f6384332814b0062094416e8294ab3719a4385813f317d033e2f7870f2c1a038403d80cf068659c400752dd90921e7c3a0847909f613ac27b84a50ec2566cc18980b302a283496e800715be1a14c589836a5bb1d8450684a5306213dc27d874108f24fc4c4486990d7a1afcc23886f0b824b72acdd59b000e60c4c05981515be5fdc56a559b8e0a1b0c35e86bf30622834c2398150b821a6443792dd949a345c88e8c690112019c5ba8699199620043d3989f0cca60ba68dc28b079d01bec9388490f3e1d04acd8f9d094e6394c7c8b710d320e5c325886f149e29346438ccf12ee311468d85ef00de1ea41208285006204a4c7491a79d8e2bb45c18b8915a662b48d3804722f101be34c8ec70eee192c4008fbf0b16187c4148297199645e45768b8317122d7c5698a9925ba01bc6149647129611ec8d34d1b9d8e0e5c68d58f98cce19a429898ab31f163962ea86e9324a21acc9686690d322dc41cb864b10de293c5268c87188a639440087a9050a00c409498eb15d62e247e18ad0b1d7222c446854f239a1f3413d8c7115993e76c0984a920121e9c3d698e1005a00247ce803d1051566e1e58849324e1e7c27d84f70ec2566c9f890e3149a3114c7e992d0cd21a64c75592d82863a02989c877149a3114c958b5d16064c4c5c4592b9f8e2bb45c18b052c722b4ac94c03d31561b4c33459278f3e1d048dc559b872e12943b09831000e6054c05959b15bd6496c9186c3315619a2c91c5310d7e199ac19c7a92b4660ca9f8c6c327e164865788b0315ee5024579591fab460d0ac7cc14331f16476334866d0daa3aaa424c8951091646e1b98159020d646600f835f0469645e59b8ded151d645659c8ded1521644e2898a8eb22320f413b8836b21f2c845998c9b1515)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31145038b6111461cd47e482ab0fa2221c59c8b1331f22d5ac99d97908f20e5ccbd8b7310de63ae5278c87326561f65b098738f762db2be8cd5b10b55e4e5b58b7d1b762e22941d97900de5e64849866d022a48a4cb883151afa016423c87712fa20e3479d89eb04a60734bdf80310d9e1afc250928330e663accad979310de29945bc8b5b2c662caabe8c47926d30e5c5b0936916f236ec5c2579989fe01bccb8831532f2016423c833b32ee1d9c129838d07825dfe5b8936990e2293c509977e89ff01bc02c997932e213ac27f90930cda04543b59229112a1a6418a84791ab23f2c7e88397071a094c12c80310082128436786bf2fa13f2e5328a5f142a31147e5921db0da228a27fc31532ee094c1c68397078265f2275d97132f201bc02c991d023613ac27f876725762e9c020881d04b2080c17282c089ff13ac037997132f201643b884f709fe2254c8e8115062a2f7440e8259071a3f041e882e12e9a0b027e0c81d30f913fe02c98c289d701bcc8e8115023665c418a800932f2016423c876d0ed613ec27f84eb30a2630c34c86d50d82010412c838d072e65fc1e093690062069c2508085318e5c9c0788fc116562b3c90e8b3c9f8321c45278c512f323f046818a911a822a32cbfc315323a046cc6186d5008209641c6839732fb11e4b99d73332f72de45c28dbb16cd5ccebdd8a612e6565e603787412b0a65c2654cca910e163b636786bf31d965de33386690aaa0454018597590e229346228b7530da655acb9cacb07c22bf2cb8d82700dd65be84997e6b2db2f2c435596b806265a61e0889a993f37644018c9eb2cf094c0e7596585fa2b34cb1ce5b15356586c368e2e9c971ed47258f62b2bf0ebc57d4ca9b29e32a2caec2230581656e0ef8ab4ac7b58f4566595990de29346229957b29e2292c8cd919165165565b68afb16de654e1d78f62b2a32dc4592974f1a61653e57d83e11591653601883bb2ca9652e12f8394b293246450d59479afa5eec5b0873517c2299c7e88b72b28b1a14593594396e636ee6dd8fc8b11f623cc3959419b7e2ce2c9fc04104125efa941d8730e7253549418b2b170a1a145ad5873b0e62da2c47cb7110de293c509988eb27b046c361866ab2772dbc5928b6d2e9e3a5ac9bca71190e2dcc7b18b6eaf7f5efc02058218f4e638441442f7a2e62cda037d93700de0bdcc1087652f191b8601f86e0b26b2994c99cb6131b736845b65821b26e01bcc9a982105ee64cc95d84ab005a00bcc6d49d996ea2dccbad89d8b1b763bc30e86670cda48a47df8fcd0dca0024c6d8e14b26764cc037593780de64d431785ef304264dc3b19938b26f01bcc9a862f0bde6084c9b9939a57662bac9bc2f700de1da4c0e593580de608425699338ed21d8c17b981cb26362bcb888eab325f00f4bd5582180de0bdcc1059058c5e5e327fac5b9007a15f47fa4e0fb1c24b7470742f7912a016417b9905257612ac19d802d0cda1b5c36a8fcd008256c470a590596e601bc02c82f7320964b65b08aad145a2beac82c769320a2b8c5b7992b96c2294c5565905916a4a464598d0d8dae1b5463542f780de0bdc02c874110d63434c8288792522641c476866cb20b016445988b50daa1b5cc82592996aa416c93c59058bde62bcc7d94009a1b01bc17b87410eae1d7c435805926aa0becc8286370c3a21e494888b5116619b491486d501f65fc4ad1834316e63434571992795f60f5456459058bde2b8c5b98b6f074a017403382fb155a2bec0078311064a2b24667899126594a4645a88b3320a500217bc05900de4d5423c9291095e12b417b802d005e13ec3b1876930a2649c45a88b32e421b5c9b2844d08a20d5c0d25927b24e61065928b73302229944eb9840a52301bc3a0874b0eba4a44c09802d320e21aac81d903167d649e9aa9925ae9e2c92c8ccb810d0a2d62ba7d74f16e5641e33692291d01640659b950716495796af28c98b1f34ddc2ca5811b1ea2232771cb73109322344448ee30f6a2b9c64c8afe80df2254037483596ea61b4c08479fb16a2dd206dc6bd0ccd01be424879f01b601bc3ad883516e9620e4298452906b620c41a58f1867a03441a258eda11a63ae5278c5116e6640459b58e596f62ce45ab9409164d62365b8985d90de293462293f1b17e229a06dc06f1092036c9f857f98b0e132abcacf6315995c6e3da8838ad7321c45268c452ce33bf4c2e88a4a4cf151c77b40cf9f9e033c57250e395c640265d28ac881b701bc424879f0e82016406d90090ee6438c0579266a1c72834a6b50098ec25e5434c86bd302a5e9c134d86d1995036e424900900de1e7c3a5874121c65c6cc4698e5068e09a4bfc85ef2ce2191c06b80a101b65c54b5c800eace3192c5b8886f149e321c5b98ae314c60e94c7587cd0f862dda134c79f00b21d2c424806f21c65c6cc4684a731ca2dd4c36864b235250ecb8882272ce2003c1348113006209ac14a839716e221bc5268c4511465d6cc75c5d50dd221bc5278c87199e2dcc446888b0a9e3c8c57158e596ea2dc4c5ad86d10de293462298bf11496236c098b75311361b45b89811999a199abdec9f915cd5d664fc8ae4ae37438c3b9564f80be003a871c84900de1e7c23c84a50ec260c4c05981521c6611c5278a4d2a0e321c6228685302261b445186993112591e0038ade9fa7) (ReplayFast.packedGroup 6 0x58cc5aa4a4980de08c423692291ab619b408a846f095a1dd423c849b1cfa00c4708861d16ea1b949b482ed14913846037846d0cda045423782311cfa48a46ad84ad001611e42f7945b14922dd26adc6d519eb3b4c0204a498eca1d5c34c8b6116e65e1c539976b2caa650a3bac89500de08c43ba846d0d861d8c3ab8cf5149219b267ac62f31dd2fd6a24945a8eeb01bc36186bf008208c4236866d022a356c02c935508de63843ab86bd0eca1d8c34c84790eea1c045fa84b1005e33d41e8838d1afa0bec5b98b612ece2c9459b9539142133d617381a110b620045ba88a314e6275cbc398d297eb11e424d803105c2216c4008b7316ea5e1c708477588da19b49aa86c30eca1d5c34c846f08f221ac73e838116ea33d4ca79782846301bc23682310ccd13ae1778347089508c6037846d001613ac118866d24525f7a132c6992fe62dd2118c4eb00de11bc2368059095a08c436886c117ea09947248479093e530c4379781149e3144643992131ca2b8cbd98b7284cb11b491486d500821b44005866d1f9a04fca268d59248e099424b87749ab30b8c2284bf584621b54037846d2452010402c96e48e8361c4570423180de11b433684eb00163f3409f846f095a48a434c805908f21d045fa97bb1ab208c43b584fb09ee125c3878fcb2e6908c60058fcd027e5134118876c97eb11e402c806f09d611b4914846f095a19b4005944d1f9a04fc3a08bf50d3211e4c428b9397262bb25fac69919ea2fd43b3978c99eb1afc8c6845097eb1dc4177844b068e2fd4c458cf48e830034005846d0cda3f340158267027e48a4a2684790932127c3a0869910461dccc7680412fba0b8c225822905811d0624f800b08da19b47e6813f2452513423c98ed00821d0434c97ddb11a2dd23a0c2e708a113ae037846d0cda045427587412fba1254c54876ab1ef077c55156619136126cb3058a9a91613aac47cc4530c7653c45357dd80de11b4336811532d613aa3a0c49d32d513ae037846d08de12b43368115245213ac36a86d10d8201043a097dd1c93392413257dd80de11b4336811508de12b427586d10d8248a436a804100b21d0423c988f0e822074237849709361dc401882dd21460e04435474188f21d2c24c849f093a00c412787412fb95fa61578294afbb530c4378a4f18a2639464399510ee62dccba182dd1ec60e5c14a4741849e1d2c3a057d1976e61641c65793914e5dac6ec963caf032ca4c8c950716752ede12798a889d72edc037846d08de12b434c84792fba01bc236846f095a2edc411866d022a48a402c84790932127c24e877331da00c402082dd09d6428abbfcacf07c22c02bbecaf91a3a2b1ab6fc20705815956caf8b72a5bb1a1471850a3849e657414a4d5b855a5b7a5dbc06f08da19b4914846f095a2edc23c8d5b0ece5dfa6adcd5b00de11b4336922908de12b45db81150d3211e43b88bf521460e5ccbd92dd00825fa417297d0a5bb11e4c76936909360bac01850a388f22edc5fa8771022a1a6402c92dd0062156424d98ed00820b9485152dd8d320bac9b48041049e4b7414a53698afa162c42d4d5b80de11b4336922908de12b45db81150d32003423c86bf0082356c24a8767006207bc12782e126d20a526adc06f08da11bc256866d022a016423c877105ca5954b6f838d072e65ecbc98d5b2efa5f442ac96669ab70b941038d5b05815df6bc9994f2ef95dae57e8d1d15955b7e12782b92ed600c2b2ac77105ca11e41c0838b17ea4b7414a80310ab2428e851885aa5bb088c16090a39002428a5dbc11508f21d2c24f849d006263b4020824f0e830b8414a84eb870263f2256d22925ba63da037c4eb00de11e45db9655072e12b43338669084a65dc5ff85551d560e0c1e0828f30c600fcca387410ebe5d52256c89500de59545db90930cda0e0408a922909d665bcc9a86d5008263f443581c303923b4c1cb84792dbe5e0425656df872e11e4b6f97818ed22dcc7e8978114c95b7e255876f005e0f4483c82e306aa5b7ac9ad655176e64d4c9b4d9b9afa5e4cc3688a314e629c450a8c871fa2366ac9bc699072e64dacb8cacb1672376c548593796de2dd4936993716d964d65db84eb2caa0e5c23c87570eca2dccbc39934aeab39f4baa5655976e01bc02c9971084a65dc18a9654b2e3424cbf38315071a62460e6886a976f01bc5db997117ca199c33493b517fe046c1478531001e1c9cc48597180b201bccbe97e700b201bccbe8e8332d92ede03780591e522edcbf1593387161eb25dbc05900de3ca4cb897e689d713ac0378059176e65f4cbf9979326565fe02c806f09d62edccbe97e709d601640378bb732e265f69a8866531f165e6bf38e8390d219947414f29862a3ca2cb8c66517960e3ac99d9330aaa63aec99866531f22f2c1ca825704ba00c40a4800f31d6608acadd8210cca652e5e6838eb26719b41c187acb1f30c54ca558eb82ea0192c19c6d7062e04749dd9822976f13ac03780590cce19a49da853104ae63ac12b811b17ca2ffc1478bb7306563ae5e6838c89d701bc275930511355e665aa8afb07ca23ac5e18957030e5542941c203058113fe0ef8aac89d701bcbcc909324521a6427f84eb32e20c54cbc805908f24a0c3b39933071a096402086cf0d7e2fd4bbe8b7316e221bcc758d7d10de293c5268a571426)) (q (ReplayFast.packedGroup 6 0x21bc5268c45114620044538a57122e175432586e90d7e1b0c2f585f3008218c4bfe8067151e0b9c66280131a96024c8ed8428a4cf2dc44378a4f149a31446438c451a2e228c4538b6d16e62c445928b37055620342e0911d2a1e0574933868f17864b161da92c4a4cf37444468075076a2f0a683c8490d321d643ad80590d7a1b3c3698b711a0e2dcc5568b1116da2d54020829710ea332c5278a4d190e311447088a702ba17ac2f9861f00ce33145475195876a2232683cb7110de293c5268a57190e311450388a3114e0aac6838b73164a2d54470974f2329341e45388a305562dec5898b2716ae1a14ac18da890932dd493388490eb201646838b7116e621bc5278a4d190e311468b8b6d2eb62cdc5aa8ca311460f4c40788e102ba0f943008afb10ca17ac2f9970f0c8e03a41cb80e3089d341e5b887591092341c02c8871149e333c56482fd0cd22f94b5d93cf00ce0c9c0e89774ad77016495c4d079cfa1c843918d072cd75aeca3b52679092016433485eb1c7f17cc31892148853004c5b6886f149a311452a89b5128e293c6438afb030610a471f939913e21a442a592669c7f229445183e308561adc477893d21b110a6446888904fa10a44528cb52cd521264248e3f2eda2dd271fce3f10921d645f286670cd247ecbc1838717fe183c30b864901ae037422757e98a5a003abefc00f2fb314b40204e3f909238fc5b9976d165e2e1c5af97f7160938fe42487590cce47ec71f5775a8ee1d4a71fc6170c1e192405497d9165e2d7c5c48b051c7e5ebaa9cc477001d21263ac875b2eea54e432285b30cd204544248030aa735dd43ac875b20ee036c8fd8617011254e45b850778c4a41dabc8ccd300615dd6bba9790afb35f645b8579196ea2dc44388a4d149e321c65e979116e62db45928afb166e2e843e187c12a2617041f283e32fbb329c5e157d990e232f4be7d94f2f215ece5b88871197a2dd4bc8cafb24022dcabc1d47710d55dd6334811b0eb2036c8fd8be50c2e183ca3b86251cfa02caa9ccaad16222c94547807319894fce14783d0909321241e983fd07fe2dc45ba8871149a311445288012eea334a424c2ed2cce54e4228830f27e60664920838d2fe2094c14188490689341e8fd8d06af030a3c1c8576798e22b22bafc041023619baba8c3af16012126424820aae8b39745715735af9e2dd2b96ccd11079595659085a1160d57b66438e4d16d954ee6b98afcaa730bb4b338451089a06841b054c3902a2e3aa2dc7570ec612c292cd667072139a65518b27164647f45784d9b8b420b4c7348a049ab32db4c3695ed16c12ff65278a4d1426311490e97d890930ad4bf4477587822ff2037cac91ee22f0a02cc06f001611b4237823100b2199a24ac62f0e1108c644d866d245221ac1c0944c80b31dd4037846d08de12b4118800b00b211e424a8d5926aa647436b86d11f9a5134015813f1092366c24b876924b235f4bdd8b610e6a286c6369841252364b4a03525988a24d944594d9bb23a3f340168479096261dc43c8a492fd9212636a86d700820a5cc8e800b1f9a04a407d93550da2003423c849f31fa0bec18c8d9b15c62dcc3af83a5116620044248a6514ce297c4eb8e6712ea6394c9097a32fde0f641218b6f0f6a20dc9fb8ffd15512126c0d8b5710923d8cc8c4d9b869629226acc4950eea01bc236846f095a08c434c981f2ffd27666be975e8e971b3cb964495892a01bc236866d022a48a43ba846f095a1d2c4ec86d50da201046ac84791b3535662378479093e125c24d97bb1cfa21ac018838107161dbc16e82951afa07445b98b610e6a286c6368ac92b122bea3a5c49500de11b4336811524521dd423784ad0462016423c89d90daa1b44020874b1ab2366e5928b73166e1704c9d4d59892e126c83c876f2cce3c7c6ac49d9892a01bc236877508de12b411889d91b35491e5628685157d3ee6ca28b569b371a645ba8479243a29cc5388a77142a321c5038b731b365eec6be97909b372d545b790b5164a5d3c70349d9892a01bc236866d022a48a43ba869908de12b402c8479093e366c02086cf13b13c865948b3b159a376c549449580de11b491486bf008211bc256805904624d5433681150eea1a6423c84951e421d7cba24f2188da48a435f804126aa19b408a869908f23c847dc50a3af7629cc5388a15190e38445b48fcb96ca2d8cca98af89e4311bc006849d1cfa208c5ba820d00625e4cc36824f14ea0b0473382c316e6603441c8e498f6a2db26cdc479093e125c24d80310ede0b7441190a3072e366a24ac69908f21d2c24a835505c63c846cd4e119f8a442c5574b93871a0ab422644958e961a6400681ef0e9611e43b78d9b092a0e5c5c9474b8e9612745dbd66717272edc0184775912a0164037800b08da08c423784ad0eea38443b287570d3211e49488b9316e65e1c53993f09c231d8c3ab8e11096200b492c4e11b1de21e43368a4991da3f323bac8950eea08c43b287570d3201bc237846d00b211e43369229095a356c5248e491cfa21ac1c08b7310f22dd4708862b1e3e113c7e54e4984621d5c037846d2452356c23784ad0d3211e45ba8e491cfa3f2eca797509c931dd4118875700de11b423784ad149248a43b2846b001611e4724953b0c2939265b98e119afa5e1c5328b61164a5d9c50c8c5b31ca) (ReplayFast.packedGroup 6 0x95c01859858fb26602a8fca5911aa293c64383b32a3e2232cc1c22d16c16606295855eb2ff15344445511876e5442a66c689299965ee0148bc1139a2e642d293ff0df165e631685ea9c1b11e47068058a81f544ca07596f8d722e645e0868f26be2232cb5c48d0f9e1cd2cb3d2a12eb565762b6937eaef708b4bbd8d5110e2293c667992d29162b8acadc16532a304fc0d159478b6a188438259458be618d490a577b96e608b45b68d7d155a5dec5b0594383be5342c9bcc871b215aee50f96bb181d64662ee832a9b232bec6c88b60a61302bc98457958b422c42b10ca6316e510a65268c452e8908b65ba8b712f5e08b4c8c87dd0e3e1d4c0e884292f2a079c0f596210a56483457d993590e2293c6678d8915c55e56bca84292fb56466c8c8b70b2432ddc5ab905f106d6466bca8429045a1fccc5a58fd8d8619a2214c22d0852324408a97950fba2dc46309257243963b65118a74afbf47ec3335795a10a08b61168b74a8331a3c34688de9e1b0e7c786422d845a2dc29c1c0a1001d13be0188f9d001d099630b84ef0c2508b64378b732f5e09941168ae3149e1c7c5f6cccf190e298c5f68c289893298c3d89418845b09949c188232fb65e54571886f30da293c5268c49190e25dc62283d307b62dcc90e8afb05fe0e9453186990f625ebc333866901f60ddc120822d0ea651dc02f94c6845b079c111822d28760b040b6805f2fbd63ae95c8668af2b2b8c437986d149e29346438c4516e60e945d2979515954e0e5ba938316e150664bc8a7306e622941209418a70709943ad864b15c6001c374886f149e29346438ccf12ee31145b98aad074a390c53184b52036153c62488a7196a3dac9c158a9874a0bfc1b9588983062f0abd7c74900b13e669cc88de84cb10a413293112f5e0c3c7cc8b70aab3599cb614f9996e604543d895591f320e4abd7c42904ca4c443f087df2f5d5f3eb33866d0f3a14cc1c997b3888e5842bd7cb71022a5ebcb3393b50cda1e742989259267a52e2bd7c7b110e2293c64397af17122e8458257af90e229346229863106b1a649da473f90e2311c2d3d86d114909965b884290e920994bd7873f2f661d842d3830f07f62e743fd855710692e761dd82870719169e4118b750b4e622401783bb051a0a1c223838d24b20c5408d8b9c84cb5ecc21482652f9e2dd4c44c7fb0aae6222132d7b304ca5ecc21498a90ff6155c33358a996e25ebc1dd8429050e111c146802b2f661dcc3a498a90be617ac040835301c61152c54cb7308525ebcbd987b116ea1dcc592826b0426109c564886f30da293c52a8c49190e399c1f8888b11122dbc09e868d177e20e2bd7d7b308521ec4bd78b752f9e1fec2ab86670d32623690e988b94e2321cc3b8b72af9f0a1c14997ceaf5f10a4bd987b12f5d5f3e187838d0b4e2dd2bd7d7af16e6222cbe79750b0ef2e8457d57cf90e232f4be78b74af5f299452f8cbd188a5ebcc3688a510e25dfabd9c4290e7e1d6c3f487f7109e0454bd9966730e261dcb61c30f2d8561deb33811530ee05dc1fe8e56b10b22245b95877889a11440cd8360af6761c434c87b11cfa5eccbbf88711952293c5c4956516095dfebbf8b86b0e304543345823822a0f42bf4cf591ae54da6c118be4851301643a9875b051256140f642898eb627ac2148289051e07a42238ba717f64da25d3d7e9174d4da65e588b502e24da467a586b8daa2fdac20c81b10b5607e08d97ffacf222dab7ac28f186d534e1ff94b987fa0102214c89508515016c308040a33f0c541ca82c12de9111e18b94d28853111c38f8429233e5014bff97b929715ffea0298210a6614acc75995aa33f01642148447233e1c7c5f297ff03d24ed2bffc059001e14cc23b87a70b126082223c44716e95fde69588a4afdb131423b44478852111cbf697f397ca51da223c429088e5fb634c97f2aeeb1a641344447888e5fb4bba81e72fe32f94b16c669022a00c4b16800eafdb111c02c81eb0ea55e063da878d2d7714443334447885261b42d384470e2221a4a3b811d17ca0e541c7869904820e5c6658b7f170a392c5bc44478852169c3b98059088e1d4c4f5978102365aeabc0c6990ea627ac90e8a751cce169cc3688232f0207b418a81bd072a0e3408a866527e6599c2af858f0afa010416082c330d5111e21485a700b2111c08d875313d65aee5e583150729169ec3696bb16e1111ebba805908521dccbc081ed062a00244f5838d072a050c9f9803128a62dc41cb81ed037a27ac3b988230b4e010416084472dd25fb2a29c5f328a617aabf6cb7310de293c643888d303664647b18b568b4f01642d3578193d661b44118289051e07a45b896bb071a0c5c1878b9d841a0b040208b9d001d5dd602c8752aedb0eec79d99668b4f169c291855eadd31c2c2808708ad770f4c6254bcb93d65e040f64429ad7610a43ad80590e3e4d2c8ed8a4517761eb4332804102ee63e45e58394ad7710a438f934b23b60104b00c11b0cd14d2e40c934aabd71894b005583abd607b2933d1fb0c2d476e29888170f4d341e90a8394885310a45ba484987f65ba2214cd0710921d643ad8b7100b21a649338b7310de293c5268aad16222db459b8c87188a228c45382ab07a610a45aa88e1029a0f942f585f30dca2bec32380e90afa160c071855f198b599c22744298d32))) (q (q (ReplayFast.packedGroup 6 0x4b641d3834721da2f0c8a78cd523aa05ec062844b072e12028deca290446229c451880103aa0f4cc7498dd317d445606d92bb222928a66308b732c6a66745148223045a07543b38213105a228c453880107a60aac4378a4f149a295c52c8cbd190e345c50388d53352660cc7f8b3716aa653c57d918321da3a3496a832d075e0f945e089052f3225642b996db237963fe3b382ef31fe17ac32383532cce112c07185f2b307228c40088a707a63ffcccd800f0e4a14cca7193bf0e9563fe3ec852b0cda1eac1c198feac6b28a4111822d03aa31845b9876733520aa437485d5042620b432588a3114e20041e982ab0bd61864318886f149e293452c8c87199e2354cc18b37151e2bec8c18d731742153c8e696351eda219465359a980b24aec9738f8ab33b07543b38b10b30b599c10e598385de599c2288703033e660ab1ac3af2c6928a65148b70b1bb0d1c17787670552114c226819f033206840189983003e0a3c2d682352dbb081c0204a298eee088c11681d50ece20b45888b61164a2dcc4378a4f14aa29345098c51190e26d462291832a22228c45382ab2dba237c51488110ae615a4b0456dda9062184a8756359ae60f948e68039026e5b72b03c31f0bc50aa62d982a88447088c5b84da38bce177c03a8da2844708b45b08b732c6a088c0ea960710dd61ce0cb97aaac0f293c3b39606ae7f53ac57d560796da321c50985d50d325aec4069607162158d61168b61044608b46be81d50ece21bcb1a8b72ad672dcc4378d7d2c6b2c945278a1330e641166bf8b108447088c7c5884d0f621a6411681d50ece411433486670282584e95d85f2a08b1a647ce886f149e321c5b98fb311113e76385813f0cd1088e11180590d3241147ce8b72a08b19a4333852b171617ca7cec86f333a088c5278c871f3a3eccb9f4f9d94ba016434c998500623e7434c800f2c2608be39391db045d297600687252d6508be0208819313d088ecce87770d3208b4416826b04462da4570822f16a621bc5278c8725b2390c531868928e508be570826b0eee20b41178b2310de293c6438e4314c65444346947284471a64cce822300b207543348a5d00b617ca52ec66929c60bac0158059023e003c0b7816533520f2c2298353083b519c2f942959c862b7a117c02f0cd2538c52e97ab2c49088ecce869904462dcc0ea8767005619a433395d323f6185cb1a422396e6319ccce81d510de0bac01586990ece192c5278a4d1426333c4bb99ab208a19a4333992301f6574c08c8063008247ec7c682510f521c4430b822323523b1c46b9797045e0e5c77f8ac8845f1ba413598dd03a21ce439b854d0bae3c8a111c3cb052a088c11782c106821072822c69929c60baccd6800f0e4e447c8ed8847208966b61e599a9001d66aea7182eb0056604444683973352003c33486673246574c08c91fb00823e348d482510f523b1c38888d70c2e390cbcb59a983ca095414a59a7802a1392cd2cd83151d668e1a981a108a9667634c999d33431f6c9da599f8a564d42ccec699333e2f943348667001e046c298999cb33f1c9429991db26965d7accec72726960102cc2c5b3330907560ea8b70aef7272cbbd56cd9ffe003c39296ccb337047418b8be5192e0e54cccc6d3332f09740204fff8e4e0c547ff5991a6a23ca42959666b2cf2994bf6d201281f0f8ca0757cf92c64802bbdcb990b4a060437b41d5845a07545b0521b8e4a14ccbf641d5aef6548411687712ef60754aa2921b0f6221347c59967000e2ab45b98ae32aae2bec08a97ceb2cf18b438792a3828a17ba90dd967045a1dc4bbd81d500b266445568b73000e2b8c0ef8871149e29346678c4524362bec1d792a3065566561fd830f0439486e45188a710020f4c90d5993802e087a90dd5452cce08747948869062e486c3d3599180b208b4cbc8770b2cf08b43b8977b03aa551434c94852eb6186ccb387db0cd22e2c2f75967845a1dc4cb381d4b2f701642f5596780b21a64a429966aa8b1f6429585b10942157a72ac5ed1af701ec00741d5aef608b43b881d5155a2d84a908d7b0fb214ac2d880590abd35ee5b98b2509a620b4cc88afb1af621bc5aa974f149e293452b8cbd190e31145038e8d1b52228c453907d0f9e1f44155997a9af721bc5278a4d2a8a39546438c450f62213c42088a7111657d46bd4e558b6a2934aa28c450d861afc72a88a2b323109c4389101149e29345718a13190e333c62288a707a6653c187821d072e222c446947103be6466c8c8738b31f14ac2d8855eb30f01cc0c659839f165e42b4ac81905ce0ff4afa8450843b0e3c1c68115330d0756bbd9521330608b4bbd877109a620b45568b2516e621bc5278a55149a295c10e8c51190e251c6228a0716aa5d3c6d486a90d5622343e787d12d2a0754cc5d14d114a0a74153821883ab075439985e71a6204e46d1569591d6663c5e1421d8d32551410e8afaaa8b16d4154998b102e411640c804103321c2a154c7d900b2661210ec6e90d32134cca38a4f190e5514592951314b223545268c4514aa251c6288b370d6e1ae42e09901178265bc49489a9058e0f8c21a88a5031a0aa410e80c5018631a48229694b2032c94246868d320155163e89544b31f272409a85a50df527ee39289fab31b153c39a598b8b6a66243ed8cd2b31300c40cf96e8b30f) (ReplayFast.packedGroup 6 0x2dbc34987b116aa45c46888b25175604a468b880b2412218438a921f166e186c2f793478292226290fd49529e630ca904cb5522e221c452b8a07149e284c6e78e0d0e6a078495085f32eb64854334931d0dca05347fe921f178534465aa8b6f00e650f46888ae322932f3c44c4693975604a45478871149e284c3d888850c961ba43498b250c5a17bccbc903f241205240a2807d092e4524854d585001d1a4e4388a4f199e3144039869310c2218c9a3469390e2293c6288a131b9e1cd40f086929e9748542f74f3da42a5c42349c48d176200a434991849a230bfc7b7908b1b1a4d6c2898e0904f245121e6c3cd16e1159e82890a8879b08b40ea876d0ed601bc2b383cd1a2136bebad82689a232db4c368b6f10de293c5268a1f188a525c6ec85111b5d0f36aba8b5516de0d4c26983cd0a0218d427d862910de2c94bad8b37149a17046228d170c0202246888bab03363cf40338c69090a4d6cbbb88a3292a05747a54d11b30248321e6d57516aa0d4c00d83cd2eb62cdc4378a4f149a295c5098d17140e344402c8e0d175621840cd8601011203da688c5eb164a44742e080890bfe03dc259817b1a210f36aba835300364f243f18bab033603e407b807f0282325c1e653c986a6006c44d83bf18c60f1c295866d315e574c07a43cd8b7619b433483cd279155d61a9801b034218ecb7492f90d7e1b0ca5297150081159e5b881d52aea61b4116876b16de58741cb856715f62d545b687b310e248c46658a590d325d6c37788d50c5243dcca78432b36f18d42f5456783aa08b43b584d32aea35f45b7986d0c961ba45b687b30acd58760ea957530da08b43b5961d10e2332c52686992eb6311431490f732ad66ce43285e0ac3b0754116876b09a655d46be8b6f30da192c374961d0f622db42b3cd4110e248c46658a4f0a8a159c50f85a30f1227244dc937eb32b081411a5575aaea2dc2b0ec89b00dd55d6037822d03aa1dac3259575072e65bc5d58bcf02925574b0e596f912a01bac80c6a52c45587657d8b25317e2b8c17f887122f2293c5268075199e25dc6228e5d114e32d46585575913201ba8eac3e11b25452657d98bf15c60e6417f887122f2293c03389772292052a7a5c80b186501be0378b7482bf27bc9da40db990e222c18d8f4a80df08b45b080db03aa08b45b8876b09a601bc5b7886f149e29345b98c87188a345c3e28b552eb62cdc45188a726b622247bc918310161a2446f8bc3134e057430086050b9612f2037c1d501b666cc1168b710eda21bc5b791d516e629346228a4f190e1f145aa88a326b6057c4448f792306202c1a3868900dd53d618f8738a5271b3c36991a90081057e5278a4d02be321c62286cf0da6222c4538041072e0f4cc5d51d596e62d543e286a90d5621bc5ca8a4f14aa1bac344868b190e399c41f883711160a7c13a8bc281b708b45b099b303aa08b45b8876b0eda2dbc5b987c501b64a4c4378b7316de1f14374864b149e29346438c451a2e2224445918314c6228c93688a7072e04f45718801101620241e98fff29ea2a3c8ea85d50c5a473429d821d0bd60c5cb0e54f586a6068431d801b01f203dc225977305c657a4a7151d5966e2c94c80911d02ba02345e18b9922ea4752949c6bd10e2057e5b98b6f149e29346438c4514c6228c93688a715c62004a7183d3336d036e5b98b6f0dd2109c26982130c96036c4378b370d721adc3e28a4f14aa29346438e67188a2224445813d2aea202c475895713e2057c2ea8691004e4a4a0afcb370d6e1ae43e28a551cce29346228a4f190e22244459575101623ac4e48c51164a6404cb785a329e9036e43785f716e62dbc3e286e90c96293c52a8a4d190e399c6228baf1112222ca7483972aea61b440588a10d76036c0af8a631b2614ac5719995159155d609e8839106e229413a90670a8e55d2cdcc0290d2727dc34959b79ffe666c00759b584be073acd9c1d5045a2dc45b78b6116e65c1457d4c9994fe2a0464c8a96b36316bc38259af9d4e2252cd6c04b00ed426e42d909b0f555c0646f90232e0222ea0eac1d516e966ae000830b03620dcc1bb83d9020d66a618a8392989b1ce46268e26a22f05dc88b59a7856e0e3accec2ff11ad660e17388192be963fe127838cae172264a908895198e3a9c0a1970aacef1bfc0d09676b1bb170455f5799acce0ff422843699426333c1b489c683ab07545b850639bee0c5c43541d583aa5e6434c948b20c55e6677a81d4adb7236ccd3506395c6318492e9062ad9b0c7c63456b381f637eab1ac3472aab28a4412800ea37b0e64218511585fe2b6a1d3c2ff15bd088e0b2804083ab2dc41168b6116e608b40ea876704460e9c8de911516da2b8c3dd9352a37b2dcc5b08d7d16222db459b87bb10de373c5278a4d1426321c68b948323aa35e46d092a9027a237c0ec831b1176173446b5115874e088c0ea8767045a46f45b0822d222a2dcc1b28d7d0c962c445b68b550f76373c4378a4f149a32f45098c87143e3114a418fc923aa228c23f92d5101e20340ec894b1372092c28f878ea3ab1f446e78279111546f6b598b60874f0e9c5b84a2986225552240cfff2d9a003c7c5853325cd0e9e1168b6118c246f451482231146229c15583d3333a07544378a4f14aa295c64389b5140e4fc421382ef16e62b8cc748b551ede)) (q (ReplayFast.packedGroup 6 0x334e5fd88b68c8b61ac8b842958e3e476a071c1ef210a45c432286c103de1d6436b86d50d325ebc0718b73306621bc52b8a07149e321cc92829484a31c7c40a87d51f3a50143d4989f1a8a334c7e0826081c72dcc36086d10dae1b541288ebd0be617ac32380e901c601fc229844f05da0f3a14ac889052a01043d8858f1f81094636086d10daa21bc1288ec92d7560ce4378a4f190e5c06c92981084a3293c643981104a23b1c443970ead7721bc5278c873022094444385f30bd6191c06980e9067e4dae17d970e8c8b07bc84291710c8a22d27d9c1652f5519165b9917103de5ebc9c0936b338e1d647d996bb0816102432286670b6616b4ce656bb87a621bc5278977330219a407d8afb15c62b241cf99ca9f674dac8b88fb32d2f102ccdd55d38a4600c29c0c8150faa472a7d9cfb32ba545068a097a2a6d707bcbd792d98cd217cc0b797aaa3971c7cbdc87a91c1b512c3a9448197ba207420998330901057e298815e83df07bc5b8433982de48220f7cb6122e2472c0f783390d823544706840116da21bc96c8a4e9c1b45c48e583390d82348470699c703de35f42eb886f149e287c5b986c10cce14446078d0d900222c22ebcb27167221bc572936b15950ce68e58d51239645c468684011c1a21bc5268a4f143e321c50999c703de35f43258b6d06722dcc9c094d11f9235e417d98f70bae235a96cd6bb16e50ce63b38b252e9e0ce2686d1cb1aa238348b891cb10de293c6438a4d338e07bc6be92d933aa5a5c5758b2d0b82235c1828ad11a4234349f7569790de293c64399251af14b666438c5114262c9c59c8b7b16ae3ee4c728ae532d61704444848525b24d0c3e8830b2e0138365b099d122e2472c70686c10cd2521433392bb2d2e607e200981ead2f45c4b85886f149e67645b94e0d98ca472cced99d12e1607bc6be8a131c1a2dcc6439171080236841cb96972d775aec40088b6b3b73194b858b7322e2472c0f78d7d1426383464399d11b4267641cb96978daa1b5c0209171103a10241739697089a11447f680e10be56766b5d88012f624822cebc6650abd675658e8b332c662cfab49c4112d2567460f78b6ca397472ca4599d0b26f64dc5b659d385fa5c3a9c0cd791f9236843dd94d10a960e5c09e8279071a237c12089b90f164e043c759d183de36427dccfb916f536465b68871149e321c6c88b72867335e45968b1909160ce2ce2cb0316ba2b4459f99c3152d5cfece28b38a397472c3b3886f149e333c992d92d15c5472e8b8973f2e1607bc6be864b338e2db45b0886f149a2b8cce891cb264967465838b09339f1704cce51cb90de293c5098885112a1ec466387351afe04a42a5869514de472a992c86f15c6293c6678c51339e2c1c5778b092a0e4c946c459cf90de293c50988950f6235fc5924e718a6e002c00684751ce16736bec8536b3970c141ba59c9882e22cace3c6d132de61ac45a881d00820996368817302de0994337573f90de293c6438b7303de2d845718b6d0f765cfaa03d82d280e5d2c7dc87bb29d62bc4b198af6b38b2bf45ab8a911596670e0c49438b31f2c0c575986187324a4617f970e84cb099493341efa2e2205494881eeae6f067c3855291a2e25ec494886d52e6d5a5e8b8996f289217cc2f784fb0c8e1dc40cd957586a6114a948d7b1116e10246ee41ef83de3e2c948811522e220543ed93b5175219b436b98330a660104a79c4131ffe003a948c1ef0fae447e3d8850190de2dcc128ca4f190e298c5278c8717422b520f7c1ef223e45c440a81ef2f62094402c8f9d17524824360929100823f0428085eaa52345c440a8771280a0bbc42d5209a9e619a20f7c2512e164a448b882512d2e1b5c36086d51f3a205402c998f0ece010411781ef079612b400798612aea4822c30c3cb102a6184459598f8ee216dc42d82e500815a5e6929170ac3b01f42f95575822601f42f6814b0c6a06a2a79d7ab0be5501669286d50b6d3e76016802f241109468b8881525223e743b394051a4a1b5436b804105ca216c84d85b704a200b49045405a2e2205436088b0895b1c9429984aca52345c440a88b3082653ca749c11d1d26111a7ced1712d2e3e7214ac6f30529447eaa791709f3b225488f94050ee201648b8998f00624a4436085b51f394a464388a4f199e4a44b0e5405a23e45c440a9575022a5014cdec6d5337967063d48869072966feccb8d08b37b2fec4595405a2e222d464a8bfaa23f22548b899bd102a447c0f783cb30d622c445986d7280966f68b8881504ae1ea43d5853117f63a0c45a59bbb0d63af2cc0d86b1d9165be36888b0a413482401857b188161b5c45b5697902a61acb4b97379d7a22cab0fcb252e9e58765b995d390e2293c6439810aaeb2054018852b2e6e22caa79d86b2f6d4f26a019644a43f028c00752098a56587a8b8c06f16e93d2e03f955c9a2301b45d8469395da0e64bd843cd82a20632116d8af0be501be1168b6100de2dc20eac86521b901be0ea822d0c9665bc3d88b6f10e2293c52a8a4d1426287c7338c4500de35f4c368b6d0e6a48c441c94971bb222942a28cd120ce4dfc4dd8d3480df0f345478871149a31145278ccf03aa08b43b5806f32de1a4c6888b2522e2228c34c975b0cd2186c7a5517180de0754cb7822d0ed6134c1e68a8f10e2293c6678a4d188a) (q (ReplayFast.packedGroup 6 0x17fc83e90249d33551c4308e98b1a33b1c54998d1074a01cc9455a13924a4802d08d20112de36aad06c07325034a0490059e996aa6834cf48ae316e62c945ba992515f662fcc0882ff2742321c54791910c560b345645a03b4062c12cf4da0d324a67a2d07d25d20a229c2d06d9793417099443e5a0986b22202d03c2ff2741680e9d08a98b40333a4a0b513195de44c454059e995c62dcc5ba975b2bca2beacbcc3552f19621e0038ad8a2a7454c66bccd732595e6ebcd8b28ae87207c7644d0196362adc6808a9884cb3bd4132557395f22b845b58b2316a62a341ed91f2a8bb2b8c5928b55151e2becc5f91f29ecb122c2d08cab80e6062466e4a338c7e42022ebc9cf0bbd12563d98a3284cb09947b284952f5e65e224acf650bae09945b9849516de2b8c5b08cab0f8a2d545318a671cce64ac3b48b110b4220dc400974311713d962eb826515c62dd47b297af0ebe3024a4d4ff5a1f62cda7b2c49516e62dd41328b6f15c6175c5b087c5195627e4531876914be3114cf4975b28ba44fa655c62f181232ac95d80590aba3fd4c434dbb8fea65ea132cb7315c612545b785d7164a3d9417f83a51b765ebc3af90b504ca2ab459b957326aa0f4c4588801057e68045b695af0f6a15fc9fb8afb1a42309456493e5151d680638f881f008266eca3e875315f60744169968eaae72c942e08b73074a0bfcc928e4322b62994036807513ae258cab98de29b772b8c5b983a505fe3d942eb8b25092a2d84d0093551162680c3b48b1104ca122c59b9a07103e36ec5b65a0791620afc02081690e1218f4d02cc53151d680e7b29a0126aa22c415f880116e612545b78b610f8a2b8c17f8b25155a5aec9fb8b3715f61704a3e8041177a207c5b65a0196c23d945b98ae3092a2dbc2eb992b0ed22c441328b3733ff2c945b999252ac14cc645a99dd11613d965928f65092a2dd457185d726622d84cfec75f13f14cc65b98ae3092a2dbc2eb87c514c6299450a89d713f21da458899e5091643a459b873503c21704ab0950f0bc61a3c03693309ecb2b8c5b98495164a2dbc2eb99251c86299450a89d71eca2d843af80069ecb2d5400387691622122c7b25979a5b222d24f4c9e928d932aecbc84f70e1619a40b28caaa8bb19a46559229021e046495d945cb3f7122c8ce59f98c721e0acfbd7bd1705629e62298a6b3eb2bac5968b8933e72d7454b8b03310247ca67accf5152d67c616f82c0b3df22d445897852b5d629ec538b6ab3db18cc2f5581988ea199a604c62f0bd5099645a8f9d11620994ada8c089f67122c58d42a5854a222224ac5d70eca3ecc6928ae330321254003581996e6175c7d98d2515c61d943b1981933ca001ac0ccae3074a0bfc2eb875716c21d8c5888b2509162dd43b28b37000e314c547981933d72b8c57d98bf2f9e64b2cf4c61d33c5677e31e9080b1071d8c3b2802106ae068431e80f70e1a52940b99882b033068431e8708afbf5f7cc0c86689f67677c2eb87651f665e326ffc2ff073237facf3c48b2ee1678600580b29f67175c3ab876333ca125459b8d7d33c11256334862f092a3ecc2f75897b12e2b62cf2c62333c75f7c30759e195c62d845b68b2516222dcc3dd85c109160bfc8ce59df8bae1d5c45a986b1162200440e8041081605bc337851118172b8c5b08b6d16e62bec3dd8c0f181653aac4dcd7d15c62db4c4d8b72b3bb207cafe4f9d91623e7445a589b96c22c9459b8b1115921eec245830531355ec6b8197b0b3b70bfc92f88d510cd175e2eb8b70a91f538ca474d1180ea3442931c09700da498aaedc6852bb54c0e182839f29d60f5498159d995e2382454059d5851e0f22ce8c02d0a6d673659c8bdf1521670e5ab818915215b8e45c83d3196e2b8c4bc96e2b31b2b7c56a8ab915b6670c53f45d79dea175acc0cef911355e1601e9784b28b105c45c58e7986e19a41478ebab08765142f54c2b886210cc14c814f18555e0655f8d8114f95ba62a5998cadc737ec57d51db97523b228a0c0991731175e5b9886f01c6175c3b9998131ce673457197031002293c5b78c87143e199c33496e90a22161409f811f0016010c29b853b22822db49698f630f6a5e0409e87890492237c38c88baa283293c64398429f3b58a4ad74bed87aa2bea2ebcb731f3a5ebc07199cd33a25c0c2eb8bed15c5175e07199cd1f3a1d84ce8947733aa2b8c38897af241245042eb886f149e321cb7191daa2833e74a3b8ae310d245041e994dd29ad6756b1494dd29be185ace8d98116e52fb64378bed149d66068b888b907a62b8c8a0ccb712f24502c6ad8d50cd15856b0a8666b1cf673407198e733022dcac73d8e701c66734ce8962931cd6746413803b1f3a5ebc90459cd9f3a639c8b88821103e1c7cbd7804133761d4ca258bbb10d60704a4759cb85062eeaa47d48f001d66ee9888795021e19aacc0c86f149e321cc929842b1cf22c48b858e5a5b222dab5dd6bb116960ce15f96d6afe70e648bc5743984632aab5dc2bf04ca5016b1480409cff2dbc5b099251cfd476eba198e715993e765b980e316de2d8457187c526a53af6174844a995732ac9044d459fbe19a267acb2d1b062cfa071c0e316e10a2640e81ef881222da071d17101c607bc36a86d7051119162f585f300fe191a144ccf522e107be0f780e322e21914bf982891082) (ReplayFast.packedGroup 6 0x63127c9c03b1f255c7e94c971ea8df1a1ca3757bf862264faab7c3152f7d377e3388dde8b8f0bfcab740578b8e015aa79c82129e568e6366947cafdf0bfcbf758c18c3263025edc17717b54c061499300ae2b0d1cb8a55dd8b6a57727f2c7271fc968de3608ef4b2bb14fccae5617807e585a9bfc53f26fd513e236944ea6430bfc34293211c8556961a995a499770f640c08cbab46b1f748b25a338d4e68c60c086f4b45f053c0835a2d97ee3b2445a42958faa0a52d13c0473219688e38f87dd0e9a689c3a7579baf362b9ad0bcd7d16c22c94d05cb55340f2dbc5b694b5162109fe1ed8e5d04fe37ead02cd7d138d57ce30995f30c2d67ce23a8728b3df645c56459dd963a2bc45428c49157d66ee2ab87f8a613189c30993090c1d634e57b8afd296a2bbabcdcaff07b65e6aba1ca9923e62c12680cd0116d552d63d994b4a7a7217c7cf85b6a2c72dbc8a98ae29e5748ec65f953e89af3bd426b4c0f957e2b148b18a7c89af135c9e984d734165d0c1aa978d04ca21ec79588b11f3a22d4ada8821181d5d0e5b984d704ca685c43d526791a667fc57599f316593cae45888b530d6207460748d391a62cba6d8c74d1e5611da469cb0517122bb45af9a0715311c762e68db089af1c741328c3d09ad1426c928a8f11a6390a26bc71d09ae14249338b72ad2f634ca85c54b3371499e571950b24ce2dd464789f8aa17499c1329355116221f421f99dd2b5e15fc3855267966e2b8c13299eb24ce2dd47638b2515922a3c1d283eb17b301cc5ec450996e6135c39585091d8e5a5a284d50b0e3a135c13288b5116221ec43e8c8f1aaa10241ab864333ba0d5c00e8ec7104e15fc2848479166e62ac1ab9a051649542e763871d09ae1caca85969795c62c94c928b55166e2dd456486a5207634caaf8d43505de13d442f550bad2e22d238ec71d16e536b631e9a088e3b2b8c57d974309ae36b4d16871d2be13a5631e950a9b5b68b4ba18e9509ae66ec5718afb04ca0e9438f8ec7164a2dd4564989b317e27e45478dad240218f41ac808912c6389c19281d100ce1d3c079819d262166ee5718afb345a5d0caf8cb7516da2dbcc3687b52be15d0e74a84d704ca68b4cdd887b26aa18f420c88b12e8656bcca8c57f0b0a1c2cca8866ab377099443d863926aa22c415f99ef08361c7ccdd874d0e9e604cd115a2d9d2a135c1329a2d345e410c5718b2515f62dd4c4d8a8ea4971c7c3ea874d0e9e604c9255a2f84ca68b4aef8ec7166e2b8c5928afb16ea2b241d283d5341a17049008dad151e24944b180890e220c94033863d11060d6401080f1033a1fdc3a698130ccd626e1ed989ab45b4d54458986b103a3b24cf44e959d2a2dcad15c39905fe17040c4807323e635c48ad83d907ae257c4b38ccf1a2e281c4c88eeb086e2e6416890589d2b135c1328b25324a2b8c17f981114ca2cdc2e089250e223a52d14ce9b05a24f1ad13d813344b6384d11d44b0f5968861ac887cb43f48f485f8ce49d2b4a3474a916783a2459a74ace953021687654083d514f9686643581c10e9d68461ac9298b3d3308c20d5017a02e32fc62444d789ae2dca511c6230c26569caf744d789ae288c9e9c265190936b61829a1089af2d8457182651b5a30f45928a2309ae36b49e98b1109160994cf599e9159167ae31e90b2b3d32cdc5928a8f060a0e9462953d384ca18e49e988832ac32dd41aa97daa7a718e4441935528fa1024c1a85a9008136b65b08ae3164a135c511826533d22dbc57d8b3716221f142e0848b2ac253ac347868d14ca28544eb896321d21cd42f188630e2a1c5c9e98ac91b5a18f464d8a8ea7a753ac52f8975073e0f549818373008e4f4acf4c4d71446099431c99e916de2beca8587c529d629ac46a8639159255b4d048aacb3d3288c31c84d704ca2dbc57d8b37151e1f141cf888b14ca258c4b78c491b5a2b22c4dc39f05fe68326d6c883069e64b2624c3051b591416259858f0a09135e511826534162c94624834b2bbe0d541ab8c851d8e50a45708ac7166a2a345878093074a135aa14cb37155a2a3ccf48b109893288c1328c851446682c592826518920d3c1a8942915c25e5c54e8a7f18b250b456b5429b4163124b468351069e288c59283a516c22cdc5568a8f0b820bfc62c8c53162211e431c942898932b8c5119a0b164a2d8457d8ac9166e0e7c1ea83050b8268746248bdf151e0d64d0c99eb16ea3494c4d4c49873e25b44b78c87138e1c447588d2518922dd2d0ecb370c7218f45888a8f0916314ad0cc5b50e0967a62e08c58b2570bbc11e823f037a592c0f8845505223d7ac68c2ef047a08fc0de8211057a0aec42e870308a5499eb4b9354929b47a44a6837494472dcccf492671a42288cd05835506ae2b8c529992515c664acc684a5396462ca45298aa2a4cf2dcc5119a1924cd686e9d08a7eb4332b8c5b78b6133fe294c1ac8aaca4cf09949338e0b33c6685e31599ff95c62c945aa8afb340e2a3a933cb55144609945718b6f164a2d8457d8b3705fe4e84cff8a8f1e5f3cbc5884a23b3d222d4c3595fd16e667a445a986b11622074132887b181e20046928d7d1446501a607c627008205bc0b992670cdd288e7648ec70836288c0b785110cdd288e5328a67124a288cd0b85c1166a303c59c5a179646303c5935a1596ea2cdcbad85c12bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x56f41a248c196e62cdc5929a4916ea2d842e0882d16aa2becc928d7314ca297c4eb918f188a329ca04918519ca122c1f188c0b4c7229c45183d310023ffad09c2fd07c2684ad2ecd1106456926436894d2c8b3b4cc35964534915dee18f873691831a9434285c11ae6299453489d7140e4084a0488c12ef5692676997b7af6e22d2d21c63913e564ae31e94a4a0630c148184d398d0a31446438d39281108ee11f823b055e0842487c1891892243ca1c524f8e3e493ac81d90316e61b5436b887d008269642048b6f116620044108b6d1afa1ed482d82a4a10f2b8c564908731d164a627a874cae9f0becaf08ec6ab4b1b5436b95a4ada737b46fc8c48abcf0c4c05a55a58082456e20b96e4929b10ec5b84509869a5b4a21dd5a50a1210ec57187110d821afc3618699129a640c5928b3700822dd45b983a522b6579c5b789f92e9e222c7b187b10f8a2db4c108b6130261d7c3a6574f94ca297c68c8c45223a63a404491a8abcf010459b8b250d323cd41738a8f1bb62b241a591a1080635f4cc18452a2b72dd431c915b13f229261aa8f12929b218c36086bf0d32253444c8895072e0a4c77483c9028e3a945928b75227e27e453989631ae22a3c31e8f432d81253643186c10d7e1b0c37486990c9625340208b7515f62dcc14b98bf2bca579c453868d0d1e29c4643897723d262a4473895304e110eead285090d821afc3618699164a2cdc5718b750b820bfc82888d714e2284489f8a4916e61fcc81f88951aa222645b08b6d16de0a4c6319097337615742ad843b162129265928b370b822b8c17f88d712be0e945248f3524f335c45474a4995c60e945ba82ff11ae297c8288a7116de298c2b3888d2a224b44453854f10124252268c765341110ee35f86390e1e10ec22288830ed259dc33684d1001629228dbc6392529456e79a876322a718e42da9435003a528a79ad9eb03420d5c31e9a610eca0084a5280f901ee0284020808505ce100ca244ee186aa64aca1a4d3f8ec616d469f49b79ae22a324d7c2e53491253617f8af1165e2cb41cc95e507b6579c92e854f14e2321c4bb894c8a13569434c864b135e21844318b55164a2cdc571850932062bec1cc89b716ea62fc92e946f14e629c468c897722e617fc1ba837308ca46bc8ef81bb209126de571990315f60e645928b5510c61c4434c86d50dae3a940208b6f345651bc54789b716c246dcd29916116da2ab458887190e360b4c2d08ee10d0622543d8883f146e258c86d9a429dc30e648ad8e0700da280c50588bf1a322354483911d265a446c04d49b795c62becd158a8f052e0e64431872b0e2e3ac441095b711662b241e9926322a645d41098f4311b624ec588801503fe1684245946d136e1392284cb37164a2d5457188610d325d3c5b98ee132525e3428492791c863cd45328b1113ae3464a0484d50bfd64a65b98b252e9e2cdc34c86d50dae010420488b3104235f42849929341f0d5c43e4ee196e65d3c5aa8ae310c22bec6b98a6524f23b844eb8d190bfe159481259db9bf254faa25d44b0f51640e3f995fda07e35f28dbc7dd10425ee44594ee190c21a14c08927914ca275c68c90530bfd3b1642e8ee110ad3a968428c4daa4235f24d7d5a50d322d545928b3715c6170417f89af189a2dd4828892512aa28045388a6518b668fc752974f236e2dca752d03f1aa233de5b68dc116dd313636a86d7008226bc20488b310422db4d2c8b6f166e2c942e08ae316aa33dcd2e95fd225e2dca4d7cb37164a1704571869915f626bcd078b74936329c492e49af966e1b5c36a8041052e2b8c57d839905fe2c942e08b550d324c847628b6f34562a3c4d7916134a62c44556946f05fe1704cce8ea533b627fc4af84b907b2290480d8bc2935f2b8c57d9a2b151e51bc2e0804107320bfc5b095fd16da56dc4108ac911660f549318cdf0562454c1ac8f43162216842458c4d03a207640f08235002213944d889af18a2345c81092a9176557f617f999d177a284455690972b633d0c5884ec596e62c94b7283d3082e2b24ad68a8f210a6884d278b611d8a2ab26a6c4092b6133de36b86d50d3233dc6a68fed0082225481f87f3081222cc159845118c6155c947c66d1c2a513267bc2ff19ee2cfcc818a87074a4a3a67bc2ff0b82698cafe8a971166568c4e38d3d13c22b4488e834b19ed698e2e082ff074a219c6369a5d1ae22a2ad30c357273b18fc9ce5a5f9b062a62d2ec5c12641696ea4f8006b4b31024b725a57836e690a79ac63f00361da480286e502ea05ac79a5a55a1fe376ad29c3591e2d41be713832503b241baa4ec7692939694638f87d52f7168863b29a20b49f1d8cd26c63f10f5692e2ad85bab4931d9442b55a589ae2dc2174c2e903d65692d23c63b032e1c22d22c4a30061690e46f88bb00da0c92d20c3d91bf568fe03a86870bc168f603a85e0a91b170ca465a0d875e6832470c80f11c15d5618a9754b477227cbc643a9a5a60ea2a28c01b28a12f6617e8bd8ab1b0024ac6593f8dd2526a7c9c1771f25615e392985680af0c0c02b4cb18aea32c26d8c7211b6161d6c3a85ea84a30a541285793913e5e4aa28c63528a143362e090ccaee31cacbb854a78d6e529a25ac89f096946ee31791baab1b0c4cac656778e0259dac41d88333d52e4e1fe8b92aedb0c54bb658c58076) (ReplayFast.packedGroup 6 0x29944448cf73005448e1ff83fd008214c433641fd90da25340fe964501ba07f43f9886d129a4a645928b550b8246843958b730d0a2dd45b6975b15920bf481d8dbf1de2203440788e111de29944eb89252246461497752998eae1c7c14a943f0faa4d2c3a79299249627ac9d884992cce111c020800f07fe664294cc75705de57c4873885e83fb2c94436894d01ba4a640fe97b1080222cc45a86d52b464b0c34c87f316aa2dbc5b68b73324a2b2417e8bd30f6a2a3caed835732054b0e1a5957ca53307f406e87f32585391e4eb8d8283fb21b44a69a69164a0374436894d03fa599c3f99a8b0e3e1cac5aa8b6f16ea2b245b999252eb60bf45e9903b34c62a3cbbb835707a6087418b9299001e2c447238e070f62552c5005a8f822a4c42d46c3572531391e2998e471f7e1e9ad45c71f07f60c3c1a58fbd248a0cf40078f3b33220ef49885a87a1fe0102d42c411145167ce1c1866d33e621aad40d86d115569be4e98d1733dd64ee29594b6b2030e5c719562b98061ffaae3c5331c1d4ec63f48f068ff700b401587fa9b7b15546de4c9f85a6327a961cb7316de2dd4c368b55164a36fc3428f1babda29c26dec49d2fcd07f638f87df0a56383a0aac75300b21d3a06ecb3702aa21b44a68b250b822d5457d81fd2cbe2dccc9283af34d22db44468a6514d2275c4b18a072b8e4614d1980dd16de36f44008807100a2e6478d8ac905fa389c4929123036622fa78dd5952d3e58ac58840dd8eae21ec769887d30d6037407680410dae105478d4dbd90da25340aa8b2503fa597c5b98b55324a2bec1d79a6916da223453289d7281211e45338e6712c617046de87b515920bf4713892503a21c443a8905b106d36f64168afb2cbe2dcc1d78b55324a1704208940316da64ecca987b514ca299c5348dbd13ae399c50380752b8e56545889a331c0e168424386a328be20ea0fecb5515f61704436894d16ea07f49618b73324a35cc52f8c45194e3394155932aa5872004842986d0e3e1f743d3852b2cc907f65ba8b5503fa2dccc929a6e83fb2dd48428b6f25861a94a3785c132020f8417e8a7314ea29dc53c89d712c625bc68c8e67140e23549d8946d066217fca3593d7012e238cd4081fd0596230cd4384591bc56a0647185ff17863ff425d8eeb0de6230cd43842d036d4b0e352946f0b821cac564830f1a1e2db46e08a7314ea29dc53c89d71a32399c50388d522e617fca359a81350a517c96183e3350e378c8c28e0720764a1cd44c30120ad6a1e2188435072e1bc4691889ab50b060404886f9151e1684d41d59516216a0625c8eeb16220624aca8a8ea58717042ff946f1786517c47787b9121226ac41d92c30b42178c94384bcb4ff0eac7fe532b8d4a1a146b9932b14ca297c53489d71a323114503918522e63474d198ea2b4cf2ea45fd5403a776500cd338040b4fb49041315a7b875e435ad3cc3dd059610d2ad6c5a12b5969d6187833cab5b517c41e548791b2237c00b81db043d50fe3ab924ea6d304541ca50ff8dae105445a4dd38d161a24a2f4d0d907239bc21b4a199e1251020aac15516c12306a2f88d5086905560aa8afa91271a1c0c2c1850de9055659b8b251a1a224c436894d11822d545ba86a528de43fc55682d302aa236c5018a37287e51ac6da880b101269d246dc48b03be2854a438dd321d1055655682d303be2dd4352946f0b824da44c98a0314e651aca1f880b101256b4d3a87371422286450d8d1718b6245c4a48c6d043e236c00b807302aa50ac8a348db91b2236c4758bc103020eaca705a758f9220bc5e181810df156b65ba87111cfa618aa1fca73146e0b4c3529445115620f46f483e30f923ff29b4c2d303be170450a89d7128a258c68c92f5287e087c2ff806d00e6005c46c88db2672590c22c8738a1ff2d545ba86a528de084c87f85a126d2280c51b8a7328d61be40c095ad101620245e19a7385a21f246da55ad915610ac41e53698916170450a89d71366346464d85e309ca4aa4036801511b24ce445d81d9184d43fe5aa8b750d4a21b44a68b1121fe29cc6e08b6d1e862a3cad6809301124da456450ff96221da410986a50b82346487f91730bfe2a3c04484b300360d6431f95ab00165e7a9b4c30f069e375c7de833f05760814007840f26d156b6a0d88f32239375e1878dd6918323045b74d0d96c2224c436894d112a45243d888c11a1a2beaa13cdf7248934365aa8d0d166d43fe4eb891312c645aa686cb251afa69cc4c98a03146e2dbc5b68d0d155a0b4c87f8e1e9a1b34343418687284e2c442d094b5212e20fc4008807100a284416888b3175e2f0c20893b11591509ea4e8f4315922a3cad6942734a93436d3a8b11296a34347035a758b8252747a18ac9151e69d44ef5a77859620e2686c6991a1969d6ad694278d32509ad39ca1513ae244c4b18b6f16da396c84b8aad162245acd38cf43151d69be6b98d291b7d224e4498b72b4db0104d35c41534cd224e4498b60b4d32ea4a79cbfb34ce01049ddd4f3062e04749dd5a67823663e4d33489391822c9459b8b5515f664945b783af0f8a224c53289d712c65024ae38dd1091634445888e270c7e2b241a888810ed24c5ad33c03b0dae6994bf15a098ed26822d32c5332ebd53ce410825d29e61c94d24c5330f5d2306436894d29162302adec30f067e)) (q (ReplayFast.packedGroup 6 0x1d743908723300a5c6207cc829014227cc83180f90c4e11ca743cb573386417c37c40f9905227cc05080f92506351434c945516c22dd4c36979314ea399c57d8e8716d951565ba82132f2629cc4eb891312c62c94c368d7d16c2682c2698b5515f645ac5474d459a8a184a941c9f310524a0ca2a8b749cd339a459455aba00653760e48344a923142c23795aaa8ab2d8457d986d28372db45b7931fa3fa2ab2977c28b05f14a0e4f98829069e22043b4847388e62c9283fc30f081a570207ccb25105227cc05080f9226a2d841158b750d3244d4670cce115f53a1e5b78aad0f6637a2670cb6130da33846be979314e22db41848a7312c628545b787b30e6e3f1417e90dd176108ae5ba986d19c208ac57d4ce195962aec56691fd153511ce5aa8b611afa2dd4c369a0684570f8430980891b2661b474340f9905227cc6be80a106b2349c3b48b7530da338483f8823045603e400684732006183c04486992f2629cc4b791d51591325e44d855f2cc503e64348b7510461ca40e699e30d321b3c36997930082537c539861512de022464b866d1e7e04540d380f904664a0c1e98d931591325e34c979314e625bc6be85110cca325c1ca823107a6364a670caff31a62be2118cac715961ecc566422bb0da02841ac8d270ed241fc6be886b062a003ccf186990e965e4c5388a75143e399c11887b11df2325cc908085263e14443c580f90cda0904119822b070e0b0264bd86d2f2629c453a8a1f1cce1e24c9049f3992e27cc5924c97992e1c8c3908869105202843158c9f801e04745f294b70d9e182c29b8065005a021a4f9cc970e461c8443488290142003c64f86990d9e1b4c0208ce11d26506c1ad89f32e3202245ba979314e6244c4b792ef23aa2beaa0dc7210e46003c08e8c9f0d9e21a4051971900ca3eb43ae80e5296e3aacae291269d27047489a80af081a01941c78149010d33860508829192e1c84391800f193e1b3c34c88690ebe3eac1a78359296e515408e94b711363aac1cb83c30eaa021c0e8806501123a4c5828b5f15a62a647138ce128353a4ebc98a7312263a4c17e92ef95762b14a0d8a7c9d272b244b1896f2c76676264fd4dd0c25325e050886b062e39f464b862b0106327c36981a9179a4bbc1184c9f8c4e5f7a64bcc97014221ac18b831510523a4c34c8c9e9c9f381c5884c9f90d60c5c18a800f1cfa0bec11887b11922045433684710c2a02245ba986d193e2becb1183e11c9d327e5658abb159a327c54d42318462226c9a5c5272cc53a4e007860f08e2199a64bc0a110d60c5c73e875f192e18ac3138083179a5f7c36981a91d264bbe64883c329213a4e3a6889b093a598a64bc75f10f520a659280a11d262d5434288290e4a1c9c007999b023a325cc338b7517ca047464b86990da665b4020839704ba111a414ce0f1d262214050934b105242a28c8c28f03e520a605088290c4e3a4c5aa95c7098a623c3d8860f226a58aa414ce93014220a4315993a9053383c977876f1d2622145aa80a111065cbcbbd88290f624644cf186cf0da65efc14881f2a3232dd48c897deae5f3a4c5aa80a12b8e623c3d8835129c658ae5ba91918d324642977c0a12be24bba9a5d99b023a325cb158be4a5df3a4c5aa80a1269621a4392872725de003c08e8c9729be65f431599990da6182c020806504ba5cbc0435999afbe0282cbec11d192e4bbc342860f0d321b4c020825d088e0e5c5ba996d9c66618a9a5ce9301424d2cc9dd88f2b0b5614cb65903856608f2c47c88516aa14ccae387b129c619b434c874b022a09743d782bf30060e3417d830f2322680ac01c29307a15dee007999b023a325c265860f2c571b4c020825d2f72111c149962aa6974cdc05051919b52623c52f482984be4d443d4853123f620a415f997d0c1d3a4e0508e9316e544d6187919106a2437c36798669d2744d44348bb9023a4d2c64b839333323a4aaf8c6272bb71da443d5149a29222529a5d93b2cc544d689a886aa5df0c3c73e834f1f7a1c9c0078825023a02bc2078c972533337c1a05135862a0c5c0078533095a4b9c5d5507f8c5646440548e7d0d9e537c30a4e0f9a1e0c5c18a800f0a661c7c7079a8f0cd940863ee96648143028459b4e0388a6113467bc1470349273e70188a483fb4a2c44640dd939e3602050ccf710da2534b2281fd01ba33dc6a8886d129a02846be8b2516aa2d845ba8b6d16e664943dd88892bb6299417d82fd13ae2b24810913507f641fa810c5c122e64bbc4f08c51204102860fe80dd19ee3544416877701422c945aa8b6116ea2dccc928ac90b820bf49a1896d140229c483e8dbf1ee23dcc6b440a190da253406e830f07f666143ec999f06960cfc61e87831f7a1d8c00780a10c8533de0fe80dd10da25349a58cf7080222d4bd888b30daa568c9618f57164a2d54bdd8d7d16e62b2417e95da99ef07f49a58d7d2be25eec5aa8b2516e6576c94c86851112299452f8a15188a33dcbbd8b6aabe303744368f5712994d2e436894d34d207f406e903f16aa2c945b9886d129a4d2c34285c116c22dbc56482fd0f8a4d0c6d489e1140229c453289d73429552e17e903aa6972d5419683fb061e0d2c6509985011214ec5ba92ef8d0a1a948b989e11a32321c5018a73111a1bd46df8ce527fe0aac4c352998d0a37444e989d7188a) (q (ReplayFast.packedGroup 6 0x1ec44008b7516e664947184e398142028c1aa8f151c7139c60508e39afbe34a605183fb1a520c3c1a580a121be69d473e81c904160abc15a83951e3e114a694c0a101460d2c65080b107f62094ac6907f1452236e020800f0a5a199a469c2e5040e08f207cd70116e5028e05080a309ae1b3c34c80f911b6234c6948899112a3ba466381431ce219b2469c8d3193e5ea4bd380071e262a7455c93b91f8d327e3b292c091a7234ccfa8c9f1f8e29c453c8c8711aa604434293c69a53548407c48db814603e40508e931f72236c69497a91c72501c77384729a531d9469448db9d26028c26b869901f20284a4f8ebf22b25e9cab993f1000e29cc56c8ad711b62a727dcc0a10146135c07c95211f725ea471c8ee71e26591cc4380072c5629fa7dcc6d30d9e1d941a792ef11013a4e05080a301f21d5c8428d292f5238e4aca99fe9c73028cbd480a1004267fc315945c9a534b04933447394ca275cae440d99a523ee2051ce931c7203e405086270ec62204a45847306b644d40518b7316aa2dd406c869930c629c46438b250d0a58ca06cc6270ec62204ae186130c1e036426384c5224e16c429b86668147522c3b1862724361b3c36980a32eae003c39093bf893243aa051c317023a028c020806500f21fdc92393f3296e3aac6cf5247b34e0e4a90dc6130c1e028c26290a9a8ee42a289ac0a11c72189c07c876311023a4c239835b291650fc91991350d321b3c36993bf001e2dd4ccd83d316e6543490d8685248e229c57893b915454efe39285330e9620649df521bb33601041e9825d114e64042235135ab86184c90d921e9d27028471c862701f21d8c440830f1cfa5a3489a8e932922418c26384c530ce56ac30686672b8614dc2a991269d270c3c39087231d2544d618780a124663ef4749d309001e3a4c3a542f190be215415982f09c732dd471c80f929162c9457d8b732dba2d5271ccafb164a2d5407c948b014244d45b986852dea1a6471c9862adeb028489a97deadbb2a3cb15c6852c55543657b8ac52a1a2aa2b1dc0b100813c9e00780b31e4d56a6342962b14f911ce2398b749f7322344458fb90f765d2a239d5a908e603e2b19d53b2c665732239c765291602849608472a26344c457c5233862a48cab15da011ae556a6a4f80f8ab1b0d3c83f874aaa632a1459683af183d50fea1f915d9a1e12645e64473964a2becca78ac9151e11cc5b94c9f96422bdc5ae8ac515160f84239c2fd341908ae286850b0ab216ea07cc0f92f1a03e411580a108e64b748ae84d70d32327a8d3c331215a469a8aecaed22ba2cbcba18b5e993f3b1cc748a7312c6327ca2acadf16422bdc54583991ae1327e64f98e8a78f625c5788a8524762b6296ec76925830d646934e8794e2321c73fce7f16e534065038ce2993f29e446a8c9f15e22a1455f8ad90312362a671ce8715f911ce5aa80f908e6135c115869916ea2becc748b6f16222a3c0c485a119c5327e64f8afa88e703e426b822b0d32028431583591f56084c5ba8b5515f62c945b098e916de2c445398a7514ee122c2d089b31cce281c37c84e5148269cc9e3422b81f2028411584731a025ea477399fe9a0311cc07c84d70d32028496e862b2b1a028496e862b08e608ac07c84d70d324b0468052dd88e6008411580f909ae1a64050945d1a025634960cf132c8e5ea438f886b05f660c40039a1a88e708ac05080f909ae1b4c367834f13e651540209283040e4b74305887e845703e426b8699014208ac23995a90e960a5c77397a72c8e3c4cbcd8b2530da487453a8a7714f2399c50388d5000e2a7453f82d31bd24b040c48893107a54c4b11c3e51ff93b9e31380a906a2349c773945cab5311cc11580a101f2135c34c95a90c565632ad4c473004208ac07c84d70d320284a2e958d96ea3c4cb23979b30da487453a8e67000e2b5c9ed8a9ca8bb02a41a89271ab1a5e7a239c0a128aa0d3c11580a101f2135c36986cf24e218ac305801f28ba1d7c239545d8082081cad48342a4e30d3c1158fab08e53c4e0038ad4845702841158627105203e426b86d30e963c4ca2e8b749e27189c05483510c2a4b74ac684c50412003a414c34f1e2508ae07c84d70d32028411588290ede49c4680d62315da2cbc5af82ff1a01588eab9979b000e2b7c56a8ad7153a54d453f4829814203e426b86d30d9e0d3c41492ef8c165b7496ec341068621a4188831308420adc15f9a49001d20a605080f909ae1b3c34c874b105251745768b2f160a2d7c5c18a9916360bfc1cc81890b4235c437c8a0712cd327ec5f8a8f23e62b8a414c0a90a12185415b82bf23f6537c3d7422b8e3e1f74d11886b2f5e0c443a996f517a103e6050882901f208ac3138b752506327cccc869930c6393e53b8a0716aa2c945b78b730d0a393a64fc30f014208ac31588291cfa1c843918c9e93e70d3c78b422b81f220a405089f325ba5eec5aa8b2525de2dccb15822b16c14bbe41480f925ba576c94152dd93e620a407c8b7525ba1a64bc98a71190e2dcc5aa8afb075e606a96ec0a110f61d74cf149f3905203e441180a113e62d54592928328aa4bbc34c8b752f7661b45b092dd2b832dec5818b8123fa2ad2977c30f0c1e184c98484c70162619c020825904120e3497782c0a8ab0d3c78a5283964a35f4bf08b6130da682a4f9c87b1cfa) (ReplayFast.packedGroup 6 0x37b44f08c51199e326c17e8073138e0c9c3988b60846767ac1ab81a10c7a52943b7823308a5383e04389d911b61afc3618e690d32383c9e38e7ea87f0d54c5d53c7b3d60d5c0d0863d294a1d7c010529386ae0684c954e698f060fec1a586ff08a669d4157804093b3236c34c89d925262dd49e388db0d324a4c5ba8e6913b2021c44c839728522d84a1f8a732f2550fe5928a1532e23c8484b8b09157a376c54154298c7a501e99a876f10f54a4e46d869913b239a48a48b7316ea618c5388c8715f62d845d18b6e9cd3276446d869925262dd473493c7af766232734d29311b627640438899112a677cb31855716ea61b418780870d861afc336837d318e39a4977d42916c14a4e187808711b61afc7de98671cfa3a0c39397e69b7b257c71349d991b61a644ec8dbd1c1e39fe5928b75243a29cc68c8b370b8267ba6dec08711b61afc361965f13b2559c4f9869916ea48745b98afb14e2321c5d087b11cfe0c3c4358dbd0e4221e475494b70a6e154c01691be9b7b021c46d89f3061e1afcbab886b0e4236f429b94b71d5136f601781ed1b7a1d5273fc30f2eae21ac9fc8721285e0104336840d248e2e4e29b924117252766043965f11b61a6431e8e0f1c06677c5ba8b732f262dbc57d8a71190e2e84ca9984b27722aba46dc0870142236c5928e7f13b24a4c3b78c3d278d4a4e04389d911b64a4c0508b251cfe0d5497793c795922cdc2e08d7d2f762d8458882fd33f54bbe650942f0cd14a4ecf5863d266a1dba947c01f047d2f1e7388bc70e994a0e1ab81a10c7a03ca933d8dd1581236e4ec926707fe0ff45f2975711b5499e5f289d9191e39fc411900328ee2f94bab886b0cd2199c212820d023604541c592670062003ccf897d8a4cf00bc2ab8bd0a0072f947544e7f810e028473f8b2513b22f94a71800f20062b2493383d307fe0ff40208531182615fc38581a1151e4f9459b526797ca538c0078315010e2c945b9998533223ca42ad87b1072e1c1431e8a8f259a258c854c2fd1ae1400e1fd834b187a28a43b749d9810e02848018b252152499cbdd8b75329e169c5398b1116c2122c4ec5267a4665e92854d135010e02848018b752f7642a41e990e6a15339f489a900320c60c3cc0c800f039a07241ca8345215269d290bca71190e61da89ac30f1f7a449a873d86d31162292854c351285d400ebab8669022a199c5f29601010e003c29685270b721c2c0d18ee78c7a1c12754d7572c6239f2743d3ff086539fea718be5215139c63a882910e9934bec368d2e9c9f0bf40fe4e399c72046c5f298f9001d38e601d803d34c9380e1ac8faa9a53046cc7e4b93805a0f42050c899112a3d5c1e196630ab630043858705327a18f40d140878142021c3688b930c4e6144ad386129727028404386d12fbe028404386d109ae1b44304c411116902ce5f29630810f028c05080b30c4e021c524978c8167028c0598f13010e5e32059c0b30142021c26b86d30146182494183c5912a22641e299bb251d182604380b309ae1a6405187f31c9d02ce050808709ae1b4c3678699014640fc0598ebf172665e43048b751d0e63a25c9d9791f5902ce051808701663c4cbc640b39726028c81f80b3010e135c34c8b55164a2dcc3428e7f14be29a46228a0731d23aa25c9c0a317263c4c3ab924a97271c7c43580b3014640fc04384d70d322e4cbd39831301667dc003964731d21a14ac38ad69727028c81f82fb0e3e021c26b869901420d547d5875f0c56007c3a582e3047a08fc15a82bd03a21ea43d88b733156222c5328a5f12c63114c748b2f153201cc19440b3814640fc050808709ae1b4c367834b016618248998041104b0b9c2018e028c1301042018825242e003c7de87250a66571cc83802d00561ffa059c0a30696028404384d70da61b3c38f886b248a0c4405997af0082003c201853313f6183430440b38166028438f886b0622028c1a5808709ae2204875860b30261d2c201860986860ad415e87ae81670284051834b010e135c7d5860b2525021e05080b30d32021c3048e391d7e03645928b552f762dcc3428b75093b658444440d98c4e41a2059c0a1010e189c69480a3209e3512043cd290142028c0438e390c1239c434c8e4f22661b4c24e906301661b3c5b98ee7041a1d2c1fe82e701b20b0476283fd17260dfc1c5844d0cda21e48fd86149727418c43599f3200621e45c940d987fa200415c80d9072e61ec1c84ee7862a010443583fd05ce09640e482c1071a20041cb80d996ea0364451449d8142028c0438e390c1239c434c8e4f22661b4c36797570eae21f443d860b1d26003c3a5872107fa0b9c87590e710ba127415c97991e3e4962749c317023a010403292470292532a727cb751c9e4872304c0a1014638e430491351dce1a64919800f0e961c94299825d1d26638289ac6270c1e1314893d2332fc53ee6919800e9dcf1b4c36794b9333538e67ab80a28c133b9c73840878142028c7ab83551a523c5471c86cf0da63c4c77392831f561d7cbab862b0c16182400f823b03d63ee40078317023a01049238065077a021a78ccad105fa3c627dcc74b07fa1d2c6d882e3093a08f4b338031056a04541c84f199c122a5a773c0a101461b4c36786991eae48cc7734f1386aa3c62773c04107fa0974ccd800f0e4a14cc5dd8e938f5e)))) (q (q (ReplayFast.packedGroup 6 0x29cc17e89249dc30cd402086bf17ca3b8418a8f2904be1c9c11981ce9dc31afc4d04ea9810e39663b48dac9c73303404382151c72677c7498ea916ea61b475497bb010e18e44148e5916c13aa6187825d1f7a0e5408e8fb89d2718e444c83c32cc616bc8df4e59ab822bec5b793f7155938e631c8829061e677c69480410d7e2f9405a8345041606f40e281c92ea933e6af480a0984f1ca473e4c0d810e08544ecc63920d126be5d088db95e62aec9f38a80866b1b0c71c42a9862e33e2119c9eb26d24fca10ac86d08760854119808705520ffc1fd83fd11b60aec010833491b7021c3ab80410d7e58a4429c5ad0d7e217416bc4410e150aa6119821505520b5c04382bb007e00ec79a8ee68963090416042d785ce021c3ab8cef2f32067c3fb8f5f10f50aa604382a92bd23034a0242a98466021c10a82a90576008416b83359dce620c361929285af0c3c1a599df19420cf4a1795ba85771d947708dad003d0aa604391a10eae67ac00f82a9057616ccb33833510ae0b5c17689eb03da0c541c643358b66599c3fb8851033e0454a24814a85af1d5c6cf88db0e9d0aee42a87e90fee599c0cf811502961c2c387844f31fa020cb1386bf1d250aa61aa98d1286908569e389af0466021ca4589d9042a200440c82b9057e0af47548b7316ea2c44592950d14e6655a10ad3c7135e08cc043948b13b220b437488530d32516c1e9840d05620aec15b8b7316ea39644538a7314e2285464382a92ffa2b2459282152a1a2c4210ac297007600fcc4f87a917761c44007887f088e0d6c1cb80bd2972229c5388c87111a153c53c88d514e625bc50a924b1e32309c34787d115f610c42198bc1125225640c682d702a2085419a42a9807e133c3d8888b072e5f0c22382a91622679c59242a9855212c4a984e599cb2021aa5ccf31114d516e4298699278e00fc26789af0466021ca4589d929721bf443d945b299627644d7808733be3b9aa5cc8530d324f1c01f84cf135e08cc043948b13b254e4a2d94b929972dcc5ba8b11164a618ca868a72a973522c18799df20c63eec1a282b5055e0e341ca949110b5516e12e82a92972516cce0811d299554e642e8855055a0b84a5c930f0ffa600c2ab855d071a111c43483152a7152e63ec8f8b09620454b8e94ca9d530c3ccef834513f750bc1ca4853a78e26bc119948b13b252e442983d3081a2dcc5ba8ea92f82213456489fb16222c945b0950d2ae62bec53987d10f9e32d4cb349fb807e133c01d989f13f65f8a754d6bf0f6266845888b252a1a55ba429d4b9278e00fc26789af0466021ca4589d917ca3aa442997c12996561c5b98b11164a2d84a868a6520060b041068f3b072e636aac3c08713b22f949e3803b061e677c05a83451cfa0824c0c8728aa1b2854cf38b60a9734f1c4d78233010e522c4ec94b916e62dd4a8682b110ae1ec456499a116222c94ab9cd7d1e32122cbc3956f95f629945d05531807600fc4fd87db001e07cc393956eaa1b021c75485b32972522c8018669022a00c417088570582600c79d820ca9973ffc4fd800ea97300eca45830f33be10345f280b5068a0ad4157838d072a215ca48c11530054f1e04382332bd23aa42d68d2900814bbe69484229e332cd478c8af8a4972c245778f198b82684a773d2ef16493aa6773959a9cff58042114c0d807a38e441549af8466021ca4f87651b5a26bc35f86c300820b9400f89d9181a4ef472cc85d1c1f1bf443d4c0d85ca1b0c35f8765291621ec37e885d10be568c7348239062a0a440f849af84663964172803b010e1d946d6801f293e2764a458c0d277a5ca44d78f5d04720a449da87fc981b08cc72c82e5010e1d946d6949f13b2522c334811532b630347c598031086400c1c682c105f607d45928ac916ea35f459b85c1138e25b49a4833301262a02606c2e5007600fc04387651b5a007c4d788011032568c734823905f6199c0e8851116ea35f473f8e0f15e22c9c5968c0d164539fe59c8af3166a303459f4e0f9592170446b895f1e3267641f08e0e9cd300ec01f82b92b460e541c68239022a4fca72cc08704661d946d68e59008216b4acd4e599a52021a707cafb341a2a3a5c9cb3f165a2f6454b49d9846627645c98e7f010e39a41194b93810e383c36186bf04661d5c6d6801f00820b946778b93022a39641cb9247062e21ec04186ff0295396611980872916276470786c30d7e1d5c6d680410d32492c75493bd135e1ec472c4ea98466021c4ec8e0f0eae36b400f86c30d7e01041728cef1726045475487b1278d396672c945d85fa2b229e3c6991b5a492ca45804105ca21ec37e885d05720e5417d8e58a4972cbc5a08ad31bb62a6272ccb731cb22bc455f83e12a62347272ccac91cb25b2c5434e599cb2376c5404e599cb22a3a754c2e50eae36b442f86fd2745383e11980871c1e16b4734959a9c1f021c119960113b2383c754500397ca0964127962c9d5339a473fc7571cf30d6c43e4e698eae18f443d4e0f810e1d5c6d6801f00820b94677987117270b943ab87f7006226bc0f595a3047127661198757010e522c4f9887b10fa492c80186bf0d8601042068ea913b239e474949d9861e39f47548721023a2e4ca5b48db88de12a2119c86d0876021c46d86bf0d86276473486991c1e01045928ac907fa2cdc2e08233151e) (ReplayFast.packedGroup 6 0x5cf45dc87fb10d2377464a8fa7182e41e402084091a9a22d445996531bee1b4440095a305660aa492a95e10172002c5b98b6f034a019478f8451072e2db45aa8b110f6a168478541a5af5651240d2866d08a25c8429b4bf590f217aa5dcd73d17721fec6ee8c951f4e305c83c804108123fb445a88b3003a1b4440082b329b63ee400787231fd218cc1158bf520053ee63fd9079182e3e9c5dc8041081222cc4008c951fda37743908fb91fd137767ab8fe697732ee43fd4c958c5e1b049aa937924051fee60b87fb2e7a01023fdcc17192a377443583151d5e07040048fa720f210249aa88b31fda20041598fd7200621ec3198fe90e9e1d443fd9401320d3f5ea2480809bbb35346ee4c9590d63f5c031931d182e3f5c4358063192a0c5c757805d1f4e41e4020866908121b044598fed1002400c43d86331fd25c4487550038be65ebc3fa8058992b353402086d519293f5e5d38c1720f2400c7eb8d4d0081400e60b8d21080e0d2c36888b31f76647a7ebcc1720f23f5c1aa920300823fb61aa8409287e0b8c45a8453028e3fb27ebc86b1f4e305c83c80410812003c9aa88b310020acc7dc8fd706323d5c7f4849f21d53fa65b78b612f762ab45888b6d16aa168472d91f1106d3f5e3b797af0be617aca2488792dc13ee624b99ec9f4f305cc359a5900813d7e203834b2065305e36b947c8953305c87581ed005e12a279acad515ce2a7457296fd15d5236e46d8af09e3b1c4ca5a4f1992de364a770cc01296d3aa601d800f062e39fa719ce3311453a4e58183e115a139fed3e83949cb318f47014e39966a2b1ca9f8a8c9bd72d04569953f153126be4d78b289b832cbcd2f8b40936f2c8c5c989b68fb7095c3ed87a89b5b44e45b54d2f89ce1c1a67cc02d1f4d30363898803181933d6129839299c32c1485c8ab6981b1e24c7688a498072c245868b151b822c4a5c9c2fd158d26be4018b2689af45b45af444795e22bcc57b8b0515762a043528dda8143128cb3140878142021c36084d726aa111c31c84ff17f5111e04380a10d82135cb22808701421b0426b844726aa4c9ca1486c111621054ca88bfa888f021c05086c109ae4d544588bfb0b0a19bc08e83872f050cd61078040842b1d946d6420f869e41fa050c087041e1af431180a122661e0c6a240a1810e083c05086bd0c463afccf140a1810e083c35e84d7014257bc19a8215098e1314893882320c6003c18a886b039a072447983d3088d23ce18a919f071a0e5414598228a0f42a45474215810e0854107443ba62e299219ac6bd0c465d5c10a921b2612351210ac6bd33c9083e436843b010e0854107833534c21d8c8a986bf2bbd0cd6043820f042a18e419a83ff07fa010435f84ff8b521c1219acc0d010e23cc361820f042a18e45248f570d7e010419a87f510f621fc02c8357003a141c18a831730b2020c00784ff176e067ca4945078d7e141ca6d886a8a0f59dc28385af2cce5e644d0c2ad071923ce1078087042a18e4cd8966714923d5c5f28c0d066a1fd43c1887b10fe66241ab80b71e3a1c142d4804120065f4219ac20f010e085431c8a49066a268435f804104ba26bc15486990f062b24592887f06ae00745c98869062a003c299866d0f5e0e04159845102f623cc259967708f22a3c59b85c11bd6326a479cac9151e2cdc04980730b82181c4799438972766147de85af0aba3f5a4d7c2a9332245f24d0c087042a083c31c8be53362599c4d0420f810e085431c8cc3041d20d60b4870c89ff16bc293855e841f083c1e9883509fe111c44c88952cc60df460144ff810e08541078d2f135e396441a914915922c945b98b75166e170467c8b9319c22bec5d083af14ca258c71384ff16c133863d897b90e22684c57d4b938d3239fa4d7cd2f041e0f4c10a80870dd2192c7498b931c72657c67048359a5e083c1e980872cbe2dcc5ba89af0e3e0f4c97782bf056e5ee43d787b10fc24c44299811519ea0e5c41a94b89c732cbc5a08b0515a62a641d78bd899eb5ecc9234b93967e2e245818ad1152e2e4ca9f83ad075625b4628969719e934be10783d3010e0854207840d1c723a4c6978087042a38e431c8829041e1034207875d003a010435f85a90a1a1c1c2c0995b0cd538e6cef80869a5f010435f9135088f2dd4bdd90e68467485c452420f9c723034043821504663a4c5648b2516ea2cdc2e0820f1afa111cca789af8b4e29c46439954888f2c0c7738d2e841f38e41198087042a3a4c5928ac916ea33841cb8b370b82083c12e8ea90d323ca42239863001e29cc5388bbb1a32321c3d88ded135e2a5a754c23317ca38e467083971341338659b8ac9164a2a3cca78bd88467083c71c8c0d042a021c6708b25159239645ba994f166e170467c869904663c6267ccb73329e618cc068b610f8a2ffecaf94b884672f9411989a19e522682119cbe529c62ffc00782330e4e3fa47ff4ce19c7230340438215014245247a1869916ea3384592420f810e0854107863919f2208c69480410d7e16a45f28ea9001e0c54770838f32b61c1a770d6b10e0d2e4e58183e117253aa62d484c32fb261a267cc087042a083c749833500821afc2988be519f2003c79498f929224d4267cc0870d7e538a107ce39181a08540438cf9164a2b24754820f16ea653c59b85c11dc23c666be85a71dcf)) (q (ReplayFast.packedGroup 6 0x11bc3948259260a0e323bac64517ba21a40328bdb0d8216f436886d70daa17cc2f580670c8e034c074807f01ce0cfc3ba87f516e22b244378a4f199e2dcc17e832722da5c3c0e88afb072e2edcceb838e8eeb1dac4598f57112a200460b87b1224d19160328d7d0c8a11e498392a28c8b01945ed88b30daa209c36886c1099e1dd4bdd8b7110de293c6438b731742191457d52a3af764a8c5b852ef9afa4a8e4379063949e284cbae46458c8a21ac83196108c8b11dc332852724b2093c32280308eeb1b4436a84cf0d82019443585f30bd6418c323961100fe2f7423b86650a4e1dd4018529396ba2bac91d8b02a2a72c049818acea24f454c893887116f22d9c55991fd1601449e5278a551426399c893528baf764a2c4378b1716b62dfc5c28ae90b420e94785528b949e295450f8e6732421e243898b65161e36dc5a9524b999e321cc1697c516d1486e5318ad515c2555c54e4e6f9cde4cb290bca6315bd476e3d99230a397321c4bb919f17425bdc56a519f95d637ec58142df87760b7c2254c979922226c9a58c969cf7065473d519396f22d9c3dd8b84a2fb2da4be18324a2db0ebc8bc5163acce0e328a9cb7f16ca2ddc9a08ab0a0d741ac5164dd39ba62b1289cc187086544d6643897a9ba70bf41d78dd2a24f648441b88392f96396c8c98aa884574a5c11550e7a85e0d1284dcb110b423ee27fdc2ff15c53f6e434847688772d8421d8ba09c9f0ebc7274fb996de3a6c5564fb78c6e380a7d3c0672759057e36a881f0a62057c33787252fc93a0695181a69ba74a2ca20497b8b42280451a897b0df21bec6da86a71ba53436564956d155932fe1598040982f0104ad1990297773edc00747fbaba2264c4b78c49166d06960498cbe80cb1fec60b81a500ca56dc1a7887d17ba09920d2c7fb2806699c3fd40658ff6069403288b511622084cf4425192c63ee2032c7fb0daa1b5c7fd86c1034a305c6fb86d703523abc1e58d01003e1fec457841b00ca0adc158871f10d61ea43d78fa72622199402e814a80cb0f4c75781a50d82343460b8d0100ca2bac5818b5d15a22a5c7958b3e80cb069457d87fb115e069436b841b1a1a3f6c60b978519be0adc158801f21361b041288e8121ce1ec4aea97b917761eac434800f0cca019403390030f8a2a4c5668b59121e2cea873c01f1d8e343460b87fb21ce21f411a81d103e20a44c6780590e2217cc033900318ae1cda873c01f034a343460b87fb10f208e40e881f1052200bcc678bbb09561c442f9806721ce400ca75873732926632740ca3b0f563a042f550e79d8e29944b194c4a1371c9cc4f886b1d025a6c0e094610bd53feec7d88b2982f1fec60b95b723b64f2445a4c178ff669a43fd8ffb034a426c13282510ff60f4c4578c1724aa458a84dc87b10fa405e31b835a982f405c31b8c1710f5405e7578b731d8e0d6c43e876f2f5e17cc8e580670f623fb6ab185c715a9343647b86d12d7622c264ad2bb1d021eaa128d6450ff63494ad287fb1a4a1b0436b968304a220544598d0d30d6069464a82b70562426c74085eb0be6019c31b8fe99fda2bea740d2bb295e1eba3fdd73d0ff537de31b93349a1b671c47b47fb8ff66a1c6864cbf866232fcb644d0d8ff6010436b88b52ff64b6264ac8b111661b5c20d47fb9a1a1fecb418ed3103a5b941588ec50eae325431b9874992b069468687fb2e165a0c769915b103a65bcb7282b11d8a1d5c01d8df710d62bec7f4930f1d0232540338feca0072d4c5468ac715c2243c59a4fed951e2d5459b8ae3121e2b227f4cec510b601642db85f30aa662ba6fbc7571bba37dc040c5f3315e020423a99d09e6b258c9924ddda95e0162686cc090d825fd23fdc7fb116665bc2098d0d0c6e17bcc9885ea9b771da41ad4d0d87a6104c20b8eaf034a2dcc5718b55166e2bec547901715911fee3fd86371a1a36c698585ea9a1b18dc43d9335182e45846dd4c178ede2fd6bd785ea8ff70ae4159803b2b460afc4008c17083a1fec31992551b7621ea3fdcd0d10d6069401d8801057e568c15982b9182e107445a86d11f76133c3fd830f2f420d0c007834f1e6a2fd4bdd8b7314c629942e38b61142a019c6d3977097eb127c5fa90ea8ff7007c43582fb083a22d40d28b730ff6377418a800f1b621fd45b08fe900b217ac23b88790cca08d4b2583909fd31074bdd8d7d003e08e40e881f1005602042f984790e76286c6368afb1f730ebc1914db18ebe127c7388db09bbb107400f8ddd1f4f1d7cb4d83188ff71fec18a8fe9001e419424f86650be63c36a3383909cd32bec7868aac9a1b00ec40082bf2b460acc15c8c17083a22d43688d0d1a0200ec40082bf2b460acc15c8c17083a51dc3fa81a5116a1b4443494651a1a007c7d3838d05660afc734946700b217ca7d3d4771bbb5eec5718b73034a2bec56493030b8e03ec0338c949a1b536c00e94770fea3434319997b0455107644c930b08393436a3b8fe8982f0aa460b886b00ba018c64a4d018c66576a64ad91d0be5305e0d28eaf116a1a646fb9255003e305c4f9875f04722b8c5b981d10e8e17cc0338c290b8e3254667984b15fe2a4c5ac89912ba1325661485c712ce1ed46804c17834a3abc5b98b6f155a2bec5dcd6fd16d91fee5718b7316de2bec1cf8b6d0f6a2a3c5568b5515f60b4c0c48d0c834b) (q (ReplayFast.packedGroup 6 0x2dcc64b8ac918e229840e887b10f8a45945b0449396de2b8c2de8ac883d30b7413280e70cd2199c249852b021e523c0188bab0e4e226c0f4839725764dac4354a3b83de039c3f2881f34d91f9616e88b086731f94cb441ef86720b74073882103dd0ce607382dd00764eec1328493007e0ce2249d2090676129cc739a3485bb01945b882dd00ca1b0436b86d50926038c762449385ba1b4436086d70daa1a6407385d516222cdc5aa8b6f008229442d08297277620844378fe715c6293c52a8a4d14ae32f45b98c8712ee26d468b8a071d1a1a2496992a90df2238c4d18b73192e0bfc53187b10f8a2d84249871f09ba1ea425c82411786054c1b942dd80ca0b745b84853a57612ac3d5855910a5140657d8b7315c64c0c56442dd81ce1b0416e970b0da21b5c34c82231476192c57d8b11166e2d545b98ae3192e140443987b1149e293452b8cbd1d1a08bc66789771a2e281c0078d89255243b4021827b11be246ccd588ba9477447c2564853855a216216ec06505ba2dc21d8d2d327ea0ec216ec2dd01ce1b5436b822306732dbc57180410b7a56dc56442dd81ce088c36086d70daa1b4434c8065067214ac16e86470bd617bc51d871f186e5ebc0a48c0685bb039c34c86d10daa1b5c3608223017a175457d8ae305ba11e4c304339b1de191c2ea98af0be611e405e82dd95f62c4459b8b5516de2b8c02085a1073221cc17f829714a232ec8bc8a55149a04ec4da8d1709ba46ac25c90b084474eec5ee40e785ba039c33391fb3182039c11182dd0cce19a40328bdb01c60a24c0f885331720ce2429c66731ca22dc4298eaa97b7039c16e82230cce5ec49ab8bdb2411088e0328b711b220b7407386670cd23b8c6f285ad1d56639440e82231c7e1c22771c2dd01ce3bd46c886e90baa192c9088ae316e62ddc57e887329f24d4c5278ee30f96333c7915211a4222dca6f2c66930f21c2c318995a9b232db403282dd01ce19a4333811b25b2364477a81150dd217543258de504d64a8a96cc30f2d3e10442c298b92b460cf4c63834506c6034431885eca5472b244388a4f190e333c57d8ba11ae60ebc17e87c12a360c92908cafb16de3f7e3da8ed49bcb0f44018852326165fc26c8c2dd1dea2dca073c06501ce2dc26a4d80f24223ea2605c58f1bc92e9e0f4800e8c8b2db46bc8b60887b21cc5278c8732aa2dca073c2dd0cce19a48fd937901ce10f4cf186170c3e017c0b680411fbe59e45d3969f241248bc95d443d80ca039c071937905ba19a43338d9118163484b93864532623aaca008d490bde10f417784410c8e467e01080ee8c8b0b7419cc66906725c2c33488b71036088c90485f30bd6043c90a80e90c89302e0328d9118160b743338eab0af211b4c5c80e72e16038c33480fb31860f4cbc28a0d10d652bc42c82c310e6293c52c8c8712ee23548cf9811239725dc8e597a3110e10c456a528b95f637ec571513b96062b4457583d51eb5302e6c882dd25b2302a7add19f227621ca605c06501ce5c2c0718d9126d20b743338511117220046054d9180ca039c07182dd0cd2199c08a811b1eb6364420097fe9eb74aec21299770fee07a639181e90e9d364616e86670cd204545f2806501ce038c9aa8d9101cf4de416e866723f619a407399e30c2e187c02f816d00823f7c5d397d90b0a2834b4f8bf925764822073d37905ba19a433380e71dea4a8c2008be5022a046cbec800f062a0104291994c81cf0b7433380e717b762e445840e785ba2f6c13280e700ca199c2889369251622c25edd37905ba199c334811b2e720102073c06505ba19a407d866701ce09945ed936931725b8a603cc910062226c147874e97b74aec5ed40e785ba01949bc86690cce2f9408a811b2fb258449d68c0706fa21ac44d94af192217cc2f58afb0ed6485443780e901ce29547338f5a980f0e346039662a75b0e0c602889aa5172004945537985ba199c01f8eab007648249a5c41311693d6e5888b6d16aa2dbc5b087b32a821684b7f8fb903a23d6a6adc18128bd0b760328b7105ba019407186c10dae1b546ad8ec59d8a01026adc2dd00ca038c6ad970b0da21b049a593692e22127c25386d70daa010436086d50b6e447c40e885905c200c408994773432003a9b4c5f30bd662bc323807f00f64d56a3b8bc69d8b20741738ec49ab70b7436b8d5aa6a304540a4924717b94d2e16e8d91ae1636429a0c873326e293a985c315008209645fd838c9dc7293c6438ee28b7b2becb1c8b7285bb019416e85bd16e24a8e5718b6f1a372db4c858b72992f0e945b94c1796de39245304645889e346c22945bdae1a191216ec6450dae1b542de82dd2f5e424c24f84a72e2252dc08a8031001e0c540f4804104b22fec391976d0e9e600c1c642dd8c8a2f74bab85f30da2019436085eb0c8e01ec073807f01d21b5426786d70826003ca3b84770a4e2f1c0188773116607ac16e95a3046916f632286c10b7a1b440329757182e424c24f97e6982f17cc2f5864700fe01ec64b800e8c8b191436b8065182e11e4b88930b2545455677c9154a54735f4951530b9c2a5134cc08fcc982f19140328c172f762dc4893c86f15c6293c6439620982f19140328fe717b72dc43bacae330c22bea322c06517b619144348bdd0eea11e4237872904b20e341cb973317b619144348bdd0eea) (ReplayFast.packedGroup 6 0x33c43a893b11ce218d43d887f70be64854a33866d0a6e00340f682e5023e10247eb411f8daa17cc90a866d0a6e0034033806500ba5c2c36883e904ce047c76382950a02663a08fc81d082e047a280c87114c2295c1d2891733190fa602e82e5242a019c032970b01ce104c673935107220d7c17d82b50bda0a52079d45106ba03ca0afcb9322f9018e02e86d50da25c2c07380650bd6514c0af85f30c6a00ac03381410cda14dc006847500c6099c1f482e7081251221f4c3e915d22e148c985c687d32074cc78775082e21ac17d811f10e2293c643924b2436088e4439178823f0b94b6f40639da6017602e86c101ce19a4316806300b617ba040c7b10a01018e031805d0d8219a407392e11dea2ea4a71811f008201743608ef500c62ea4d3580e700ca4b84040411f8076208408f800f0e4e0fa202ec0e700ba1294031822300ca69a404042239dea018c36a86d700824eec073805d094a019404080630daa088c36b804127761b440738065207e59342de806516e21b5436b804100c6017407384a5207e4eec4378a4f199e1e649924c9796ca2d4c54697cb17ae2be2609c831192d1e66073806304461b5436b804110421b44b26886f14b223549228417062640fcc6382070cda1e943cc82c111360b0c1cb8c12992f2b7c53f8bd715a9304e5aa8a8f17ae2bea2deca4b16b62ba459e8a95159e2c041ea8f2a8447018c1118fa300ca039c02e80631826325cd358b71094a16f264bc22300c60104639c8211161304e1118ef4949721bc52684fb975e096e59b8a8f15922bec6248ae28447039c02e806500c6129412d82230101096e03286d101ce018c02e84970dae1b5481f8223182613ec52598fb183617bc24b825b1756635a60dc0671fd1096e24b84a50bd213f412d4a4ba46a003a12dc35f16e201044378a4f199e3b1c0d4800f04b61c9c3d7866502960e5c19181d11a764c9227dc6d100ba304c0318223207e039c24b84fb0bde63bc0338a4b1fd1304e07380631e962e9e5d5889481030204846411f80764eec08f405d80ba2f921f4c02d0056291c3ff853331ad017602e8bdc838f1d84b3e405d80c6208460d85f3315e14cc03380e70bd618d40328c130dae1b543688de50e3e21ac17d805d28a6003cb3a989f245e071c3d88c9702520a5c4378a4f14aa293452b8c87199e399c5d7891718e6102416082c32e1e0c9c5d38279107e38fc1f48ad126a62ae21f4c3e926a6485c56d8ffd2872054c5ef43e996ba2bac59f8ffd07d22f7a71fca9726a629fa6f2cc1b0be6019c0328c130b7a2dfc5748b67170a1f142e34cd3882e5b6264bcae90b8e2e12639cec7331a533cce24c1b8446018a609c6d100c6039c03285eb0be618d411198af0a66019c81f8a4b0eeb1dd4487cb5b15d22c045678b3d121e2a52525d235314a21ac3cc8894852b2e14ba88a4a82cb400c57c4063852a039c0328c1308f212940b28b7916fe2d9c38987b300c64a14a5f4165852a018c0738c13094a11e40b2406380c63bd2609c06317cb1d040734bdbae0605bc45c4b7b86a63e923a0d9b731d50b7620998fe852b018c0738295094a0b7214ac065052a2dc216ec66917ca0454a29429580c619a408a8be501ce514c23c82952f764bba14ac0e717ca19a408a94531afa11e40af9663113621c43d8906280c70b7403180e7094a17cc0338741052a2f6c5bd8ae505fe0e94b874bdb97b62b9c5d3929097b72dcc57187b50b8d2e9e5c083a515cd28ee1b38bde8fcb325c571429580c62f7407384a508260a5415c88b28e835c3403145ed90e2293c6678761046e0744193429585520a52031c06305bb01945b840638dae1b5403180408233468c60d937e80c7018c15c80e7023222bc16e82a90b790b766be80e702321b5c36a82dd08f2125c250800f0b7a4c2cb338c652f76284c64387351f965e3a16ec0e702320b742dec86f0103293c6438080863315ac9bf42dd80c60ae407388af052b17ac2f98635242a3c3208cc8951132046414987f880c71b5c36a8063008107a62a585450de5020614a8b7280c766f407380812c9a07a423c971100c60594368942f00ca3f9c16e8417067e63141b142dd90e2293c5268a13175e07bc8168eb10e6907be56387411c7107a600580090be601744cc4081b37a1b5c04084792e223f34a268ef9113605966be97c681031b54073815f337a17ac2f98635315e020429b800d10d6672418c415f805a1284a29407b80f618d42f641198942155cc21866c81cf01945b882dd01ce34940b280e705ba057ca71866903de09940f4961502321f845d341e981ce2ea4c7d82dd03de099477a80e7175216f4ca2804082cb0b740af80e71752199c29585b90cd207a40b287070c620cecc75429596de2b8cc658b6083d30b740f787e482bf0b74073806503d220540718a0902be1c7c3ea8295249e3e54a6198d49413538c33386690a56043c7c5976882bf07a40af82dd0fcb0cec904415f81ce0b7440a815f19a507bed3480e682bf207c2988c1302bd07a60f782dd01ce28ec13281e914121f94400881f00822c445aa8b6f15c62dcc64b85bd0b423c2c05887b10f8a31cc5b094df19f61d32504c0e705ba28ec0f48bdb0fca2004267826516222d545b78ae316e6325c2de85a11e161f145048b609b231c744e34bdb9752039a2decb6f15c6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1743688063277625341018b73324a3612101c0632a4205941338afb00c6096402e869927761b444a68203166e105c5aa886f149a345c88e8089065a296446a8a551cce0a5c5b7839905fe68ac88d9179151e46ac2848ea3155a16642b990ce84cf018c9dd8ae284b32bec12c8b6f0da22cdc02e86d100c64eec4a68ae316aa21bc52b8a070d3251a45268d17223a293c52c88d5175e333c14b8ac907aa0c14805809701320e649eb925f036e4f648a2425980ba1a64368806327762534101c86f149a345c08ed26f166d018e02e808716e2018c2048699023a354440e82e701c6215c42e87b10b1e080c439420d889a114cb338293028e0f3a101cb7316aa293c52b8c87140e222c37c839721c904760b2811d16de2db44378a4f190e2d54a5d8b72823b018c7ab87f30dae0f12031c6d1166e1b4402e811d129a018cb0f41a782a202fc91240638da2017408e894d10e60174031811d164a17045278ae305fe4214d02411d9da6018e02e808700c501962d084b91b6a356c37c406396e22dbc3688b3700c601745928b550d3221bc5278a4d18a225dc68b926f24922db434c8d17223a192c2e08afb15c60e6465d82ff333a68ac8bc84650e3601b445f88c3120e247c04d91df07aa4a2a031cb6d0da22cdc02e86d10c961a64031806502ca2d5457d886f149e31449248a4d1a2e1a6488e808924de12cc2e08a57140e296446a8a551cce333c20984d30da2080c0d2811d034e16644028eeb09761bcc41e9911085a1a0cd2b4203aeae0ad41549477001e21ac24c830f08ee67bc10695c500364dea0d3c86f149e293468b911d0112170452c88d514ae281c5d78a551cce333c62881a5023a16644028eeb219e20f40c4842b155a2a3c197850915910476044926f0b820a5cbab81a5034e12f422b9287001e178c08e8317172d069e4d489ad119668cc0ae93d720b1069617d82fd068a2b220b2c05d1649025616184b080cb01945b78b6d10de29346be8b25012a2cd4ce78ae0812b21bc5278ccf14262934aa08d9d012a2b6c5798d1105fe43c204ac5c1333a2b8a032c29716de2db45928b61166e55040ec886f149e284c3d9896b14de36741b28a4d1a2e287c628926f223a34445aa92491762237c04a894b1372451c125880500c9057e5ab8b531cb62aa2031c05d0da21a643208063129a2b8c4378a55149a295c4da8d1716de281c57d8b5507320bfc5928b1122f2144c52885a100ce177437c84e502f6004459b8a8f2a0a4472073cb151afe2d92040d655165101f644c91551129018e02e8ed11002018cb2f9a1680cb1e3418c8fc480c710f45b8405d81ce017403186c12909018e03e806500ba018c40a8ba91412010203ec0e700fa0174b8580650cd2018ca718815328a0a249dd803b2f5603ecaa285ef02be044c0078081045d01f603193bb00764824032c06500ba038c031807d17ba01740739545102a0b9c20481a510ba51242f984f50bdd057e7c5803105c23fe203ecbdd00ba039c03280e300c6551440a81a51e960174031881501ce551403280e3034a56dcb85807d0796057c24b86d70daa1b440d48165001e1c9cb3a87af0cca306c0a541a59f1600c4170885682bf2f7403e86d100ca018c0af95b70be6019c3ba4165822647220afd9b701cd03ceb0e800e80fb0174240806280f71144070844c80c7018c03280e700ba038cb85807b094a128403e866731723aac2d58d4710aa0bb43fe407d80f6018cc49807b00fa0174b8580e7094a019403180e30cce19a475580fb007a16ac07998c307a6057c0b2886f149e29640d288d5034e4c3c42c82c32395069e25297d282cb05945ad415f9eb62e12079c0e700f601f4c98955c80fb01ec031805d00fa62e440e881b2ebd01f6031969f01ce01ec252847900ca0174b8580e30cce19a47558581023604542d596052e4e01f490a815f07a6069c5ad8b85167a2c0454a80f3159d069e6be8871149e293452b8a13175e245c71c98551fe63f24a6a973f063e67320afd977084a094c18a805d01ce0e34149828b040501f631a807d0a1a019c00d8b7302be464c56782fd0529057e4388a4f1426333cbb8815e834b293c52c8c8711aa3264c16929282cb2c04ba88d491529047e131890a81e7062417e81a480fb069c31a80f280f72f94031c06301ce01ecb8884a51c2901ee031807b0daa1b5c020805d01ce1d6440e800b001205942f9807d315e1fdc29b8755005e16c4b4e81ec80f7017436a86d700c6010440e800b00ca059403d82e701c63d7429b822c80f71b5403186d70082059403286d101ce018c03d805d2e1617cc03398af0a22509c08f416580160174b8580e7023a52dc18b8413071e14dc2d885571f8233e208fc165121e21c45278a4d14ae321c50f8baf122e5cfcce2998d0f761c4c6d094eb0f1e2aec5798a8106d628ea031c6d70daa010402e881d28f6018cb8880fb01ce125c007805d094a0194b8586d1023e3eec12c835d04ce2ba45c2919322a50d7620b820906220d12133d34122750966b88921500ba207407386d70daa5c2c985811530060f4417082039ff217ba08fc0632e22039c24b800f212618d4c7780e70c6a017440e86d70daa1b44b85806508264c2c08a825930060f4498c88f300b20b84104820310b20d7427c94a480c72f7436a805d01ce018c3ac9477236a) (ReplayFast.packedGroup 6 0x1ee496b5155a91a228a8a9cad316822a6458296d315d9450ea5190050e0944ee98a9467113944ae1a78faaa23f18e45244e39990e31442e193e31112177c13e81390a9a237c01489a5144e44ac89d831d223e38e44e3513b80060124a80512b98a2170c2ef847d223f31442ef854d230a385445d50ff8d4a1a6c569805d158543c630e90fb0bde3bd47d296270da6183a865d0cb14ed4396bd78c08a163475c96650918c5e17ba729caf9151a2d147298ac6873b091c1b94203873a080a846d9c315f9402e54b8b0320162b427f7cfef1711418e5998b3f0cea2cc27a2cb33167e19d4bf88b309a3f3d1468f500b97125d947a28d1ca0072a5c55a8b5d16062b445a78b19167e06244b08013012624527f9cc452a453d16539896f1a323d14a724fe995e22afc5428b2f15b259ec58f4fe78e262bf2729c1890d3e394ca914fdfa256017468d4f118e262b2a68dcf111a362c727ebcfb116612da69f085e31632122c5b44fcd95860f8457a4f119a363c426f8ca87166637c45794fcb960619ec5784fbb914a29cc53b89d7140e179c5788b1f150a0624ac54fb38d8e1c127d2cef519f600f4b134fa386a243e426f80a91c360c442c3841f25313e7610395429f374904adf838e9e3334741f08f1914e531f67638f9d0d3230840448ec124a6019c63e8f951e972b1434f8ac298fb3d2c63e8f9a9f3b18748818ec71f3a264c7ca8963157643c455c4f9d9f8e29cc4b18f9b310261ba7cdcec731ea0c927cac98f188a264c4b78fc72122469a7adc6151eb6183a7aed66332953d2e7638f4a9eb705d47714f4b9e6e469c53e8abb247a2ae2775c61d1dd53cde57b91d515893caecb98d929e4716843d9883699eb0c5467a4f0da17e48ea77ac61d1de93c2e30e8d0110fe37dc1a78eeb8bd63bac77ad19918413bae30e8ee3007a05d467d968a9dc7589c2f74edd8eca23da768c7c72a493b363f38e629d8b07441954e6583be1f148eb41858cee061271fc4f3004138e699c87190fa538568a883010fa6379638d89c69b570ebc9404d7982ea1b7a6b6c8cb135a170488e85ff1d46000c25e42e985d269126a4c03119223c1a372c5c3168d130e26284c30dbf1b7c02e86e49a8f066c7cd4d3b80ba45c264ccb251a3632642f04d1b8b8617045984cbb94ca275cb834c99842e19c45a74c73801602ea615c21716e5308e181957e8637284ca6881d914de321c3898d791b425ba418d83b7138e238c4e891cc983722542ad870e8e1b15fc2c5870c9833170c5a844bb83fe24ec49f88bf0072172c35184bb0bfd2f968fd87a697bb17540434a238d8e288a466c3af05a623342184ba9875e0f846b99201276e29aa5cfc96f24012e5e5318adc92c317249d341cb80ba1ebc0e589612c3600fc01d967295d7183c30a86d90db60184007804110423cda52ec81f0995294e56e869f15bd2536ce58a5c80df017403797af21f6021a36bd86d32411b060a9815106610ec65b8977501c701745ba4063965e3ecc5b5405d80ba021c5b880e300c61b047d180e30762018c3608d2516dd0ec6071864b00c653cc4a686d70762353414a46d7ab6e1b5a42ec82132890ec63bb8b7315922bec1d8830515c50ec64388a5911aa29345d78a4f12ee2b8c1cf83d507623b746d5951f06e60dd40da804d18550a260a7812b2445038e5b880630d825cec14480e310b928268548a7e90bb018c57d8295b4720102071ca0901c60a2414a86d78dae010214acac910e6293c4bb842700c61b0457199270529038e5b682891412294c87f804116de018c36080e30b5a206c42a885d051a1c2c3338669027e574a574c7c10f86238a529c0630d8243fc0208fdf15f61004b1488b694771f2c9c2449385a607ec91184348513018c360849305122dc2249c41711690a2603186c1141228ec132849315c62dbc40e8289116e2bec158839f27d2215a249c0630d8228244428a3b105a124c20488b49477018c360934a94132dcc4a6da3700c5243e0ca957491e709241b946d78dae3b323feca5315b11e665968ad9157e2ca4551839f2ada4fd4447478d96520204152477592ee37ea145cafb16224f6c556406385162ea4145806317ee3e7236acb6f1cca2d82368c0a726b9199657199272f390a2e031828b0082308c45a4641958a0f3c19845ed98a2333cd2e85de8b7b041c0d8837687534b4ca0c83a889eb238c46f88c309ea025c63c458189162d82141c28304c515cea458b6e8ae30b443dc88388a0320e441b936328bd13e61cc82ff07ae091ca4c925e859f1ee4167883889eb23ac45d80970ae112c61e28afc89030624541442d891631a21f4cb21173e2d4a145c05d010e0a2c5b84295860a10f2145c06318e60a2c14a806307d20a24216443d873e450a216c05d2c3d0fa65b7805d05160a5468d8ad915be2bac5728d6d15cd0f3e56f8ac507aa2bda1e2caef212e2be21b5c39722f10c665aa8b6f16e652ec5b642e1983207ac01842a98d4e4dd214ac0631de90a2e031934a84cf48dcad64259a8be2f041cd843084070e6c5e0416585a6664a031c6d70daa010403193bb0da20174101903f129a059459f886f149e321cc64416582ca018c9dd86d100ba2534101903f0d322d54213829716e621bc0d3c685149e293452b8cbd18a2345c5038e8d1ba249bc88e86f30dea15940d3420395f6)) (q (ReplayFast.packedGroup 6 0x236ea3e88b48c07227c4b48fdf00ba4d4c763908529be538c4008d7d10ce31b44b988c133ba180c6b89a1c8c073b1c4338c6d28aa25cc301867115863f5c6c948c19572282456c46039d8e219c636945512aa267462d8973124a28844f688c12f02180c19885fd11b5230658e8a87226e03721f4d0852806230434f8b5716420fa438989da9183230458f4d679a3640348b9915291b7236cc0099151b721e2c6b38fd6a9c722cc0bb88b0a9bf010436f881d11614d566be9354a9b70bfc57654cf82ee22ca055c0ab001d532e38999cc9833306459754c5a8b62a3aa61d523168d52fe4aa899d33dd467e8cf86429f773eec59b500fa01e2d12a5ec05d014526fe35796d28adb15b41258953137e00e435a995ca96f00b4afc4825807620929d8c759276152d6173840908a5529626294a38c522e324d0c30f13420bca042c149010a0024105549985ce5c4aa49cd213472596a65fc4071a4268e445986cb197d4d2e9a58a8487370f5c1ec839b2d5d52466cd8de082ff1bd40bf86f2a197432c92e4eb9ab6a56dc75c548f8126430a240c48115dd52365399776a8ff1c8c0f6547d8d9659b2a3dc8b511665c0ca3bc58b0dbd519e6fc8960a17b1c7c3ea90bc88ab113c22a82b105e55196a2785850f51338658283af0f621f549888b83174229ac46a8ce107a63ca40a198f8862f1c7c9198d0f21d60c5c65753cb908e1c3c0b58704a6a350ac193943d06560c0c1d69322902f13145c64787a5d6222227ec03d26a1120e45f8483178108ce3eb8b73102a2dd440c881704660102278c3590472007c27884fd1fb508ce40087b107a608cc1ff878715c61ec4531423387a608ca9e1c8a52aca29c29d9c7a90b0a1eb2773cee71a393ec61d794f68c0717fc301869b1f614c6e1a38ca0a5df10349e551e18ce22d427ddc6af168d3e6644a863d1a4222c445a9833103e15fc77c931b0e153d9618f85e49e974ecc1c74f1796de2c449778b609ca72c546f38b649c7b2754547442387260e340b78422995714fc22d88df137214842cc856b1c7a377a0ebc91f1242230c0eb88c894832bcc55d8bd3150122b6a4f933712d222b45788b21163e2afc5428b2f297a548a456c969266e57c42fb949f14822d0c57b8ac515162d7c2e182fd07c232ac4e98c45175e266c46b88ad1e6e4d249c6865b03723dcc8f04a4194822bd455d8a8105fa170c97489d313ba235c63690a9072e225c3eb87e71fcd290678b91711ca60f8468e8a7314ee29e44eb896312de281c46a946914821bd40c4818105fa364c8c293d72786027278bcac314fa170c4ea4e7595ea2d0c4ea8a889ca72d442e1984499bb2d7c5828e77170532ae2f085df00e60fa4d298a8a91834034af88af516862c2c460949f22b227cc5a58a891eca500a460cb432be22c2c35586a915ea3d2c7e682fd11822d2cd108a8900e606248908397075a0eac44b87d70fce2d24729848b19ba3eec2cd8f9891833f34af88b0b15ea16846558359151201cc0c491211cea33741d68a0b090e2302655cb0b15ea21fc78b862b1ca62a242458caa9c631a7c71854618c5e5aa42f791ad3141516e0438b25168e4e7c7ab9722a8a70bf4704532fa65e4472a28cf3f1f3532664eb8c9916a902065978b21163e0204ac0544da9da5302a1fc25f335150e65628fc315bd509e25281c6a833059c38354159532200c5484a39947220eaa02c69f1641500e5b58b530d3e2d12a00c3ff0719154e2a987a6a7eb043c33653f3acce0ffc2285173913e40347e38a731a3245cc46d53df9ae64fd4d3d4b8196962cec5498b5917021a6c0c4867528294f66440968d20094f2614082f2a78f1a7c7b8937b0b294eee36388b69fcf3f9c57c53b7a81a30d4a0e507583b20004a1e8323027241d29d6cb0500ba2bd29d3c8bf22d211642f153899336297a3bfc77f0cb54e1602e93850f521e9cb0d802f2c314e1602e87df0fc25864b0d87aea6f7228c15588a6a6f30e5c4e18a6927c54dd63b08cf0a6d7168433a82a4a6d368e46a6936380821b2cad95357955e0d3c56546e5a6ae22641cb91491d8e35c44b38c5b0baa021c588848b00e61b942f153578c7240fcaed9356a6bb503459b5357817a0d6c43f52e395ea4b8c553535590ce31b49925353af0a22cc2c588b4824f049c0d4814aa6a300fc211534b89162a0a651cca313fd45ce5ba8a8f166e2c94564917316a94d062ae85eaa61f2a3c5b78b551b962c42985c5eb0bde15745c55303988a266c9c452ef9c0e34146f352d995ae2c2454196d315794b5e6a695b525a751fc02052b58f8a3cca951cb0f0f662c4a7a0cf4116454a6634692938f822222948c1e90bbd4a2e1fd8bcd06894a162e486b126e94a060ec89d1138d492e2e486af209a17fc23085209e1f238445288a307e21aa447548f185de1d9c7874775820205f41ec86b101221dd4478524985fe1724081808d00d2278c4748966a48b245c4ce80cb0c0205ec911c6990e11430ea0e86af2185486e50189d725d148461a59209880e0d0a8b9c09327be45ca68fc6a51a3d277e34d89dea3ab18e48ea4dab87c20bf46d551d58ec64ad28e5c07f033a03c28e4c899052622528d3c02b04ae58ba8d1c5cb0e32271a8cccd8f34f269fc21b500ba0162cfa8bec631235945c658d8aef0baa2a0c0438b0b0b8619c434f89d4a2cb) (ReplayFast.packedGroup 6 0x4fe6434834103924fe20d3ca4d034e31149bd4135826a04f437a527181520d440109270a9e71c2438786cb0b7153b602e8b4aa9cb4aeca724e318cea38c2a72ca5b28b21e9a5cfcb9f28d9094617e8250a99755f420888b511661b3436595a2a97f197432d812d08b62ecaa5bc089283900d60198035102109460ef8250a8ab1a944e98c5113ae31146538a011d1a3bc49bd92769b7b0bf40ef88d71b79370e17e81df1b85501631b887e9c6f0ebc17e8e3699e733cc191425184a2480271ace351ae52fd64408bf5010d500e536876ea74b17ac2f7971109422e2a9aac63310fd402e5368765010e18bc441808706b24d527fac1870df129b60438eaf0fea402c3b4805900ba3abc6048b5514da3fd29c4cdb716dd29b6bdd8b7530da2c445368b6ea017021c43e835920164d5679e9090a0173abc02e887d069e2b241ac8a8f06aa021cbdd88f720162cdc0498afb1d16038a5ffd94f17fd43fe56290ff15813cf679e8c089d5f3abc04350a7960a2d7c8538ab69d5f1074757533b8292675295bc0a316dd48ee8fe8b609dc31a6478c441d810e36c444c86372cc63b8420e521b9e8650a28f2c393248e098a02fc30f08221824459858b2e06209cb2082b912160e541e1805f024127a61cb89e8a3c32dd434f8f16a3771d5c43d51778d8e22c26b2cba3075e39945324cdd965e2d4454c8d65243633728b9c21729dd240e17e8902a2d70fac8f25153a712197289dcd810bbe4d2c546512198b22c92883cec7000e572c0fe50e196962a4c9b68ae6a1835c8422296c0a177068c809c57f0e093fa60d18fd782d21c22793c67b11992f568bb867d17aa2442788c9f914fd068e38494b703453c3691d925f14f53b765478b47164a4db45714ecb90f64e9443f4eb59c564f8a753caf11b022a02752caf11502438457a4e8f875e35cc53289d712c6389cbc04e0f8f6a4daa6b3cb5316ae1ecc5ac4d65a3c22cba682d6c50e11303e006800b1e2a189c262834f0c1e18540ba8f2692d32bec5478b4716de2c945aa8c1916220cdc33889688c073c2c0518087191e1d7c9608c850c062bec5478b4716de2c9460c83370ce2314450095f11cee2c424f6c69f031254a24b4cd051ced1fb64eb83368c071d7c6428b5489bb275c1a1cb25066f2a3c5a390c116a9086e28d8e8e816346ec90140af906e42bc39995ad09721372051cd510fda086c8ac89690686028c3b18765210a522c5928a8f15f62b8cc968b750c3a333c2f589911dea48f405780b113da2d5210dd48b15c60d0c5928603168e35943f69083065a0cdc0518765210a2cdc5b08aad151e2becc96801303be2594636839905fe251c433924904363fc438b9175058e54ca456c2ff12a91fb66a88343164a522c45687ed1ace2dd2456cc0f11591fb63018fbb0fd922b6a4583430c06028c3b18b251dd622b47dd8b751aa2359a47ac8f514f537fe6f38b6098b32d8462c8b10868735446ff40d781ae0d0a6ffd48b1aca028c3b290851d4a2d8457d8aad1bfe2b8a6b3c33701461d9484287ed1d8e1a6469293549acb028c3b18b1098b32ab462c8a8e866f180c19b8c18989b501458f4c19a20e2d1a504ca850b862a2219bc603066e28243c1861d13b527b698a913b2c1a42ea19bca0913da187484280a30ec617aca45887f1dea0cdc44c886b1dd252c2504c6031aa228244ed8c0f8c6e21fc3f68699184203442f74a0981461d8c301909d1dd62cda4f6c60313b7427459b49b7b12e2cba456cd510fd9210e0fd8aac8fdb42145b080a30eca1fb44b48afb155a2dd4a45901315c51fb659b948b1d8e028c3018765210a2d1c99285c912be313446b4603ae16021a223c899335e17ba1f4cfd315b62ccc5438af315823c3468e43c7a676276c8ad96d683af0bfc54e40a3814622543eb87b1210a2d846be8aad11320e5ca4581df15c6359475040a3a93e225444c8ea729161fb484280a31a0227b2051c843088e22546638899078e522ca4f86031fa61f5cd108ec7072e028c6b38c191d7e075c1f4864d15ea2d0c5449121163d075ea458895198e22641e3949f3442180c7e98843088e028c60c8c0f1ace3b1c1cb8129115a26dc1988a0900a23f4c60c8c0f1d8e29cc538896312ee51544608eff1fd219c434181570b8a2bd40eb81069413229c60c49b79fa625bcbc44843888e21ec311862f010e346a223c895198e22641e3948b293e180c7e987d710f6688476383970252421422386230c5e210c4af8baf11ae282478881ee90873f4c76389b71182383c492886712f225cc1b999dd1d4206c413688431ae229f2421c92512f20dd443389730f620cc402693232339111e44a8cc711320f1ca45949f0c063f4c3eb9a2110f63b1c1cb90851086189c3198b75088e303c504898f12be51544608e0f256e40c43528a8694133b1c5d788d7299607ba421c895198e22641e3948b293e180c3eb9a2104260e5c3d89085108635f45044e0f936e1c4c5488d71164d2826763886718da28244db4c0f9d8e2aec6078ab894133b1c043886712aa24646368c5b28aa3fa4cfd8a8322d62bba421c8952916527c30187d734423b1c842970b1dba40346be94be8c076884a45949f112a331c44c81471d4e0f1c1cb87ed0fae1ec484288430c065a0c4f6c5f328b252c475a484393da210c45849eda8fa383c76549dbadca))) (q (q (ReplayFast.packedGroup 6 0x114443c82f3007e5b02670c397028e338422988791a1a30ac8838b729a1b4304387857d0e113386179803f007616e4bc6870f0e16188c3734ba98faa2b0c01083d301ea02ec3f093110fbe066c1ab8ba9089e05248c0978c97530d5cb338454958703d41e9875d175217f405d81130fba1ec438f90690c72189c5614ba98fbe1c7cb338ba8997727e4788980915722b7433d939e95872b0cbd34ba99e52343c9df8bcc9587494c5b945fda4aa1f543ef931101ea2adc05d81130fba1ec42fe4ab78c5e28660cf92fc8bfb2dcc5ba8b6f16aa2c4493e85a111120a9453488a1296503d63ee811301761f843ea87b101ea07042fe963d1fa6072c50c8b05174233845338e6728c2429a50cc7dd01761ec43ea81130382653c2fecb7315f62dd45648e8b075e0224a5c869918423eea0e0cb6f03822dcc2fe8b51156e2c147938b2e8bfb2dcc57d85fd15862a6c7938abe8bfb2bec17e8aad2a362ea20e5ce9317110706ca78b7481eb1f543ee80bb24aa1ec408980f522ba1c7c3ae90eb0ea2070443540f596e63434c1840bb817603d443d40f995922ab457d932d15c503d607c80bb01ea1f740899563039630ac44f87e10faa1ec438f8a191a9a21fc99892d705e60d5c34c8e791fbe0e5c5b999ef1eb2224207cc7dd0226558c0e587d50f6217f407c92d7143132ae57a85c315e128666158b7316aa25ee57d905b28823c247dc479995162bdc0398dd284573ccc6748ea681f317f407a81cb2ac6227c089931102521f843ef87dd0faa1ec43bb8fdf01f21d745b78b55166e2d1c6158afb0d3608ac5b98aad164a1e643c381db195508ae615822a8f333ccc5328a6712c6399cac48a9b214a2af22fec0bb10f508ae5b98b2515f6083665d94408177044cab181cb0faa083405d862b25ae25a205dc20d01ea072cab181130fc24c443ef87dd0faa1ec438f80bb045603e66a682f3143102ee5b78c2b017603e43cc8b3715f62dcc4478a6514ce29a44d995311cce281c5888b551c0e17f42d08dfd1b6a138cd14897a8177190c6a6819b06ae4cc4179845508a60524205919f008202ec0048fe0841b03d40e59563113e044c3f087df0fba1f543d8871f0eba18fc313801d1fbe08346a6887d05e628649988e79072e10e4459881f34963b2423c959721d53b266158b250bbe27744eb8c6d14ca222c56890a9152d39e66a69117008251dc8b34a19a64e5534b33911728ed083631f875d1cf203d638f80f50eba48bc87584992df503d675c80f50396558c08987e10fbe1f743ea87b10c860d441158d4d080e0bcc106422b96de2bec5aa8c2b16e628647998a6714d6399c46a8aad05a60ebc70f40f58fba044cab181cb0faa1ec43c18eb904560d44aca8b7316de03d45998b31154a2c245798f3305a6326207acb6f18562bec07a8b4315522c8444483af22e60b4c535806711aa5c7c0bd843681eb008461580f514332a9c50c8b0a99333c246da40f59e66299468c8c992816019c04480f48457558c0e587d50f06044c00e89691d7248bc764875d2ac61f843ea871f21d608ac01f881f1fc2098445c87af270a57142864ec98eba3ae4ab187d50e3e1044bab90eb04564f64b554caf96ba2c0c0c48a9683971c7c80181cb10d618741888cae8397400c92a95630fc21c7c73e886b246a0c4c00781cb103e1e5426790648397072c459852f1d9132be2f58313195d2e065c08afe9433168450c8e9a911f63d444755319a322d54a058b46aa5318dc6a754a9a95202da9b5cb0d16162a0c55e8aef0cea277a801d56302261f743ea87b124aa400c459880116e62dbc5888b4726d62d52801d5312ac61f8438f9003080235342058041103e22c48b3c583039621aa801d2552a5254c4ab181130fba1ec4801956531ea459aab2c71f17f6207c45885832ca21ebaa94c6372a5221eaab1d3110fbe1f549b4955d26c6558c901862f24aa0d6c0ce94f2a6c756dc20c9362aac74c443ef87d52ac6067431e916129e5558e966936902261f743d893a30c46558c5b9951b111125ee4448c8716aa25ec58847998f322bc2966d55d082a104c9b15167a2ce4b32ab1d16714c9557645a88b3104251f207cc9d714ca03e2aa2c28b16a9550e357953995820f84579553396e62b2457d8b252e463eecafb55318c3a23dca94c7490bd55496545869f15113436b918d0caa375c8c5924d0d911229ac57d88d516de343457152539856403468d8d2b31d253c44db4d2baeee30ac695516792de096a893c7dd16e543c63428d808b8f2bb45978a9900e6171a116c9d712c6179c8b3945282271f74a8687b1224e4c44089822d1a9e18dc5b84113822608b60438b7082271f743ea951b2a1a1ec438f822d02262dc4878874b24a543c602e8ae316e62dd43f2975b13f252e41e998bf07d60d545648a292df5044ea86822d00ba1f74a8d803f16e2495426590f10dc22dcca86822d262219a4089800f245e03ec02e87b115c62dd456483eb2ded43c630e8ec121e248d4c51551baa362dc43ee950d0f62449aa91c1e731bd08b6299849f0459546e3f0951b00125184043551ba622021cc4e909126220514c9187df0faa020c92a862f2d81543698881150cda14cca82cbcd1a1d54062e08ca69d8b226c3aa83971d8953e634c921ca9ef1a7c90e54ed8bee1ba434d94ed2ea522ae1f88f731155) (ReplayFast.packedGroup 6 0x1cdc39a81d90905056e0ad8161301d0e7618288c3117e23bc1f3839c9753258c6b8410b8156042cc174b978c6217bc8d68d7a970316e42bd86c50c1d2bae31290f689ab13542ef4add96c22c445b98b252a8e2d52561c5c91a792ade82d8b5494a744646584a19865a3e521f4c89f07d1017e02e805e80e301c45ea4a0980ba2baa4efc5f733dd2686051947a90a72064429492f941a62c2460c86d0969223e0b88bda90bb0bf493147e1a80634ea3ccc1171d51049618792ee822301745a3400f8222003a085c10b001d045e08b800e80f301e4007406180c2003a02dc05b001d010e021800e8017002c09241218016048205bc00b016d002600481248d47002409040b5801202d22fecaad151e2c445b78d1515f5171e5428a8927c62a5a254cfcb15e9115680988b087972a4c5408a7b24be29fa189cb71164a2a3c57d9681307a2b8a17ac67134610bce2e18679090e34c2115d315028a3412106d2211b6d06ee01f803b0dbe2172041d5b729250206089931102521f743ea87b10e3e1ddc05d813f0102020c0938b730ebe17f4cf58e95037607443a884792a662d445978b050cf608320ddd53316a22b4c5978b050cf60bf471a41278e3e1ec43ea87dd262204a408980bb027e1ddc04080830dd2346c3af87df10f64da4aae92cd0c7218f44f983d32f0a3b1c75285b9231263d44458a6514be29ac4b1896f124a25d446a88c133ba0dd41b98433086243840dd814f05960b441268953125e35c40c64083964a323c5b78c2b1a36020c093888914ca299c4eb8e670456684457d82f516aa1a9c34d86a305e62c2a17acb3116662c24350869d05e7543ca2f8db48457346c2f08bf11b022a1c6c0869b1511049e5a78b5d0d362cfa041cc2b310a2dcc6478b6f1856020c5aa8d1b065a29a450386f31c0e1664d418a6513ae177c5348a0703d21bd42f08a5f1336346473a8df10f0e1974a0591ab250e3a742908157013624344e0408396aa2dbc5348a071856381c5889a110455020609f80bb0ebe044c98887e10fba1f543d8871f25820bcc6158b7308aa44ac313888914ca29a44eb8a0701064b5c040408398564b045b98e7d003e0d3c1e598f510d60bec1898083024e00ec17a823f03a233ca22ac7dd022604fc1798c2b01761d7c96087d50f621c7c22a92d7095208ae3cc875f0b8e2bd4655822a8b8f510453289d7282e282474781d11cbe1d42254c13f16491156615875f258222245328a6913ae281c22a83551f5a020604084a916a22a649748b5e8953171c2544455985622245348a0716de57c4040879922e2337457d8e7709510bce05d875f190904fe05d875f11ee4c44a9480bb24aa1f8498887df0fba1f543d8813f156e18bca3085ef261644ac0338149287e2dcc7638fec827f02ec3af813f187a02ec09f871f1cfa49543af81130fba1f543d88b81245e21ac189800f093e1d440e882f316ba2b7c90b8ceb18510bce4d08455111e0bcc58c8ad70cea4a32447ca01190e2dcc33a888e88ab2d3c5858af515122e5c0c49134827f495408987dd0faa1ec409f8b8116aa268422a8b4693432cfc8318b09150e2bcc2d0932888ab172434d99ef1a32280c179936b16310bce34d85a11bc21be433a8cae827f323c05d40f58cea17244ef40bb88aa49543ee8b730e3e1f549888113017603d422a89a11cfa04fc17987e10f622864a308a5315852866c238a190d5e27e456e4ac3801218bc98a8fa32d165a9c0a2857b0e15294e07a871f1cfa04fc17987b10d322866c7a8f3127e1268605d80f50e3e39f4bc6413f8faa1f7c98880bb01ea11543f0912d027e5e3222ac7dd08aa2dca09fc34b07f65564b33813f1342112a22ac0f502261ec422a95950bfb2c945a38a8f00e6513222acb250faa008417980f50fba044c05d93110f6211542fe8b472982299468c8a8f06a218f40ce8e2901ee52dc59b45fd8f62044c039944d168d1156615888914ca275c22a85c780e64f845a34455985622245348a0708aa12a65418a8b2a4a431222acc2b025242045348a0714be31143159777201a2d5445182ab166e2ea483e932b26ee4892179c0bb16e903d605d80f524aa2dd43d881130fba0bcc07a8b7308aa1d7463f8d2a88ab1d746429255168e2cdca068a71190e530459240f581ea02ec3ee81130fc24c443ef87d50f6212a45ba8b73156e067c4fc8b47164a2b8ca60966714ca11544eb835727fa2a3a254c7dd16e602ec3ee82f302261ec40038b750952171c4538a71190e2d547998b468b8f044c806861d0bd61d2418b8a52895330ac4448a5f188a435445342f381ea02ec3ee811326221f7c3ea871f07a617f45618a190b8e5e34b338f2921d612a4c09846b05e616fc61587b102f604fc0c9925904ba1e5c020858d0d3262145d4ca69140e1bd45aa45c794322ea456185fd07a603d405d811326221f743ea87b1190a067c17989b716e632ec2e342f38fc21f7c3ea871f2cce3ca422890eb05e64d9415698130f5d28665d48ac30bfa0f4c07a80bb02261f8498887df0fba1f5438f874919c2599c686819f08aa21e450c4d0dacce1ec46158d0d08a204fc0c9838f24b22f3412e879d00823f6c2648d1b16e6222426ec4dd14c9343661582f326ca0ab401f803b071a1ebc3718d610a2257cc68d900d16e61e1c5a34ce187a63384bc6819f08aa)) (q (ReplayFast.packedGroup 6 0x21ec60d8ae30b9225e43b2921b0a062a3c34c96d292f301745a385c917b22b2460d8ae313f62bec1cc992716c213dc20b887f10f61dbc1ad8aad1e6a028c6de897916e61c446be98a904821ea442692c91f1527ee02e84f717b22b2420b887b10fe2d841aa876f155a028c4fd8b732aba4eecc3e8d7d166e42746e14503916e5e147f444f7882e21ec60d876317ee22ccb6894e30082102403e841710fe49c45ec8bf71166538cb68804108120d6c45886c7056e21ec5b0805d113e226444a87b1175606740a4870f09ee140c2fa80f11fbe31cc6ab87af0e222ab46e18ac897ef49c420b887b0ec62d845fb8b6f155a4da45b98d6515f52fde938841710f61d8c5fb8b611afa5eec5568c1b03be1cdc50d8c6d0fca0c8a62ed271082e21ec3b18ae316c22dbc5b68b732cfe2ab25fbcc1b17ee3b1a60dc8b31162104ca3e4bf7917a3fea5ecd6d129c6672402049fb8812102c020947d082e16b461748dbadf2654a45ec411299618244598f7f06a21b34a3e86cb057227ea456c8990162105c43f93070d63598c2fa80e11835105e3118417166d106662e88ac882f236c45e841728fa106405186b113e63e62358c05d0c5e18e43588ae3117a236c20c80a3080e18f444f86231fbe2d1c57d912107324b4c44a441991b622f420b8419008251f45ea84070d620f4c317863917b22fdc571805d16e6354c598cc871661354e4c88afb073e2dbc85c8aac97b32b8c4f98d7d293e5eec5b98afb16c22c94a758a65142a4112598d2b116e522f656488bd0d622b8c46d83d30c5e18e431e8b11164a2a3c5988aad191e2bec1cc8bd89663024c182801317be25c448b8073019122f65b088db07a618bc31c863d16222c945478ac9091622f44b6953e917b2c946288c9a8d634b346a98d7d0d62236c20a8413008251f4458857f08220f4c44f86230c5e3f7c31c863d00ba2cc45b08b73112a1ec459288bd15064f9455e48bd8916613445e4d538d62597c5b94b318c4618e431786e916122cc458e8b3915822cfc44a965f0f62354c17e8faea5632dbc4428b6d2a363932358c8db082a104c020947d1162206c5b786230c5e2c9459b862311b6100420a8413008251f4458881b259a2bec02e862f0c7a227c7ef83d30822200496f856125622db43da8e4d168e29945338a6b0d62275c73388d526c2140296fcb6f25622cdc4ef95ed13c14ac6442951a91b7188c31786390c7a557496f92b11166236c45a970328fa1b2c15e82b913f64b0e44f8fdf116a1a644ef89e118a22c949618b73151e597c44c8c9b16c20e5c2458ddb15794b0e44f8fdf258527ee18789fb2c814b0e442805d16de2db45928a8f2a36360c4e989d71a2e29944ef995325862bea958c62f0c7a4ac4571805d25df2d1c592936d151d2c2e5538aa326da29ea583cb0b160e4db454152b1a56220b457192df2aba227c311862f1fbe18e431e805d16e62c445a38b25151e22d434c8899112a0e5c3d88ddb159201cc97792d31b8e2d82969c2ff0c7a2a3c3178b250c722c443f98c9113e604a45568d7118a649244b2847d25a54bbe17f863d151e18bc592863916222db46be87190fe632444f98129155a35c4629924912ca4b4e2438947236217f2958cb6f15c618f4317805d168e2a3c59280a326da2dca46dced311b549c631c95daa4c7188c3c1525394ca29cc7b888e099db3c4c5b08aad242e2b248968f130f0618744128ced16d920961a588251ebe34849f7858b1af133b65649217225a3c4cb418a8f1622004c1a5978d03be650c1fd8a1b34ea252467652218d325a2a90bcac9087718dc1a8878311021d9457d987d0875474e2e486b1012218028cfc30103c546263629604a2e31b24ad04e8787ca3a1a8b3c02d0b6646fa8aec67b29dd44d602c8c08826b1a6c33a8a4f149a295c6438d17140e223413e89c50b92180409a86f5138e19740a8804f11be0db4b76511785de16d4aff5107868e41fa7bbc6811eed1dc67e0881d0b6a1dc442b50e1b4b23b3c9694ff39fe6297a862ced3218351f4458484b8332212c2d993f2a16704dc6a54e739ce621da853c5c90cea5fa42ff50a590ae3e7c4154c7d8c3a5a1c63e4e019c0234ca6f2c67b19550c1e1838de48c7718ec94a50698d72545a2c0c5810bad416ea3e88b6a067196c3c289c682db40cc0b686a2a067593c0b68120a0071bcc37a85491b291cf646f8ed103c21cf27f6c04b25613f86013854f0a8e0f9c88596da9f97122c43094d51afe077c0f081d92046236446f854f0a92179c272807300293e8e9ff818e991321bc64495109f2b18945c64f3185fa4e4a793c3e124013c4635a952a9e130ebc9f14eef8e624d12764c17301693aa631b953c994b1adc6524e938c5649c2747c17b1c513a2ec028ef48b771294d2585bb19e21d54017947e9cf318dc8594e2b9c5639da73ac5ad19f5327e1a7887e98fb028c64f8f130eca321463e4e5f8c7e413a71cd40b011240ca71ac637110137f634f93f086d307641b491509ba706841a484529a7b16846db883f29d20a7c4754d2b880e0d1c2264d159afa2e42686c873149e321c346997f2a0d34163e483ab03c2474a670c3e51ddd337640583e3114932ee0c48cd499631aac9ff86f4995f04e42f34cab98a238e49f04bdb860601b4193436990c221941b44bd5a6c656dc46d43e7a2ea) (q (ReplayFast.packedGroup 6 0x211e1878fbd108d094657d8ac9329e0942423ce7d246a5e94bf281250cda4c74020960b1d0520d631195ef0c2a1b24cf047f1958a2d7c26b8ba48fd71fac9238e568fd7046c5f447019006525a366c3b525964742353cf1111d64e6483845fda42a3e6a139c837107e09cc14f8bbe8b771a6c35293ac8b2316845338a691cce281c41b883f04e60a7c5df82d52472255c3538d3c88bf01dc0009a26818312dc22f8c6f01821382285c4a50eba18cc287850b0af616ea2bbc8090d66332a281c49f0ea513fe34d9089281513e633a919489ef1a7433985910de512c601787f12b31115645888b3082632ca21fd47d2f6d10be3a887550e461c843fb87eb077a003c8f2441b9aca2ab2159c0d50c460accaf786150d92106cb138ec08837188cc1588f6882f54f4abc98a28567188c43f88f71d82609406a8fa50c4617aa147d62733c212ac2f841d796ea546c0e0d94f30da3924bfb40d581aa188c99a40d5990a03543b741a382920e4207ec287072103563118e03002e21fc89999df01aa332430986152e321b1467d84cb001a03f4387819d01c24f3c0d1875317a20a3c44e81c0834732440e040fd8b72156c0178bd081ab188c43f80d52446005c89999df01122b2417e8b7530c629cc4b7994f066101c6c0e8017882e21fc038801718ea03540d14017802e01c4cef841723762dbc43f835710f61d743af802100ba2cdc0eb82b315c63b1c21f8b4716222ab456499270b920b4c46d839916e6106c592885d085e279c43387190e3622fc25880fd0d3251f43008297228103f620b8017237603f422a88b08963165c40284b90a361ab42bb442f873231b44b988d5064a36e47d3842e887f01c420b887f06ae2bea20dc8952d0a2262159c071082e21fc1ab8afb1836200400b965f03ae105c8dd8b6f10f61d7c55696fd16e5075e07e8b6c824f1a0447140fd802e01c4cef841710fe0d5c966955d024e1c7c9a997b901f9068e363870880e301c420b887f00ba68e421f947d0346104caa682b90566067c222838d03ae0e42159c071087e51f40d1954d0566104c20b84512f320e5c1dd83bd2e2e105c038801723761e0c43d875f0d8e1d745b787f326d22dcc02e841b2a365184abc85f4887f4da420b801710fe46ec45888b52b5e10fc38641a3882e005c03887830fe621ec3af875d2376017434c86c728fa1b2c20488b30566068c387817b166e2c445478aad159242740098093122a37b220dcb3716222db45478aad159242743da8013012649145348890834716e4380972108a101c600b841710f61d748dd8071259a55745ea81270e3e5e14bdc947d1fd101c600b841710f61d748dd80710d8e106c0d185032e0642ea0d1c6c7002e105c43d875d237645c4af781a30af61c1220dc417182901c620b8017166e2db49d18017082e21ec3af8aad15f646ec5b782d3151e1d74588805d168e22f457187750962250c4c88a350bfa076c0e9807101622dcc3da841b1d3613e48f68805271501c61cc82ff00261724592924918a601c49f644b1917a2b8c20b801707320bfc54791bb16de321c66799531ae22dcc0588b2488ab115445a441b9cd22dba07ed47d1fae010200bc4f7082e21ec07e88b5057e005c40d8847106a010200bc41710fe21ec00b84f728521dbc1aa90131fd103f620b887f10f6005c51184f70d321b34a3e88af1042207415e94290ede0d3c1aa80b90836105c43f887b002e1dbc1aa834f285235f45118b6109fe2c9407e8ae3115a2edc25848ad89164b0c58444ff882e005ca148d7d16c202c4bdd90d1096306948ce441b80ba346c2f785eb2c1a5c5ca7941d782422f3207ecb251afa0d947638b6f12462f84258839925b2425ccb84017944601744ed805d168e03f427b841b28fa208440e8b61002e2b8c5b782ff177a2db200bc0fd03ae288420b887f24e213fc27b841b28fa20846be881d09a620045b088bd06b602f45b78bb703be370c39b8abb1596286c1698bbd292e252410f8303060214747a7801681fb075c51089fb16c249c427f84f7083651f44108d7d103a0a5c511880100ba2a7c5528aa7155e2ac42e49953292e30443d98ab50a36147428b807d06ca22f44568a9b05fa248c4aa88d105fa17240ec81e1049663dc4a988e7118e00e403a80fd012e23a20ebcb6124e213dc20d947d104235f440e8a2300ba2f640ef8aa5154e17244bc8925117a075a4fdd27109ee106ca3e88211afa20745118b6100ba29945ec81df154a2a9c2e489fa97b3285439b8bb78f622254bdd49fb94be29945b0927109ee106ca3e88211afa2074cce8979117a2b8a4bcca15124a659417e8aca89ff105c52484f7083651f44108d7d057a22bc5118b6100ba309427f88851eae02c44bc8ae32e9e235c592895f166e4464816892317c225548ce87371a22077c5d88aa714f6040c04688e889ff13dc20d947d082e21fc524882105720acc40e88af0d9a01743fa8c5d09fe2f34c2c89fb005a067cbcc49fb82422edc1c885af316d13fe1c68395077a04843518998883713dc20b841b266221fca1b88b5306a16a4ad7441b89ee22d415f841710fe50dc93884ff08aa2f5420d9a4706b5115620b84552b5d13fe45a84f7082e50dc96684ff2b5d25e602e8d1b01622cfc2e48b4e89ef13dc8bb8b3689ef27ec57d84f717b22b2402e8b47082e) (ReplayFast.packedGroup 6 0x1c7cd1a87dd13d61d34a3287ac8a0b378c23c86f30a0a49ba511ca77140e29cc68c89d71bc651ac9439185351240ea510cf5715c627640034a0f836e230a4fdc0691185276e24f950492f717bc2f5807f175659824b6c0d11de9252657183a503f9250e0c480ca851f1874b45861502ea0a3a441c19927e5143e3d487ad0b0a14d2038c0e500e112be6d8808681d7619c1c640e58ec616d44a180e5005e157417840e59286039428786390ec6220c2da91b70e0a03ac0cb819d200a4754020846b1a7e1fdc25749438b6a18e43b188830a1e4c34075870e81cb143c31c8763110616d44a185f101ca4c324a1c76311ee143c31c88830b6a250c8ea80e52d45250e94b803f0b125ada287c5b50ec618e400e91d50a1e11ac8b38943095e23dc8a149438c7246ea0ebc9490baa250c4b69a8d16de25242ea9595010e075a4b6c087169d25265b9875d129225b4cf58b7524aa2dbc37b9595157e2c9c57889798f6a0f849e1496da4aa2c824a4cb7516de1bdc92a8087165a2c7c59387b51c61250e5ba89430ce225245b9494396ea250c33d8949ab2a2dbcd4681c092872dd42ea86f70c9656543ae8b5d33d6072c4528b3114e1248e5aa90b51d5e2d1c821872b10f619c45ba869f0c7e18ac6018abd2a962c2248acb33158a2d0c4678a8a8b231ed42c840cd802606242d089171872033477b88e980ce369a468c3511c6922f60398dc68def61b45b78b75100222c434c816310f6005c5aa805d16da2d1c37b90430c6e18fc5648b2518322c4417e86711c0e280c7ec8a008def2a3cc368b7500ba2d1c40086f716e622cc1e9801716aa22f402f84551592234459b48bdb0da2dd400b880102c62d5445e8afb151e21ec45983d311621a64571979d23e6265c5928a070c664c3a45eca8f00ba2d1c45983d31162553461e840915923b1c6598b3728ce518a37bd86d16ea005c5aa805d02c6200444288e9168e1bdcaa68c3d15c61f94564983f14ca258c68c88bd151e42a44b08b2511ee2cda45ec88530da2dd402e801711d2058c37b88012a9a2b8cc1f8a69140e0d5c4918f2e8def2bec5b7986d16ea005c5aa805d11d22d1c48a8a8f0dee062459b869b0dea280464388bc922b2becc368b75002e01744748d73122a29a41ac8a072b62248ec368b6f16ea058c02e8b47002e2d544748de11a4e2cda48acaad16de2db43da8805100e2becc368b75002e2d5402e88e910020ebc6b98d65119a29945338a5f14d62d841e989631cce266c46a94e1030e060447789152b2a426a48acaad00ba2d1c56482fd1c4e436c0e988b90436274434c865a8def2becc368b6f16ea017400b8b5511d22a3c37b93df15591bde0b192c1151e61b45ba805d168e005c37b8b5491d349f45aa48bd9ae6654c7ea46f796de19d445e8e4d14d229ac50388d50dee2bea45ecafd1ae629a45358a0711aa1bde40083af03125b2421b83d3106622e434c86f68cc3239410d8921020a19823bec9d31a2e50723bdc3e502fa5b22358c6a528861bd44178e9d14ca36a2271c62f10fe4c1c44c86b10161058ec3684e31d5e20045ba8017116222cca7183d302c61df436f8b6f16da2d1c59b8ac90b9223a4bc282fd122a25b4a9f8a8f12861dec3b489231179250e5b68b6f2cbe37dc5b08923977a2ab248ac1631592138c4008b751166005ca7188b10efa1b7c474978505fa2cdc7578b470b92597cd0248e98efa2cdc2718eaf168e17240b18ac916ea005c5aa8b6d1002538c45886df0ac222cc1e986991eae2b8c76388e913c2279c4e289732a7e2a3c83c8b250ce240ca474ceaf168e17245b78b6d100e25845478e5f20f22c44592940b05524aa4338809711d62e6445f871b333a24942eb89d3213e121cd1f90c88efb23a4271860316ea200445988b11966102457d845515c6058c1e9801716de2db455b8ac9155a0b4c1cc925f141e26543be955e91d3138c4008b75116622c4659840908aa01f246dc6711ca52346ced8960919f172417e94ac915b25846fc8bde82c720045ba88b3116267242038cb302c628cc5b790831fbe1dee271880111621a6400b8eaf16222d542d08b6d168e2bec59b8b25115a377c3388b61140228143af89c51cce196c3bd8fb8915b16845a38b37219a2c920b1c4e3115a27cc46740918122058a467c8011166101c208807c915b2004459841115c622c420383d30d32005c45688bd16de2c445aa85a115f62a3c78681892d8e265a45ec75d16c122b640088b308222b8c20383d305fe22b45bb8aaf15fa22be0ef82d307325a3a456cb6f155a41ac57d485d95ea19d4581459199323932271d86d16e62dbc2c8875f16ea017400b84e316aa2db45a387b50cea25ea271c5910ebe21745b78b1116e661b45ba8b6d155a2d1c00b8805100e2d5455b8675115a41e454780131c9a299453489b3140e138c6f086f30966488459b48ad968e19d43da8c19164a567c5328a6714d23a5c4eb8e67140e121c9f091651c0e1bec35081331785164642e8b6f16e661b4bdd876f0fc2084c4568355084e35f45888b7516c22d1c00b8b5515ba19d495a8d6f119e21fc24485911d6d22b6c368b7316225eec4568d7d16ea2a3c00b8359280a2b72456cb75168e2bec00b8b551e6619d4715485d96de2db43ae8b7330da1da45ba8b61155a017400b8b4716aa4ad45328a153285))))) (q (q (q (ReplayFast.packedGroup 6 0x1744bb888505fe2d142548af50b92194c57983750d8e186463b83d31f661c249dd85ad02ce31aa5a2cc87074a2234531854f06521ba44bb8ccf05fe36241928f6b04f617648e6899d11c5248e591867b16891dc63638619290a3ecc3078e750bd51b2e5ec88b285af01744bb8ccf190e0e9417f82d70d9661f45a48b63112230a433f868103c2238c4ce9a048d970ca402e833b12ee0e9417f881512462f64ac8905b17a21b2c7e082e7289e1bf43b885eb06a64bba5ecc40921812f4640a959120b6660ca5a42d7999e0e9416b881f83a23a8240ec71f102a1ea216bc329103a102c204804128fa32742d682d6903b22d4194889f199e0e9417f86c70d9651f440e8fc10dfa0c940338bd10ea617d4388881e97a301744bb83a505fe513c4918b6c96a31d6ca504adda89e1d4a553c75b05de1d547cf885f094e12942db4a9b8eb60bbc1a3823e915325dc87987811151267632989d103625fba194c3a5190e0ca408849718b423dea491c7ab0482388c1b948a9a0e60dda28acccf074a0bfc6c494712501038e13d96b50541016602c80e286770164071833a89df129c9e9433b968e0e9402c833b09de005c28a885d8cea2d5240fcfdf138d13be6438c51110a2d44491862f0c4618f4597867b1b8110f64598f5f103e35e219dcccf074a0bfc02c8b75064a019c00b805d190e221444685ef18550ca66208b5481970d547d54059999e0e9417f85c700b218bc7a340598b8e10f466783a509de016457b80cb16a63a840e881df17b22aa2065c4ef087a016457b85c712ee333c1d287572342495473c88f7158a2c345458b331dfe0fac04998a92a7e30a46c689e3036225c40e88917133a2f64a0e8c6f1552230c009891f345e032a02cc4ef0b8e10f44bb8c87074a221417f8f7914c622343d8854f00b21cac19481d104f6367c85e88e7126e526c1098bd903c621740d892ad2e210ca62778059190e0e9453187b10b8e10f466782ff0652019c92a85f3094e2bec3ab93d305de526a02ccc87074a2234531854f0f623de462084ef105a171c21e8977199e0bfcc3e877706762be45a2947304f647a419483eb00ce2b1c2f9805918790cee64383a5188213bc2e3843d06762bd442981d103be2f645534853999e30a219dcc8714c661f41d287b109de171c66782ff06ca12b4454832900ce17cc76085ef00b218cc25592bb10a60cec016802f15ba19b4914858b2a32098464a48a9990e298c3d883a5111a12b42e391830eee153c7bc8c41087a25dc17f81d103be076439788e71192254c490990d01f619a434c88a9153648d4021810700660fbc12698a891530fac81898a900aa22a254dcabb17b22a6a277cc8709de632c5b748a988f61b86019810689df2d5464383a5113e298c3d885c7199e0bfc1b28c4116c2526c3af88f7168e2f442f984a7093e22a438f84ef0e9e3efc370944a9153171c64383a506ca3104454949b0ebe2d1c17f8ccf14c61ec45e885f312ee612c77f80fb2e2122a65b783a5190e310453187b11ec62d1c5b684ad24e5171e0438b47164a321c1d293e2887b22a45f0872b0b8e2c941ed897717d20bfc21e8699084e333c1d2836524ba29e446a8f470c5e18dcbce4be997c2109c5f4872b199e64b25f4c8a906ca1d945f78c3f17d12fbe3b28c7c97d3321c6b9888520c62f846438d7312ee0f6cbd181311742153cc5482ff23d2333c1d28c2928e2237c0d88d908b8f109c6678c87074a0bfc2ea93d11ae24f8c0438ccf190e0e9444292e3168608542e34be1990e35cc4428be10baa021ca8d4be1990e2e84454882d05fe25dc1ed91e91ae6153cbd18131199e239c51287d3185262a43c089370362078c109802913ee1a466438d7312ee0f6cbd181311742153c17f949b138e1ba432986909153321c6b9897707b65e8c0988ba10a9e62a417f91e9199e0e94192804711ce237c49b895312362dbc5d18ea10362078c6b9813107b60d9410997bd32a6497c23d898f0066202c62281070ca222a25ecd4350eca0d5417786370c664a3a5e8c067065207440aa87550e3e64c2270c9b509c10a8639782a088bb11748a54b5d90de293c62891851a6268fc9914b4f892e54f42f84b31af320102212c425212619b2581c31d336516662cc869d0de513be38f84ef02a92b7691486df0ccd2ade4378c43107d0bd635082f486171c5c18588d6953f166440291da930b21a417d8bee82cb239c471898511ba05941dc49239fde22345c4483b82924fd4299982e8a1f0034393850e89df079c0f584ee8ef7228c54f88a48cc3403c5468ac727ce2cd229fc7c52e4622220ebc65d0f8a222452f8c4514ca275c45188a726f620240ac8b991376075c29f84850a41075e6b785e5008e45d205dc9230176075c5ba86610eba30f406c89f915c62b24547945b166d198605d892313da2dd4c36808716e62dbc5b68b47164a2bec33d8e4d14d6235452f899b188a299c7338a6512c61ed42e183af155a2a3c16988cd24c23ec44f1877b23da20ec1f181db19a219824ecc75d01021c7c4ec4ab195262bfc5668c4916752a7eaa18fcc94432d2433d8b2693db248c0eb80bb8e3e1d7405d808713b31d3c3a689eb0946126428749238eba2dd404389d914422a7c4f684d312462c924f6cb2513b22d544f689d718320cda4f6ca03151e2d1c4f68afa953f) (ReplayFast.packedGroup 6 0xcc4e3415b90a6321c53183a5111a153c13d815b024e2324480833b017a333c17f84b501c60c944e385d93359049e6678f6a80ab271c0938033000206c41b9837707de041a019c853190e298c13d83a5111a153c473895311c624d4464892112ee0bfc0f18da1321a0154083803302b211ea0adc85302ce0cec4bb8ccf190e0e9417f815b16fe2a4c0d68a63111a049c2898f6d13c609ec2a788c911c647341178921126a21cc6d081e3149a06c462283771ede041a0adc2a102b6526c109823f024e321c1d28885111a30ac2ea949b0426298c2a7885304f625dc66782ff15122d0c7b689e310e62324471822f149a248449a8da1075108fe150833b02b6526c64383a5111a298c3d8885303a231443258d3b047e1cac3aa847906522a9ca4d8213190e298c1d2888d0a9e214c13d8977199e0bfc5908a8506263de44f1887315d22324526893512420ea662281e31ede16f211fc64b02b6321c1d282a1111a298c4298c5130fa1ddc11f974b0e660c4c194c6851a062a2a189cccf074a2a144f1822e847f321c1508a6330fa1ddc325815b2936084c1d2888d0a9e214c13d8977199e0bfc2ea83251ed6232447380e31202254c4e3845f009608be6438a63074a22342a7885304f6059c4bb8ccf05fe3db446488e7239a51cc490895310e60764c868a4d020e31147b7415b990e0cec44282a114c60e94446854f10a609ec3d881d1018225dc17f900716b6192c69d93d11ef22cac473895306262acc07182ef138e056c5678347047e08dc00f8205238a2d9c8c981d91b4212b4c868043045d056e4298c8714c60e94446854f04f62324490833b12ee0d9477f8055020e477c0ad8e508627084c00342a186762dc43748ccf190e0e94446827184e23dac17f8853190e0e944468a630a9e038c4e3827b0dd2333c19285d9024e4732138c853190e298c13d83a5111a153c0b38977199e0bfc52188c12f460c947b5947304e21764150412790a6321c531827b074a22342a780c5024d0a8632991cc84e3321c531833b12ee0bfc4e384b50f0262a2117c8c9124203ec32991cd020e2d34374814d095a19a498e822f0dbe0104c0291a882cf333c1d28ea102ce25dc64383a5018220b47b192d1111a298c2a7868111ce254c2328653126e0bfc4e382a1035a2dd20b3c1670baa321c1d280c1111a298c2a792d1199e09c410980071ed60a5637491cc84e3214c6438a630f8a0e9444692d11ec625dc14a41558e3e05520b3c167190e03044168a630f8a4b441d28f63111a25dc4298271165e06b414ac29502625fbc23281b1278a253a14acc8714c61f141d2888d0a9e4b447b1897705fe232447380e3124224dc4a989c703c6119402a829484e3214c64383a51ec625dc66782ff0752246c4a5846504e20c9214ac1b1323509c66439511074a2234531897705fe176403689c7020e0564c5497a30dc209c20b3cc87074a0304416888d14c6153c9688ccf27c61a0459788e3035a3a84062cc87074a22343408a630a9e25dc17f899d0529030619d8977199e321c1d2888505fe0d9402e81670182298c446854f0d9a30a41928f6b04f6232447389211202254c06284a906523d8c23280fb008e0f6408393e325ca02f4438831324850f6601983d908f711ecc54432996964f8c59440c5999e321c194816701820e944468f6b14c6153c614827b0052289c47186e90baa47340628aff05ae14543e940c5990e0e944468ccf1ed6298c2a78c2904f6239c4a989771ec60314232c3a505fe0dd4bf782a308f503166438a63199e0ca4614827b074a22347b582ff0a9e175437491cd0ca6271c0d99073074a333c643832901821b345318c2904f622347b5897705fe153c464890111ce254c19285d51ec6117c4f18465126e0a844398a5911aa29544da89470f8a2f0449d806708ba48ac270963905a6497c21b83d7018a4362270caf923f22bba232cc8714c6333c614827b074a22347b5854f11ce24dc150846523650a5607189c681831b34194816711521384a3e80c11a420a543288b6e852b56d414a465180ba2d1c1d28ccf190e4b444468f6b12ee0bfc531854f1192240419288e712a64f8c22f80bd11c630a44398a4d1a2e26744e381b3321a1944cf740c186521384a3e8ccf074a0bfc643816711520c940338c2900ba25dc5bb8b491fa2298c44692d10a9e3dac5108af511c647e44f1899d262a2c4c4e38b3910e606cc52a8a4d118626d468b80c089c3333c1d282ff190e0ca40b388a9064a019c614805d12ee0a5c6a68b7716923f44531888d25a24f8c2a78f6b1442232447388e323f224044a9899d162611ec22f89c706ee06cc071887720e6004c52a846508ba138257aca2120c22a42454c05d02ce0e946438f631696333c61482d7990e0e94531888d0d022bd20b3c05d199e321c1d282ff105a298c44687b10a9e059c16b87c318520c947b58ae90052289c5a28bd105fe22a458f85d900da4aac4e34bd18f86153c70a88a90bb22c7a5a2c329190e298c3d8816705ae321c53185d50f860e94446854f0dd2333c6148f6b239a2bd657488a98a9e25dc1d282ff115226744e346cd86762dc20b3cafb02ce321c1d2888d14c6153c4168977199e0bfc6c489c7064a3dac36694710366238ca3987190f020ddc02388c291531c6c3e188a882cf321c1d2888d0652)) (q (ReplayFast.packedGroup 6 0x387a441c85b0b5a16cc4418040847f0d2c65083fb047e5b0a6a6c8091731352e74d91f1221534fe1ac8e348d6328043584cc988e2332269ed5950c5644ac01082a11d2534a64f595829a4f06247164d118822456cb49817502e256f221ed2d71a9a005c203843c99931324c104c9d802e028c2038d210f0622cca3d8cb30c160af49084c999fb62f3263ec03f00761b7a4fad22d24ca0612335c6990cd64032188c31113e931de1ca82b51cfd31d63d98af898e731cc24f90fa9853005c4d080a3185256bca714c73a1f648bc7454267830e060413346d98db258120aac11302a931ae20890e719cd31766a78baa98a753b459d4c4f950e2bcc6e58b089887127c5e64c3995162ccc56280931e6d30a636f8041307222d251cca390df10f2e57183db247a0f2a3f4c4a70fd1305631791ba81eb2a3c5a380f5159103c690f80f097ef1c7cd12875297cf28dc5018d0b1ab636d25c3c07f029527f639387ac907700fc1a391c313f9072e18781cb00811fa63f48754884b076c1da8c70876304f48e640e997ce20ec006811b01d23abc9148669084a149c1d88bf72cc61fbc44d40e997ce20ec006811b01d210942f540e9ac0203a431b922917ce20ec01e8eab0be62fdc015953c970b618c5ba40e997ce046c01d80e90e9619a2074c83b001a046c01d80e9061e072e2078e7e81d3017469480fd01d2046c92b8b85039661f45c341cb83965eb25c3cb8518c2618c76a8b04970b2e1c5a68b8523265dfcba894b881d3046c3348be707fe20ec006811b02d648a421285270be617ac5fb966724b200ac140953d01d2112a5f3c83b0a6648a241dc11b0cd22f9c5e6817702ea20ec9144be7979a58040bb811b072a62443cc40fd97ce03f45f7483b82360e3c920852b31f220ec01840fd81fa543425640fd893e1c8407e811b182a2fdc3344c159a7639c25fbc00d0076098c91485f3267a149cb3181492cce0f4207ec11b00765d5c07e8669245205dc5f485f317de149c299803104c6052499e4befaeae54143cc4be9893e5414b8840fd823603f424f8bcd2a0a5fec92040fdaeae046c5f3924110d239c43af8bcb0ea60a4c07e4be782362f9a5f0c7210e46614a056c0ad305d2f663e187c111bd2d365ad8b3d22be1a6c02e8b4c97a31754319863715062a2c33a8bd113c234646438a0314e6223427c93c697a30bf433a8b4b0b924aa49d7940b05522f445388a77190e281c7bc84f921de44a25e8c09705fa4dec47688ef12c623fc46181b323a20c9c1db807691db280c4764b4b8b9240bc4e3892507e627845008a7112c223b25a4c9c5190e30ac7268889111a197432d87cd0f9604bc230856b20b92d1692a80ba96872dd4806986314e6346468d8b37124a29dc5038b6f164a2d542ff8b470ce2166453989d7204a40ea513ca2716112cfe1d691388b7b084c5a38b75164a2cdca8d939f151e06841ab863d1f76346c2de8b3f13a6277468b899b18da50747b4865b01124a0c07b806700420c9c26981d3204d2cfe10999eb06ae546c5b98b2516ea3eec5a38d1b27c2177c0338479230238fc01095dd34862cbe5b781d716c128865108b6095eb653c9db4ad19b562cfa559d34100612a9e37b8a629513653c57d8aad168e4ee4a0649fb93f6238a531cb37168e523c5474a43a20636aa2ddcaf70b762bca513caef1a3e2a0a3f5d2150fd528967038b6e86730ce40184a21955a09445b949f586823b2419e49bf8b9226fa491c9230bd5267640a95b726c6416a491d1670955243ec3e8d6a8aeb000481a426f92ee0c145d28fc307d642b49a693930aea40d401c8051009a254c4e38eff06f209bc8cb42ad855a4f22476d37b1d1a489a3c3c37306f204bc8ef41d78cf6170c3e287871112297c622899b1bb2075a460d0691ad922a63d885110f5518ee0d0863a90a761f479947d38c62472444c85eb1a9e4c141e44781916622c4bdc8cb28efb456c65946e18d8a2baa366c6751e66223432d865d04fa150c0979472895f021c31784ae8d232c743388b328d1b2714735465184be095c08b810d0a5200c22ecc03b007a03ac21145bda30a025c3be44e189c22b42254c51509522e8c4914515ab9e2222270d59d158d12d6346901e80334acc00c447b949e29346438c451d0a222a21fd0c51da6206c21f4465801e00c222fc353189d0f66143930a8767161c8e143a9880e3484459890f0b1651dcad196ea86ef1d6c677432984e22832189c30f2cb10b5e87b91571f290a8631b90f91c5205ac740429580e6352a138c4970bd508fe476816c845f419c16a4167818231920adc71f022634ec678413182621a0433f88e68263223444483b30f9e239a093ccc1006103163a781e703d65182060c0c100662dd202ac62d252900ce02a8033190e0e944468ccf327e09c4a4d4055990e0e944468ccf04263dac6438a63074a22342a7885304f625dc17f88c901c6248402a4033990e0cec0628a63074a22342a7885304f6059c4bb82ff16020f6cc5497a3036204c447388c911be28944fa8127138e194c811803304261a42093c27b0e5e1e043e940c582ce214c4bb8c87074a298c446827b0a9e049c0ad98a90362031410981df28e61e044298c8714c60e94446854f04f6237c06082ff05ae271c0039023052903166438a63074a22342a7885304f6238c17f80e3018a) (ReplayFast.packedGroup 6 0x1d7c4f5422d808e04b408240b796ea1a7c2e1868513a6275c4cd8a651112223413e865d025e196c2a188a711464dec0ac856f178501860308bdd168e2b245aa8b750d3e170c342844914e629c453b89d7190e271450388890c8a223432d865d0a861ddc097827d016e08b2224cb5516ea1a7c2e18685114e228c7e183d310022b8c22489d313ae266c532865b0cba2224322888d0a2203ec3d883971c8111265aa86851bfe2c42221c6f71c5e1912116cb0f1c0e51ca05bcde71621018635884430baa021c2a886dd16aa08b424e8763105a2dd45a3869f0d0a69840038ae30cb2228c453880107a64b3c17682e7016e22249f187b1072e215403085b10b561124a408040816f17542e184dc80c3222432287b11e5221542d885ab006201040868179071e02dc030444396aa08b424e8763105a2dd42ea8087168e1ac40658e15224a2b8c32c869f0b861a1445188a710020f4c96782ed05ce11242218f39276200c436687b11e66513452f8067133638940a546cdb2522152358cb55045a12744168b750baa021c5a3869f30c619666f28a708aa32d541168ebf093914160ef8902893b2dd42ea8087168e1a7c05d8b2e845b15445aa8b750baa021c5a3869f0b8608b43b48685093a109c5648b3705fa4e7ca2a8a8f16c218fc6f193431402141224ec5511e8612722a8cb550baa021c5a3855114e6275c9749a708aa32d545ba85d5010e2d1c34f876930c60d54705422db42208b44168f130e562d545ba85d50d0a52f45a385c30d3e15445408ea7157601cc4e989d705fa5134622899b14ca037445187790d9915463428d731fe656a224ecb7516aa1a1424e422db4222dd45aa8685045a036424ecdbd148235ccb1595a914be4f74543422db4221da42698b55084e032c3138dbd0e562dd43428b6f045a1c7c24e921d0f6a288c59c422d8e561a141168a7d1582288c69c86b11b7d08b63958685045a01cc03a8a87144634e46df8f7126f628044049276845b1a141168a870b8251546e8422d85fa1a1411681fd140629cc74683b526f605fa257c05d13b11076aa6834b0c120c4c650858b2b7110660438b46858b17548b98b4685133444304427faa7a5162058cbf3168d01c620e841916e601c405180b116de005c5ba8eaf15c60e6417f83db084e39c437480a3095e154468d8e8134461bdc72e827f13f229cc5388a7913e6258c4b7897711aa67746b8837308662a0c5488a87048e0b141444551802e2dd457180a30c0627e2257c01716ea028ccfe8c3e8163106420e8b7300e239c42a880b116c22b8c00b8b75014612bc37b8eaf168e35f417f8e5d04fe29cc5388925143e170c32c8701164d12be57186e5164a0e6417f801716ea0f6c73884af168e2cdca068a7317522a3a372cb251ce20e6417f92790c4621fc738801716ea0e6417f83db12ce333c62d8991059a4984219817b25f22d1c2e188bd069e1b9453e48bd91ea2a822a8d2b716e5107620c8b7300e239c400b8b750146452444a841d2cbe138c37b87b1168e22f47428b6f07c2229453989d70aa22d8c5898a91164e122c0398c308aa30f84539896f1b260bf453c88d512c64f5c53a8e67188a29c42a88b23150a303460f938d0a36145c1d693588aa30bf487985c321ba271c389871b151a2c3c0458551176522f65b98071162222f42718b24917b2dcc038965f083239c45b08017083a2d1c2e188950f624524b2f8b750146122c45e8a9115263f148ff8a1114f631141a792ed10fe188c54348bd9afa22f220ccb7300e239c420c9149112a1074b2f84e30f622d1c5f18e8b15de2a0457e8af91cea2bc2745c41d077e08fa5f1c41d168e22543d891492cbe138c7388e8505fa2f8a742cacb158e29f455e8abf1ceb1c4c73a4be3acbe138c8a48b25083a2d1c44a87b11d0a2f8c7ab8aee9d0b597c7424be39afa2f8a742cf5715f13a0e2e48b3688332dcc0388afb225e39c4058841898af2ce459d8aa503be315c72d441995c62c947578b47207e39c405185c308322a44549934b05fe5c9220ccb111d5e2d1c2e1872b207e122c6be80730831154633c84870b3a145c2a84e81b3fa2dd273ac5c3117939c6738863d002e028c99a8b752cbe5f6a738c0a3285101c65b9863910f61d743b4807133be005c2578b75014627e457191491ce101c631c887b0ed22ab45b980a316de01c46dd8e7516d901c631c8dbb0f0621ec3b4914900e139d600b8b75100618e43c1887b0eba48ec57d4dbb8c7221ec3b4875d095e028c6dd903f1ce1195650e88d70caa1c02738cac916c22ab45b78b6d05fa077c72d8bbd1436306463691049b7718e443f8dbb10f5378e4f08d1918a229cc6f185e1090a4552734c117071d394e24686791bc539468d59338939f3c449bd8b9883f7202c0fd89ce9c7f4ce439c4e019c0242b266fc17719bd330e007982e968b439461f40cb9986032c5a24e358c7e46d2715ce2b087a4cc2715c407002e51ea714c1bd0415250e00989429c47320447b83550edd387e63e88b89c2f1c84236874c9c2b323c00346ef907a1bbc21b4c5398a62d626fcc14302d9372e5548aa51b8f1a9434d8dc182222dd26ded76316aa01745a38db18d362cda6d3c14905262aca6cfcd4116b1351e1a98d4698bf077c62f4d91875e0cac8e880671c2e1ce26abd31d0dbd354e8eb8993146e))) (q (q (ReplayFast.packedGroup 6 0x29940a789e11402275c26e411d951e014c6de80b700ba2d1c2e18b5534de4ba2029c0b706e204742ea80530c860d0c02e8b550d0a2214122834f087a12bc22d8d731d4a1044144947a88b71754239443d869e014c05b8371023a1754321834300ba16ac1448edc848b02dc1b8811d0baa014c3218343293a21f43ae87630b550476029863f16220dc46de80b700ba2d1c5aa843d023a116c1228b6088b71a1475a8e06823b0dc46de80b700ba2d1c2e18b550d0a1754442845b16de381c5018a011a322d2408e445b851262aa21ec3711b7a02dc02e8b470b862d54342872b1bce274c4eb899b14ca197495a8b6f05122b8c446839f06da235ca4f8d7d15f610f46924343869621f4a4e87631c5509161a8912516dd053e2e1868527c638b45328a5f14d2275c4cd8a070bc2177c32d865d0b3207a4703804708b6053c2489057133e246c4dc88eb045a148440382451c95014e02980b706e21e0c1a18dbd00ba2d1c5aa8685072e1274c7a97c319ce03ec735899b16de297c95a449d872e02dc3c18dbd00ba2d1c2e18b550d0a1964500849d13a6266c3224659872e01745a389c50c8b197407d8ce731e912766de80b700ba2d1c5aa868516de381c97483af150256545774053868602dc1b88dbd00ba2d1c2e18b550d0a4f8c5328a5f14d2275c68c899b140e19745b78e07093a196446b80530e5636f405b805d168e2d5497483010c8a502494381e920ad196624e872b068602dc1b8805d168e4f8c5348a0716aa36f43428b6f1c0e299468c89d725d21374322ca872b2a2c2226ed26f20a6377a24ec0b700ba2d1c1b88dbd0b862d5434283430f064f8c52f899b0cba196c5348a0714ca34644eb8b6f1c0e154499088d715c60bec208849d09b9154659b926f1bbe46bc820905289bb0cfc04493e314ca3464a058b36893b0d441a785aa86871e0c05b828906e202dc5718dbd00ba2d1c5aa85d5110a527c43d90810ec60d0c7524371816e01745a38b5522b213743c1849d293e21ec144876306e1127626e878322b212742a888290b572bec5aa86851ae6299453589d711aa2dbc1d79417192e399453d4551816e13743c19159093a01745a385c316aa1a142ea8551227633a478445518d0a2bfc57c8e9915dd137624e80b71d7261f43139159016e01745a385c316aa1a142ea913b13ae2994acf449d893a44cc69e449d893a02dc02e8b4716aa13742a8875d1f5a30f41a78aff150212bc9748afd13ae2994a5d455189ba02dc2ea88850aa2559c96b805d1d49154624e86f7016e01745a38b5516de2c447078b6c89bb109c05b85d5110a1374187841128a2154405b8411061e01745a38b550d0a5d5c73e93090e421a646599805305e0d1407d82b51cd64de44854551884e127405b805d0baa25a226ec0b700ba175476e449d816e01745a38b55293e468475f915905120dc657185d516162c1c2e18685302229944eb85df2a1e11f49469185347e46c21a1c2ff0b861a142ea8f09075e27548b98a6514be33cc53d8a8300da275c4cd81db03a6543ca5f85de816f02dc0308b5516ea175434283711e26021c5a3869f000e0d0a1b8cb550d0a2dd41b88bdd168e1a7caf2849c86e3175420c80b7105a2d545ba86850b861a7c26e83650aa231144cd88a711463dbc32d865d06e2235c3c295e28aa32d543428a5f302113765aa8b750d3e170c030832d0d0a04bc5aa868516ea297c44485d5111a09f44ff89d30d3e170c05b882d00c24ba47538f7906a24e74577950f19561bd453893ff205504be622899b114e04bc451449d8d3e170c34285d51ae60ebc52f8e33188a266c9bd8f110cb619742b78b99123a08b48b943438baa2b8c0438b470b860cb4213823f072e4f8c7198a5f188a266c453812fa6f6196c32e81590ade344a05bc06116aa175434280b71b7a021c5a38d1b093a04bc26e8a710686321c4e2830f111a19741cb938689bb2d5403080b71b7a127409785d5010e346c5ba8685243a13749e8956715c513762ea808714ca29a44eb8a0716de381c5889595066d04be2ea80871a362d1c5ba832d0d0a2cdc097844309a61374451937b0aa2299452f89d71a32329c97488c08aa320043428889111a4f446b987b1072e2b8c57d8d09061e3ca41a58ca1062609741c7820b1e8650ba26ec5d5010e2dd4442868514e2321c5b7853f144512765ba80b70baa021c6de8b55110a1a141e9977714e229dc6438a0716de14fc7038a23166d112653b8a071c0e288c584434394e2321c2ea80b7010e346c5aa868515c660ec003871f0ebe53c2097c6851e2d02de05b8a6513ae01842ea8087168e170c8ac8336816f02dc030915916aa2dd434285d5111a0e5c0308087168e170c34f8a8f347635cc9748afb13a65b0c4cd8e24816f01845aa8685069e3c5405b812f16222d545ba85d5010e2d1c34f85c30d0a2dbc70387ed140504be44285d516de18ac043853f1c062d8205bcb750baa29a45038b6f010e2c4486a8e0680c3175420c8b550d0a2dd405b8a71190e222434f85c3138a196c2a1888d04fa19740978a77140e018439583430892116c01489a5144a1242224c0b714e6275c5aa85c32edd0d0e05b8a71105a379205bcb5516ea1a7c2e1864b00c2175434280b70bbe11e42249863224a0d5c1a1444996ea228c400921d0e3e02043a687530f52) (ReplayFast.packedGroup 6 0x58c60a801716ea27e45718197159236ac5448067262a2cda0cbc62f18122fa48d697572fc9058e0298b24829f01cc54840f7808a0cc205dd94f281902960cb80a501ed020602085ad0d8a57aa029c0bb00a6053c04085d5110a021c5a38a8f0b8619ec0398b6913ae29947218d7327c62b8c57d8397047d014e0a799df00a5053e029814f184a014c0a7801716ea17540b1835510fe021c5478ac90c462d1c03982fd166e19eca62894882c7058c02980810176175404381d70ede32120b1c05317ba2d1c04085c3029e02ec15d8c58829f1754029801716ea058c0a7805302c60204442801716ea18f42688a2082c7020405d88850baa014c00b8b7516de058c06a80870952297c6228fbb30c5058e2ea8b6f010e02ec44285d500a6005c5ba8b470952170c33d831914ca321c31189d722620b34270414f9d96188c18c84188103014c00b8b7517ba2d1c33d814f02c6188c8dd82a5191e2dbc0e0814f0176058c029862323760354152875f17ba2d1c33d871f01020cf43a78ae303a24a32152c0530176058c311801716ea2f745a3814f23760354bed833d30da0dc434c867b16de10f4152858f0e0910f67248b6e86e319ec90e8f1b16dd0cf631191bb002e1c7c0409585199220d20b1c14f17ba2d1c19e8163166d0cf6029801716ea323c72c831882c7053c5ee8053002e2dd42ea888515922ab417e85bd1511053e0298017067a058c3af875717ba2d1c33d8b751d022b8c0a78a8f0c7a0d443c18afb075e3c245328a5f14d6275c62288d51e22170c2f0918500ce01d4b8f837102f663620a7c32d168e19ec2e180bb00a6005c5ba80bd00e62ab40a7834b194202242f089d313ba345c48c941d0192004c5844163867a1d5c5ee8b470176014c2ea888524c603540b18ea515020c3c0398d0f0879058e3ab867b0b863c2453289d702c6360454941639e1229ac46a8a671cce29944eb83af0ebe1d5c33d80bb00a6005c5ba8473061e343c0b1950908b6233416993f707c60f94b8d883d086e1f2c5898a910b2e622222dc45b14f511ce33d85c300a6005c5ba8ae31b02498453d433d867a3214029445b80e6457421ecaff15fa1ed4a26433d80a630f474a832d17ba2d1c05d801716ea0cf457d43718d5e31144cd8ca7139e197448e8104829f2d1c33d85c30176014c00b8b75029e0cf45408af30d5e360c09789d2867b19ec2e18f0914ca297c4eb8d19188a3c446c0867b0b862a1c54191e3275e50748c283e31d45053e5a38053002e2dd42ea888506ca171c7528a7107b6626ca068a868177175420c80530c72005c0a780cb2376175405d882916de2dd47a1867b0632303c19e98111c9a5414a9d433d80a6005c31c814f2376175405d8f43019620a4532896315f62b2454783af21510c6618c8a87150229f41f091e2863319ec03983191e12393c5328e4715810c66579939f1575053e02985d5010e053ca1b8319223e0cf4cfc81d780a6005c5a3867b16ea2dbc0eb8a6511121f1459a8ac7273e2a320ebc9631a3219840eb86af150e2a9456081df28a50cf602983190c72413a18cc5d500a618e40a79437010e2d1c33d831916de145453289d734122d1c59b867b33490c6602994370631053e75f85d500a6021c5a3867b0c72053c88f8afb1ae60ebc532896306790b3617e83e105990cf641492dd0a0e2b2219bc34b07f608fc19f833d077a05b4c7c81250415053e029814f24c60c6657d8b6f08362d820a7c8850baa014c00b808716ea2b245b78aad16c2288429f81df14ca44cc4b19453151d0476290938e816f4d4ca6794de80a7053c08e8053016e01745a385c3113e2d543428ac906320bf457d8d73075e393c9d08a6514ce29a45358cf300ea2a3c4928e67140e23540e8862b0e2246ec7018b6f155a538446682d303b606041ee8ffd066e1d74257874f0dee348a19bcafb155a0b4c3428b11051616442cc88128633047405b805d168e170c442913325ae0cdc54789d726da299457182c5063109164cd8e6a829f04740a78053016e01745a385c316aa1a145648b6116de0bf495a8e990f8a299458895d913ae35f419b92d71e86106c57d414f823a014c05b805d168e170c5aa8685048a51740a742c59da63b3c759424580ba2d1c3888d7d25ae349440a8699196611543c088b3056e63d43d887af11221444975414f816e01745a385c316aa1a144928a651ae6438457d411d816e01745a38b551b7a053c08e8b370b861a141228a6514be29a44eb8d191336281c2f09409230a502c32d865d1c0e1bd494382c502a22494990904b04590b16937918520821372122d2b516c10476122811d16de053c0298dbd016e01745a38b55058a170c342888515922d8457d82fd1bce122c4e989d70bae266c53287111d62196c40a954f0a221e9c3f29372858b2c44d308afa848b2cdc5aa8dbd016e01745a385c30d0a35cc1d782c5214e299452f8a691c5a275c68c899b140e0604a04865b0cba377c76c81e90ad615442d293211392246c116414f966e1cac08e8dbd016e01745a385c316aa1a142ea8885048a053c57d9a8d1622381c5018a011a322d24937424580a62b2417e8b55016e01745a386850baa2dbcd27875734a62c44d078aad15f645cc85383af28de379403684b719e6280487691b0829f170c34285d5110a429c6b983af1692)) (q (ReplayFast.packedGroup 6 0x235486d80f916c2077c6b28c5f1c4e2dcc1cb81dd1b4a3a6a0eec13b0a8e110401488df13ee1a5c5ed85dd1c7d03e65b78b7110e2296446a8a551cce293c667872b01f2116c85c8e2707c20f741ef81d1093a151c0ee449d96ea017438f877705a620f474d880110261ec42b08add0f4d11ce8168e9a81f32dbc196821310e2293c6438b6d32a62dcc52c88d5084e597c44c839701f107765b08b7105fa2dbc1098871149e333c86d8a5911aa293462289c5084e116c85c94e1265a389c8bc83dd07be04cc0e988e311922f045e189210ac608b469a81dd00ba2d1c4e8866288b70e5c1d78c3716e5077619684271709023e1698427018a2d5422089951cce264c4b181df011e389cac48de902cb0e5c6d28b72818b0314038408f905e15a40ef872b0a8e0bf41698213084e28544a2896312de475c90c87372216087c8a6992d064e436c09e87151dde136c9cb81dd1ffa059404791ea88831bc421b813d2331106e05e825b16c22bec5b7801716aa01745a38b25088219c40298dbd16e63c5c2698f4314662ab456482d305fa077c20d8993140628dc6c7859908b637a43d887c92006225c42183dd13d1116e44f86f70eee204c7b98941229911065928053017a096c57d8b6f266e45643158aad159221ec3b784d30836264c51b84411002387422a96f288832bec592805316e640b46f4443d904232ca20dc2fd155a2d840ef8afb142a25144b192f5325a389c86d90dd02c9096e57d8b6f002e2d5402e8b4704b62c9460c80530ce22dcc86386f708362a3cd299161155a2c4416993db292228dc51e8b3713ae25144b18a071a7a17842ef82f50b322b240368075090e11f4b2191b11732210c10c441b80a6017400b8b73218e1bdc5a38b550ce22dbc20d80d90c062c445568d9b1ced106e00b8b5500ba2d1c3388dbd13a9096e57d8b6f002e2d5421e8a8f0836597c86392550dee2c442208e77140628144b78e6727b62ab430189f304b5110600b8b5524aa2c442d0965f15c6431c0c4805d168e19cc33b889511321ec49808dbd166e30a451c87750ac2517a20dc01716aa01745a38b730cea106a21ecafb16de005c5aa805d168e227c7db8aad05a610f45b98e350cea35cc4668b1114ce29a42c885a11cce281c37993db0b321a841558812887b3edc5568afb16de005c5aa91612cbe431c8418ae30dee2b241cc8e6f0515106e5b9801716aa06245b78053164a504c37a8e771b7a2c4430e91b488332d840298b251bee485c71b8aac881705ac98c9529035110260b38ae285db005c5b8805d08021024205840705da2b8c0208ac9033e11042d6830530821fdc7c58d7d083230645c84419802e2dc402e8b470ee207da176c409081601042d6947d0e150a7e17693f283ef428459b40f385fa31e2061c02709ee42bc3e3859f0ce62adc37986fb053e1a840c48f04806718b4374803316c2077c26985d510e2293c52a8a4d1426321c667831b128e31148c193911b2250946118b6d178200a446f8afb267224ec4ac89a50e72123c002845d05fa2b2451f808333162dd2019c419094a4a8459b841b16e6134c4368873149e29545268a57190e27144a38d17140e3de40198d3b0ec21d645a38aad16de172434d867509f23df4a0586f502fe196c04680c303ee409a019c41b16e621cc37484a525422cdc07980bd19e21c4438f85f316da00cc5a380fd0f8204d20adcc2d02b5106e079889488334b845aa415b8be6019c76240f3894a056c3fb84190e461c84079415b8f6221b4252917b25c221cc5268c45083603f45a3805d02b62dd4a7c98ea8837129464893470be510663d887f71d9a2dcc97080fd14c22d1c3f2811530e203a49528d5681fb2dcc5aa8c671e6500ce970805d16ea1294033871f0e461c8402d91b50c66186c5b898eb0cda4c7443985370dbe293c2ab80fd199e2b8c762803316e50dc652b8a07149a3114658433da67e2ab219dc2ef33450cc673e85fd1d8217cc2379711304e50bca6e4319875e349c54742cd901a2db215dcd7314be266c45383e526f60ebc4e788ef123a274432e822d03fa0c0c08242b396ea04fc57d83af00a6327c15995db05763bac6de42bb80a604fc57d83af16ea0acc5c28a7312c617bc033951d15910ace0438a85157e3134ab542a583d6471211fc6e31dc6184a10ac5fd0bdd07063449292827f031457d40e584be3ca467c850e818b058c317801716ea03145218ac8818b03145b081630c5e04fc414841b01ca2dba09fc0c5027e005c5ba816303822d1c10a8ae3317e0cec538940d166e0acca4f97cf264908560b180c5027e07045a38b61075e005c5ba862f06ca0c3c7de821528620d3c5b782b30f8a2e8c7dd8b3714ca297ca5c85c91a32463c622899b07a60f8cd3188a3067e010c4048089209a273c3038461117d08560b180c5027e2d8420d8b6f061e3ef4cef862f1245075e61a8f68838330248488847327104fe062987d174229945b09317018a058c317813f042a527c765413fa0162d1c5b6801716ea61f45d08a5f188a61b45b7945712f22cdc5649689056503161d7801716ea058c3178c150382084c7db912b1f560314c3681d716de25e456440c58ebe04fc38f80c483af4d5ccb98a91183e169a0e0c1c102c6305400b8b7516de2ab411f8ae32ace075a11fc33b1875075ec368bb88383) (q (ReplayFast.packedGroup 6 0x502c6f849039e66222c1d78af691eb1124896813e8bf717ecca141cb807a00ec0e548ed94ea399caa28b6e83af075ca0642f796aa0bdc5924449810e23a402f91490891017e8a4805e91d3058c5b94449964a2dd45a38e8b00a62dcc05186f700e2170c5aa8afb16de2db434f867113aa2a3c470872b2b2a34f422488a291c3014c0388b550b8619c44ea8a8f16e6028c5b78b611e2e47f47a18aac919b21ac23788c18bd63aa42f9405f8146017a45ec2fd205d22a61d58bc2912f21cc5268c451bfa2dd22eec5dd0bdd21b64039a76875b0eb419248358de63fd4b7488de905f0ebc6c2887314c21a2c3448a4d197a1f0c6229201178254b41f187748fdb1f5438f87a91cc61e9cafd97088fcb1c9caad47878b4a1bcc7fa86948aeb0eb46cc89e3013d03dea978f508093012407b426f996a0c142ba826e89831c5426046ed87b63184376925c8f0b21843988c6887370b4c65c90d7072e0e6c6d2883e83d307a4247477f91360e5cb8745038e42140a3bcc30311851dd63a086a917311dc6355803511451d065278a4d190e311447088a28e673ff47c746f1a88e1e1a372ca4d175e364c04486168dc74dec25446cd8c6a09c235dc2a91ad62984345827909e91ac60a186a2804721c452c88d5149e333c01183ad21ba01d450b886506020c0c6348d75091611f409b88bb086e24c416981e28d2f21c452a89b5149e333c6288a131a0a122c7e5990918d234c40368fe1337119869ff84348cb340a41e64651b1e601d439993508c8b53d4634454b9ba250ac2f1854b090a237c461830321b918fe2e288c28beb00b4318807f0bea25ec25544ad949a2ebc6c982fd14b223545278ccf142610cc19280f9017e01140c683e7125109c613884ac854b1d84152463d9af60d8a04ac87114b223545268baf149e25dc1ea80948c73097438f8bc88c0f226444a862d1b4e17ba2eec97b1af50256182839f1dbe40041b981f50129175e18780eb0b8f37e41ca45bd875e2e7c17e893886ef0bbc1bb45ab85fa4d32232c25d04ae194402085252c2e11922cbd1f72045154e2ad85528b2353a435d456b805e2acc2f5855513f915a609b91cc8ac73c7c27543df87be2e622abd3c111dd15466fc838c8a8f2f5402f453fa54e481a28ac83d107209ec2a48bc0820f1044187881b28ee35e40b881068a1f21cc5268ca71a1a2f0a18ac3153369141e5968b2b1b0a2bc2270ca6514be25bc62288a71bd5134634c8741201912de3d687a92cba1614ad144af8e46509a115c02d0c3208aa256c5eb0bde1284c5944a994ae281c1b8907d1a25127607484ad179a5f941ca931d332d087665e837111d9079e0f385f3094e127cb338bcd043a0e341c7982713d6045424e41e78be6129c24f9667179a08741c79827022a079c24ec7232eda00c223fc807173111ce38990a0826b293c4e28c870cea3ccc3bf813488b7310c4c2445988fe1cd2220d1ad0bde17ac6bd807f094e1c8c60342bb9ae633ac1d78cf3251a0cac43283010cba196c719812d0ade0aea163c7651a7d09464308711190e2714a8141dd90ce2554492897d138629941b9865b1122090445441079f2653fc1a240f994b223545268baf07be1b0421940e381c6222a062c2fd149e333c1928a5911aa29345d793d71b263ea447180452499023e1f08c610dda3472019c033018a2dc2019cc2d01f21ec4047882d16c2077c4388033149e2dcc5098107164a22741cb91d13231041e44d839723a20cac47487388067153c4388a5911aa293468b8a4f199e284c0ef83af0fa20c8c8e8832b10ca0c04181873900ce04ec99184790906238c59285f511fe230c03b847f08b22c44019861b16aa2cdc7d48bd70bfe0b1c8ec40c5811e2d8421380c501462d545b986750d121a2c5a3805d16ea09440ee895f199e258c4ba899114ca2e848c187b130fa23242568847246a248457198bf008637ec88d810683bb2d8404780a316e6109c0628b550cea2d1c02e8b7504a2084c992884730fa03e60478b6103be03e48eb8a650882333c527888b10e20772220c1df23a24cfcaab81dd96e205960518b7281f32d841cb83af16e6028c5b8933f1afa1f5c44d408f96c2077c1098b6f05a6023c07c854708822dc44388a4f14aa29645098ccf128e23546829333043e077409e8029134a059499f910b10c61c5426d8eef091d059610981df0a8e21c45278ccf14b223545098d0514aa251c99981dd1aca05920eec42703b911065b78213084e03145aa86eb0de211045ba845b0f621f144178b7311360e5ca708c8d131d116e2d086f10a8e0b4c0ef8213084e116c09e83ab005226942398993146e10d46f482ab2c4511ce0ef8a1512c63c0488585dd26a1116ea7091d71325110621380c516aa2dbc16981df00ba2d1c33a8b73112a22643d883971aa503e65b78b6108b603e40478b6f05a62d840ef8441107e352c51b84790a96285465e91d70e6e21c409e83ab10c61c5c38a8eef16e2238c19388c3164a019c03492750be911060ef8213084e1ec43e2854f0f922dcc2398a37128a4ccc44d839703bb0a6ca70832b036e04cc100893d11c503e65b78b6108822652047cb6f01f22d8404781dd08b72594220ce671d361ec43e2889516e507765b081df1c4e56241cb889916e503e617e8b6f05a62dc44388a4f14aa29645098ccf1cce) (ReplayFast.packedGroup 6 0x1043d2812b0bde17cc31786330ab213342c688b30db904ae12e825701d24ed40208583263a5f9c1c58fbc823f00f47ff811f025604be7de805b072904ae08f803d10d22f343d7846d0bd618dca9e92150345047e2f785f30c66276c64a403d80be00f41c3838902de3ef4919805b1a1e047c05985ef0be618cc64a411f807a0e1c919886b0e223ef4bf28b4700b60f4c02f8ac908023b045ba88bd166d00f6919803c815738c45aa403d80be047c0978fbd0e4a0e1401e841f01661ebc23690fa807b45240978fbd070a1c9408f80ab168e0f4c02f8b73032e1ebc3d6880101661ec4119803d02d205dc20a8b7502561dec5388c870bd6125c24d85b901a6240a0cbc12f1f7a0e14392811f01562d1c1e9846d0a5e2fec2f5812b80be2dd45b983650c5e18dc6de88a709c229cc53b890312de281c3d88c390f5219d44008df109f204aa097c11f01562d1c1e9805f179a5414ac28711025e1e941c9823f22922dcc0cb8cf9002e105429a85831a4a083c33a81f3122908fe5e69585025e1e941c9823f2cc6155487d423f8c3a2f34ac2812f0f4a0e4c08f80ab032e33e42098cb32c32183a107cb731592083c03382f0841f2dcc3888ac9305e02247608b6f017218dc72a8479062104be055820f229210542098041002e04bcac287112a0a2f3408f83d300be1154458857d047e0e4c12b879b05110c466b78e9115f10bc67278afa85132d1c5b981f301722454c17867500ce6284018855f08f217a47658b6f1ade2e4cbe181fc847f083c8a48415025e2f3408f805f06f61eacc0198a103e65f22107c12f2b0a2f3408f805f09fa065c107804102e6615cc508bab24160dec3d5420f856e491c5e787aa832f047c02f84fd2b0a1c4405583d316e6065c0f9820f0c3a107c11f420f968e36f448a84e10cea61220cbc13f16e504beac28711179a047c05583d300be20043d080b30726107c20a817330ae59741cb8b751af6028c5b9812f0c5e3b2a097cb47122a19d4a9b411f81562d1c1e9805f15920ffc20081972b0a04bc3888439280a21fc64080b90c5e1b7408f419788022dd481f8b7329a602ac5a38fbd0e4a14bc1c287af0f5a2004b5e857f0f6238c45aa862f185d04be02f8ac9080202ac1ff94d3179a56141c9871104ae1e6c3d2812f305e3b040f980b8825f2d1c1e998a12ee635ec018811f0afa161c2af85e931465f5436e411f98422a3c4678b3681a718bc38340b3978a4ef2055d123246645245b9805d00be13f4334866d0a6607cc09f80e900be1b7c775861d2bb60d6c9aa405f80be211c02f8449061e3abc069834b06a20cc4069805f1d5e02cc08f8351069602ac187844910d601745ba80e907a61034020931d022a48548488ec11b7a17bc46685f310f211e425594af005e156417890a3350102ce08f805f061e112443580e9032e1c8c3908c732fca02cc2068e5681671c8439197e51cfe31f4059411f889218cc8da805f01a611241a88633274a00ac08f95790bdd047e0698351089218cc02f93a500562d3c61340d388924d54187805f089221ac0698c831bba43ea069c44900be0c3c435811f0156034c391872127f25dccc1385f30891047e3178c091bba2202069c0ab00be3abc5b9830f089221ac07493f901a60f4cd3a81c90e52583c468843b0fc1034e02f8eaf16e601745b08dbd30fa0c3c224886b0e222dd4bbc94b914220e5c39a84790be6034c3f540ab88925a241a7805f0156320c18780e9066a234408f886b1bae072498e8115119a5f9208fd42f263902ae3af87650fc1017e187812f0822017c1a7820f350a0cfc0558e7f02da03960158143023d02ae0978411061e017c1a7833f350a3ef40558bc51165017e0978411083a017c14483111e5263e40a1980301c90c46224812f061e0a247de805f0822107400b886b03e6343c2fe82151d8217cc31981bb2962082c67c8c6a851304bc208801708920c3c144886b06220c4cc02846f21f50c4e189964f285e11bc0694313872a490473f8eed1c3d0c460978449061e21ac02f8411083a005c19f83510bfa3b042f9846f0c1222cc3cc9476851304bc1448411061e0c441a2835d1e7656f40a1888f0d450c46097805f0512104420e8449061e0c44abe83510bfa0c4c76080b486275c0c0ba969e862307142e38f3a83e718dc5dd412b8d3e1724a2b8a771386196c32e8a0721861bd4379812b208e14f48cd412f825e2dcc0f9831122921124187886b01461ca446683c333010c462249255025e2dcc051830f0892343c745807116ea31cc8068311243a3edc53b8a07261e2bea188c12f16e60c3c0518d0f0dee3a2c0388b75201a0c420f9c30f17f207ca188c8ed243907ce189844903e63c2c1a79083062107ce189812f16e63a2c0f98afb16c20cdc55641f3862a46440f988f58056482a19bcb7301462dbc37b91fd16d90c5639383148633698c90e4313861e5d32097c319025e559c1a58ca106260fec187833710d61c84b278c76866f071479d83952e560ef4351412f86321124187832d025e3c4c19b8cec825f0c641a58ca111ea2d1c5ba90d516aa19d40978d5912830c3c7de9233300904be1a58ca107f6109c5ba830f065a0d9459b84430b923ef40978a5f111a0e5c794964f2d850c6647a8b4716ea112486a8afb16aa19d48418318927329cc53b8d19140e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45e37986f50b421202069c655142100f68a48b7300a600f4592404d968e306402640d195e219c457b404d85fa347478c8ee71c0a29cc53881b912c6271432e865b009a055c23388c3123e08b41d6810481732c9459b841b17a62a3a01ed233007a07cc08f80d12fca02e408b8bc516ea017c4008a63159100f608f8fbd0e4a0e2c01e87ad08da484c08f8fbd07161c9401e87ad08da230201ec11f007a17cc2f581411d5100f63d8849b092e127c0698bab1f1600c4146803d0bde501ca9e403d9f7a047c1c0923301a202e4400803d0c5e18dc6de8f1f08a204ac07494772f4904ae5b98b47024205c448188b531c6297a069c0b90f2a1ec408f80d11002017c564802b25ce034c086862f0c6e2f147c68b75201a1ffc81f88a314e629d44b78e6718724e24513411fa46602e401e805f03563ef408f87970f2a0e441498bcf0256126c24f803124b21ffc0f881491032211442085ef042221f42789016825717cc2f581491d51047e01e80b903563ef409581450be6126c08f8030828b00f405c81ab025654f431b814504ae324c01841458e4a1eb423685ea825f04fc038412b807a02e40d587252466034402f812b029201fc0a28391093a226c12e87a302d6125c24f85e9025e005c386804130424f2c61f412f96e62d1c0b7885d025d05be4008ac914c62dd20b5c03d017206ac7de80d1193217ac2c4816e825700f405c81ab025611b42f9412b807a02e40d58fbd0e4a1eb41bf812b178a052c0b588b48257034402f803d017206ac39285ef0c6e18bc91987ad02562d1c7de837f10022b245ba900d1136052c5b9817b032e064c4518a7302ea29da0cbcb7316ea18dc31788010352109c59b8191832e430a097cb73168e200440a887f10f61dbc1aa8b6f16aa04bc5338a691cce281c0c8979522fd064659a8de1161d04be95a95cc81a302e401e805f24660344097800f035504be30e85eb005a125c24f846b1a9e0a3a068c0d1246602e401e812f00623b040c881a303572f347099584834704bc018849b21f5064602d8fbd0e4a14a4c99412f81a248cc30e803d04ae17ac760812f023f21a45e6846d30bd034605c803d0f261e5c9809585072218742f58ec108d6485430a80d110fd034e015930a8173017c08f825701722f34069861d02d24d0401885eb092e127c2359313051d05a65c785ea81a7047c05c838b179a21a401e8fff0256097412b805f01a61e9c5c785290a5e00c402085eb0c5e18dca5488b30dba05e40a285f281a702e45e6816908d6034c2f5816f8c66133a0b4c11f04ba034c020879d0f6205a405c838b06fe2f34434803d1ffe04ac12b805f20ca3f6c24b849b006205bc5b994e5034606445c341a3968e3b2c31785e91b7a052c0bd840b11722dd44818a6514d205d64b78a0719b230e20b7c0b9179a047c3ce90651fb611e43d88169071600f402f8ac909c622cc3358b7502de2d84c318a73142a346439a8861322d05be31b897a81a7034c05c8bcd02de11ac2f9416f81a6047c3ce816901722f34434803d1ffe04ac02f90651fb6125c24d816f110a53940d188b302e9068e31796a31d9505d65ba8b470f621b742c689030b1e21345328a6910f625bc50386372b0230e20b7cb7300e2028c45986dd302d034e08f879d02d202e41c58bcd007a3ffc0958b4700be034c05184e311661f8c33586dd16ea05bc7ed858d092e16fa0b7c4b330c629cc68c8f69166d034e08f879d0f6205a405c8bcd10d200f47ff812b00be2dcc0698a5b1fba22e45ba8fbb17fd034e5b980670f6221a45a38ac91fc601fc0a2816f0b0e034c45c8b4115a22bca0b7cfdb0bd23b2a069c4b30b0e15ec45c80d316ea3da47ac890282d3047c05c838b179a21a401e8fff02562d1c12e825700be40fcaa68b7302d236f436e816f0c6e52a40ba953d028a05e4020852f0f4e1ec459b885d034505d60ba85f28347172471d89de82eb00f47ff811f04ae04ac05c8bcd06fe05a40b786372a9a1b7481f8b731b7a017c5ba838b168e097424d8a5b08da11ac5c780310296064c020858d0b1e214442681750b92277c68c8a032b022d520bacf45259e2cca0b7c5eb0bde40fc24d8a5b171e00c4a24884f10f505a681f862f187e41e42f585ef2a7a296c5c7884f289102e601e8fff023e04ac12e825700be3ef44358d0f0f4a05a41c781f3017217ac2f7827129621564bb98eeb099a068c67c954d02de05d4b8b86dc834700f47ff886b00be3ef40f9811f04ae02e41388eeb099a17bcbb998a11a1e17aca58855902d21e94095825d09c622cc81f86dd035605d62c68179008102e601e8fff1f7a07cc0b4811f00be21ac3d2871102562d1c564861d0c5e18cc05c80a3116640fc5ba866b30c62dbc5398a7705fa25bc4928a071872172462740b98c5e18745b98dbd007a3ffc08f812b168e21ac02f8fbd02d21c4456480b9305e3e6c213954d16ea05d459b81978c5e024c5e841758c5e18746de8b4700be065c56440b98c5e18746de803d1ffe047c0958b4710d6017c7de81f30e22095c5648089017205d445c820f032f065c83182fd0345083e5ba805f15922bd45798f45166624e468e419796ea2dcc6de805f168e2b242138196834717249788600832f2d5459b82fd169505be222887e82d300f47ff886b1f7a016c08f8257001e00c4760825d022e) (ReplayFast.packedGroup 6 0x1a7c097801315c603a49f88a7314ee275c503811711b503a65788b292caa432a06ec1871ab5035637c86f50ce25952069c0c114e1032e0978b54819304bc5aa80b780ba2d1c097801315c636f45568b11151e062405b8b6f01462dcc33a91c0816f20b4a9a825b16c1018602f802116de018405b812f155a2d5457d801315c60e6486b94e11d1e2a3a05bc12f00be2dbc5aa801315c6264c4c8899512c6399c14586f7264a03048638b7280c3017c5b78aad15f6004c571992700c22dd4055c25b19ae004cb784061955a2bec564801315c6017c5b7812f16aa49840098ae3060a263c50c8c45010e530a02fc0a316e6014c5928c81009a004c57180a316e603044888afb025e0d4487d8ef501122d545568a8f12862c42026c61d0bde43ec4b68eea807b005c0098d25102a02dc3f688b30c3a32cc15b8c950bd5004e0268b3701d22ab4065816b01560134030817516e636f4029805f007a2b241b28b6d164a5a0c83c8b11151e004c04980d300ba2dd406a89131a3203247fb92a900d212e44b782fd2a924e3407981f91735035653992531b7d034e0498b47213a19d44b089e113ce271448c89730cba196c064953f01e60564116851b2021032e0308b54815701340308b6f166e2d54030817516e605ac06e803d009a2dd46de921d14e2321c7bc80d514e6017c56492d101961a240558675168e034c0f38067023e2a3c1ab863717e9047e68c896f12c60bf405e80931fee277c199832711c6118c2e681af1185034e0ba8b73007a0134030816b01ba2dd46de921d14e2321c96880d514e625bc074805f15920bf46be87f5155a249409585cd0b962a3c04988e3066607e446140ab80c205d45b9803d009a05ac06e8b751b7a48745388c8701aa29cc4b7805f15920f4ca69953f01562d1c98e838707120df44358be10fea04ac54740cb80c205d45b9803d009a05ac06e8b751b7a48745388c8701aa29dc50384431c0e3d4c92a8b12815701840ba8b73007a01340b580dd16ea36f490e8a71190e035453b8a0701a6017c56480ab1e9a19d45e880cb1bc22c4a074c0d315f603a40ab8b2481d30184069804d007a04fc31b817515f63c4c06e8b75023e03a45369757305217cc0a098ea82eb034c7ab8afa827f034c0b18afa80c301c409f805300c22c941aa920280c305d401e80610c5e064479e85ee832301c402f804d007a2b245a38b37155a17240c88d7d30fa370c5b04191802e2dd40268061187e05d401e805f15921d5c553417580e2014c09f9079164905ae0698afa81ab014c01e8087164e035458f4165837e0a0a06ec04d007a1004a3d40d3807a05940298b7301461bdc03880dd010e2d1c069872b009a2db46de88e082cb037459240b98ce202e207ad0b704950376069803d16da037437b8b6f263e013459b81651b82172407a80d3007a2db406e8b6f0f6634045aa804d1b7a2dbc01e86f7166e017c5888db7146e34646fb89de82cb03d45aa804d1b7a034c01e8b6d01ba2dbc3d986f7166e017c56483e1243a347c24a8a75151e2ab47338f431b6e2c4207ac427025d037621380a316e604fc01e8b6d01a6028c5b987bb009a017c5648dbd16aa03745ba83e1075e52e206ec0a316e6013459b80d30e5600f402f805d168e03d433a841881a7109c026805f01a62dd402e801701ba2d8459b8b5504b646ec051863701ea2dca06ec0d316ea109c5928b6100a6059412d40d3884e017c026889f01a62dcc03880a31d5e03745a1805f28b903760268b3700be2b2421380d316e601c402683e101465ddc53a8e6714e625bc5b7953f007a1bdc5b08a8f16aa49547db828a81a7017c56483e1084e034c5398a7912c623542de40d380a6017c026803d0b4e2c94c318b61182a36f2026c0dd01a60b145ba805f02d6028c0268a2082d705ac069816f814623a20b5c0d31d7e017c8998eea81a7034c57d816b007a1bdc06e941a82d701345b040d3807a1bdc02680d30c3a188c31380871eae2dccbdd8c2b00a61e32069cf5716e6014c592804d007a1fd45b980dd1afa017c564816b002e30fc89a8b75168e0bf45b78aad16da2d8472d80d30bf505ae026816b007a1fd40558b47025603a401e805f02de05d46a293a50d9e1d2c1dd824f29a60e320bac05f1dd505be02f8bcd1ac2185423585ea82d7013402f932720f2388c36d816b179a3584261861482d755349938cb3057241e42008395242a3b02055c03d0dee2dccc3e80aa82c70d5443f40ab81562dd206ecf0b164a021c5a3803d009a35f402f8ac90b86014c5b9807101461bdc0b18b6316ae2ddc17e867101ba271c4aa8a91146a316c3159a093242379c951416380a62dcc038803d01461bdc0268b5516c22dbc78e95f116210136026816b02af014c7ab8b7281ab2ca47a68b20809b055c026806182c601c2026c0d5009a055c02f816f01460b145b98061164905be043896881ab055c06a860311d103567d6804d00be0d6a026c157009a18ac7018017237627b406a404d82de055c8998afb0146021c5a3805f15920d945928b550ce2106c5ba869f009905be0ab88e882d72c940abc61d235a5d5c30e81572ee617ba0abc61d184218542c392550995051617e906e828348546ab412b8c6e65ec73c411f807a2dcc6de86f7114629c46438b47023e2ce459d90631c99047e02f81911591)) (q (ReplayFast.packedGroup 6 0x48b4836409980322d1c33885c30b01024600e8019168e19c4008805316e6170c0098c9d1afa3b1c2c04061807a2d1c008805316e6028c2e1801909a61dbcd078c58807b014c5b987f3002100765a3801100a601c40098ae3003a38545b0401d96ea1a7c00c867100a62dcc0518de718a2280451240199622018400c8ac900221e0c3138342803300f40308091015e00743b187690022005c05b8e5f0032005c44f8fdf01562c9402e8b470172026454340b9b4aa2cd43488504803300f40098ae315522a946e58a7b00322a8a048c011226600f403080af003a1d8c00892d70ed2004c571830500ba02445a340b7802602dc5b9401db49a31fc00e40b780a61ff200ec0ab113e3f7c008801315c60c141968017003a2dcc051887d06aa02dc44c83971e422c9419699710172376c5468bbd14f502e659a8a8700e6315a05bc011002e227c7ef801d207e2dca057c01100c2005c44f803d351a1d7406c8c3d1fbe2b2400e87f316e502ae00b8dbc81336954547401d80262b8c0298dbd163a2a1400e8dec80c3004c57180610eba50b40038c8f0021018601e8061293a004c57188e9110a02aa030c03d00c200444748e5f1b7657f4043900d1a362dd4009908680c30044030862700262b8c4748e5f02c636ec00340618c4e1e0c008403d807a2c4404c8060815701c40034099966e18cc00892551492004c3c18ec720f201745a3968325ae024637b801315c62dbc5b08a8f155a2db40ef8e5b1422286c50e8c6d292e304480d83271b1a147428b824913f500f6008801315c600f40488b0d002e01c4896907916ea2b245418ec707d60304a55409180c2005c5aa406180225a0c319887f0026558201ec03d162200443198782807b00f483c8010807b2b2437485f70022004c57180611d5e40fc04883d307d600f2048cb471592004c5718305115a2a3a030cac900262b8c5b9806100ba2d1c33a8e4314ca34644b08a8e80c3004c5718b75151e024c700403d93422dd200ec0c113c100660498ddb17a601cc34183a107460064997401195f6018459b801d1592004c571803d12de0f54a9f8011151d00f6009801d025e264c332801180222dd40558df70121004600e8ac900262b8c1ea8061025e5234030812f1b7a018401e80991676007456480131d8e25bc9a48ae3215a0224057839912c63a840ec81e107aa0c9402480671366032c055812f1f860fa453c8c1f06b2235488d8b3f1b160a6c94f8ffd02f63d0c48380ef1612120c00884e4813302bc00e8ac900262b8c1cc89631d4207644b78ec72692032c0558213013102be057801d1592032c0098ae307320f54055821300c23b1c0978b352e9202da057c01d1592004c57180b91f8602bc53940b980c2045a057c01d1592004c763896f269207d44b180b915c60e641ea80ab00c204bc7e183e914f202bc46a941e8173007456480cb00262b8c1cc83d50156084c7638dc7016f34cc5388e0512ee0dcc0da80999a6629e446a8399053629cc68c8e01012e026425d40af8ebe004c5718359103e08da055c0d3007a004c571801d16de2becc9380ab1559024602e8b4700c20074564803d019604bc6de80b9164901860578091007a032c0978087164a01844b48b470ce218ac701841b23c102be0488f0b00c10246009801d1d8e2b2401e8ae32be22bec1ea80d916de2d844578aac803b04bc0098ae3012202bc3138829000e02bc00e805316e6024401e801301b23ae403e40af81220184048801d019617540438b470ce2014c5b9803d0c0602bc31590f70d323c5a057c01d00a62dcc0488603069e175401e812f00260354068401d964a0074095803d0196004c5718afb04b60e640578a8f031203a405b94e0815f024401e88d1015e03243b7401d8122004c5ba98bf003a0d44640401d807a04bc009979d1326258c785801d00c2142c992412b807a2dba074cf0b0121035606a807c81930d3c7aa40af812204bc46882a109e6386a048c091164a02440438b47019619c401e80af16de04bc0098ae315f636f420d8b75000e432c7a19794815f2bec048812f010e346c5a3801315c6032458e8691015d032604880cb1b8e2c940488087168e346c06586711c7902be17f8a8715e601cc1cc8c54812300f45b7801315c60bfc0649689007a032c0978df715f636f459b8b11151e4c3c07483990b4206245018a0514162dd46e0809112c626cc73388d504b617244fa979d16c20f4c70e80af064503a60098ae301962bec59b8a8f317e687a064d08301922bea069c12f00bd03260658b371b8e034c0648aac81a700f4065801315c62dd489f90bf0795032601e80c924aa2a3c5b780cb00262b8c1cc90d7016f3cd44c9403d81462dcc0b7803d16ea02dc16380e901a6187415940d3825e004c5718dbd01a63bea074c12f16ea2dcc64f861d1b7a004c5718afb018226c205bc12f007a017e009978c807b05bc0518b730196004c5719683007a187431b805f293e03a4564405f819602dc57d403d81462dcc065805d168e19d40b79683002663d48dd887b0eca017c095803d30fa224479a8a648257032c57d9083016d047e9518b1481a332040684117825e36f2074cafb0ff62a3a06ac87f1d72190a068c087168e032c097801315c62dd4074869f0ce203445428b2907b6062465180d481d3032c0438b4716ea) (ReplayFast.packedGroup 6 0x4ae0088b78822f00441af411380220d82074c011159d03960088b7e81b3004458b40d58022191a069c0111679034600886488197004454a40c980221dca05cc0110ed502de0088b66815f00443b640abaa5a4dec475405d9bca2c92009d521002601bc02e8b4700222d545b88b730cea361204ac16715bd01c6082865e80df0044a908b7115f6553c0098b5515f62b8c870805d168e3a0c870805d168e2dcc6d8881500ba2d1c33a805d168e21bc5278b73138a1974643825118820db44e34013902a26740389521002610fc008905b16e22dcc5648afb012a2b8a009c43f00e22bec008805d168e20548bb8071133a5e1459b85c915c62b241828b7100de2d845b983d3073e004c020814d10e629845278a4d2a3e1f443e78baf1a2e271c38a871709e9004e40a80130d3222c2009c815133a2b245718b73073e01745a39177166e172418283d30dd202bc388937110ce235c0ee8013295a26444be8a5f0d0219fc05540af80222dc45b993e92f7102ae1cf843323d21962038c8150d9501be40a805d0e3e1f5403787a701562d4403895910b06513c522407180e20bb4055c0710e3e20543ea87a700de0174b8485ad289e02acd288041082a4e02055c01100e220543ea806f2e1216b438f87a700ba16cc29a91770a2222dca9086990dfa05a45b8889f1fbe01745a38875149e2714a8d865a80e301c4037825d102a1f5438f87a701561054020852f2b0902ae038806f102a1f543f2871f0f4e1194055924f0ea61d6c5e540ab902a1f5438f87a700ba513c2c196aa80e33494038871f102a1f543d3806f00ba160c63e944f1c1901c638f88150faa1e02037c7d51039016602c803b007e1044187805d2822590415c85d680b30c3c02e841100b201c4c48806e814735f44388a4f143e1e2c557933f16c501c673f80710aa101660488411061e01741a28059040a39fc051888f1332039409040a3a63610fc048805d168e2dccc3e890314ca32f404cc87100bd0166008830f08220d14048805d168e082c0e28059072a223c21f8b7110e2293c6438b7310a62d52048c411061e02441a280991e76242c15a820b01220c3c208834501323cec48582b51f02098c017802b050202ac5b9931b32be028a055c30f08220d1410594d705c21c845f7804110365a7c2be885881330c3c2088091068a02640e282b5070639fa04cc099072e2dcc051c011182e2dc204cc30f08220e540488b730132028c0558cb3116902ae8708b73012202640a187f7087e03ec1cb830f08220cfc1a2805d007e00ec1ae82bd055e0484b4f86991a5202ac3ac84cb002201745a383631c36085c4468c8b14be091459540ab90b21d542ac80ab0b6e139c30a40ab8ab23fe42db40a3887e0c3c20883450146082c15e8c7d2d3d028e1878411072a017402c81711169026600881430fee10fc07d8397061e104419f834519a6535c1a6931b04421d541e884790132028c15286470429028e02e8b47113e085c7ef888d14ca297c4eb899b0bbe407432e40999966184cb4f861709d2206c67d409188220c3c02e80910b8e0e32048c30f00ba1044030807105725042043c01106c501c673f8263005605b2037d72b00b101861878bf880bf00445b84059871a1ac41ca4053979a39a2026c7a908ca1e9a00ec699003361745ba4017861e0724c33834480270c1493f40118022004c571801700ba021c00e8f130032305400340198032004400b8087003a3c4c02e80133209006600b80870032134c00985ef327217aa00ec01700ba2dd400e805900a60134037801d00b2014c00b8087002200642698e2280b3005c043801909a600445a290790c5e473a029c017003a36f45aa805d00223abc5b98b750032109c0098ae300b20e945008a3514e206b4c74805316de381c91c85a116c21f1434482732161014e009815502262534939401d802e00745aa80870032134c5a287e1187d007600b8eaf16e601745ba801315c6007490e805914e1013600b88f7010d007600b86e9010e004c34c8dbd04ca23da00bc01d002e2c9201eca13199e554c53789e31b1a07645d94017809a2dd40088053207e327456487f31afa005c01e90790dd22d1c0098ae31b7a2cdc5618a8e80a7005c5b9803d0dd200440268b7520f2017c0298011293e209202fc03d166e00f45a3801716e619d43748dbd002241e40098ae30b92277c4f08c87307d013600b8b4700262b8c02f8ac9009a017c564803d0022028c81f9079154d017e00880610032005c051803d207e1bdc5a3869f00262b8c90e8a751cce017c6478b611afa159c2e48b3b1e462ce202fc017113e1ba402f4061807a227c00b86e900262b8c5b99a5b00a72d1c00b86750032004c5718b3716de03045008de0809b45ac5b9403d8c3a0064269801120f21e0c7754017802e2d5400e8b25002200642698c81225a013200bcb55002e2dd4038801d168e00440098ae30182278459b85c90d5e2c9483c912d13bd0076029807116aa014c5b980a316de00f400c85a1003a0044030809126624b5c34c85d50022014c0b180710032134c32180bd06aa21f45a3801315c60bfc04c8b37015e447405580891592482411383a8815f006433889e118a237fa055cb3700322d1c33885c30022109c0098ae316c24aa488e82a91bce1c5c04b89d318a223144cd8a01125a))) (q (q (ReplayFast.packedGroup 6 0x74309457b84a633d40f382a88acf2dd4293c5290a4e2bca2b2c4e716e90d2e1a7834b0bd5156634d869f1681154643b8547949a311486993f08a7b2b7c26b8e5c8a7315640fa453598c214c62988afd15e64bb457f4533b0da515a298c53116722ceca738ada8a631abca06925d30fe4bb4573441985021062296c877149a311429485268a572ac457345298d5e5e4a293cb3915822cec291c3e125fd11c663d940d1665108623893f0868317ac44d945908d63d6a16ec2171d590ac630995a70c1d08d636c82dd17f632ccb344173840a28a41a0823502e60ac4210451f834218c47b0451b82c254520c1c18328bd145e3a981d1142d142e02480768a131a845cc43df87ba0f7a062ca5911aa2cfc06245058a0a2dba283cb571b3e2d4a282cb6d1a822d8227acaf9066a1cd2279c7f909bf00c42f7814911350ece87c84df0766386a278d11506ea2b6a273cc7b09cd13be7568c05072113b644d920b0fc6045420185830442534c7ae44e998a64bfc59c44e799fa138e44a889905260a6c779828e89c308fc14d44dd8f1e1e2c406851e846f08d411b8767003d133e08a84cd1fca0a22266c2210e4a1e9a221c1950885130e11f94d289771a1c3418982893b1a0c95785e687171c7c3d6838b10d5125612e88210f51120ea7e88a31a6a22921ddc71f0342106ca69848307763af2241c1a10902085cb33807900611206c70804104b60a6a23fc80b1a9911c634c829a88db1e9c3ed82170061119e1ad835d074911964518c0b0de50b5640582d480f30454a1f814b00f211561108eac88931fdc0cd83bd089d1116087828e8887029c3148b7a8877065473d80a705263aec0bc443980361d84abb442f90de293c52a8a4d190e399c622888b147620e4a7e8275177d107e08a828e883b1f2c5e0441b847e1066128829a882b5aa403f931482a70eec1de96a8826f0f4c4378a57140e29346228a551cce1684213841314a2342c0bd813702a6112c1618ab7107a1f243e3880b0e65104e35586a9114220f4c8890671e0608ba10eca4d188a1a7c33a821c8817085c14d4403822a3ab21fec5c928ae4dec8349495231630ca1f4cb6f0f6a2dca1cac05f2b260e5425287610ea207440338873149e333c19382fb10d50e561ca84af2b261c84c508c9111360e5c3b084a50eaa07440338a1700bd0e56952839507a34b8402f8daf16e90e560888b7300be2db45b787b525c203f217cd4d3071d0b068b784cb0b720104a0c861083570c3c1ca811b051201040d5820905f20b021e5c6210ec20d7430a816f1e4a60121d6caeb25c2186498a9171235a183cb0684cb0b5a1c1a1d4c6c525c2186498a85eb235a33ec91798a285cb1d6c1728856874b0a2414740eda62a052430c86151f2a391206bc70b0e0a5ac407680d6873f16b42c297372f210ae617382b910b50e2608d825b051d0e1e2d682510e150e163ad82ef033233bc9f9437f88e249421bec699051d0dee19d875b05de2d4400f90a5057a08e2008ca0d00225f321b6ca0d300a334cb50436387322b8a1b0ce630eb60bbc277874c86bf386cbfc90f8857f1d6c42f90a510ae0afc15c8391071a04544348d5f03e50d763918ed681eb0a8c07a435b8e42127c3a643598c3e39f4054971886af14ec88882412cc60e321aac7b90f6e237a083da2d020e5042030d2150be6127c030828886a3144414d40d181a2183a132c265046601021a7c29b31323ab21a5d0931d5664bc14743438c6a330219fce7f18fa0a3a19bd08d0f662a4c0c48b58866b2bfc63a8afc86633d04594409b8aca172425e89ad121a026c8d7865c862716847fa8be7100a36da133c7b90f6e061c1338bc108fd060643b8a57140e342c0c085a11fea04448778a5911aa293468b8a551cce227c7be84b900ca56b440982ab29b103762d080dd2dfd0ba62d08d0b05d23fd40c08312862b1ef430d92332cc623d4138431391d63b446da43118efa68b2178c74d0ea61d844f542ed8df654bc33b945e81bb037437d42e98b421be487780dc85c3025c45f41358b92293c09a87c12d490b7e68b8c450b821a946e88ca720d24dec90242db9072152441e42c78c62111a15bd16f15d5085634d8214845f08bc16d42b5860241d20d3c6a5034d0ace4318eee809b1f9402642af8c961b9a005c64b0015002632580088553192c35141218c960482152c64b0a710a8632585348247192c091429b8cce2d1a147c669168d0a2ec668b4685135f945a34283a41e2d1a140c52d168d043e0878b46822b04545a3411b82362d1a139c527168d09963698b4684b71b0c5a342518d7e2d1a122c6bd168d08fe2988b4684671b3c5a342278a462d1a110c533168d085e2958b46842b19c426e42118bda31520fdc3f103f5083e927842e83eb2e042df41278c5a049a0f9c75b05c1042e506810a83cf50042ec41dd8ec20ba20e3d16f2ec107162018d5c837f522c2a340eb861e03aa0dcc7232a4506d631891ca83571c8c0e341a987fa0b7a0d1c25f08c905c6b248cdf02e101be0378058832f19bc5a341918b12568c41582bf068905d630b857b09da132a0b8c0a9069a0d020b7c7210e4660120b6c0a90a1105ae0c486f9284610da008c0110c7905a6008850682c700445a64159802248fa0abc0112f15055600897ea82830044c0a413f80222d6a097c0111601) (ReplayFast.packedGroup 6 0x14c45ba404990de296446a8a4d188a225477c8009061e01241cb85ed2cc64c1c29d855b0be64854abc81cb2c1a1c2c157803f0ac239fc1e982430306159c0be8b0480930c3c024802f0aba17cc90a95791e9501261878031050e0e4c07581e7242a5894090841880131f4c02f800901720124a458a4a8173186436382b08093181c02f8009112a22640248bab179e1f8c0a3887129e6293431884fa80931f4c00488950f6222641cb811110e6293c5268ccf12ee287c5d780b92cbe3b1c571852b064a2b245f699cd065e01241ba821b21e606dc080839d100a164c91840b991320e5c44a91c90ff21574ce98ac8801302e431881ef001216d4387819d221900260f780b901d2094c004805e84a74a7495084971af601fc3de80310c62108c5d5872704aa1eb43d493b305420914147965d2f55002605c80e9253a07bc95084971af601fc3de863104a60d2c00483dc84a700c45e6966304a615ec1c6824509fa14dc14d40e980be2dd40f780b90c624b8407484231d8e5a8c033807f06d6482a211c34318ba5992074c0b90c6203a41e6c535069503a60f780b90c625a8c1a185eb00fe598c279849711360a1c5e68d7b10e6108c2bd8a4d007e311475580e883df07bc16380b883df07bc02f425f8206365a0f7c0b90c620f3494e903900fe07bc9058bab04be3ba41e48285088e45f438f87ad27660a842dc82450e0e61cc1474447a57652c43d641ef81720f3494e8067088e3b1c2ec81ef088f02e41e6903908f218c42208b7510e2293c5268a13188a35f42d384f532e658f41f08d41158d0f7e12284ac879b2dd405c863107be0f342208c371dd21f7438f917d0c625a8c26f8d7b04aa1ea440096b8879b0f7c05c80bd0dd217544388a4d14b22ebc46a8447160a2b4c17e85271fa62bb46c983991b1645e409983cd2c6e142a293c6310bea482c1cb92c6888f21c45268baf188a293c1ef80b90c6202f42238fd31f8e229434c84ad281a1ad4560826f15b512b695e829a888f17d412fd20b2cc618c42ee825f0ad50f7e05c863107be2dd4220834b18c2149a220c5eb0882129c3a4966487bf21c45268c4516ea02e431885270bd64aec074c29b0d325e4a05cc0b90c5a03a41b1c5b5237e1c3c0a3889881d3017c05c862d01d24c54033921507ba08ec7638afb06c645e21eed2a52542125c23c87bd2f6a045c0f7cfd30e7d045eb318bcd09e649ec44d40e981724b845ba8871149a045c52c88d5175e31145278ccf142603a405c862d0dd20d047e9852b03de59c40c1940d15e62b0456d8d0529b20e646c684ac868317bc11dd215047605241e0957904e108ee905943f046300ac1384117975e311407480b90c5a17ac2f78497242a3ab4147823f0d32096c02081171f8e161208bc5ed179a491a074c0b90c5a03a4970852881d317ac05dc5ef242a15fa05cc0b92a42522c08b80bb025e03a45ba80cb01a616fc0498ee109c5045e30c844681773f4c7638873149e29346678c45175e37ac4538cb50d32138ca0681830d6a2bcc5608b3915b616ac6c9956921e60e64477808b141d02e602f85c7046202ec98a86190bd602e461b871f0fba46b4253814900620a143d693b3054102e6033801f022e21c45278ccf06820e5c0a495792c9602e411d917906560bf4c4a8b92817708c42e38873149e29346678baf1a2e0f7461b839701762c1454c8b1b17062b4c5a08deb13c6024c17e8247066631bc1ef81b7117d02ee1cb87dd0e3e21cc5268c45149e25dc05d8ec71fa659c4a06880123de2b6a05dc87314b223545268c4501750f764398a57122e293468b8baf149e333c50985c70dd222642ce8b0516d62a645c18ad3168216146f58d0523a6091c04983dd2cc623ac6cc853b11bd16761cb887314b223545268baf188a02ec7e981ef0a5650342b38af31582009c01287c7095902ee1cb96630a76159c05d95388acf060ca068243196a05f457942c18b3a48c2118c5c70462159c98a861900ce17ac25382c1072e598c76391788583171c1188567262a48541608fd31d8e171c2b3931500ce31842d385d9960a5fcc57642c18c3217ac25391ad1eba2f3427e92470581159e4398a4d188a159a118c5c710e2293c5098529262a186403385eb04fe11e444d839722f20bf45c98acb04623f1213fcef904fd14a64388a4d188a14a45b58b7d15a62d04389852d85fa4282294c52d0a522bca2e3c5d910e629346228baf0b8e180c61b871f0fba17b42c28fc72ce21a64400828f0f52050c14283c88c0717644398a4d175e311444c85ed0b0a3f1c34c828f0536180690a96128bf705240a1857f0be5171e2ec8871149a31145d788990bda3f4c2c2852b25fe171c59c45edacc6300498292b91d59176698a8245242a0a3a2ebc0f51821171e5488acb16fa024c79545bf81d22dd40658ae3137e034a2decb5f07b62b7a2dbd83727e1163e35793f0811b0234925458d97060f6c5734249b15a2dd20bec43102fa10ca0c1ca87281a2a620bec17d0305091e43b8a4d1a2e15dc58d8b4109721ab47b342439706503459d421b860a0dcc1ba99cd0492090c123810101fe41cc10d88df0e3223ac40287888b0b2c1454c858515a50d2e1a585ee8b0b2bb46248b4087372bec5b78b5515c62ab41cd8a8e8b03515c451869f166515fe7569093051d15f634f8b52803b)) (q (ReplayFast.packedGroup 6 0xaac0018ad515e60bfc1f78f7d0b92462c4e388ef135649aa001c2ab1142271492e8adb1efa17248c5800307f903864398a4f00322934622897700124fc434c85bb306e0a3c1ed96b2805723bc00189ab097900665ba805f18c20064065869f002e03b430d8c7b07a600ac070834080571ef4b31861b30c60c3c73e838d039a09c40158729102e2d3a076c0190012005c2698873149a3114238858116aa21cc5268a4f06ca2cdc05dc2ab1142345c62289c50b923da428d8ca711de26aca4a8003800611848264019802e452407080190c3602ec95040198012005c8a4801910e6293462280cb01da0c3c6fa80f481c30d0c07040f5a2922264b3183c309420d0c2f992152af20cfa076c87314ae281c5268d17188a293c667801709a617549bd88a32ed65df43898803101a03b45798abb05fa3bc44e391a3173223bc2e688fd135622fc25e943d03b23fdc03b8139064503b62ea8885015627244f887870a760386b318898819700245aa40b7851231f473f40199132598c25084d0802f2dd402f8009002e0064057889701c102be34f83a715ee2d4c56f807f073221c45278a4d14b225dc62288d506ea46f421981030cae51d48ba90508033005c00c80090baa2214069869901da02bc065812f016e2b8c09f8189073248f44c9899712c6281c6c68ea103c243d2057c019002e02bc06940eda53a40e495d834e81c32bdc06fd10115bd005e5ba914900be005c4398a4d188a522c90e40178012434c5ba914900be005c98385f2802f002400c80d30d3221cc5268c4516aa005c81c88992cc6126c1af9862802f019c069869910e6293462288a707a6293c6678265052e08cc2fb92150afe3ab42f585110c16005cbbe943d01bd005e1878e7d2db2005c23a801081bf21cc5268c452ed6037c5778d1d1579037e4398a4d188a228c406871314ae245c4538a07149e287c6678a1306ca17544428a6f01be2aec17e83f30efe03d49d440dfaa5a347405588ef14fa27c441a890919b6166c2ba869481a712b4147829b0c3e180200ccb7500be0064069800910e629346228471112e01fe2de8af68033006403f8b748033548400c407f80be0024069834b01aa00644398a4d188a01fc2f992bb084101fe004834b0bd201fc66393f1306e0bfc3bf40d9842e3ab406bc4cf02363e32069d48b003101f606a92150afe17aa00ec1150afe17cc2f5807f01a9006600e800916ea01f444c88950f622eac09481210292050c2f992bb0cd6006409780d901ca034c571813f07b649742d081d714ea29dc8658e67140e19cc032401d80122dd48a4801d001245245ba8873149a311406b986d0b01035e8a484e30d32035a00ec0d901ca02dc095813f02c639b2004c009003a0f1c44c81bf239222545ea8ee900621fe40a480498be6127c01dc7432371007600e803b0092421406f4049a62a012444a807f198d037e01d800901c2037c02f40e18c320b5c2f540df807618642f58479003a00248b8931529165484491960d003e0034235953d0e1e1c240e380ed00561a6444e81f10f62213442880df10e2293c5268a13188a38449f88b6a81bf081c11c403b803a0b1c00e8049210a00ea024c62d06c500ee00e948b2a4200ec0978b7501a62b8c0ac82ff07320f6c070902f0be64aec024403b803a522ca90803b2576012406f8b4116d6536c2398b7c81bf21cc5268c45149e25dc00e948b2a424fc43578af315b644dc1cc83db333a195c2784049a9163ab444c889502861fbc1e4403b803a17cccd78898803b002401d8049015218642f58b8d08d628348b886e100824c546bd820931e2103487b8171003a0502024c03b262a019c30c85eb001245c490a960d00924b848d684a70a7228343838d0f0d3245bc06f805f04d21a4c58240df881a3d72024c03b262a002430c91712c1a17ac0338049022e037c697860e822f002401d93150c3245c4b0680490bd6019c29c870701bf1a6400c812f16ea2b8c17f839907b632b41924049a62a485430c85eb009239f429c846f29621c1c016916f2af20494394403b801200ec31683290bde17ac24b804901be2b8c0a0812f16ea034c17f839907b6038403f8d7b00360d3409381e502e503860339215064a257c622940d06fa229a06fc0090076012431685eb092e17bc1948b7501be01fc6bd812701c2482c5d5872704aa4cec25b81ce81c300ec316800900920f345ba40df8bde019c06f819d036d037e2f79215051e02be34c985c809318b42f58497094217bc97083292cc6226c074842300fe35ec08b84f3009215ec148828d0b52094414d870706fe038406f850d332a02ba074c5eb092e128411d9215022d00ee01d805e817321cc5268c4503964fc4450935c807700ec863879f2cbe00ee01d86312d4617ac03f92bb01d20d3c05c8bab24163ba41e48285088d03a601d8631260e17aa06bc26916e9012644d83d901d500ee074804910de2934622800902fa226477481830be658940f3800d29624aec64a89ef1b8a586c130803f007616e415780d6830703a444c8ee9029254f4255818283cf20045ba81cba8ae229457983db15b506de88a8af32fe62b6a0c1cb7501d2060c024817d033b21bc5268c450b1d060e88a8af315b60e64b87417d91322e9c090c149028617cc95d8eac81d34524024c04900f902e64378a4d188a) (q (ReplayFast.packedGroup 6 0x645268c4514aa399c57c8b63161e2cd45b28b231b5a48dc67095010197337401185711785018e4378a4d188a29547338a4f143e333c5098049066a047c1988dd5091609ecba081570b82153c32899b880931cdc0f081d90092016c5898d7f164d016e6ec92ff100653a40b085d68093039c594401980c65ed2008cb2716524bb458e400995f22d8c5b58b650a462b1a001c05f15f6000c02d8011094a00248fa81d132690026001800900b600448428395094a21cc5278a5514b2333c73388d515c60bfc1cc832500ce17c431a839a8023016c0088009000601243ee871f019603844388a4f14b2333c46a801910d62b8c1cc8985093e129c50680f9141229745f240f98c3e1992070c0490022004c5b7404980b600440888009000617545aa80e1105a21c45278ccf00322b8c17f83991b1245e40e8806701f2044491780490a062834c02982f111e5f5c09140f985fe2db40628ac8803321c452b8a07149a345c52a8e67105a2cdc00c8b1081c3000c8428b6e818b0f541cc887301c2293c52b80f9018a17442e78977140e13dc479839c80b7597c00140198222016c088869b28163df400c8b6e80232bec00880ff16ea00242a8410383a268d207fc87116ea0044061ca4d188a293c4bb8ae3317e37ec92e80fb06f9004600180c30fce0044252875902b503d66308580802300445ba408780d2022c06340118196004434f80090006030c07a87e7162221cc5268a5714b2311450388d5114e54b4451937b170a43bc1e98801061e39f4687872102de423c166835f068a021c5478229030a22a40b540f58fce21cc5268d17188a15645ba8b11166e54b42c0889b0b92462c954937b2cc623bc253877f01db0c043bc40118006030c3f3889b072e598c253877f0be60bf40338a170a2e21cc0e887210e4629343f483a5188a1d6c34c801130c62b4a061c00900062dd4863965f01860f6c0768c610ac903b6630853c81872b7c5728ae710063984665807f8d32138a001c00300bd01160809a40802f0f5c190400396c22bec03f8009002e000c08885d501ea1ddc0098871149e29545268a57199e25dc7338d17140e2d5407f82ff073203b4516934f064a1c5c5b793250186040c4f180451bf62a3ca0583d32daa2cda07fc01715c503d66be8b5510e2293c57180ed8732443c17f81110baa333c4e3934f1b120c942e885cf03b22744462890101fe21c44ad839914ae296450388d52236554421983d711de1a7429f407f95f6005c7638009000604442ea80f50eee21c45278a59199e25dc46a934f16aa01fc4e385d10b9e03b4571407f8e2a2b8c5648665324e0e6405e8b3f00fd03d600b8ec70012000c08885d51afa03d468a8871149e333c08885cf0ba2175452c88d515c60e646c4832503b2231448080ff1b162b2207fc1871fd903d656f8b57158a0f3c1cc917918e221c40ec8a4f149a29644bb89c721e62ebc46a8dfb0ba222ec3208d8b01fe23ec05f99ac81871c5499c88c711f6254c061990c81db0e646c4917903b2274445d894f11f6643432b865319b64b92061d07301864b92070c39910e6293c5268a5701f203146678977060e43cc5d78a0709ee0c946c980450739037e9be8b56819b173c2e89541153e35043d981d910da274445d88ef133e1a8417481e880ff37ec0818144802f017c001801700fe0c5406640dd978a183c2628052819b1ef4b3186d90c36522c08884f3054a08d45e68497098a326203fcb6115f6002400b80032916044406680dd06b201fc58840dd8c3e48cc2ee407f90e2293c5098a57140e29547338cbd1afa2d545b7807f16da2b243d98a9f05fa0c4c06e864d138d033658880090006522c00b80cd01c214142b9848901bd03862088e7d061e48cc4a08fbd211e0d14043820706da32cc52e969e81bf21c452b8a0714aa399c65e811116aa168407086990d421a7406f969e819b000ca458009162204445b78b55159221c45278ccf142634144388a5911aa295c5038a551cce4c3c54786a10d3a06240668e7734f2030c33b8bc281c3338c3d9831281bf2004106883d066e0bb200bc05f002e2cda057c1d929a9019659d8b35142644dc59c9741138e550487981e90ba2076482a401796c2000c0048873149e284c2b98065002e2d540888a4d1a2e502c04485c914ae281c52a8e67138a333c269836522a202bc06f830f08220d140dd92351f7a3e1410580430d9a084c2e485ff15f6409c547805b1a0a198c8e980c32ddd037e08885c91592645c31a8422815f000c08885c910e6293c8a8948b1426293468b940b0112295c50385d51afa271c17d82fd06062b24208886b068a072439484571176267c0f4873509ea016c768406580ca017a03fc7c71b65019657d80090006522c00b8b55166e2dbc588811110e2295c503805b149a345ca058f7d14aa399c00c405b830e19dc69b4019822243bc6858181097201940a88266802f000c0888db10195000e5ba805f15f631840048019000602bc6fe80de8007016c00b80030032318413286992542125c30d85ef0696229c7e383d3125e0ca491a860d2db2004202dc01700064a8424b861b0bde00641a587bd051e03ecbd5921500b62e2c08790f70e4e095444c8ec71fa658bc1cb880115c6405477e40038012006400b84d310e6293c5268c451a2e0384238858100fe) (ReplayFast.packedGroup 6 0x45d40458492811b02345ba411f85b60482046c08d00bd01ae405880908fe23ac48e806b091a19e42a0822d0bc9023657d8b61021e02345b7886f149e29545268e67023e2cda09fc5c318a2284c4e380ed090a11a439c864f1ec9047e00484d30dd23114a2285c118a2540466e88eb11de272408f802531e6168c24288370e5a03b44e3408d96de043c5b0886f149a31144058809166e17044378ce1011a293c4758ed1199e1942093ca531cb903865ba80e1316a017a070cb75176e000c004836509a62dbc02f80e116da2d8457d86e918c261b44528cdd07ca48c46a08cd1091a2eb2091c36900b5045e5278a55149a284c50f91511cce3114537805a81c30384593408d90de293c5098ccf1a0a29346228c510b82202c404836919c211fc47788eb0a9601d403683e680d727240934023988a2ebc65a8cdd1e22155cab4400980be2dd457d806b07b6002457140118022088493940098012023438f806b16de000c07c81231cfa0f841f183e50dd2000c55f8abd10de293462288a30d6623945cc88eb125a21bc52c88d514aa399c179802311be517c28a83ab022d048e38f87dd10021e9cc0991f5186e074409141338426032208bc437330e285a046c06b07b62dbc004813315c60f4c1f283e3011a043c374886f149e29545268c51199e399c622994f061e3e1408b88a302821acc58788ef119623ac09f812b139a121409380ed21b905064378a4d188a29547338a4f18a21ba44428140828b0454018414196c2122c011813f0d2d04ce03583db15c6000c0048b6f00d60f94046880908fe2c944508b61162221bc52789c518a2284c4dd891d07c60f9447583db07a61ddc245994f061e3e1408b85c3025610b4c79822d1da2198c47c8d7e811b0f841f183db07ca000c437808d021e2c445268a4f18a229547338b61166e122c2e08132827f170c09588a331e61acc475945f1da220e2099d4a731e623ac08fced10a01043e0018b24811b21bc5268d17149e27146288a1310022024450847f11d624744dd8b250266043c0468ae115b62b5cbcb811e821f1c445b08b371622122c6bf85c131e63b42046c3d30eee043c09f8b0f161204ac6b6808d223904fe2e1830f1ffe0bcc09f87a70a22198c5b0822d085904fe3bb8bab179e0e3c07d800f2d5a198a099cac715822af4933811f891610b4c7991ab1da2047a035c009000601ac625871f0fba20043d3981323ea074461b993502470e5c73e976680d701ac6254121a5ee20f2035cb6f00062c940908b610bee21bc5268c4502464ffc5888a5911aa10d452a89b5149e284c40481331352269c0354133906620c4b0484c11afd01ae46c8a4d188a296446a8a55136a293c6288a130cc2122c419883105a613946bf93eb00d60052091c80b1012048c23f412f8b8621c452c88d5149e3144095820304b210cc33e81331ae9048e4758122824f3b44093412b8b86123497941278b46517c41f41238bee1ba4588887114b223545278a1309164eac2e182f331e62f0476893d521d104865b78003164a2d844378a4d188a04846708b36824321bc52c88d5149a31145278c511426202c40486e9162222140909361281a1a5a090c48b11d64eac2e182f331e61cf208fd1751afd043e8d3830f021e096c128804104ba10345e44117848a043e14d82170442598c01883a5022a50fa07cc71f0fba106c44d8481042e598a00cc24500220a3c10b811506710026004801902562df4c3f873e81cb45d45c8401996ea017c004801915f621bc5268c4504924bfa00ccaff0b1a2e0c39f80e48023091414d400980be0044374800316de00245be8afd16262c9c4378a4d14b2311446a80f916c600642e182f31e223374011857711ca23bca2f8bc3125a0eac21b818d3212144c07fc47d01d903e60018009164e2dbc589886f149a31145278ccf14262bf45be86e9110a008c682869705e63c442bb8bc119ba2e62004c00916e90066122801881970454b37400996de00240018b251622000c4378a4d188a376434c801915f621bc5268c451bb21acc4018a551cce48dc065401980c6226c14d828f2cc60f0c1c083833026046c113827300820e9439181b901922f1a004cb7516de0d9400180e10012170c07c8019161d03e643782f3149e29545268a131cce31141e28dd90d66032a004c00306ca2dbc070880300222214122829b0a220024587949701cf3dd44384009848a200c2fb86e910de293c52a8a4d14ae284c7338c45122e425c1e292370ae2376497f802300123a2406588df337205845758cd1120a44f4546883d013e01cc21580c681c33d04591871310e2373c5278a55149a07840ec8a1f1cce311402d404990e20b4c2bb8ccb14aa293435a8e67188a0b6c8678cdd1759006638980488023017c5ba80030032004457d8b3710de2c945268c4514aa2dbc733921d0d32018c44d96630a762db465280cb162100464378a4d188a2954733801101c2091c2998af316122ce417980ca81c331142998b3a8197376497f81611006032a031c41f192100661b286e90006221402f886f149e00645268c45199e314407080630022170c0248863226e1c4c72986af2a022bf44e7934f21ba2f02024c86f149a311452a8e67149e287c50980491722047c6ea831f0859018e031871315fa2c4c5bb8b2700461a5a070c05f10de))))) (q (q (q (ReplayFast.packedGroup 6 0x229445388010d3213343f283a480332b24571886f060a43f452686ab188a2ebc00c404f8d064a42008c05f16ea21bc004804f0a8e0042027c04f16e9030e4e285c30cb602e428e80ed123d013e1b28011021e030c0278b6c8173170c62880b8809f3184338869f11464dec57d880d1e222e644399691123a293c116868c80232db4004804f002203845ba8ae3000e62fc6308cfd0205038600880092e69004602780110e2239f2027cb750012043c008887314b223545268baf188a293c667871b10c62d54c318ac915f6653ca9686a9269a2cfc9eb914480232dd407080110012013c4398a4d188a03e49f886992f1a040e05080110fce1d6c0818a0d1c2e0a6a081c0a100221f9c147875b01f248bc435872102de59ac0ba82830516064442c8ec3113503e6917830f1cfa1c840b78289074a099420696e6809f0384196810f0012000c57d8873149e31445268d17188a5d6c5aa937b114654b459b82f7101a3734696804f1d462e641808073274d03865ba8afb00122d544398a4d188a618c35586a9021e03842fb8ac910e6296446a8a4d175e31145278ccf18a20f8418488a5101e0bf4a368b3f27ae40d481b81af28a50386bad8ca88023004402f402b942600ac5378c510e260da481189c706064c8c2f1831f2e8d00460088b74817327142f0822d1cd5004657d886f16c200240088003164a2d545b68a57140e51a45268c45149e284c451952d273200aa008cafb16c2000c050882d01861aa43558b2501c235f405c8b6d10e6293462288a507c623bc1e98873149e287c6678c51317e0c3c078835700222f0a05ccd7d017103865b08d7d32b202e65b688a10d561aa44079399173221cc5278a5714b2284c6288a0711aa02e2015c96b005500469a787bf10ca03b42428010817327244b580b920b2237c0708d950b4a10cc2458cae81731efc9ea87368143017c05c90c701422bea078c1d5347d0286001800916ea2d544388a4f149a31145928b6f01422d82070cd9520b21bea05cc05f10de2bec5268c4501722dd4c368e5d2cbe2b8a061c00916a902e64378afb00122dd4c368a4f16de2d545268c45021e398405c80a116c502e65268c45149e54b466e935b173226ec5b080b3943e284c6ce937f0e0102865098ccf1a0a314466e952d26b60da45cc914522d268fa046ca4d188a29547338a4f143e048a03fca4d188a29547338a4f143e048c5ab40098012017a008ca1318a2271cb03873a80130024a90801080470bfc1cc89511b1100460088b7480370c0c99196070e710046004908515f600440118003164a2db45b098bf00362b8a015ca6f11bd00962e1867d3479008e008886f149a311403f93f08037170c43a8a4d188a3c445278c51025621d4526830b188a32d44528a5911aa293c5098713101e4e645c888ef17320c344618203090a10c4c798fc504ee237a00cd34d2cad0046a45800980be0094c0e801b004a008c00c80090ec21e7c3ee871f002268d41e5889b344a13142638ee90541006e012981d004a3b1c0048019004600ac38f87dd0c42000c3b0835d113668d43a683971dd24cec24c8c07028e006c024d9131649006e00d80f0805700947e9873f16e9009600c800900921c7c015965d004a39f40594025804a03e461b871f2cc60f0c25184b1055263e2024c08d0032008c004862132ea01ac26986e916ea61b45b78afb00922ab2046c01900460024310997500d6134c001808b16ea1ba4c368b6f15f62c945b68a8f0b8621cc0398a55149a35d47338c450cfa19e46ec8cdd0d4e0d5446f86b313920b4494d408b861e592420682b680d7091473e816f0c25008e02f802316e9009638f87dd0ec23c1c8104023804602e40118019004a1f74004889b072e043c4388a4f149a333c4bb8c4527e201ac0458ad513f23a843b08102811710a4438406b9142294c57140238032009438f80230012134c374830f01f200ac400806b10e229346229457114a2bcc1e9808d1f0a1d846a4802d204101ae7398b3a804b62d401180190012009457e8aff15e621cc5268c4525da208c03540258012043c5b7808b09a60d94012408d80922a92045c0090032008c4118871149a3114035d21d0b4e1a641e9806311360f04b3185af0946157c1398227074a06ac0e682f08047017c5ba8c6100463f4c00c99752ce23f1c400869926ba1c7c3ee87a90f4e226c10b82850062050c147402380462dd2015c71f0fba1ea417880a1186d008e57d9975003203e41b2800909a6000c5928023004b2cdc2e188730d5e293c5268d2d138a3114a808ce1114e33740154023ac7a3184121401980be2bec5ba801916de2d844388a4d188a5d140018871149a31144048ae3164a62fc0618f11025e11fa00ccb7501c2023400c800900062dbc3bb84d30dd2008c5b08871149a311466e85771e2223bc5cc84d3004a228c59285c30d3226ac4388a4f199e17dc25f808a804b21c45278577149a311466e8f1111de26ac5cc89bb06ca295473389c518a217dc26986e9164a12fc2e1812100d6009433e865d0cb604b429084850bc904862e18871149e333c34c808b827e45d45ed8aeb0e62642454740238bee2d840018871149a3114c31995710e2293c2bb8a4d188a337478888ef13562e6452c88d5175e333c59288a1097e2b2417e8369027e43746c995690046) (ReplayFast.packedGroup 6 0x4854a9e994a81631fc456f404598c2026a004c017000640fc5ba8b61008a00245b7886f149e29346228b250186170c05840c3943e284c5b688032a82367438092ff1bb230449be81b1054609b41b7856c80db000c213888500da2f6c19282790771026e59389b725fd0116001903f16ea00245b7886f1afa2d845268c45149e287cc36809b018601140508b388187515c2e080a1164d026e527905101362db2050cdd90e021a641a8409b8f66045a027d03f000501162e18f90804b21cc5268c4521162ebc9c983eb21fa2e9485693ab08fe025c2fc80e48023376497f869907a60a6c5ce99ba8013000c3f98011000640fc00493150c3217ac23c802506521ef48c4920d23863be48f38e450c2621d434c8bfc804b18642f5822b0a721c1438786c5034233ec20b40098012000c81f8f571afa2b8c17f81f6804727e4bac8ae10033575caa0401180061fcc00c86190bd611e40018f57207e2dbc0aa887716ea0044526986d1ac62b2a00cc0170012000c81f8f571afa3b1c0fb40178fe6000a008c8772f6a35045268803314d00260018f57207e22543f98899052666ec631834f2c7d000e02f8009210a000a004cafb001200444398a4f199e000c6288111021e170c33885df08f200648fa81d11b121c7c00b8e7d15c50066004801110e6295c5038111021e19c452780230b862dbc2cc969100da314466780f114aa399c5b690f3138e1c6c46188bb06aa006200bc009002221cc5278c510222043c2e186710bbe11e452b8a0705ea333c078802300061cac44f80170eee47d40e8832307562dbc4398a57140e19c42cc8a4f18a2170c2ef969100da4ba45268d17175e29547338ac9009e04b405092af1781005e4398a4f2d2201b452b8a07149a345c5d78b6d002e2b22011c009002221cc52c88d514ae281c5278ccf18a2000c088889f05f6219417e82ff0602043c078969125d219c417a831d0bbe11e40128ac9008a16640118297059610c41e98b6d151e026c8fa80a92c9238a40d240458006343c5bb4025801200440888873149e29547338a57140e043cb48831d05ea31443388ccf01e20c0417f82fd14b2235444f80c30d3a2dbc01182cb100e1bba008cafb16aa002406f832d17aa043c00481110b86000cb2f8ae305fe22641cb88730a26293c5268c51199e25dc4e38d17004a0c8c1928045036601b400883d31efe22d434c8b6d0e322cdc45f907b2239037e08780090222170c0018899072e597c76388730a26293c6288ccf138e0094192806d0006002444c83972cbe3b1c4398a4f199e0c8c0d9811115c62b241ea8010818b1a8436086f48143241c5cc809d01e5008e8a283f92c05005e17e82f50ce2314497485c321e60c1c4e388bf11860854483891f013a36e463c80a1017100464bb837502020dcc667887314b223542198431031a0a64493894b117643cc011400380be2bec5b0810f002e21cc52780030012044400880090222170c00983111d62041c7fd89c6802321cc5278c51004a170c52b8a07199e284c06f86712d220bd489e85df176236240818011269e0312008cc510b8619c42ef8485025600944e280ed0022247c4de869d0239040e62880250055037e2e18b591a0a03164398a4f18a2009450980df22a22e4418193230c89000e00b800900060314009811116c22c9457d85c30205013e33885990bbe1a6c7be8de1250e013c81e412d9ee6204a081c873149e333c509915101be271c17e8ac5159a19c46828b5c81bf218c4398a4f199e3144095934f22a21c54066cbb50f0a0c9a062c0090222000c44f801701be03142e185f710e6293c6be89c7019a0b1476340df9fbe040c4398a4f1afa271c5c982fd15762b145658ac121fe21cca37802b149d03362e18873149e314401280cd138e3f9c4398a57140e29345d78a4f18a2170c06f8b5316c62b1c5b286712d224ba417a90f3060e166489e88c3117e23bc483929f01e5037e4398a4f0b86271c6678c510e2e1c5406f812b269e2ed4b4840cd90e6293c5c982fd00562b2a062c017001204440018b2716422bc455f8b2302060bf443980c514aa295c56c8e67140e0b140668b28824f08545a94103964e2afc591871305fa2e4200bc05f10ea002400b8bd5037e2b8c17f8d7d0222000c8848a4e802f002408880030206004c43a8a4f149a29644bb8baf11aa4524763910916c22dbc38b871515f62b24571839907aa005c76f4103801204440018d7d02063b1ca448b24820700240818f7f07a645dc3638d7d0222000c5fd858910ea293c09081258b86048ea2e89c682431b9455f41038012227c0018fdf1afa21d4526945d11ad028634e85088137295c5038a4d1a2e293c4e28c5115f62cdc17a86710bbe178434d8f7d2816377c27f928709aa026a00cc86d05ea23ba00bc305002e4cb412f83748013002402f401198a24614008400980122dd2008cc510b86177c2429151209202e2004c01100060024050801916aa21cc4168777164a19c407cc69f0b8629341b895e28033017c57d8b750142004400c80f9315a043c0508011003203e44398a4f149a333c4bb8c4515c60e64093925c81f31f5c06b80d9024a0c3cb31838f0726103c12b8041006208fc20140e1872e491a00ccb7500221ddc050882d001203847e9801916a9038600880a110e62934622994f0fae)) (q (ReplayFast.packedGroup 6 0xb3c8fb91130dd644f46c08da30b8a415a000c87314ae245c5268c45149e333c6288073035a422c7b78d8d05fe4d6c5cc88eb11de144c704893311b224241d081e31786416416f80010bce027c243936e8057000c1df83fb131a0c3c7948f8526ce09740d180388047002400c886f004601140158007164a293c6678a1318a2000c2138885011a053c5578c5f1be6077c43199b31d3e12ea015c009003221bc0118011008a2954733986d007a00ac571403d80060d1c1df83fb131a3c7c22582c324b500ae4378a4d188a3dbc9ad908b173226ec5278ccf18a2016c88c803d00562a4202dcb27135e3984059404590de29346228a551cce293c50f8ccf14262d5c590806d00b500e608d8115051201045d580310e4a1e9c2c5840a80470024008801916aa21bc5268c4526b6008c5278c51199e00e43558ae321162c94547803d85fe446403985130742451a01cc86f149a31149ad8a4f18a2333c4538b2515c6477454782ff00e60da48b48d8118d20acc5c840258daa2c92011c003077e0c3c05880df164900665b08009004a013c0119759000e0062011c2130012009402780230022000c2138871149e29545268a1f1cce311427383d3243a53dc35284130142417c01c8b3880472d5c54584d71ace2b7c01183a710e2141c8ed8a4f149a11742a28c45007a0d9c97f403980060d1c30d9555145208c45a740278d56344a012c0090022000c4c6804f1e3e21c452a8e67004a004400183fb061e4d9c120986d205a028a012c00307f60efc1a3844b30da0b0c7c4889480472d5c26b80e7182100465b78b61004e004405e80091d8e21c45278a4d199e31145d78025009e033c34f8065008a008c109803915962ae4036d11900550196032861f069500e64388a4f149a2ebc622897726b653f49c988eb173223bc4bf891d127a00e40368ad8804b2b1456f802527260fac5d285f704dd0096a1c8b330d5e0092061c1d91c41009e5b7802716c101fe2d08412804f013c00880bd001203c41b28871149e284c0af8027164a03e403f402790e2293c5098a4d188a287c1b285d5018603cc0508acb26b6009a079c5771cb6009c56540f1809e0d94008800910e2293c52a8a4d1426287c7338c4500b603c40798b2502020234565410180120d944388a4f1426287c52a8e67149a311402d80f101e62c9407cc871149e2934622935b29fa3dc44758b9912fe01b2079c00306a6084c1df80bd09ce226c05083d3026e3be42778b130c6a17ac9858497179a2e72078c871149e284c50f8a551cce293462294f700b72d5c26b8d6714de30446e481b100b501b66678c5105fa0da48b49a3f172201b48ba402790e2293462294fd175e29544a38e67149e284c0018427110a0bf479881df18be23ac638813912fe0ee413a8ed1004e087c41f910b09b6521a074c26501a503960048b5481bf170c3389302818721c45268c45149e287c5548aaf1bb2200c3808d410f664d6c34f820d023101fecb18aca8073563c856830507d61bc2008c873149a311401c801130da438a022c0451651004601c8011001221cc52b8a07149a2ebc6228a4f199e31441b28b2500fe030c35586a901be333c5b28acd16ee2a4c38982fd00e6271c2d5943d2735037e008887300720d945928b6d16c202365278a130f6629bc04640c381722d945668b7715260bf445580730a264e347048893114609e440691468173000c21388851bb22b2c54882fd1156144c704889304f212ec0bf407f949e284c5a98b5916ae359c537807e8073002400880b901861ddc06f8699164a2dbc01c80fb051d00e60048ec7004a2b8c35486ab10e629346228a4f211600e44a9900912ee333c4508a5306f22d841d083690499037e05c9478818721cc5268c4501861a7cc7440c390e6293c6678b210b86030a05cc777002200241b28b25017202c2069c4e1051e046c02040b990e629346228a4f199e170c06186710d3e0dc407c80b91146247423f40c396a62b145458bf105fa38243c28b90804b2d4c5ac8ac5004a2b7a05dc29b051e47ecc2d40b180060efc07940658012033c05890ff01a660da008c0650022030c0048ec710e6293462280df017651e4ba490ff306e034c01240bb8c3617bcc74921506f901960088873149a311400490d331d100460618009000603c4032889501d23be405d8bcd10e62934622801118a64872008c7b110e6293468b8baf188a293c509801116ae2d8c5658a9116720bf49c980932a921a947fb8ded199611fc51884630b9a22fa05dc4972a7a17ca032c00910e6295c5038a4d188a293c1b284d30baa03942c0847109ae228405d806505fa2b02072c00910e629346228a551cce293c50f83650c361ef4279826b29ee2d5c0728b5881d3186c07485ee81e3000c1df80f101e713b420f920a81e300244398a4d1a2e311406180f10b0211c44508b370b9267ba078c61b0681030e001903f0185037e5668b5915ce034e1f584e68187030c00480d5112a17ac13f85ee818700244398a4d188a037c06180cf01621a6434f80d2818721cc5268c4514aa399c5278a13018503964018e6116a6359caa081d900b5030e00488950f621b5c6ec92ff0d320f4c06980c30af9037e0048873149a31145278a1316ca2b345bb8b5909ce0f4c1f58ae70187000c1df88950f623be47e284790be6) (q (ReplayFast.packedGroup 6 0x1b61a481a10c6252641c380a50081019609e87372dd209e48e640639a2e31142e4940d28ae41a49d782ab1ad1016e62f8521008e1ad4331401b8036017a012c5632d85006e5928b6110e6293c6288c87199e00748c1801b00b6009200dc873149e218c432801a80b7218438b8715096a0332027c3b70d1e01d40fe40458cf600aa00dca1318a2321c1b489c72306544400d403b8b96173401d403d876e471c645403b8052237c4d288bb091e02ba01cc1151f16035a015c245328d009643a8a4f06d20092013c6210b6a651c387998322dd00964378a4f190e460c5098c8932d6237c8118b9106064c8cb6694d4803b00045b9401185de0d1c00882371f1a081cc034019a22e0bbc47887b11f1620047c6819308f5005e122861280130ef40044003a4022b52000c0031aa20002008c199080a114a004d4d308a1000602f801716c2000402788950f6235f419e40018006000400484070022524c65f943334723e748d48dd32bcd00460018d21080e22cc2c5804f2e06209ca3b816d05c65c5467b8d2a801300240008011009e35f444f8875149e00647ef81228033293c00181111efe1b1c1e984011aaa04847638eda802300045aa8871149e29345d78d1714ae281c0088d7d02220494592401198a2000c088889f084e4b5c7ef8f571d8e2c940088b35024e271a008cc510ce204ac1088ac90ce24ba4d1f80c5002234dc59b4011a0560e845714009800622547ab8ec711320e5c631855d2e1d00065ba8b6f18c2002401580010022013cc3688a30d324afcbad400181ca00ac1968019007a00040048003084e00e4003802515ae2a7443785a114aa399c84c801d15ca376497f935b004d00e60728003084e084c027986d114622944378a551cce00e2015cb6f18c2002401d800715c6000c1df80e50032002401d800700fa00f40088001084e221444a8c91005604a40cd811515962abc593814b05fa21c40338a4f22f2333c19391f703b612ec1dc913d1aea18fc4c0403b80fa006401e80110002002400180e50076011463080cf0d321a9402d8629051e0a6c79f95c51a8e077421c405b95822ce42ed8ada808b597c000403b81ca084c03e8003084e21cc52a8a4d1cce311401d80cf162201fc2d3403b8006006459283bf06ca21cc5268c45149e3144072821300fa00f40088001084e221444a87b1192200ac094819b022a2b2c589905f02960bf41068ab700ce45e44058275177e12ec24385e68057376434c8062803b02c40649a2280332dbc0018011000200f48bd801d06920ecc004804f003200ac0039759306e200c665402b800200f402780110012000c2138213072a00641a5861f00b5007601e8001009e0024008801918c2019200cc8950882324430f801c80232dbc004801900020044003803d15c6009600183bf01962632008c07d0012009400c800130da00ac0088b5515c60bfc5928a8f10e6144c39f8a4f149a0e841d1836707de0fb46678a1f188a38249ad9145212a06cc8888b6c805701f410980090006109c4378b5514aa29347338c450b4e00e493640118ec2000c1a383bf07f6263418780111e3e20ec75e8f3904c635240068205021a555405a943a804b013c00c8001007a61b4666828f242a17cc24f803b00d900665b780e5001200ac0128873149e333c5268c45175e295c503800700fa006434c803d00020114571407da18e0002015c001009e00ac1e88873188e00ac027800910e603545268d17011a01f42f7408d8b02135c40194151596258459c402b809e0094000800930da00f4952887314aa29347338c4500562d546ec8699008a64fc571403d809e002463094f716a9009610980010e5600240018427110a00f4027808d10e6293c5268c51199e287c622809b004a1a7c35286ab0d5243fc59c8a87163a13a41f885db100601cc854945311d6232c13c8931138212ec0f185e70e3606c4cae8790813721cc5278ccf18a22b1454584d71666643c59080f500e642a4a298dd126be09e4a85408d809e002401e82130002000c213839500b721cc52a8a4d1cce3114601986d2ef200ac5aa807f1bb100f602780e5007a009434c8873149a3114a7b8a4f199e61b4000805b03a20114763809b1c1229f45d28a7e80b7013c072803d004a1a644398a4d188a53dc52a8e67149e333c628986d042600040018427008a3b1c04d873f0826167c2d086eb16221d8402d875508f2613a036c0030536226c2aa8c6280b7000c21387b1192220e4094829d1f0e2efa022c003077e032c147402590e6295c5038a4d175e31145278ccf004900f6027986d01ca084c00080090006109c952887314aa29347338c4509ce00ac6ec8039af2a104a015d02d324100967e7801981722c92000c00116dd004600183fb26cd00065b080e5009e0004008800900060094003986d1b5e02a48d4886f1cc2295413290f900310096072804f00220004004986d004a2b943d9820d15ae31844518699257e60da012c04f30da0394000801100060fec18793fb26ce09044378a4f149a287c6228c113281008e05494a3088646a48554019815226d487b86170c5212cc012400180220cb40048003084e00640118b53151a2c8c4398073149e2954526969118a2333c7338947188a0004570802b1b5a2d8c6ec92ff26b61aac6899067054e00f4555849d107a) (ReplayFast.packedGroup 6 0x278c063839702f613aa028cc87230653347bc88c9138a03045e08a2b11be246c01a91a510e2293462289b91296287c5098861049601443b887bb1f92534426e845901b501466439183299a3de446489c501822f0451588df123600d48d28a13199e24ec4ac88e3134600140ff887114ae281c5268baf188a2624483886510c21dd4b2b8bc307ea0ccc028809d0ba6117483e8cd50e6a02fc111403590e22934622869f1cc2549c2e8867526f620442b7803500e100164388a57140e29346228a55128e21840ef9943000a4cfc638998b0ee22f0c443907c8087006c2ea8011105a01945aa8427105a21c45278a4d190e03046228baf299a3de48c18ae31782237c4718a2b00d22ab40378077138e1c446be8713267200e43b880430d321aa40cb8bc3042e16acaac8ac88087332cd318801008608843d7819704ba099203bc2fd01da2b2422b834707f65552037cc450d3e549c33a87712bc501a64388a4f190e53348c18f7911c6268c5e08a2b12b224ec46f8a57140e29346228a55128e333c50981df32860014cc58cff0ee20bf44e3933900d2453a032cb552eb62cdc4398a4f149a32f46438c451d1a53348c1937b00b621944398a4f199e32f47468c872306533446f871d03b20c8c2e4886111ce28bc5268c4526f6295c5038a13007602bca688771110e165202dcd17188a41a4bee402785ba5562008c01b0022000437485d516e6009c5b788712e0a293c57d831b26d22db2013c00116e6004cc3e80271daa2bea013cc650002109c0098d7d16e604440608ae321c201bc59b852d1591004600d8027003a004402d4063979a458a02dc0010baa1ba44388a4f14260c6c0608ae3190e460c5268c4514aa399c1098b6f16ea2db4b8287c5172a2bec445813d00b6473403297310a761c448bf883f100208bc5238957044208fc99c94d31ffe010a02dcb6f172a21c45278c870f8a222c09e8b752e0a2bec0608ae32306293468b8baf188a295473382130dd217542bb80b5019e032c4738bc1166e2574117883908fe053435a8f3106322b2488381c68023004400e8b7518ca2bec1d786e90036175464380c11b42460c5d08d7315c62db43d887cf00b647341c4803901b204a409d8f8d051e11b40188dab04a221a492098651591016e57d882d0036018c59b8619190e460c5d087cf1eee23244908131145e238c5e08ccf075e51c46d080c1138a284c4388d91149a296465e81d9188a235490089d11d0e0f8c4e38bc3060603b4359805a80c7321c8c18ba10f9e3ddc4648921026228bc4718bc1199e0ebca388da10182271435785c9138e0c0c076805b90e2332c5268035188a04144e785190cc5006642d88830b660974b338d088023016c01382ef003a21c452780c100222b8c1c480391f1a0a3c75695f504a2085c5984011803a2dd402d8027003603045718077151e321c7bb9183199e1ddc213882d0dd221c45268a570032311448b8b1100c62cdc30c809f0136030c444867f1192237c49693391f46308c04381d100222b22061c7cf0e5e237c6119338813703045718a132906026c471409f8c323e2c0cf83bd013e1c2204dc0771426026c4e380c313a1026e17e80ed159250840e88010811b186418781c5019901de19d851f2ccd016e00e801b0baa2db44388a4f0dd20c6a02acd17175e3fdc450953e804f2dd400e8871149e321c5098ccf01ae1ddc374801b0baa009c8c18b6f155a1f145ca81df272202348e688df0aee016c05a402790e2293c643801b004e2bec55680331ae5011e7c6885510ae16b48c6402780aa1864213882d10e229346228a55128e175455681df004e662c02383de80ab21c45278a4d188a29544a38427105a321c8c180c1142617545568ae3166e077c9c8998b008e0e2402a8f8d162250847c180af1782238c3d8895911fe03b43f284cd05b2317c0218ff100ed011e04d804680ab0e24a42805504a2660c02040d7803a1ba400d85d530fa35f4438933f149e0c6c55740cf8f9619fc6b5405b937221c45278a13149a311452a8947138a077c99f998b28422184431933900b623aa065c6af2552032a066d16f0c1d032e2e486af28ae50348a8851b26f6507423f82e11a2502e63578a4f149a321c6228f7725a2222c652841d139d02d64388a4f190e4b447bb8a551cce284c2bb97050f8a2e5433f88e71782238c4ae89cb1346168c780917f107e077c16a40b390aa57ec3d3400390e6293c65e80c1000502c657b8f27158902be4398a4f190e222c444813d2306293468b8baf188a333c50983b111be238c35292a901da02bc39b8e51064d02bec5e8ce50556076438e86bb20d2261a052ca57140e29346228a4f190e3ccc33a87b108c9028e68b8c450b921abca2b8ca720d24dec6b4405380a6010203acd17188a172403a851b2819027eb4a916e808f35ac3408871149e284c33f8c872306238c4d188e712ba24fc46f8bc1174229345d78c4514aa251c4e28ccf03be4cfc002998b10c24ce47988cff1732011c35993951995026e3e88871149e321c7bb87cf11ce257416c88e3134624fc5e087bb149a2ebc6228a55128e333c50981df000a08646388f3103f2221c5cc89d10d66578a002c1df33160b6410c8201000a0ad438b8ff1091e1ce2046c13b027a0caa03fc25b088901f60cf800880eb3114031939928ad)))) (q (q (ReplayFast.packedGroup 6 0x9201dc039032e088411f8bcd05f1007e57181670039000e001805e801f1f5438f88a3001e229a001cb75003e000c003809b15c621cc5268b55188a00ec57d801d105e2db201dc7ed1002206445186990d3e034a00fc01f16e900ce1da8a60803f00740018007006601c45aa809b084e21cc5718a4d188a20b400f977910e6293c6438f7914ae281c5268d17188a29544a3975b16222cdc5b68aad26f643b4962874111be2f0402d93ff02ba1c744ac86f90c0a074c26c92fa803f007c01d407196aa026c2528759249e000c003887315c629346228a4f190e021c3ac84a5084e0cb418783fb00c6083c06e81c31a5100ce5ba8003000e00745aa887115c601c4019809f949e29346438c45010f3de45b68ac9258a070404f88de80e3109c04d832d10e60184031ca4d188a1a7c33a86e318f501869fd83fb061e39f4917872102de0e94030928b1e5a0992019c03316aa026c630801f8d3e1f5438f8c7b1146003ed3183d310021f6c02681ed0a063fac5e683bd071d000e0018873149e333c643801f01361d6c007806316be2c1406083af1ae62e8457686750f62119c1ae835b08b60a2475685830dbe35e40bb8071305d003e00e800f000621cc5268c45149e321c65e801f013603042db8087016202b4bbc8afb105e65ca056c75b0faa343c1ad8bcc810f1d6c18780872ef22bec5aa83d31ae62e8433a87b108ce0d741ad80b6810f1d6c38f87d5249e1d3c059835d06b6129c0f58f8d00626284085400f800621cc5268c45197a293c00f809b15f60074793800f21fe618a007c0c10b6e0c3c8bd84a509a2229c1e980872b25000e00e8b750136007c0618003019a003c65b80b0801f4a94253849f001e02b43d887f701c21a7cb528a7130c502b695284a7093e003c3ad93d305d600c4070869f1951003e5e6875b0e3e1f5405981f306ba3e3400798a1015903363ad8871149a32f462280b130c61a6434f80cd083e1fda066c35d06b61d545e681d101bd000e7e980028187026c00f875b02ce21cc5278c8701862d7c5768b05061e36145d086750f62119c1ae835b04ca601420696d88187026c3ad801f254a21cc5278c8702ce030c1878d0f16aa0334253849f01aa1ec43fb8f3301c10356187875b06ba4f4cc0282eb0062628466140cd8eb60c3c4398a4f190e059c19680cd0f6261da066c873149a311452789c506ba0d6c3aa81d101be31ec34f867526f60aec25440c3b1ea2b5456f8a61105e1ec4572835b24e5007e00e82ef01361d6c20480cd003e129c24f8bcd1a1e2dd406d80d901c21fda00fc01f019a026c5ba80c301aa17aa061c3530eb621cc52684092ef20f4cbab844906b635ec2f9401f819a026c061801f16ea21cc253840905de1d6c06d87f701ae038608a857e81b70bbc3ad93d2803f2dd404d875b10e6007c20482ef01b621a43908723041e07443a280d701bf0a242f9846700ce09940708a1681b721cc5278ccf01361d440e885f300ce33fc56440cd96ea026c20492a510e629346228a4f199e1d6c25284af05de036406688690e42083c144874509a2229c45183d310020e3c42c85b12ccd036643980d780222d52066c4a50eb61d4443581d105f60c9c0339592803f0bbc04d875b068e10241fd830f01ae036406d801f094a12bc43984d1019a2d7c5be8b41026a0374390907f051239fa06eccf127621fdc08a9558803f036c06c80d707f60d1c177875b003e035411e88d3153606f40b285eb0e8e129c24f966703e6003c1c840db861e0fec1a3875b08920d741ad93831af6531cc17874d001e129c0f940d98eb61c7c3ea924f06ba0d6c25381f3001e556206bc30f07f60d1c3ad93fb2aaa41fc5148d0f06b63e043fb83bd09d63c7c1c840cd861e2d540088061067d032e52780c115c5030e38f87d506c102fe0d0851f2cce00c40da9727170d02d61fd81a10a3e0d24662408d811a0fec04e84c92c6902be0378fdc814b0fec18793fb2d860e3478f82ad08a102869cc94fb11d5027e7b88f0e813b0c3c98d81c52c75026e002805e800300041f4405980020162048c0010121023e0008168810f00042fe4077800203f2038c0011f3501be0008a5a80d3000454b406580022cb2031c001171101460008b18806b000455a4033806600e4a698233006900160028b6080873ca430d86d9008610f406e404397d666fa01fc29b01a6088410b825d00c500ee01c803309863ab2019c0430072599c1c784551799004634f80a4800b0004008800502222dcc5aa8675172a2dbc009890e800b0004008801b0baa00145ba8b5510e2293c5268c87143e31145d78b7316de014406091831ef21f1495a935b15c6222c1cb80a116da00cc074975b166e4dec057805b10c200ea019c03f052e09745e180eb1e622b22002c0010022006c2ea882d000a2dcc5ba806500022dcc57d83af16aa21c40288c8b149e293452b8cbd00661a2c376808f190e31145039201155a2b8c56491832a5a0f4c1f1830f2c922f0c65d8a8e80a31f3c025c6891ad5010e3ec80d8806b08fc0cb4005803a2dd4632804300361754008882d00ca2d5464394cd23063de447189a311be246c5e08a2b12b224ec46480c115c627146678a130bee109c4168871149a295c6228baf122e0014556803500a216ac564834707f64fecaaa8a8f2636115c04485d30096) (ReplayFast.packedGroup 6 0x2e00e800b16a900b65e08bbf090620f2005c00b00062dd421380bd16de21cc5278c871ef2295c5038a4d188a4b449ad8ac929fa3dc491280f71785008e0018b6e80170d4c0018035113e04442038a290016007c02c830f20fe5a647729383178a010439288b90a5e1a643d387b10046006c5928fdf0fbe556407d91270cf6454c44440238e4a02ba005c40702220d4c001802301524fecb75816d2c6a5b3c65996d52d4211ac0ca8179111e006c8fd8f3f00162fdc077802d044a10ea01acb55003a009e20493fb06ca009c0018b75065a02f4213886f149a087401a8c45100261b4bbb801305562c9434284a8804f000c5ba832d084e006c5aa886f149e2934622801d0182018c57193fb166e1a946df921d06322004013811b05121c94110806f08ee0a6c2c386de806b2934622975b114500c60318b5480271c7c1fd830f1792095c00987df094e085c2a9855e80270514aac400f964a2d5470c801c8007017c00e800f000610fc204400f803a20b404d872b000604440098031006a2cdc5aa800f10e900d65ab8b390cea1a6c2e48873149e32f464389c52d4a3a3427c865b0a8651ca018c05f003a000c1628408804313147cb4019949e030456f8ae515b6003e34d8134801319ec6bb400380be00240078003010a00745ba882d15f60ebc59b8b1110e636145308a4d0d02028c03a8bd880230044592400396ea003c00480030136007457d83af10e2322c65e867b24022c94022994e802319ec6c2400f96ea01b40048003105a021401a801d003221c4527805d003a026c1c28871149e321c7bb8a4d188a0084416803100220e140cc871f0faa003c0268d868063066405a851f053e02fa00cc009003a20b401c8009010a00d400e806d0006026c018809b105a21cc5278a4d190e31147bb801900232cdc5888b6d00ea4b1400840198e3e1f547c6800f00321e9c34c8525073d00c61bb80ad05de599c018819f2f32011a018c3770fee00c40f5837a808f0bbc3ad83770082011c2d68fa12e6d00d6042842700da002400186e901361cac03d814d070a01f403f807100d2014401a806510e601cc2e18a4f14ae35dcc848ccf122e19f423e91f700ae0a52026c3ff033216cc4259667009a113caac811280ff1b240cc807e80fb1b240cc86190e1101ee03d801c80af063c02b80ed125501ee042806d0012000c03d808110e6293c6288a8f27fa2c9200ccf8d0082534c173807d0fee0062040c625034202041738f612f3101ee001809b0c32054c6a191ad0bde0104a6984cb05ce01ec03e8416810b0074001809b00124b84038c82d007300e4592405790e6295c48b8a4f199e01ccc848e09064a121c13c8bc111ce24a449b818f052a078a023c7f70eb607cc38f90a4807300e4439404587520eb2015d50132cd00964398a4d188a2ebc79885ab2755002602f8b75008e0024012802b003a2db457d8b25166e0ebc686887314c2293c5268cbd0f86321ca8097ec8057009400480470006091400e8b6d15f62c941d7802b162221cc5278cbd1b0a29846288f270d1e2ba45648aeb151e012407f8d0280572bec439801d149e321c0228d72804b01b40018071013500260368365008e000c374809b0e56109c0128009003a2db45568b2500562cdc2e08d0d10e6293c52a8a4d14ae29646288c87143e251c6228d172a02245ca8892c520d22f0446f80290a1e24a448d9399014226940c78109114a2b24151808700422c4414a998b151e074c042808918de015c45d408789a618ec5478c9b183a124438c879080570074592802516da109c374802b010e2c445478871149e293452b8c89190e311448b9299258a023a042c3fb03420d24424949901de021422740258e3e1f5420d94d3004a0e247c6408f852a2f044948fa2810f091483b407f8c4a1c22036c01f00bd011e02f8b75008e000c04d801f003a01c4970806d10e2295c48b8a4f190e1754374807f16222db45478aad15f64b146b98ba10a9e473409d90b280ff5d5c5cb407187121c7c3ea8f8d099a5612036c38910e6293462280ad00da1fdc08a85fb051e1a64128986300820c3c923406d8eb60e24233869904a2228c020880105c9014e30c82450175011e02f801d0006026c023840925c200841c4805300820b9c03e94d30fee01b4bab8b970226114c22681532cce1c0c37f84a70abe09cc1d2406d80a60e2402082e700fa01b41fd830f0fee01c42d984a70572341c2f94071acce00c412780ea80a716b4128973705361fdc113839e808f000c04d804710e6032c004c2ef06ee599c15f87f7033e0e1c00440478eb60ddc38f804700fe07ca023c7d5008d00ee6c2808f034e2bca01ccde5149d00465ec94c911bd000e02f8b55000600e45ba8b55003a000c0088b2510e6026cab8978d149e321c342888d072e09f421381a718a2295c5038a4d188a333c3958f7900762cdc5b68aad010e4fec5ec8a8f00e6165c878401180be00445ba403b905a1ddca3985490a9a1bcc2ef86990b8600ea008cb550006004401ccb25003a21cc5278c87279a2bea008cb5500062c940088873084e00740d38b368023007c0018b2500222d52012c03931f21ea43d3846d099a097411f83bd00a5004604d875b10e6007452b8a07149a31145278c8705de00446d486850f62223423283970d3200ec04f83fb27f6)) (q (ReplayFast.packedGroup 6 0x296446a8a4f190e0004002800330da2becab383af1742304c573400d96ea003400e8025004245ec002400d801e002c00e8b5510e2293c6438001002d002e002801f21f2386c2c3861f01520d7cb8c8cfb001a002a00fd2a50009003e0028b75003e00848bd800e804b00044398b55251200ea010cb75003a008c0008873149a31145278c87197a4b440108ca516222bec5aa975b01564b52010c00110e6293c64392d1149a31145998af31ef23374a968006803f00045ba8871149e29346438c45002a00745aa801795f64f345924015800243e470d86990b0e4fc418781708017000c06490ea8003000402f4009a5a23de4003d35b0029000600e840906ca001401180070dd2109c0018001166e002c2e4801716ea007c56482fd004221c45568a4f14aa293421289c5138e399c4a38baf1a2e033c01e8bc10e22009494280270d5a2f0c00488430592134c10c883901922792013d2851192262c49088e3155a0bf42e48027006e0fdc6c9832f012e07e408290190cc5009e5e08aad05fa2f0c0048843059231e49548219012e46c2012c8011835008600380050812005c5ba801f1592100400580010046084c17e8b370b9221c40678b91007a293c5268c87175e345c9688bc100320e5c22f8a8f322e024ca9f8def18f23ed200cc0e318e1005e0058001166e1abc665800b00022cdc2e48023101621c45278a4d190e033c9688f7700b5002e0008b370812001401180070006370400b8ac905fa00f40058871155a293421281fb188a32947788bc31a1a0084592986d25c2009a005c0070046001400b8ac905fa00f46e08001166e1024001800b19961ae435b801900422f0c3e68032804300143e58d0d164a4b841608b1080333184a7e400b85fa370459b986d1016202400c8a8f10e6293c5268c87199e31145d7805525a23db47788bdf09662f0c1e98d0d00162c945e6822120c9005e6e084090222000459b8365000a008c003842700060cb418783fb001621c452a8a4d1cce31146658ca5114a1ae4689829d052e20e4b8d87b116da1c7c20d98210082085c08d955880172004c368639006100265cc82c9023d00062048023000e0024000800b15922dd417e8871019e15dc01e8a4f149a321c6228baf25a253f47988bc2801710047bf4001801217dc2048023000e1ba40018111048a2b245ba82fd001621c45568a55149a07ec7338c45175e3cc49d583d3007e04445ba8b6d24da00042c8400b80122b2417e811116ea17dc20480050046001c37484270426002c0148049164a0edc1da8873004a293c52a8a4d07e60fc46438e67188a28ec01a847f0059002e109800915920bf40888b75081200140118007084e000c1a986250032002cc368b6d164a0004027842e801310241b280050046001c2138003065a007c9fd8b75151e005c0048b25011a559c4388aad30da2db452a8a4d199600047338c450aee1ad441c85a70592344a004c5c30011005e9fd8a8f003e2dd4374842700522c944398073149e293452b8c87188a245c0109511006a2ab44948fa3052a031c58880890c42005a01ad2d1147654445e040318712106c02040298c324b84035805280430d1c1fd95550832027200fc083012100661a981a107764c441de8078801709140d0841507121c1c14d81a90af20102003c01d16aa007c0058007000a000c0118019022219d45648a8f013201dc0b38a4f149a1ec43da8c8b15c6314468b8b6d072e10049748961164a2cdc0218026803f2d54011801f022219d444f800b000e00144398ac9151e01dc5278a55149a295c17e87b10f9a1ed43e58c51190e399c5d78a0716da4ba47bc8599018a1c7c592812d17864dd47a492691621007e5aa8b75000e21cc5278a4d190e31147bc802325a24d6c56494fd1ee2005696d8bc2800f001c0028111002a01dc0b387b515c6559c5b64015800a000c00f8013aace0162003cb75002a001c0108b55000621cc5268c45084e0cb401880052fb62cdcbad801280432d5400a8005000e000c5ba832d084e5f6c04c8063014a0e5c645868500c22c9200acb75002a2d540018873149a31142138167065a00c40028b372eb62b8c009d8bd034e48744008013164900565ba8b55000a0cb400584270132059c0318ae307f60274b1a823305021c84264802120ca0342005c01d16aa109c05e800b002a006408880050cea008c5648aad05fa21c40b3803d149a295c6b580cf084a2b8c5d78a070f621ed45b68029166e03148158d3680531c7c24a8401196622e45e28195014e1b440bc96a123f60e2a013c0c9062d00665ba8b5500462b2455682fd10e207ec01e8a4d084a31147b8935b17861f2c02540158016005401380190129009e203834900b24fec187957d03763b941058bc51ffd00660058015080e04441a4802710e6293c52680190182345c0dd8e3915b5009e001801f022219d420383492af65bac86f82bd141a22e434c8a51294a00d200fc16715cd00560138b54801700745aa801f06ca002c08880050e56084c05e84270cea008c4398a4f14aa293452b8c87136a345c5038f771e6613e44468f4d0b321f2c01488c911c626944e0892111ba00540228b25007245ec4b88b090d36062ca05404590e6293c4e28c510b865a4458185df271e117429040398e56175430f91b512e22c4201ad18715ad) (q (ReplayFast.packedGroup 4 0x33c6458c7122da00f4527867503a2019c6438b551742654c98a91f90f622db459b871f21421d3c0998018800f001c02f4009801600040088110800f0074000800500261022000c05f16ea000400e800b159232dc793400196ea0074004800710e2008c0008a4f149a32f464392d115f62c9459b8a3b0055001e00480010046001c4388a4f14aa293452c8cbd190e399c62288d525a22bec5928aad24020ebc7438a3b006a0b4ca07847f2e59001e43882130046002400d872b000e00045278c87199e03049688afb164a2b8c1d78a3b2a26022c02488e3151e0c0449a81e31f61002600e85d5000e1ba40008009001a002c1d7802310e2293c52c8c8711aa4b446b98ba10a9e2cdca7080b90ad1003600480050e56000c1098871149e293452c8cbd190e311446a800b075e35cc5d08e870a9e48041f18b6f25a22cdca538b99178624cc01e919f1f05002e0008afa80130004002800700061864004800b254a08acb54802f03ea46fa004c0070c320004002800325c208ac43896a9149a00bc62281f5002a46fa003c05f003a000c5ba800100122dbc4388a4f149a32f46438c4525a2618c0588f790d56001ca7e8cdd1575002600e800d10e629346228b7502ce003c4528ccb16aa05840008873149a31145278c870046002466e8afa801f) (ReplayFast.packedGroup 0 0x2f801d00120074000800715920bf4011800b075e0014088800310e6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307645 : (runProg 6 (evenMask 217) (s2307645,get4 s2307645 0) p2307645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  intro h28 h44 h51 h52 h58 h59 h61 h64 h90 h105 h110 h115 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u26 := (R (R (R Z4057 u51 51) u90 90) u115 115)
  have good : Claims4 f s2307645 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z924 u3 3) u51 51),Z3759,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1564,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R (R Z3102 u122 122) u123 123),(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,⟨(R u70 Z1086 70),Z4019,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1698,Z2339⟩,⟨⟨Z596,Z3417,Z596,Z596⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4099,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1842,Z2470⟩,⟨⟨Z749,Z3601,Z749,Z749⟩,⟨Z1460,Z4163,Z1460,Z1460⟩,(R u71 Z1997 71),Z2707⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2847,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z979,Z3805,Z979,Z979⟩,Z1584,Z2254⟩,⟨⟨Z503,Z3231,Z503,Z503⟩,⟨(R u7 Z1122 7),Z4036,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1730,Z2386⟩,⟨⟨(R Z628 u69 69),Z3446,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u26 Z1286 26),Z4115,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R Z1875 u5 5),(R u121 Z2522 121)⟩,⟨⟨Z784,Z3633,Z784,Z784⟩,(R u26 Z1486 26),Z2028,Z2739⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2886,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1004,Z3835,Z1004,Z1004⟩,Z1621,Z2270⟩,⟨⟨Z529,Z3320,Z529,Z529⟩,⟨Z1158,Z4067,Z1158,Z1158⟩,(R (R Z1772 u3 3) u51 51),Z2411⟩,⟨⟨(R u70 Z664 70),Z3508,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1372 u123 123),Z4131,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1914 6),Z2570⟩,⟨⟨(R u65 Z826 65),Z3670,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1516,(R u57 Z2067 57),Z2761⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u57 Z2926 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1051 u69 69),Z3874,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),(R Z2301 u61 61)⟩,⟨⟨Z565,Z3373,Z565,Z565⟩,⟨Z1193,Z4083,Z1193,Z1193⟩,(R (R Z1823 u44 44) u52 52),Z2431⟩,⟨⟨(R u7 Z706 7),Z3564,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1425 u90 90),(R (R Z4147 u51 51) u115 115),(R Z1425 u90 90),(R Z1425 u90 90)⟩,Z1958,Z2689⟩,⟨⟨(R u26 Z863 26),Z3718,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1541,(R (R Z2140 u44 44) u58 58),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2814,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3763,Z935,Z935⟩,Z1569,Z2201⟩,⟨⟨Z474,(R (R (R Z3179 u58 58) u61 61) u64 64),Z474,Z474⟩,⟨(R u70 Z1095 70),Z4023,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1705,Z2343⟩,⟨⟨(R Z604 u5 5),Z3425,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1232 57),Z4103,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1848,(R (R Z2484 u110 110) u128 128)⟩,⟨⟨Z758,Z3608,Z758,Z758⟩,⟨Z1468,Z4167,Z1468,Z1468⟩,(R u71 Z2003 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z2857 u115 115),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z986,Z3818,Z986,Z986⟩,Z1590,Z2258⟩,⟨⟨Z510,(R (R Z3235 u61 61) u64 64),Z510,Z510⟩,⟨(R u7 Z1129 7),Z4040,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1741 u66 66),Z2390⟩,⟨⟨Z633,Z3470,Z633,Z633⟩,⟨(R (R u26 Z1294 26) u58 58),Z4119,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,Z1884,(R Z2537 u115 115)⟩,⟨⟨(R Z790 u72 72),Z3644,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1491,Z2042,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2892,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1022,Z3841,Z1022,Z1022⟩,Z1630,Z2275⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3327,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1170,(R (R Z4071 u51 51) u115 115),Z1170,Z1170⟩,Z1783,Z2415⟩,⟨⟨(R u70 Z676 70),Z3515,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1407,Z4135,Z1407,Z1407⟩,(R u6 Z1921 6),Z2579⟩,⟨⟨(R u65 Z834 65),Z3689,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1528 u90 90),(R u57 Z2076 57),Z2766⟩⟩,⟨⟨⟨(R u26 Z424 26),(R u121 Z2943 121),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R Z1056 u69 69),Z3878,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1661,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z569,Z3380,Z569,Z569⟩,⟨Z1200,Z4087,Z1200,Z1200⟩,Z1827,Z2435⟩,⟨⟨(R u71 Z720 71),Z3570,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1431,Z4151,Z1431,Z1431⟩,(R u7 Z1968 7),Z2693⟩,⟨⟨Z878,Z3733,Z878,Z878⟩,Z1546,Z2158,Z2791⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z2829 u51 51),Z141,Z141⟩,⟨(R (R Z950 u67 67) u115 115),Z3775,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1573,(R Z2218 u105 105)⟩,⟨⟨Z481,(R (R Z3183 u58 58) u61 61),Z481,Z481⟩,⟨(R u70 Z1102 70),Z4027,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1716 u2 2),Z2351⟩,⟨⟨Z612,Z3433,Z612,Z612⟩,⟨(R u121 Z1257 121),(R (R Z4107 u51 51) u115 115),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1852,Z2488⟩,⟨⟨Z766,Z3615,Z766,Z766⟩,(R Z1478 u125 125),Z2013,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2863,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z995,Z3825,Z995,Z995⟩,(R (R Z1609 u28 28) u64 64),Z2262⟩,⟨⟨Z519,(R (R (R Z3258 u123 123) u125 125) u128 128),Z519,Z519⟩,⟨(R u71 Z1144 71),Z4044,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1745 u66 66),Z2395⟩,⟨⟨(R u6 Z642 6),Z3488,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1345 u28 28) u59 59),Z4123,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,Z1892,Z2551⟩,⟨⟨(R u1 Z798 1),Z3653,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1496,Z2049,Z2753⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2901,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1034,Z3860,Z1034,Z1034⟩,(R Z1637 u128 128),Z2280⟩,⟨⟨Z556,Z3335,Z556,Z556⟩,⟨Z1178,Z4075,Z1178,Z1178⟩,(R (R Z1798 u67 67) u115 115),Z2420⟩,⟨⟨(R u7 Z691 7),Z3522,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1411,Z4139,Z1411,Z1411⟩,Z1926,(R Z2591 u122 122)⟩,⟨⟨Z845,Z3703,Z845,Z845⟩,(R Z1533 u90 90),(R u57 Z2083 57),Z2771⟩⟩,⟨⟨⟨Z434,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z434,Z434⟩,⟨(R u6 Z1067 6),Z3882,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),Z2330⟩,⟨⟨Z575,Z3386,Z575,Z575⟩,⟨(R Z1210 u72 72),Z4091,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1834,Z2450⟩,⟨⟨(R u71 Z727 71),Z3578,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1440,(R (R Z4155 u51 51) u115 115),Z1440,Z1440⟩,(R u7 Z1976 7),(R Z2697 u115 115)⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z3742,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,Z1552,(R (R Z2167 u105 105) u122 122),Z2796⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2836,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R (R Z973 u28 28) u52 52),Z3782,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1579,Z2250⟩,⟨⟨Z493,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),Z493,Z493⟩,⟨(R u7 Z1113 7),Z4031,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1722,Z2382⟩,⟨⟨Z619,Z3439,Z619,Z619⟩,⟨(R Z1263 u90 90),Z4111,(R Z1263 u90 90),(R Z1263 u90 90)⟩,Z1863,(R u57 Z2505 57)⟩,⟨⟨Z775,Z3619,Z775,Z775⟩,(R u26 Z1482 26),Z2019,Z2732⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z2881 u52 52) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1000,Z3829,Z1000,Z1000⟩,Z1614,Z2266⟩,⟨⟨(R Z525 u67 67),(R (R Z3263 u123 123) u125 125),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u71 Z1152 71),Z4063,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1751,Z2401⟩,⟨⟨(R u6 Z650 6),Z3498,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1359,Z4127,Z1359,Z1359⟩,(R Z1902 u69 69),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z808 1),Z3661,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1505,(R Z2060 u72 72),Z2757⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2908,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z3864,Z1041,Z1041⟩,(R u1 Z1644 1),Z2294⟩,⟨⟨Z561,Z3351,Z561,Z561⟩,⟨(R Z1187 u8 8),Z4079,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1806,Z2425⟩,⟨⟨(R u7 Z700 7),Z3546,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1421,Z4143,Z1421,Z1421⟩,(R u70 Z1944 70),Z2685⟩,⟨⟨(R u26 Z854 26),Z3712,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1537,Z2124,Z2782⟩⟩,⟨⟨⟨Z448,Z3098,Z448,Z448⟩,⟨(R u6 Z1074 6),Z3886,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,Z2334⟩,⟨⟨Z579,Z3410,Z579,Z579⟩,⟨(R Z1215 u72 72),Z4095,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1838,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z735,Z3593,Z735,Z735⟩,⟨(R Z1454 u61 61),Z4159,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u71 Z1988 71),Z2701⟩,⟨⟨Z900,Z3754,Z900,Z900⟩,Z1560,Z2183,Z2802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2808,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z3760,Z925,Z925⟩,Z1565,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R (R Z471 u66 66) u90 90),(R (R Z3104 u122 122) u128 128),(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,⟨(R u70 Z1089 70),Z4020,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1699,Z2340⟩,⟨⟨Z599,Z3418,Z599,Z599⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4100,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1844,Z2479⟩,⟨⟨Z751,Z3602,Z751,Z751⟩,⟨Z1462,Z4164,Z1462,Z1462⟩,(R u71 Z1999 71),Z2710⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2853 u115 115),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z3806,Z981,Z981⟩,Z1585,Z2255⟩,⟨⟨Z504,(R (R (R Z3232 u59 59) u61 61) u64 64),Z504,Z504⟩,⟨(R u7 Z1124 7),Z4037,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1731,Z2387⟩,⟨⟨(R Z630 u69 69),Z3462,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R (R u26 Z1291 26) u28 28) u58 58),Z4116,(R (R (R u26 Z1291 26) u28 28) u58 58),(R (R (R u26 Z1291 26) u28 28) u58 58)⟩,Z1880,(R u121 Z2523 121)⟩,⟨⟨(R Z786 u72 72),Z3635,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u26 Z1487 26),(R Z2033 u8 8),Z2742⟩⟩,⟨⟨⟨Z368,Z2888,Z368,Z368⟩,⟨Z1013,Z3837,Z1013,Z1013⟩,Z1624,Z2271⟩,⟨⟨Z532,Z3321,Z532,Z532⟩,⟨Z1163,Z4068,Z1163,Z1163⟩,Z1773,Z2412⟩,⟨⟨(R u70 Z667 70),Z3509,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1373 u123 123),Z4132,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1915 6),Z2573⟩,⟨⟨(R u65 Z828 65),Z3671,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1517,(R u57 Z2070 57),Z2762⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u57 Z2927 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1053 u69 69),Z3875,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1655 1),(R Z2302 u61 61)⟩,⟨⟨Z566,Z3375,Z566,Z566⟩,⟨Z1194,(R (R Z4084 u51 51) u115 115),Z1194,Z1194⟩,(R (R Z1824 u44 44) u52 52),Z2432⟩,⟨⟨Z709,Z3566,Z709,Z709⟩,⟨(R Z1427 u90 90),Z4148,(R Z1427 u90 90),(R Z1427 u90 90)⟩,(R u7 Z1962 7),Z2690⟩,⟨⟨(R Z868 u2 2),Z3719,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1543,(R (R Z2141 u44 44) u58 58),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2815,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z947 u67 67) u115 115),Z3764,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1570,Z2203⟩,⟨⟨Z477,(R (R (R Z3180 u58 58) u61 61) u64 64),Z477,Z477⟩,⟨(R u70 Z1097 70),Z4024,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1707,Z2345⟩,⟨⟨Z607,Z3427,Z607,Z607⟩,⟨(R u57 Z1234 57),Z4104,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1849,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨(R Z760 u8 8),Z3610,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1471,(R u71 Z2004 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2858 u115 115),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z987,Z3820,Z987,Z987⟩,Z1595,Z2259⟩,⟨⟨Z512,(R (R Z3236 u59 59) u64 64),Z512,Z512⟩,⟨(R u7 Z1130 7),Z4041,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1742 u66 66),Z2392⟩,⟨⟨(R u6 Z635 6),Z3471,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R (R u26 Z1295 26) u28 28) u58 58),Z4120,(R (R (R u26 Z1295 26) u28 28) u58 58),(R (R (R u26 Z1295 26) u28 28) u58 58)⟩,Z1886,Z2541⟩,⟨⟨(R Z791 u72 72),Z3645,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u26 Z1492 26),Z2043,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2895,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1025 u5 5),Z3854,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1634,Z2276⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3328,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1172,Z4072,Z1172,Z1172⟩,(R (R Z1795 u67 67) u115 115),Z2416⟩,⟨⟨(R Z682 u110 110),Z3517,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1408,Z4136,Z1408,Z1408⟩,(R u6 Z1923 6),Z2583⟩,⟨⟨(R u65 Z835 65),Z3690,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1529 u90 90),(R u57 Z2078 57),Z2767⟩⟩,⟨⟨⟨Z425,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z425,Z425⟩,⟨Z1057,Z3879,Z1057,Z1057⟩,(R u65 Z1670 65),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z570,Z3382,Z570,Z570⟩,⟨Z1202,Z4088,Z1202,Z1202⟩,Z1828,Z2437⟩,⟨⟨(R u71 Z721 71),Z3572,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1433,Z4152,Z1433,Z1433⟩,(R u7 Z1971 7),(R Z2694 u115 115)⟩,⟨⟨Z884,Z3735,Z884,Z884⟩,Z1547,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2792⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z2832 u51 51),Z161,Z161⟩,⟨Z951,Z3776,Z951,Z951⟩,Z1575,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z484,(R (R Z3184 u58 58) u64 64),Z484,Z484⟩,⟨(R u70 Z1103 70),Z4028,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1718 u2 2),Z2353⟩,⟨⟨Z613,Z3434,Z613,Z613⟩,⟨(R u121 Z1258 121),Z4108,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1857,(R u57 Z2493 57)⟩,⟨⟨Z768,Z3616,Z768,Z768⟩,(R Z1479 u125 125),Z2014,Z2727⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2869,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z996,Z3826,Z996,Z996⟩,(R (R Z1610 u28 28) u64 64),Z2263⟩,⟨⟨(R Z521 u67 67),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1146 71),Z4045,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,Z2396⟩,⟨⟨(R u6 Z644 6),Z3489,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1346 u28 28) u59 59),Z4124,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,Z1895,Z2560⟩,⟨⟨(R u1 Z802 1),Z3654,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1497,Z2051,Z2754⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2904,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1035,Z3861,Z1035,Z1035⟩,(R Z1638 u128 128),Z2283⟩,⟨⟨Z557,Z3337,Z557,Z557⟩,⟨Z1181,Z4076,Z1181,Z1181⟩,Z1799,Z2421⟩,⟨⟨(R u7 Z694 7),Z3524,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1418,Z4140,Z1418,Z1418⟩,(R u70 Z1935 70),(R Z2592 u122 122)⟩,⟨⟨(R u26 Z847 26),Z3707,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1534,Z2086,Z2776⟩⟩,⟨⟨⟨(R u26 Z437 26),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u6 Z1069 6),Z3883,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1682 65),Z2331⟩,⟨⟨Z576,Z3388,Z576,Z576⟩,⟨(R Z1212 u72 72),Z4092,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1835,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3579,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1450 u61 61),(R (R Z4156 u51 51) u115 115),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u7 Z1977 7),(R Z2698 u115 115)⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z3743,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,Z1553,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2797⟩⟩⟩,⟨⟨⟨⟨Z187,Z2840,Z187,Z187⟩,⟨(R (R Z975 u28 28) u52 52),Z3783,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1581,Z2251⟩,⟨⟨(R Z495 u3 3),(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1116 7),Z4033,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,Z2383⟩,⟨⟨Z622,Z3441,Z622,Z622⟩,⟨(R u26 Z1274 26),Z4112,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1866,(R u57 Z2506 57)⟩,⟨⟨Z777,Z3620,Z777,Z777⟩,Z1483,Z2022,Z2733⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z2883 u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z3830,Z1001,Z1001⟩,Z1616,Z2267⟩,⟨⟨(R Z526 u67 67),Z3317,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1153 71),Z4064,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1757,Z2404⟩,⟨⟨(R u6 Z651 6),Z3500,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1365,Z4128,Z1365,Z1365⟩,Z1905,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z811 1),Z3663,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,(R Z2061 u72 72),Z2758⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z2909 u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z3866,Z1043,Z1043⟩,(R u1 Z1647 1),(R Z2297 u61 61)⟩,⟨⟨Z562,Z3352,Z562,Z562⟩,⟨(R Z1189 u8 8),Z4080,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1812,Z2427⟩,⟨⟨(R u7 Z701 7),Z3547,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1422 u90 90),Z4144,(R Z1422 u90 90),(R Z1422 u90 90)⟩,(R u70 Z1947 70),Z2686⟩,⟨⟨(R u26 Z856 26),Z3713,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1538,Z2126,Z2783⟩⟩,⟨⟨⟨Z451,(R (R (R Z3099 u122 122) u123 123) u128 128),Z451,Z451⟩,⟨(R u6 Z1076 6),Z4015,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1694,Z2335⟩,⟨⟨Z580,Z3412,Z580,Z580⟩,⟨Z1216,(R (R Z4096 u51 51) u115 115),Z1216,Z1216⟩,Z1839,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z739,Z3595,Z739,Z739⟩,⟨Z1456,Z4160,Z1456,Z1456⟩,(R u71 Z1991 71),Z2703⟩,⟨⟨Z903,Z3756,Z903,Z903⟩,Z1561,Z2185,Z2803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2809,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z3761,Z926,Z926⟩,Z1566,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R (R Z472 u66 66) u90 90),Z3158,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,⟨(R u70 Z1091 70),Z4021,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1701,Z2341⟩,⟨⟨(R Z601 u5 5),Z3422,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1229 57),Z4101,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1846,(R (R Z2482 u110 110) u128 128)⟩,⟨⟨Z752,Z3603,Z752,Z752⟩,⟨Z1465,Z4165,Z1465,Z1465⟩,(R u71 Z2000 71),Z2712⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2854 u115 115),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z983,Z3816,Z983,Z983⟩,Z1586,Z2256⟩,⟨⟨Z506,(R (R (R Z3233 u59 59) u61 61) u64 64),Z506,Z506⟩,⟨(R u7 Z1126 7),Z4038,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1733,Z2388⟩,⟨⟨(R Z631 u69 69),Z3467,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R (R u26 Z1292 26) u28 28) u58 58),(R (R Z4117 u51 51) u115 115),(R (R (R u26 Z1292 26) u28 28) u58 58),(R (R (R u26 Z1292 26) u28 28) u58 58)⟩,Z1881,(R u121 Z2531 121)⟩,⟨⟨(R Z787 u72 72),Z3641,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u26 Z1488 26),(R Z2034 u8 8),Z2745⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2889,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1015,Z3839,Z1015,Z1015⟩,Z1625,Z2273⟩,⟨⟨Z538,Z3323,Z538,Z538⟩,⟨Z1164,Z4069,Z1164,Z1164⟩,Z1774,Z2413⟩,⟨⟨(R u70 Z670 70),Z3510,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1374 u123 123),Z4133,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1918 6),Z2574⟩,⟨⟨(R u65 Z830 65),Z3684,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,(R u57 Z2072 57),Z2764⟩⟩,⟨⟨⟨(R Z417 u105 105),(R u57 Z2928 57),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1054 u69 69),Z3876,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1656 1),Z2317⟩,⟨⟨Z567,Z3376,Z567,Z567⟩,⟨Z1196,Z4085,Z1196,Z1196⟩,(R (R Z1825 u44 44) u52 52),Z2433⟩,⟨⟨(R u71 Z714 71),Z3568,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1428,Z4149,Z1428,Z1428⟩,(R u7 Z1965 7),Z2691⟩,⟨⟨Z872,Z3722,Z872,Z872⟩,Z1544,(R Z2142 u58 58),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2820,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z948 u67 67) u115 115),Z3767,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1571,Z2214⟩,⟨⟨Z478,(R (R (R Z3181 u58 58) u61 61) u64 64),Z478,Z478⟩,⟨(R u70 Z1099 70),Z4025,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1710,Z2346⟩,⟨⟨Z609,Z3430,Z609,Z609⟩,⟨(R u57 Z1235 57),Z4105,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1850,(R Z2486 u128 128)⟩,⟨⟨(R Z761 u8 8),Z3613,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1476 u125 125),Z2005,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2859,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z3823,Z990,Z990⟩,Z1601,Z2260⟩,⟨⟨Z513,(R (R Z3237 u59 59) u61 61),Z513,Z513⟩,⟨(R u71 Z1139 71),(R (R Z4042 u51 51) u115 115),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1743 u66 66),Z2393⟩,⟨⟨(R u6 Z638 6),Z3472,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1322,Z4121,Z1322,Z1322⟩,Z1889,Z2547⟩,⟨⟨Z792,Z3651,Z792,Z792⟩,(R u26 Z1493 26),Z2045,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2897,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1027 u5 5),Z3858,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1635 u128 128),Z2277⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3331,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1174,Z4073,Z1174,Z1174⟩,(R (R Z1796 u67 67) u115 115),Z2418⟩,⟨⟨Z686,Z3519,Z686,Z686⟩,⟨Z1409,Z4137,Z1409,Z1409⟩,(R u6 Z1924 6),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z837 65),Z3696,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1530 u90 90),(R u57 Z2080 57),Z2768⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3052,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u6 Z1063 6),Z3880,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z572,Z3384,Z572,Z572⟩,⟨Z1204,Z4089,Z1204,Z1204⟩,Z1830,Z2439⟩,⟨⟨(R u71 Z723 71),Z3574,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1434,(R (R Z4153 u51 51) u115 115),Z1434,Z1434⟩,(R u7 Z1973 7),(R Z2695 u115 115)⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3737,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1549,(R (R Z2165 u105 105) u110 110),Z2793⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2834,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z952,Z3778,Z952,Z952⟩,Z1576,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z487,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),Z487,Z487⟩,⟨Z1105,Z4029,Z1105,Z1105⟩,Z1720,Z2354⟩,⟨⟨Z616,Z3436,Z616,Z616⟩,⟨(R u121 Z1260 121),Z4109,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1858,(R u57 Z2496 57)⟩,⟨⟨Z771,Z3617,Z771,Z771⟩,(R Z1480 u125 125),Z2016,Z2729⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2875,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3827,Z998,Z998⟩,(R (R Z1612 u28 28) u64 64),Z2264⟩,⟨⟨(R Z522 u67 67),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1148 71),Z4046,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1747,Z2398⟩,⟨⟨(R u6 Z647 6),Z3491,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1347 u28 28) u59 59),Z4125,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R Z1900 u69 69),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z804 1),Z3656,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1499 26),Z2054,Z2755⟩⟩,⟨⟨⟨(R u1 Z386 1),(R Z2906 u128 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1037,Z3862,Z1037,Z1037⟩,(R Z1639 u128 128),Z2287⟩,⟨⟨Z559,Z3339,Z559,Z559⟩,⟨(R Z1184 u8 8),Z4077,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1800,Z2422⟩,⟨⟨(R u7 Z695 7),Z3534,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1419,(R (R Z4141 u51 51) u115 115),Z1419,Z1419⟩,(R u70 Z1938 70),(R Z2593 u122 122)⟩,⟨⟨Z849,Z3708,Z849,Z849⟩,Z1535,Z2117,Z2780⟩⟩,⟨⟨⟨(R u26 Z440 26),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u6 Z1071 6),Z3884,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1685 65),Z2332⟩,⟨⟨Z577,Z3390,Z577,Z577⟩,⟨(R Z1213 u72 72),Z4093,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1836,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3589,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1451 u61 61),(R (R Z4157 u51 51) u115 115),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u7 Z1978 7),Z2699⟩,⟨⟨Z898,Z3746,Z898,Z898⟩,Z1555,(R (R Z2169 u110 110) u122 122),Z2800⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2841,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R (R Z976 u28 28) u52 52),Z3801,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1582,Z2252⟩,⟨⟨(R Z496 u3 3),(R (R (R Z3210 u110 110) u122 122) u128 128),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,Z2384⟩,⟨⟨Z625,Z3443,Z625,Z625⟩,⟨(R u26 Z1275 26),Z4113,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1869,(R Z2511 u51 51)⟩,⟨⟨Z778,Z3623,Z778,Z778⟩,Z1484,Z2023,Z2736⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z2884 u52 52) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z3831,Z1002,Z1002⟩,Z1618,Z2268⟩,⟨⟨Z527,Z3318,Z527,Z527⟩,⟨(R u71 Z1155 71),Z4065,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1769 u3 3) u51 51),Z2409⟩,⟨⟨(R u6 Z653 6),Z3501,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1370 u123 123),Z4129,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1909 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u65 Z821 65),Z3665,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,(R Z2062 u72 72),Z2759⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z2910 u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1045,Z3868,Z1045,Z1045⟩,(R u1 Z1649 1),(R Z2299 u61 61)⟩,⟨⟨Z563,Z3353,Z563,Z563⟩,⟨Z1190,Z4081,Z1190,Z1190⟩,(R (R Z1820 u44 44) u52 52),Z2429⟩,⟨⟨(R u7 Z703 7),Z3550,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1423 u90 90),Z4145,(R Z1423 u90 90),(R Z1423 u90 90)⟩,(R u70 Z1950 70),Z2687⟩,⟨⟨Z858,Z3715,Z858,Z858⟩,Z1539,Z2135,Z2784⟩⟩,⟨⟨⟨Z454,(R (R (R Z3100 u122 122) u123 123) u128 128),Z454,Z454⟩,⟨(R u6 Z1077 6),Z4017,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1695,Z2336⟩,⟨⟨Z584,Z3413,Z584,Z584⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4097,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,Z1840,Z2466⟩,⟨⟨Z745,Z3596,Z745,Z745⟩,⟨Z1457,Z4161,Z1457,Z1457⟩,(R u71 Z1993 71),Z2704⟩,⟨⟨Z909,Z3757,Z909,Z909⟩,Z1562,Z2188,Z2804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2810,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z929,Z3762,Z929,Z929⟩,Z1567,(R Z2196 u59 59)⟩,⟨⟨(R (R Z473 u66 66) u90 90),Z3178,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,⟨(R u70 Z1093 70),Z4022,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1704,Z2342⟩,⟨⟨(R Z602 u5 5),Z3424,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1231 57),Z4102,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1847,(R Z2483 u110 110)⟩,⟨⟨Z755,Z3606,Z755,Z755⟩,⟨Z1466,Z4166,Z1466,Z1466⟩,(R u71 Z2002 71),Z2713⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2855 u115 115),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z984,Z3817,Z984,Z984⟩,Z1587,Z2257⟩,⟨⟨Z507,(R (R (R Z3234 u59 59) u61 61) u64 64),Z507,Z507⟩,⟨(R u7 Z1127 7),Z4039,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1736,Z2389⟩,⟨⟨(R Z632 u69 69),Z3469,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R (R u26 Z1293 26) u28 28) u58 58),Z4118,(R (R (R u26 Z1293 26) u28 28) u58 58),(R (R (R u26 Z1293 26) u28 28) u58 58)⟩,Z1883,(R u121 Z2532 121)⟩,⟨⟨(R Z789 u72 72),Z3642,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1490,Z2038,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2891,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1019,Z3840,Z1019,Z1019⟩,Z1627,Z2274⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3325,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1168,Z4070,Z1168,Z1168⟩,Z1777,Z2414⟩,⟨⟨(R u70 Z673 70),Z3512,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1406,(R (R Z4134 u51 51) u115 115),Z1406,Z1406⟩,(R u6 Z1920 6),Z2577⟩,⟨⟨(R u65 Z832 65),Z3688,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1523,(R u57 Z2074 57),Z2765⟩⟩,⟨⟨⟨Z421,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z421,Z421⟩,⟨(R Z1055 u69 69),Z3877,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1659 1),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z568,Z3378,Z568,Z568⟩,⟨Z1198,Z4086,Z1198,Z1198⟩,Z1826,Z2434⟩,⟨⟨(R u71 Z717 71),Z3569,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1430,Z4150,Z1430,Z1430⟩,(R u7 Z1967 7),Z2692⟩,⟨⟨Z875,Z3724,Z875,Z875⟩,Z1545,(R (R Z2143 u44 44) u58 58),Z2790⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2821,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z949 u67 67) u115 115),Z3769,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1572,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z480,(R (R Z3182 u61 61) u64 64),Z480,Z480⟩,⟨(R u70 Z1100 70),(R (R Z4026 u51 51) u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1715 u2 2),Z2348⟩,⟨⟨Z610,Z3432,Z610,Z610⟩,⟨(R u121 Z1255 121),Z4106,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1851,(R (R Z2487 u110 110) u128 128)⟩,⟨⟨(R Z763 u8 8),Z3614,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1477 u125 125),Z2011,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2862,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z3824,Z992,Z992⟩,(R Z1608 u28 28),Z2261⟩,⟨⟨Z516,Z3257,Z516,Z516⟩,⟨(R u71 Z1142 71),Z4043,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1744 u66 66),Z2394⟩,⟨⟨(R u6 Z641 6),Z3473,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1344 u28 28) u59 59),Z4122,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,Z1890,Z2548⟩,⟨⟨(R u1 Z795 1),Z3652,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1494 26),Z2048,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2898,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1032,Z3859,Z1032,Z1032⟩,(R Z1636 u128 128),Z2278⟩,⟨⟨Z554,Z3333,Z554,Z554⟩,⟨Z1176,Z4074,Z1176,Z1176⟩,(R (R Z1797 u67 67) u115 115),Z2419⟩,⟨⟨(R u7 Z688 7),Z3521,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1410,Z4138,Z1410,Z1410⟩,(R u6 Z1925 6),(R Z2589 u122 122)⟩,⟨⟨Z840,Z3697,Z840,Z840⟩,(R Z1532 u90 90),(R u57 Z2081 57),Z2770⟩⟩,⟨⟨⟨(R u26 Z433 26),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u6 Z1065 6),Z3881,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1676 65),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z574,Z3385,Z574,Z574⟩,⟨Z1207,Z4090,Z1207,Z1207⟩,Z1833,Z2444⟩,⟨⟨(R u71 Z726 71),Z3575,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1439,(R (R Z4154 u51 51) u115 115),Z1439,Z1439⟩,(R u7 Z1974 7),(R Z2696 u115 115)⟩,⟨⟨(R (R Z895 u66 66) u90 90),Z3739,(R (R Z895 u66 66) u90 90),(R (R Z895 u66 66) u90 90)⟩,Z1550,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2794⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2835,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z972 u28 28),Z3780,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1578,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z490,(R (R (R Z3206 u122 122) u125 125) u128 128),Z490,Z490⟩,⟨Z1110,Z4030,Z1110,Z1110⟩,Z1721,Z2355⟩,⟨⟨Z618,Z3437,Z618,Z618⟩,⟨(R u121 Z1261 121),Z4110,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1860,(R u57 Z2497 57)⟩,⟨⟨Z772,Z3618,Z772,Z772⟩,Z1481,Z2017,Z2730⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z2880 u52 52) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z3828,Z999,Z999⟩,(R (R Z1613 u28 28) u64 64),Z2265⟩,⟨⟨(R Z524 u67 67),(R (R Z3261 u125 125) u128 128),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1150 71),Z4047,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1748,Z2399⟩,⟨⟨(R u6 Z648 6),Z3495,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1351,(R (R Z4126 u51 51) u115 115),Z1351,Z1351⟩,(R Z1901 u69 69),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z806 1),Z3658,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u26 Z1500 26),(R Z2059 u72 72),Z2756⟩⟩,⟨⟨⟨Z391,(R Z2907 u128 128),Z391,Z391⟩,⟨Z1039,Z3863,Z1039,Z1039⟩,Z1640,Z2289⟩,⟨⟨Z560,Z3341,Z560,Z560⟩,⟨(R Z1186 u8 8),Z4078,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1803,Z2424⟩,⟨⟨(R u7 Z697 7),Z3545,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1420,Z4142,Z1420,Z1420⟩,(R u70 Z1941 70),Z2684⟩,⟨⟨(R u26 Z850 26),Z3710,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1536,Z2122,Z2781⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1073 6),Z3885,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1687 u105 105),Z2333⟩,⟨⟨Z578,Z3408,Z578,Z578⟩,⟨(R Z1214 u72 72),Z4094,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1837,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z732 71),Z3591,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1453 u61 61),Z4158,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z1979,Z2700⟩,⟨⟨Z899,Z3749,Z899,Z899⟩,Z1558,Z2170,Z2801⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2846,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R (R Z977 u28 28) u52 52),Z3803,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1583,Z2253⟩,⟨⟨(R Z500 u3 3),Z3211,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1120 7),Z4035,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,Z2385⟩,⟨⟨(R Z627 u69 69),Z3445,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u26 Z1277 26),Z4114,(R u26 Z1277 26),(R u26 Z1277 26)⟩,(R Z1874 u5 5),(R u121 Z2519 121)⟩,⟨⟨Z781,Z3632,Z781,Z781⟩,Z1485,Z2025,Z2738⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z2885 u52 52) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z3833,Z1003,Z1003⟩,Z1619,Z2269⟩,⟨⟨Z528,Z3319,Z528,Z528⟩,⟨(R u71 Z1156 71),Z4066,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1771 u3 3) u51 51),Z2410⟩,⟨⟨(R u70 Z661 70),Z3505,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1371 u123 123),Z4130,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u6 Z1912 6),Z2568⟩,⟨⟨(R u65 Z824 65),Z3668,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,(R Z2063 u72 72),Z2760⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z2911 u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1048,Z3873,Z1048,Z1048⟩,(R u1 Z1650 1),(R Z2300 u61 61)⟩,⟨⟨Z564,Z3372,Z564,Z564⟩,⟨Z1191,Z4082,Z1191,Z1191⟩,(R Z1821 u44 44),Z2430⟩,⟨⟨(R u7 Z704 7),Z3563,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1424 u90 90),Z4146,(R Z1424 u90 90),(R Z1424 u90 90)⟩,(R Z1952 u110 110),Z2688⟩,⟨⟨(R u26 Z860 26),Z3716,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1540,(R (R Z2138 u44 44) u58 58),Z2785⟩⟩,⟨⟨⟨Z460,(R (R (R Z3101 u122 122) u123 123) u128 128),Z460,Z460⟩,⟨Z1079,Z4018,Z1079,Z1079⟩,Z1696,Z2337⟩,⟨⟨Z590,Z3415,Z590,Z590⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4098,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z1841,Z2468⟩,⟨⟨Z746,Z3598,Z746,Z746⟩,⟨Z1459,Z4162,Z1459,Z1459⟩,(R u71 Z1994 71),Z2706⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z3758,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1563,(R (R Z2191 u44 44) u59 59),Z2805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307645 ok2307645)
