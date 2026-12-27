import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419117745) (lf 286739) (lf 286739)) (node (lf 3154452519) (lf 3408241) (lf 3154452519) (lf 3154452519)) (lf 103916399665309) (lf 51133398294557)) (node (node (lf 117108525670547) (lf 141304224751841) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703019) (lf 102266661453876) (lf 3288703019) (lf 3288703019)) (lf 125908377247941) (lf 123710025179345)) (node (node (lf 7969714099905612644488) (lf 3391779) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405347) (lf 128657491050586) (lf 3691405347) (lf 3691405347)) (lf 15906480331) (lf 136905372803301)) (node (node (lf 12819095703) (lf 3293515) (lf 12819095703) (lf 12819095703)) (lf 31339772813337) (lf 119311307415701) (lf 139104127639757))) (node (node (node (lf 147339658756124) (lf 25233924152) (lf 147339658756124) (lf 147339658756124)) (node (lf 31338833174565) (lf 3506553) (lf 31338833174565) (lf 31338833174565)) (lf 69823216705567) (lf 69825498701915)) (node (node (lf 47832447000599) (lf 3350935) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685025453) (lf 119858981978166) (lf 12685025453) (lf 12685025453)) (lf 13826056386) (lf 7181475939)) (node (node (lf 120407060603027) (lf 3195179) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834773) (lf 131957099724906) (lf 33538661834773) (lf 33538661834773)) (lf 100949364644900102929465414) (lf 61030076801067)) (node (node (lf 123156108116120) (lf 3408215) (lf 123156108116120) (lf 123156108116120)) (lf 101716973658265) (lf 122610110881991) (lf 7584211051))) (node (node (node (lf 3422724115) (lf 208915598639164) (lf 3422724115) (lf 3422724115)) (node (lf 128104447402121) (lf 3506559) (lf 128104447402121) (lf 128104447402121)) (lf 1144019321196232862) (lf 123710025195735)) (node (node (lf 118209782145171) (lf 3326221) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449600047) (lf 136351925076026) (lf 7449600047) (lf 7449600047)) (lf 58829979639883) (lf 59930162520101)) (node (node (lf 2214830101) (lf 3424567) (lf 2214830101) (lf 2214830101)) (lf 103915996881045) (lf 6510223437) (lf 1071986469458690250)) (node (node (lf 11476983971) (lf 3342687) (lf 11476983971) (lf 11476983971)) (lf 34638576115739) (lf 136903762026649) (lf 140203907735787))) (node (node (node (lf 29138736029715) (lf 141304358887647) (lf 29138736029715) (lf 29138736029715)) (node (lf 10994520702001000833058) (lf 139648178307096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235342531) (lf 9371954918371161194702)) (node (node (lf 10330428896601853558792) (lf 3375385) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1369121227842879528) (lf 125358553464916) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1053955576194228418) (lf 130307497435301)) (node (node (lf 2214846487) (lf 3309887) (lf 2214846487) (lf 2214846487)) (lf 11437233557518980268054) (lf 6107619411) (lf 62129722662989)) (node (node (lf 95119098552483) (lf 3457383) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844221098) (lf 12765570287955624935450) (lf 1657386792662171696)))) (node (node (node (node (lf 1335443) (lf 9445818464107209818288) (lf 1335443) (lf 1335443)) (node (lf 3691372583) (lf 3359091) (lf 3691372583) (lf 3691372583)) (lf 139100905971885) (lf 68725987057749)) (node (node (lf 117110136316053) (lf 1157564759124410592) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703013) (lf 119858847760436) (lf 3288703013) (lf 3288703013)) (lf 1026937276964839618) (lf 123710025113761)) (node (node (lf 1269787) (lf 3195173) (lf 1269787) (lf 1269787)) (node (lf 12282405043) (lf 139652607492186) (lf 12282405043) (lf 12282405043)) (lf 1062963875027697860) (lf 136355549880548)) (node (node (lf 1318945) (lf 3211601) (lf 1318945) (lf 1318945)) (lf 66524279136281) (lf 118761551593620) (lf 132507057823917))) (node (node (node (lf 13691617436) (lf 141303956185273) (lf 13691617436) (lf 13691617436)) (node (lf 31339370061861) (lf 3375485) (lf 31339370061861) (lf 31339370061861)) (lf 11732696719070832476190) (lf 53332690001951)) (node (node (lf 47832447049751) (lf 3514795) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906349229) (lf 131953610063926) (lf 15906349229) (lf 15906349229)) (lf 4765294601) (lf 811075)) (node (node (lf 120409073901723) (lf 3522861) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782356) (lf 136355548954736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040730831) (lf 13355929156955920744490)) (node (node (lf 3422855203) (lf 3539287) (lf 3422855203) (lf 3422855203)) (lf 833265998702641304) (lf 999917878962077846) (lf 7584211023))) (node (node (node (lf 5570224147) (lf 17181941996) (lf 5570224147) (lf 5570224147)) (node (lf 128105521225897) (lf 100065759117336) (lf 128105521225897) (lf 128105521225897)) (lf 5033730115) (lf 123710025162959)) (node (node (lf 963870386017198226) (lf 3260687) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16040468655) (lf 1753174) (lf 16040468655) (lf 16040468655)) (lf 12175328519692063703115) (lf 1603336999258325028)) (node (node (lf 6241361941) (lf 3227961) (lf 6241361941) (lf 6241361941)) (lf 846776247694688404) (lf 12396716473473078771788) (lf 1071985919098699946)) (node (node (lf 15235113123) (lf 3473761) (lf 15235113123) (lf 15235113123)) (lf 11584825526706189451290) (lf 1117012018962530456) (lf 140203907735727))) (node (node (node (lf 46732801122323) (lf 140754603065566) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204361732267) (lf 1376296) (lf 129204361732267) (lf 129204361732267)) (lf 5704818755) (lf 9371954918370892693662)) (node (node (lf 101715094462613) (lf 3522841) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849709) (lf 138552693194836) (lf 132503030849709) (lf 132503030849709)) (lf 5436448843) (lf 1062975421309026468)) (node (node (lf 4228112411) (lf 3490115) (lf 4228112411) (lf 4228112411)) (lf 101717107957911) (lf 6107586579) (lf 68726792429645)) (node (node (lf 125906229436579) (lf 3391851) (lf 125906229436579) (lf 125906229436579)) (lf 855786745484361882) (lf 14899962058) (lf 141303419363565)))) (node (node (node (node (lf 1122313) (lf 811059) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 3506547) (lf 100617059377319) (lf 100617059377319)) (lf 1135011022429913244) (lf 68725718556749)) (node (node (lf 954862087250813074) (lf 3162371) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7315234853) (lf 131953475846196) (lf 7315234853) (lf 7315234853)) (lf 5839052867) (lf 1153045214564909264)) (node (node (lf 32437673615379) (lf 3227943) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550856883) (lf 136354475212896) (lf 12550856883) (lf 12550856883)) (lf 6376005711) (lf 136355549880488)) (node (node (lf 1297089471455674396) (lf 3277139) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 66524279021593) (lf 52232641470535) (lf 139104127590573))) (node (node (node (lf 148439304618014) (lf 140754200363192) (lf 148439304618014) (lf 148439304618014)) (node (lf 10920724719606218145800) (lf 3473789) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 140200551866551) (lf 69825364451415)) (node (node (lf 87421443301523) (lf 3211529) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719399) (lf 1523770) (lf 3288719399) (lf 3288719399)) (lf 180324605132808) (lf 15772459235)) (node (node (lf 981886983952629915) (lf 3375413) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447603) (lf 139654620758136) (lf 103916265447603) (lf 103916265447603)) (lf 14966972615) (lf 131407546245291)) (node (node (lf 6644097059) (lf 3490139) (lf 6644097059) (lf 6644097059)) (lf 1116994424494424216) (lf 123709622509781) (lf 8523735147))) (node (node (node (lf 10134659219) (lf 140754468831420) (lf 10134659219) (lf 10134659219)) (node (lf 8560118005452542083208) (lf 117657945423896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570617411) (lf 140202833862815)) (node (node (lf 18143619768341) (lf 3178773) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 1917034) (lf 12819226791) (lf 12819226791)) (lf 120410282221763) (lf 128108474425541)) (node (node (lf 10537361557) (lf 3506491) (lf 10537361557) (lf 10537361557)) (lf 34638441930791) (lf 123159329751244) (lf 62129722712141)) (node (node (lf 55528088969251) (lf 3391845) (lf 55528088969251) (lf 55528088969251)) (lf 105016045559963) (lf 52233044189267) (lf 1144046262788374702))) (node (node (node (lf 46732801187861) (lf 140203706269886) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816082649251) (lf 123156577386536) (lf 102816082649251) (lf 102816082649251)) (lf 5704884293) (lf 53332690051105)) (node (node (lf 119307280507017) (lf 3277083) (lf 119307280507017) (lf 119307280507017)) (node (lf 131953275027628) (lf 125358687682646) (lf 131953275027628) (lf 131953275027628)) (lf 5436448837) (lf 6644359207)) (node (node (lf 6375858207) (lf 3408201) (lf 6375858207) (lf 6375858207)) (lf 105015642742935) (lf 51132995624981) (lf 110016824868412175078228012)) (node (node (lf 125906229502117) (lf 3195245) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860085) (lf 14698496154) (lf 132507192074449)))) (node (node (node (node (lf 1376393) (lf 1851570) (lf 1376393) (lf 1376393)) (node (lf 100067236446375) (lf 3408249) (lf 100067236446375) (lf 100067236446375)) (lf 34638576148527) (lf 105181121517887267174711324)) (node (node (lf 30238247673875) (lf 3227907) (lf 30238247673875) (lf 30238247673875)) (node (lf 11611234469) (lf 102266795671606) (lf 11611234469) (lf 11611234469)) (lf 712775) (lf 9445746397715736690848)) (node (node (lf 10404368998033204142098) (lf 3424553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 131956697071716) (lf 12550824083) (lf 12550824083)) (lf 7449731147) (lf 59930565173323)) (node (node (lf 123705863938201) (lf 3473749) (lf 123705863938201) (lf 123705863938201)) (lf 136901614297269) (lf 1540282755446358038) (lf 9298240007368015970476))) (node (node (node (lf 13825851550) (lf 2072701) (lf 13825851550) (lf 13825851550)) (node (lf 128104447402149) (lf 3383707) (lf 128104447402149) (lf 128104447402149)) (lf 140200551833759) (lf 69825364418639)) (node (node (lf 118208171548823) (lf 3195149) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243499) (lf 123157785346106) (lf 4228243499) (lf 4228243499)) (lf 50032947060803) (lf 15772442787)) (node (node (lf 2214830107) (lf 3506485) (lf 2214830107) (lf 2214830107)) (lf 99517816152213) (lf 1712209) (lf 131407411962059)) (node (node (lf 11208532131) (lf 3162463) (lf 11208532131) (lf 11208532131)) (lf 34638710399003) (lf 123709622509721) (lf 69826438324271))) (node (node (node (lf 12013723795) (lf 210015244632126) (lf 12013723795) (lf 12013723795)) (node (lf 32438747504683) (lf 128653061865496) (lf 32438747504683) (lf 32438747504683)) (lf 13356277955) (lf 140202699612367)) (node (node (lf 18143619751945) (lf 3162391) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450033) (lf 2080894) (lf 1450033) (lf 1450033)) (lf 129206509461699) (lf 125909316706469)) (node (node (lf 12684861589) (lf 3277117) (lf 12684861589) (lf 12684861589)) (lf 30239992635415) (lf 5839167571) (lf 59930565189677)) (node (node (lf 55528894308389) (lf 3539301) (lf 55528894308389) (lf 55528894308389)) (lf 105015911276715) (lf 51133398278171) (lf 1974385))) (node (node (node (lf 86321931657363) (lf 141304358969585) (lf 86321931657363) (lf 86321931657363)) (node (lf 837765199746654370) (lf 136350717116456) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953940565911115702338) (lf 1585320401457348640)) (node (node (lf 119307280490633) (lf 3211553) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857203) (lf 138552827412566) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 1612349146315407398)) (node (node (lf 14966595743) (lf 3162443) (lf 14966595743) (lf 14966595743)) (lf 855785096552431766) (lf 1531274456545771540) (lf 132507057873069)) (node (node (lf 1026919682631049378) (lf 3162479) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 68723570810909) (lf 68725987057755) (lf 141303419347153))))) (node (node (node (node (node (lf 548883) (lf 9445818464107210014928) (lf 548883) (lf 548883)) (node (lf 3691323431) (lf 3441009) (lf 3691323431) (lf 3691323431)) (lf 139100906021045) (lf 68725718605901)) (node (node (lf 117110136283283) (lf 141304224686305) (lf 117110136283283) (lf 117110136283283)) (node (lf 3020251173) (lf 1474612) (lf 3020251173) (lf 3020251173)) (lf 116561924366530) (lf 141302345490649)) (node (node (lf 7969822186296669536392) (lf 3457315) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691405331) (lf 131956025983066) (lf 3691405331) (lf 3691405331)) (lf 14027432133) (lf 132506789388457)) (node (node (lf 14966579351) (lf 3342667) (lf 14966579351) (lf 14966579351)) (lf 66524279136309) (lf 14497259716) (lf 139104127639725))) (node (node (node (lf 1417373) (lf 25233924152) (lf 1417373) (lf 1417373)) (node (lf 22542605918217) (lf 3539321) (lf 22542605918217) (lf 22542605918217)) (lf 69823216672815) (lf 53332690034719)) (node (node (lf 30238650327059) (lf 3416479) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906250925) (lf 123157516910646) (lf 15906250925) (lf 15906250925)) (lf 14362927298) (lf 6778806339)) (node (node (lf 120409073885339) (lf 3244331) (lf 120409073885339) (lf 120409073885339)) (node (lf 29140480991253) (lf 136355146301546) (lf 29140480991253) (lf 29140480991253)) (lf 14027448523) (lf 13355938164705535475786)) (node (node (lf 1335331) (lf 3424599) (lf 1335331) (lf 1335331)) (lf 136901614280873) (lf 122610110881943) (lf 69826572574827))) (node (node (node (lf 5570207763) (lf 1711436585126035516) (lf 5570207763) (lf 5570207763)) (node (lf 128104984289445) (lf 3539327) (lf 128104984289445) (lf 128104984289445)) (lf 1144019320927797406) (lf 123710025195727)) (node (node (lf 118209782210711) (lf 3162383) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702699) (lf 138550948364346) (lf 11879702699) (lf 11879702699)) (lf 58829979607107) (lf 59930162274341)) (node (node (lf 4093911069) (lf 3473719) (lf 4093911069) (lf 4093911069)) (lf 846777897163571364) (lf 7583965261) (lf 1071986469458690218)) (node (node (lf 12013854883) (lf 3375457) (lf 12013854883) (lf 12013854883)) (lf 11584834534455804051498) (lf 136904298930329) (lf 132507192090831))) (node (node (node (lf 46730922074131) (lf 141304358887615) (lf 46730922074131) (lf 46730922074131)) (node (lf 10994736874783114616866) (lf 98967321215016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235375299) (lf 8265145767599913156766)) (node (node (lf 10330428900450345598984) (lf 3408153) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1369155862660497452) (lf 128657088397396) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 1053962173398221003) (lf 1062977070778040516)) (node (node (lf 4228128799) (lf 3350935) (lf 4228128799) (lf 4228128799)) (lf 11437260579666835849238) (lf 5839151171) (lf 62129722662957)) (node (node (lf 99517145063587) (lf 3506535) (lf 99517145063587) (lf 99517145063587)) (lf 855787295844221082) (lf 12765561280206010400794) (lf 1657386792661942320)))) (node (node (node (node (lf 1597587) (lf 9445818464106941382832) (lf 1597587) (lf 1597587)) (node (lf 10846928735012546469922) (lf 3391859) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 139100905971869) (lf 53332555767837)) (node (node (lf 117110136348821) (lf 1157564759124345056) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094042157) (lf 123157382692916) (lf 4094042157) (lf 4094042157)) (lf 125358554316997) (lf 141302345490593)) (node (node (lf 50029859676187) (lf 3227941) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550840499) (lf 125359358771296) (lf 12550840499) (lf 12550840499)) (lf 1695823) (lf 1117024664621449384)) (node (node (lf 53328528793625) (lf 3342673) (lf 53328528793625) (lf 53328528793625)) (lf 31339638497305) (lf 14295793812) (lf 139104396091597))) (node (node (node (lf 385055) (lf 141303956054201) (lf 385055) (lf 385055)) (node (lf 31339370061833) (lf 3391869) (lf 31339370061833) (lf 31339370061833)) (lf 11732696719070564040734) (lf 69825498701903)) (node (node (lf 10256632915856673923090) (lf 3547567) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 8707709976289488486564) (lf 136351656640566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436399625) (lf 811043)) (node (node (lf 120409073868947) (lf 3178801) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363446580124630417428) (lf 138554572243056) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13893198023) (lf 13355938164155175485482)) (node (node (lf 6644080675) (lf 3359067) (lf 6644080675) (lf 6644080675)) (lf 1116994424628740264) (lf 122060287959190) (lf 7584210991))) (node (node (node (lf 3422773267) (lf 140754468831420) (lf 3422773267) (lf 3422773267)) (node (lf 6789194545579406164104) (lf 102264782405656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570601027) (lf 140202833862871)) (node (node (lf 963870386419859607) (lf 3293455) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11745452199) (lf 1785946) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 13134568224772871192612)) (node (node (lf 6241624093) (lf 3359035) (lf 6241624093) (lf 6241624093)) (lf 846777897163456660) (lf 132505178595533) (lf 1941613)) (node (node (lf 8338730055520019054755) (lf 3490145) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11584834533905444192282) (lf 1117015867454570648) (lf 140203773485263))) (node (node (node (lf 29139004497941) (lf 140754603065534) (lf 29139004497941) (lf 29139004497941)) (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 6778560579) (lf 9371950412022486253726)) (node (node (lf 119307280507029) (lf 3162395) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849705) (lf 139652204838996) (lf 132503030849705) (lf 132503030849705)) (lf 5167996997) (lf 1062977070777794724)) (node (node (lf 6375596059) (lf 3178821) (lf 6375596059) (lf 6375596059)) (lf 105015777091735) (lf 102157552558725185994768402) (lf 68726792429613)) (node (node (lf 99517413531813) (lf 3441003) (lf 99517413531813) (lf 99517413531813)) (lf 1548349) (lf 122060489179290) (lf 132507192107217)))) (node (node (node (node (lf 2751668233) (lf 679987) (lf 2751668233) (lf 2751668233)) (node (lf 100617059360931) (lf 3539315) (lf 100617059360931) (lf 100617059360931)) (lf 1135011022429847708) (lf 68725718556701)) (node (node (lf 954862087519248530) (lf 3187075) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7315365933) (lf 136351522422836) (lf 7315365933) (lf 7315365933)) (lf 581699) (lf 1013431976446263456)) (node (node (lf 50031738740763) (lf 3309863) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388643) (lf 138553498501216) (lf 12282388643) (lf 12282388643)) (lf 7449747535) (lf 1925227)) (node (node (lf 88521357631641) (lf 3375445) (lf 88521357631641) (lf 88521357631641)) (lf 11511308765289750265880) (lf 47834326425623) (lf 9298240007368016167116))) (node (node (node (lf 1433759) (lf 140754200232120) (lf 1433759) (lf 1433759)) (node (lf 10920724719606218129416) (lf 3506557) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200551866543) (lf 52232909938719)) (node (node (lf 100615582834835) (lf 3227913) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228259887) (lf 116560715481146) (lf 4228259887) (lf 4228259887)) (lf 180325276237832) (lf 15369789635)) (node (node (lf 981886983818403986) (lf 3391797) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973740181) (lf 139654889193596) (lf 101716973740181) (lf 101716973740181)) (lf 16040714439) (lf 130307900334283)) (node (node (lf 3422904355) (lf 3195229) (lf 3422904355) (lf 3422904355)) (lf 1531963) (lf 136903762043093) (lf 7449960527))) (node (node (node (lf 10403094675) (lf 2089087) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034123400) (lf 119856968712216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644359235) (lf 122610245099727)) (node (node (lf 13745439023113) (lf 3195157) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452263) (lf 1966192) (lf 16040452263) (lf 16040452263)) (lf 129206375243971) (lf 128108474425509)) (node (node (lf 12684861595) (lf 3522875) (lf 12684861595) (lf 12684861595)) (lf 34638441930775) (lf 131955422773452) (lf 62129722712109)) (node (node (lf 55528894275619) (lf 3424613) (lf 55528894275619) (lf 55528894275619)) (lf 103916399648939) (lf 52233044189259) (lf 1080995317913600174))) (node (node (node (lf 10182836931263069331474) (lf 141304359002361) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 129204361715875) (lf 125355600674856) (lf 129204361715875) (lf 129204361715875)) (lf 6778626117) (lf 53332689952801)) (node (node (lf 119309428007063) (lf 3440925) (lf 119309428007063) (lf 119309428007063)) (node (lf 131953275011240) (lf 128657222615126) (lf 131953275011240) (lf 131953275011240)) (lf 6241787981) (lf 7449665575)) (node (node (lf 10805829787) (lf 3424585) (lf 10805829787) (lf 10805829787)) (lf 855785096552530086) (lf 46734814781461) (lf 132507057873125)) (node (node (lf 810742502202319010) (lf 3244397) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570860077) (lf 122060489179290) (lf 132507192074417)))) (node (node (node (node (lf 368669) (lf 2039929) (lf 368669) (lf 368669)) (node (lf 100067236438178) (lf 3424633) (lf 100067236438178) (lf 100067236438178)) (lf 34638576148511) (lf 1826911)) (node (node (lf 47830433718291) (lf 3260675) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992683) (lf 1490998) (lf 12684992683) (lf 12684992683)) (lf 5839052867) (lf 1153045214162190496)) (node (node (lf 102815008792731) (lf 3457321) (lf 102815008792731) (lf 102815008792731)) (node (lf 6863008549520194945170) (lf 136354743648356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6375989319) (lf 59930565173291)) (node (node (lf 88521290514584) (lf 3490133) (lf 88521290514584) (lf 88521290514584)) (lf 101717107875993) (lf 1540278906820018198) (lf 9298226494919463764140))) (node (node (node (lf 1204243) (lf 68726792364093) (lf 1204243) (lf 1204243)) (node (lf 101716705222823) (lf 3408255) (lf 101716705222823) (lf 101716705222823)) (lf 860289795624386718) (lf 69825364418591)) (node (node (lf 118209782161559) (lf 3244301) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468971) (lf 125356808634426) (lf 7449468971) (lf 7449468971)) (lf 58829040083011) (lf 1053967672365564066)) (node (node (lf 1946378261) (lf 3522869) (lf 1946378261) (lf 1946378261)) (lf 103916265447589) (lf 6510223439) (lf 131407411962027)) (node (node (lf 11476967587) (lf 3211615) (lf 11476967587) (lf 11476967587)) (lf 33539064487979) (lf 136903762043033) (lf 8523735119))) (node (node (node (lf 12013756563) (lf 210015244501054) (lf 12013756563) (lf 12013756563)) (node (lf 58827831877675) (lf 131951596797976) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 140202699612319)) (node (node (lf 31338296188937) (lf 3211543) (lf 31338296188937) (lf 31338296188937)) (node (lf 26941189365801) (lf 117661971955796) (lf 26941189365801) (lf 26941189365801)) (lf 129207314800843) (lf 130307766132933)) (node (node (lf 846764701413228692) (lf 3309885) (lf 846764701413228692) (lf 846764701413228692)) (lf 34638307581975) (lf 6107603027) (lf 68726792478797)) (node (node (lf 55528894341157) (lf 3359079) (lf 55528894341157) (lf 55528894341157)) (lf 105015911276699) (lf 50033349713947) (lf 62129856946257))) (node (node (node (lf 99516071190675) (lf 141304358969569) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053937981860438178) (lf 138549740404776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 12986944728738600452128)) (node (node (lf 119309428007061) (lf 3244321) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 139652339056726) (lf 3557187619) (lf 3557187619)) (lf 7315628109) (lf 196819158614054)) (node (node (lf 10671579287) (lf 3195211) (lf 10671579287) (lf 10671579287)) (lf 855784546461073558) (lf 1531270608053633044) (lf 139104127639781)) (node (node (lf 1026919682631073957) (lf 3285391) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 11658617006051033448476) (lf 53332555816989) (lf 141303419314385))))) (node (node (node (node (node (lf 548899) (lf 9445818464107210014896) (lf 548899) (lf 548899)) (node (lf 3154436131) (lf 3457393) (lf 3154436131) (lf 3154436131)) (lf 139100906021037) (lf 68725718605853)) (node (node (lf 99516339658901) (lf 141303956250849) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094009387) (lf 116560312827956) (lf 4094009387) (lf 4094009387)) (lf 125358017388738) (lf 123710025179297)) (node (node (lf 7969822190145161576584) (lf 3522851) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840803) (lf 136354072559706) (lf 3959840803) (lf 3959840803)) (lf 15906513101) (lf 136904835899561)) (node (node (lf 14966841503) (lf 3457359) (lf 14966841503) (lf 14966841503)) (lf 31339772715033) (lf 118761551593620) (lf 139104396091621))) (node (node (node (lf 1679517) (lf 25233924152) (lf 1679517) (lf 1679517)) (node (lf 31339370061863) (lf 3187075) (lf 31339370061863) (lf 31339370061863)) (lf 69823216672799) (lf 53332690001999)) (node (node (lf 47830836371475) (lf 3449251) (lf 47830836371475) (lf 47830836371475)) (node (lf 12684992677) (lf 125356540198966) (lf 12684992677) (lf 12684992677)) (lf 14362984647) (lf 6778806307)) (node (node (lf 102815008776339) (lf 3260715) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286613) (lf 138554169589866) (lf 33538930286613) (lf 33538930286613)) (lf 14027448519) (lf 13355938164705535475754)) (node (node (lf 2617548835) (lf 3473751) (lf 2617548835) (lf 2617548835)) (lf 136901614280857) (lf 122609976533143) (lf 62129856929871))) (node (node (node (lf 1812127763) (lf 1711436585126035516) (lf 1812127763) (lf 1812127763)) (node (lf 128105521160357) (lf 92369177608216) (lf 128105521160357) (lf 128105521160357)) (lf 1597507) (lf 140202833862875)) (node (node (lf 819742003801809042) (lf 3211535) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11879702695) (lf 139650460008506) (lf 11879702695) (lf 11879702695)) (lf 12175256455500821782594) (lf 1603340847750594628)) (node (node (lf 6241394717) (lf 3506487) (lf 6241394717) (lf 6241394717)) (lf 846777897163571348) (lf 62128917192781) (lf 1071986469458493610)) (node (node (lf 15235080355) (lf 3408225) (lf 15235080355) (lf 15235080355)) (lf 11584834534455804051482) (lf 1117015867454570708) (lf 132507192090799))) (node (node (node (lf 29139004465171) (lf 141304358756543) (lf 29139004465171) (lf 29139004465171)) (node (lf 10994736881380318609451) (lf 100066832859176) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1017924579749298371) (lf 9371954918371161194654)) (node (node (lf 10330428900450345582600) (lf 3424537) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1369155862660481064) (lf 131955623329876) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 1053962173398212802) (lf 1062977070778040484)) (node (node (lf 6375612447) (lf 3547567) (lf 6375612447) (lf 6375612447)) (lf 11437260579116744491030) (lf 5839151123) (lf 68727060930637)) (node (node (lf 125905424130211) (lf 3539303) (lf 125905424130211) (lf 125905424130211)) (lf 855787295844155546) (lf 12765570287405265141786) (lf 1657386792527724592)))) (node (node (node (node (lf 1597603) (lf 9445818463007429755056) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 3424627) (lf 96218610196643) (lf 96218610196643)) (lf 851282596235411612) (lf 68725987057741)) (node (node (lf 810733705035423890) (lf 1157564758855909600) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7315267629) (lf 125356405981236) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 141302345441489)) (node (node (lf 32437539397651) (lf 3309861) (lf 32437539397651) (lf 32437539397651)) (node (lf 12148170915) (lf 128657893703776) (lf 12148170915) (lf 12148170915)) (lf 5436465227) (lf 131957033566376)) (node (node (lf 53328528777241) (lf 3162451) (lf 53328528777241) (lf 53328528777241)) (lf 66524279119913) (lf 118761551593620) (lf 139104396091565))) (node (node (node (lf 647199) (lf 136904835801273) (lf 647199) (lf 647199)) (node (lf 10920724719606218145828) (lf 3416479) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 105015911309487) (lf 69825498701855)) (node (node (lf 10256777031044749778962) (lf 3383707) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1433647) (lf 138550679928886) (lf 1433647) (lf 1433647)) (lf 180325276237892) (lf 7181459523)) (node (node (lf 837756402579759250) (lf 3211569) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464594523139899412) (lf 139654083887216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972619) (lf 131407546245347)) (node (node (lf 2886000675) (lf 3391835) (lf 2886000675) (lf 2886000675)) (lf 1116994424628740248) (lf 118761685827734) (lf 69826572574799))) (node (node (node (lf 5570256915) (lf 17181941948) (lf 5570256915) (lf 5570256915)) (node (lf 8560118009301034123428) (lf 1245208) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644342851) (lf 123710025162911)) (node (node (lf 963870386419851410) (lf 3326223) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819226795) (lf 1835104) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 1603340847750348836)) (node (node (lf 85837127663781805736280084) (lf 3391803) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1499191) (lf 132506252353743) (lf 62129722712165)) (node (node (lf 1351717) (lf 3514795) (lf 1351717) (lf 1351717)) (lf 105016045559987) (lf 1117015867454554264) (lf 140203773485231))) (node (node (node (lf 46731190542357) (lf 140754602934462) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204227498147) (lf 117659019165736) (lf 129204227498147) (lf 129204227498147)) (lf 46734412128323) (lf 1843297)) (node (node (lf 88520954929289) (lf 3195163) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833321) (lf 119861129461846) (lf 132503030833321) (lf 132503030833321)) (lf 6241755211) (lf 7449894983)) (node (node (lf 4228112407) (lf 3227973) (lf 4228112407) (lf 4228112407)) (lf 105015642841239) (lf 1744981) (lf 110016382146554406048989228)) (node (node (lf 125905692598437) (lf 3457387) (lf 125905692598437) (lf 125905692598437)) (lf 33539064504365) (lf 14899962010) (lf 132507192107185)))) (node (node (node (node (lf 145138219417609) (lf 203416228479026) (lf 145138219417609) (lf 145138219417609)) (node (lf 95668787273890) (lf 3252619) (lf 95668787273890) (lf 95668787273890)) (lf 1135011022027194524) (lf 105180088500219139439820828)) (node (node (lf 954862087519273109) (lf 3195139) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 90673421238059478307651620) (lf 138550545711156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5839118407) (lf 1153045214564909216)) (node (node (lf 50031738707987) (lf 3375401) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388627) (lf 139653010145376) (lf 12282388627) (lf 12282388627)) (lf 5302214727) (lf 61030211084387)) (node (node (lf 123705863954589) (lf 3391829) (lf 123705863954589) (lf 123705863954589)) (lf 101717107974313) (lf 52232641372183) (lf 9298240007368016167084))) (node (node (node (lf 1695903) (lf 136904768684216) (lf 1695903) (lf 1695903)) (node (lf 101716168335525) (lf 3539325) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866527) (lf 69825364451407)) (node (node (lf 118207768879251) (lf 3260681) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449485359) (lf 117660227125306) (lf 7449485359) (lf 7449485359)) (lf 180325276221448) (lf 15369789603)) (node (node (lf 981886983952621714) (lf 3424565) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996995749) (lf 16040845519) (lf 130307900334251)) (node (node (lf 6644129827) (lf 3277149) (lf 6644129827) (lf 6644129827)) (lf 34638710399027) (lf 119311441764505) (lf 7449960495))) (node (node (node (lf 12013707411) (lf 69826438225983) (lf 12013707411) (lf 12013707411)) (node (lf 8560118009301034107016) (lf 123155503644696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644392003) (lf 140202699612375)) (node (node (lf 31337759301653) (lf 3227925) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040583343) (lf 2031736) (lf 16040583343) (lf 16040583343)) (lf 129207314784459) (lf 130307497681093)) (node (node (lf 10805813397) (lf 3178813) (lf 10805813397) (lf 10805813397)) (lf 31339772698647) (lf 131956429430990) (lf 68726792478821)) (node (node (lf 29140078370853) (lf 3457381) (lf 29140078370853) (lf 29140078370853)) (lf 103916399648923) (lf 52233044189211) (lf 1144046262788145326))) (node (node (node (lf 10182981046451145187346) (lf 141304359002353) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 129205167055019) (lf 128654135607336) (lf 129205167055019) (lf 129205167055019)) (lf 6778691653) (lf 53332555735073)) (node (node (lf 101715631349909) (lf 3490077) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466419) (lf 131955757547606) (lf 1466419) (lf 1466419)) (lf 7315529805) (lf 196819964149830)) (node (node (lf 10805829783) (lf 3457353) (lf 10805829783) (lf 10805829783)) (lf 855785096552530070) (lf 51132995510293) (lf 139104396091627)) (node (node (lf 1026915284316102818) (lf 3309933) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723570860061) (lf 53332555817045) (lf 141303419347177)))) (node (node (node (node (lf 630813) (lf 3080313) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 3449251) (lf 1384489) (lf 1384489)) (lf 69823216705591) (lf 53332690034775)) (node (node (lf 30238650343447) (lf 3293443) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218155) (lf 116560447045686) (lf 15906218155) (lf 15906218155)) (lf 5839118407) (lf 1859683)) (node (node (lf 120407194837147) (lf 3522857) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 138553766936676) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 59930564976683)) (node (node (lf 123156108132508) (lf 3539285) (lf 123156108132508) (lf 123156108132508)) (lf 136901614297257) (lf 1540282755446259734) (lf 9298240007367613317292))) (node (node (node (lf 1543675923) (lf 208915598770268) (lf 1543675923) (lf 1543675923)) (node (lf 128104984289447) (lf 3441023) (lf 128104984289447) (lf 128104984289447)) (lf 1144019321196298414) (lf 105784551419033653416149022)) (node (node (lf 100615985488019) (lf 3260685) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243495) (lf 128655343566906) (lf 4228243495) (lf 4228243495)) (lf 58829979623499) (lf 1876069)) (node (node (lf 4093878299) (lf 3359031) (lf 4093878299) (lf 4093878299)) (lf 103916265447573) (lf 7583965263) (lf 131407411765419)) (node (node (lf 12013838499) (lf 3277151) (lf 12013838499) (lf 12013838499)) (lf 33539064487963) (lf 136904298930389) (lf 8523735087))) (node (node (node (lf 801725406134829203) (lf 1720444884026638398) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 58827831894059) (lf 136349643374616) (lf 58827831894059) (lf 58827831894059)) (lf 15235326147) (lf 140202699579599)) (node (node (lf 84626873552489231146975240) (lf 3227927) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 62125695688745) (lf 119860995244116) (lf 62125695688745) (lf 62125695688745)) (lf 129207314768067) (lf 130307766132901)) (node (node (lf 1302559) (lf 3211583) (lf 1302559) (lf 1302559)) (lf 11437260579666835947558) (lf 5704933443) (lf 68726792478765)) (node (node (lf 10773132750418941878306) (lf 3408231) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 105015911211163) (lf 12765570287955625001034) (lf 62129856946225))) (node (node (node (lf 117108257235091) (lf 141304358904033) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944578930204834) (lf 139649252048936) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907840311491) (lf 1585320401457250336)) (node (node (lf 119307817394313) (lf 3277089) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557187603) (lf 123159932829786) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 196819963920422)) (node (node (lf 12819095707) (lf 3244363) (lf 12819095707) (lf 12819095707)) (lf 1515577) (lf 12544200348022960848916) (lf 130307900350669)) (node (node (lf 1368103) (lf 3342703) (lf 1368103) (lf 1368103)) (lf 11658900734477227884572) (lf 51133398294605) (lf 141303419314353))))) (node (node (node (node (node (lf 141841429446674) (lf 8892402629997261095088) (lf 141841429446674) (lf 141841429446674)) (node (lf 3691307043) (lf 3482023) (lf 3691307043) (lf 3691307043)) (lf 139100906021021) (lf 53332555767885)) (node (node (lf 117108525703317) (lf 1157564759124410608) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315234859) (lf 117659824472116) (lf 7315234859) (lf 7315234859)) (lf 125358554259650) (lf 141302345490641)) (node (node (lf 7969822190145161560200) (lf 3178789) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840787) (lf 138553095848026) (lf 3959840787) (lf 3959840787)) (lf 15906480325) (lf 136905372803241)) (node (node (lf 8191210140627843104918) (lf 3178833) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279136297) (lf 14497259668) (lf 132507057823949))) (node (node (node (lf 1679533) (lf 141303956185305) (lf 1679533) (lf 1679533)) (node (lf 31338833174537) (lf 3219847) (lf 31338833174537) (lf 31338833174537)) (lf 11732412989545260630046) (lf 69825498701911)) (node (node (lf 47832446984211) (lf 3482023) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906218149) (lf 128655075131446) (lf 15906218149) (lf 15906218149)) (lf 5436399685) (lf 876643)) (node (node (lf 120407194820755) (lf 3309867) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782372) (lf 139653681234026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966989007) (lf 13355938164705535279146)) (node (node (lf 2885984291) (lf 3490135) (lf 2885984291) (lf 2885984291)) (lf 136901614182553) (lf 122060287959238) (lf 8523751535))) (node (node (node (lf 3422740499) (lf 141304224653501) (lf 3422740499) (lf 3422740499)) (node (lf 128104447385737) (lf 98966247473176) (lf 128104447385737) (lf 128104447385737)) (lf 4765294659) (lf 123710025195679)) (node (node (lf 963857191877664914) (lf 3244303) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819243183) (lf 1736788) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 1603340847750594596)) (node (node (lf 4093878293) (lf 3522871) (lf 4093878293) (lf 4093878293)) (lf 828761849185206420) (lf 7584096337) (lf 1062978719843958954)) (node (node (lf 12013887651) (lf 3440993) (lf 12013887651) (lf 12013887651)) (lf 11584834534455803985946) (lf 1008925627905638552) (lf 140203907735759))) (node (node (node (lf 46731190509587) (lf 140203773386943) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816082665643) (lf 102265856147496) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 9371954918371161129118)) (node (node (lf 88520954929301) (lf 3490073) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 136353669906516) (lf 97318524526761) (lf 97318524526761)) (lf 1679437) (lf 1044961022799544484)) (node (node (lf 2080595991) (lf 3457347) (lf 2080595991) (lf 2080595991)) (lf 101717107957927) (lf 6107586627) (lf 68727060930605)) (node (node (lf 125905692565667) (lf 3359083) (lf 125905692565667) (lf 125905692565667)) (lf 846779546229620890) (lf 122610245001371) (lf 132507192107241)))) (node (node (node (node (lf 13020446866) (lf 811091) (lf 13020446866) (lf 13020446866)) (node (lf 100616656707747) (lf 3473779) (lf 100616656707747) (lf 100616656707747)) (lf 1135011022429913260) (lf 68725987057693)) (node (node (lf 954848893111279762) (lf 1157563659344281824) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094009381) (lf 128654940913716) (lf 4094009381) (lf 4094009381)) (lf 5302181955) (lf 141302345441441)) (node (node (lf 50031738724379) (lf 3211559) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170899) (lf 131956428636256) (lf 12148170899) (lf 12148170899)) (lf 5436465223) (lf 136355080077480)) (node (node (lf 1297054836638056472) (lf 3195219) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 66524279119897) (lf 1761367) (lf 139104127590605))) (node (node (node (lf 647215) (lf 140754200363224) (lf 647215) (lf 647215)) (node (lf 10920724715757726105608) (lf 3441021) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 105015911309471) (lf 52232909938767)) (node (node (lf 10256777044239291965458) (lf 3178761) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 3288719403) (lf 139650191573046) (lf 3288719403) (lf 3288719403)) (lf 1477224662940811272) (lf 7181459491)) (node (node (lf 981871590655615122) (lf 3309873) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608667668) (lf 138555109113976) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714443) (lf 131407546245323)) (node (node (lf 3422871587) (lf 3440987) (lf 3422871587) (lf 3422871587)) (lf 1116994424628641944) (lf 122060220711062) (lf 69826572574767))) (node (node (node (lf 82814444134824463330082835) (lf 16980476092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560081976655523119240) (lf 116558433779736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033746499) (lf 140202833862863)) (node (node (lf 1253401) (lf 3522835) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 1867876) (lf 16040452267) (lf 16040452267)) (lf 129206509478091) (lf 130307766132963)) (node (node (lf 10805813403) (lf 3440955) (lf 10805813403) (lf 10805813403)) (lf 31339772796951) (lf 132506252353741) (lf 68727060930667)) (node (node (lf 29139809902627) (lf 3375461) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559979) (lf 1794139) (lf 1144046262788374734))) (node (node (node (lf 46732801155093) (lf 1153061708313116862) (lf 46732801155093) (lf 46732801155093)) (node (lf 129205167038635) (lf 119858042454056) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 53332690051153)) (node (node (lf 101715631349911) (lf 3244315) (lf 101715631349911) (lf 101715631349911)) (node (lf 97318457409704) (lf 123159664394326) (lf 97318457409704) (lf 97318457409704)) (lf 7315497035) (lf 7449894951)) (node (node (lf 6375596055) (lf 3375433) (lf 6375596055) (lf 6375596055)) (lf 100617327796375) (lf 51132995625029) (lf 110016824881924623630434348)) (node (node (lf 125906229469349) (lf 3178861) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504349) (lf 122060489179290) (lf 141303419363561)))) (node (node (node (node (lf 1245321) (lf 1859763) (lf 1245321) (lf 1245321)) (node (lf 100066833784994) (lf 3375481) (lf 100066833784994) (lf 100066833784994)) (lf 1564735) (lf 105181121531399715726917660)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 11879686315) (lf 139650057355316) (lf 11879686315) (lf 11879686315)) (lf 647239) (lf 1153045214564843680)) (node (node (lf 10404224882845128286226) (lf 3408169) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 128658162139236) (lf 12550824099) (lf 12550824099)) (lf 6375989323) (lf 61030211084331)) (node (node (lf 123705863954585) (lf 3424597) (lf 123705863954585) (lf 123705863954585)) (lf 101717107974297) (lf 1540282755446358086) (lf 8855504637150434525356))) (node (node (node (lf 1695919) (lf 1153058409375531192) (lf 1695919) (lf 1695919)) (node (lf 92919941079177) (lf 3359103) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833775) (lf 69825364451359)) (node (node (lf 100615985504407) (lf 3178765) (lf 100615985504407) (lf 100615985504407)) (node (lf 3154468903) (lf 119859250413626) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 15772442819)) (node (node (lf 1286173) (lf 3473717) (lf 1286173) (lf 1286173)) (lf 103915996995733) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 87650737709102135901454371) (lf 3342685) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 34638710399019) (lf 136904298930391) (lf 69826438324303))) (node (node (node (lf 10403111059) (lf 210015244632158) (lf 10403111059) (lf 10403111059)) (node (lf 1400875) (lf 125354526933016) (lf 1400875) (lf 1400875)) (lf 97322144410151951708749891) (lf 122610245099679)) (node (node (lf 31337759301641) (lf 3277077) (lf 31337759301641) (lf 31337759301641)) (node (lf 8781505959783715651750) (lf 2064508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416439491) (lf 130307497681061)) (node (node (lf 12684894365) (lf 3195197) (lf 12684894365) (lf 12684894365)) (lf 34638307680295) (lf 131956429430988) (lf 59930565189709)) (node (node (lf 55528357437477) (lf 3506533) (lf 55528357437477) (lf 55528357437477)) (lf 103916399583387) (lf 51133398278219) (lf 1144045712696787118))) (node (node (node (lf 10182981059645553156114) (lf 141304359002337) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 129205167022243) (lf 131952670539816) (lf 129205167022243) (lf 129205167022243)) (lf 55531042086981) (lf 1585320401457348688)) (node (node (lf 101715094446217) (lf 3178785) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691421747) (lf 136353804124246) (lf 3691421747) (lf 3691421747)) (lf 6241755205) (lf 196819964149798)) (node (node (lf 12819112095) (lf 3490121) (lf 12819112095) (lf 12819112095)) (lf 828762948696850582) (lf 1531274456545771588) (lf 132507057873101)) (node (node (lf 1026919682362613922) (lf 3342701) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 68723570810925) (lf 53332555817037) (lf 132507057856721)))) (node (node (node (node (lf 630829) (lf 25233924152) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 3473785) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705583) (lf 53332690034767)) (node (node (lf 47830836387863) (lf 3326211) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686309) (lf 117659958689846) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 827491)) (node (node (lf 102814874558611) (lf 3162411) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834789) (lf 139653278580836) (lf 33538661834789) (lf 33538661834789)) (lf 7449862223) (lf 61030076801099)) (node (node (lf 123156108132504) (lf 3359063) (lf 123156108132504) (lf 123156108132504)) (lf 136901614297241) (lf 12617996332616565440534) (lf 1957999))) (node (node (node (lf 1812111379) (lf 208915598770236) (lf 1812111379) (lf 1812111379)) (node (lf 128105521160359) (lf 3473791) (lf 128105521160359) (lf 128105521160359)) (lf 1144019321196298398) (lf 105785658228184424664121374)) (node (node (lf 118208171532435) (lf 3293453) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449468967) (lf 131953878499386) (lf 7449468967) (lf 7449468967)) (lf 50033081278531) (lf 59930162520133)) (node (node (lf 6241361947) (lf 3408183) (lf 6241361947) (lf 6241361947)) (lf 101716973625493) (lf 62128917192783) (lf 129207851638955)) (node (node (lf 15235063971) (lf 3318163) (lf 15235063971) (lf 15235063971)) (lf 34638576115755) (lf 123709622493337) (lf 110621361578709332567638062))) (node (node (node (lf 1220629) (lf 1720444884026638398) (lf 1220629) (lf 1220629)) (node (lf 58827831861283) (lf 138548666662936) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 140202699579551)) (node (node (lf 10330428900450345598996) (lf 3277079) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62125695672361) (lf 123159530176596) (lf 62125695672361) (lf 62125695672361)) (lf 981897982156300482) (lf 128108474179749)) (node (node (lf 2214846491) (lf 3277119) (lf 2214846491) (lf 2214846491)) (lf 11437260579666835947542) (lf 5704933395) (lf 68727060930661)) (node (node (lf 10773348923201055662114) (lf 3424615) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 102816351084699) (lf 12765570287955625000986) (lf 1657386792662171728))) (node (node (node (lf 99516339626131) (lf 141304224751857) (lf 99516339626131) (lf 99516339626131)) (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (lf 125908377182403) (lf 1585320401323032608)) (node (node (lf 6789122479188201341064) (lf 3359011) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959873587) (lf 125358956118106) (lf 3959873587) (lf 3959873587)) (lf 13758980293) (lf 1612349146315407398)) (node (node (lf 14966579355) (lf 3260747) (lf 14966579355) (lf 14966579355)) (lf 31339772813353) (lf 1531274456545656852) (lf 130307900350637)) (node (node (lf 2751782947) (lf 3375473) (lf 2751782947) (lf 2751782947)) (lf 103916399665325) (lf 68725718605909) (lf 132506789224625))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x285c6acc8ad133e355e24c85969aab1d5441e4d53903a01bc6a8ca21185a15e26a7c06f0651353635087551a9711d46a4c6c51692274a6a3c74f1a8b20f4451c8a31455350e23a8d418d8a30a42bb4d3f84b6097c2ef85dd021e04544bcc4c3097a2d9a244ca2512f1104622d84ff0911103e2088023081d34f64208a29115a28dc5a84ccd8a9e333269dc059018934e628285030dc534de58585b715e134d61c5801301c9341e24f84649267341c4994d338b6a16b2698cba7103934be16488029a5b08341284d2b841e0dda4cac57b132a228e4518d2994322072693cc97103925d650389749a4b287c40e4d238e961b8a690c68b0209347e30e86789a3b107465e4d1b983e286268cc7a719e9345e1d288329a2b0e944184bf197e21bd2689c37d106534460fe83769a1f20f4686cc0b1451310e3d38c429a171f045dc4d09945e20f2683ca2d122d34163138cbd1a072fb42cb4d01943a268a67fca39133d2dfe5bf885699fb2f644e74cfb8062109c4afc8c913f6257a67cc1ef0e061b924abca2712ad33b6205840919d933de3538cf589321bd2679c6b1103133c60f787030d621dcc3724cef91b2289447b4cab8a2232aa676c78b005126e651289b8919b2704450c03111422332675c3f1078933a62a3867c99cf276c51c896e99cb158430e85de99c7189c6424ce1932a28b44e24cdf902615ea66ec6750969336e2a384b499b30e6441a4cd788b2128266ac12b07d124763c38028915722ac48e4919943a2462669cc0b139d33463dd8856999f30ac5eb4915927a22b448a822e999b1e1c4064c9d8f163272665cb4712692fc65f889e299932d1c4cb4cc78f4e331634f86f499871a7c37d4cc18d3e1e9c37b4cbf862210c41f14cbd8c4e216a65dc85919732d6c51b4cb79816270a471cca711c530f64358c3d10d932d6168803896ff2dfc51b4cb38bf219e2658c399106522a64548a21104132be3158cad8cfa32ae2898856995325541fe4ca7945a24ca652cc3510ad328e32085aa994325c464fca2d13a132763c6802899372884473c9cd11cd32663d886fe992f229450d48eb944a23aa64ac7a710b1324e4528a1b103d32460c28442991f0fac4264c8d86160f8a645c03102322314476ca2711d932263af8bd4990f22b451b8c858f4e215a641c5970a3a215a640c7ad10ad31fe4568a3710b531f620183e298f70c441ba4c7986821ba263bca37115a27fc3f04c75943e2e7c37b4c73890200a2638c5590af5246e184839906e9229e453891a98df2054636c93114722822635c65318d3136c2f94c6788f6160a632c7910051318e4568a3710ad3186411884118bf286462eca2d1455316e4518a2b10813166605893098af16cc41a4c558b6620ca629c9331146245c1174c498b6e3122628c8a313b9313e310885a989b186c2d54c4b8b62312632585aa97eb2fd41174c478cae16ba622cbe3064d310e4568a3710b1310646287bd006130fe195893b915624ea61ec65f18771f2401c4c39932a228c61bca19104130d660688209867208c50c8a2d12660caa618c309072a0dda617c57b185b22a44cd4c2b8af630a64ea8a071331309e1958c259336308e4e68938984325c460fca2d132930761d1883498371a7c19586c918332e3449b4c178f76216260ac1ef0499304e3d38c11904a303e42c8c0d942e302e51c8a3698131bd4603cbd9142d301650d8a1d1405300e32a85ae980317e44204bff892e1bd25fec69f0d912fee4ba8a07143d244650a891097f30f0c4a5c8ad12952fde4568a1710452fd648d88a7143e208a5f9ca2117e312c44bbc8a912ed2fbe24e85970a3e1bd25f6c9a317d7287451e4be98d4e2052317c5610c5e2f9e24e859697cb123437a4be390462e965d2893297c30c241cc837697bf2214417492591e227ec4924bdd85f20fc41934bdb85ee0dfc101832b0df624c45ecca3913b52f5e23a86c897ab1a7c3634bd390f6170c4194bd18106161a5e7c55b10292f362d985aa97970abc1304bc98dce1b94283878900512f1e37386e50a0e120a5e2c53317752f0e13b874897831a843a68724977f1a843aa8722977b28a44f3ca3913cd2eee16a8038977321e44344bb78d421caa5dac5010be12ece51c8914976314044244baf87aa17b25d6c435086600e25d5c6b510312ea63e3887510d12e9e4e88ba5945a28625d1c0a9014e2d3a5d0c943173f281c4f04b9d80be15e25cdc327173307343744b97886a197c4384b9587c62e4e0c285ec972304ac2f64b8f8d8a2e3645389d4971702841af4b8984060d725c3c5990af22e165bf899e9707196c5c0c65900712dfe456899296fb1ba4371870503e52d664568b5896cb001c0ed8b6496f7101c5ab4b798e861d241548b778a0200a25bac8c516e7008444bc89711712dc63d086f696df22440034b6d8d6e13743a34b6b80d22da60388b67800e2d960108891144a22da5b1c82306ba2d8650b8b5f947224f25aec99f16b722b450b881c96b3276c37a4b578f061e040144b5589b62d4e32c85e896a3107442c4b4f840e08245a6c0070062225451388c4969723140184b49907a2d1e4528a2e968b205440f8a091472285a5a1c45d08b61d025a0c0bb0b592cfe0418588967b07bc3734b3b96722a6c59d838703de29a259dc37d06862ce654d8b3787062a0a59ac1510051) (ReplayFast.packedGroup 6 0x6042d74efb863a1f243e38adb0072371432f8c9d10da101c21c81811d6b3ad42d74d6b8016003475949e1941e28245038a3913aa278449886c50dea1bdc194846b092e35aa12ec7c11dee1a7c3e487c70f3e3c0457180391b8a05743a58c9d026e101c0a98ab305f23bec56e856104b93c0634f8f009e0f054c2f84f019b8a3bf4780858a9c1736047058dfa9e0b126440a8c510de9097640a8a0f1416281c51689ed13421c8c392862f097a096c12e4f018f3e37143a58f0084bb09745ba4f03944a230a5c7cb8f141d306660c83269e03119c24c8cfc9dff116c2704cfd8dea33f43624efd82b2327277bcef30f921f0458d8b1715c21a9c6e287e7193a20bc20381530b6616f455d8af116160be424c8ef71df2158457f8efb970617b277cc8151c16165a77bc61b0c3a17b457f4ef390ea21e45974ef19b8a21347788ef3193a3bd60ac840b0b0e16cc5494ef399da2a1a778cced15093bbe447886893f328944fc4eed806202ac46489fb11bd274651689d09dd70be41934ee98aee30a43644ee79d6e165a772cba106b93b8e23a84ad184215da770c1cd17a93b7e3b186c69dbb21cc4344edb90f220ba76cc1fd0df539ce34f8e729daf0c441bd4ed58ebe11d4769c83d1da333242bb4997943a265a2cac5950965274e50e89d291cb28744724e839d0628fa5edc1d917b53b3e39f85f29d5b1d7c7564ecd943a25ca765c1430cf13b2635387b11c59251e4b289469d8f1cfc1f44ec580b604b2761c7a10de92fee40e8bfb09593b0634f875f1ab93afe18888189d7b1e7c3a14ebb80ae0f8a75cc1d906553ade5cf89a497ef2fdc4ed4eb58942002c00684611d670c6c40c4beb902a215c5f58a0c9d6318846424eaf8ebe3512756c83d145e28744ef8cc69d571e7c42c4ea9861633ca621cc4314513a9e0de86e89d4b0db440c4ea38f4628dc6f34ea1891a165a74fca3f0fc628165038a049d3b126474dc5470959346e40e8d1b0aed3a6618788189d2f188471d4c239336308c1944e9590d23a4e3cf8e9189323312747c74d1b993a363d384991d17340c42b435b86b61bf2463c8c700613a260508d869813302440e49a3943a268c6ab4e8789323a162cb89a51d07281c4f086f49d031e146e34e7f806223244fd88fd031d39f63cf88089cf70c2440c4e798f6238ea73bc41d05fe216c712835e939727344e54e758e9e20f25decbbd0e4939ce3af86c4933f073436348ad933e22b451488409ce31d2c3724e6f87e22102736c741102e0f8a735ccff13852ece40a822f17662822734c81f0ebe286a733ce230df939965ec8a28946f1f7c51b8e63947227fa730cd0d1081397e41e8e5d9a1a215a72dca1b103d39666438a289caf1e9c71d4e5598ba2712729c39f020927464e88bd49ca31e8435386f497871ae45e14e4f8e96212a726c41710d537ae2468dea9c8b017c722493d927a276c1ae8e4b8dee105c3cf886a9c9302ec6994e47875602241d74e4588ce1622721ce0d103139060ec8bd49c7f1cec1f44e3d8b76345a71dccb910ad38e665c8de6914b277c4528e37947a215a71ace2b190e270a719c7d50e8138c63a586c49c5f01bc1954e2d84061bda715c5470ced38a610188150dee31466288a0a96ff2dfc2bc4e2786ba389651e8941943a2502711ca3d1c4328744ef4e1f83b20c9c60c8bd69c3b290461685769c370e0c40f4e1980de35466a888229c2f02ec0824e158932151c2cb899f115a270c33b4e13934e27344a24e119b020d745058a2d127d383e4568a0910293836004800b0d75382e4d08a2d141538262ac849908ea165c5c285769c0f0fac4204e0583b20cba701c99f115a270c33c4e018722208a5c3c559170d37fe67f8a169bfb30e46ed4dfb81421662454c5991152269a6fbc8ad012e37da6fcc993014222b46fbc99f0b3137a66f483289beb11d42bb4df38f3e201a6f8c5590aed37be2a38ded8c3a19da6f5c79f0de937a667f89309bcf1e8c42b4de58f3e21a26f1c39d06ed37866988bd69bbf189c6e74ddd874620c26edc5590af137663cf8cf4916f00842628489116d375e69886c69bab20945d386c69ba715645a24dd19042285c4568a371b9f1ec442b4dcd8d421b1a6e5c4e10be5372602885ae9b8f21d44254dc590ea21226e1cbe3065d37066ae8475185536fe35d88189b7b28dc45689cf0d8d36ee24c8db98f621bd26dbc7a31b6b189c42b4db38ab218242bc8cc9108536c617f8b889b5f2d1c6c24dad843e1f825a3cb4713a536ae1cc8309068536a62a387de9b4f151c3f24da589321bea6d1c7b10ded36862b08d569b3f11cc3624d9d88d612442584d9b8ac6224a6ccc61b0bd1365e44188489b2b182441e4d938e96213a6c8c2030df5363e3058d8d8aba157c5b34d8b90462d841af4d898d421d5c23b86c491c324f451c88e09b0f12642cd4d858eaa20fa6c1c87f1091360617f88149aff1a846bec74d0d8935ee2cd84a901c12256513889496eb2dd40184d798142166a6bbc0a106c135d667384ac96b312642a387df16b227fa6b9c2f706bd35c6395872509de13126b7c06b065131c60378c709adb1bdc5adcb5b13b535ae0308b4e9ad322dc0104d67801a13826b2c3eb1ac7228c4204b4998be208250dcb49143535862ac8d5f80de15e26aec4750d892dbe1c788209127224c5b74d5b903a)) (q (ReplayFast.packedGroup 6 0x26342b54521930a148222bc96708ad23ce4b48456852b24a414a41b7920606da467c901036d232e48281b6919323fc0db414d91ea0532460c8f30299013e467804e8063232c01848bd919200c2010c8c1004122ee45d8020913f22f40104007913e001a44ec89d000d226e44d8006913322640034b8f8d422e3a214c7a7085133f634f8cfc9c87016c7214d818d3e36027d3c6b11f4d3eee3d08cf699331a9c64c4c7d861631f27afc2991ebd2f2e1408bca9dff13fc77f4fb98e0a20d27dbc1e303d609ea448c69f0d521aac00381df112228944834fb5852e0bc27d9c02708292fa626d85e8941728b45058be89f63136c3a04faf900a14a44064fad894e1f7a7d5c4db0a6d3e461c08b8a93db281c4f64a2b945620824f4c7370be124d650e8934918b28b44f448b99f2a1edc01888c5144e22e47c8875d0eb600827d4c26705ad3e9e3be874109fe1b8a515ca2b14313e960bf83e29f47158456d4fa180c2037a7cfc7770ef200a27cec26f07c13c0e78180309f370a7413d4f9981423ce624c8f389f2f192c4364479896612d422384789f2b183c7c9c3f910813e4641f883d07f20fdc30680209f1f0b0415f835c9f1b10947c5c62d10b53e2603583f906513e1e0a48328917f00844df88be9f0b18c47c1c5610b2d3e0640786c49eff1d2c3744f7d8e9e20fa7bdc5f915b93de6402850510153dde2a38a371b693dd617b80a107020d84709859c9ee731744d04973943a25cc2594f71891a169a79acf350fbd3dbe04b83609edb1e9c5724f6b88a21bd27b4c69f15c1225644a80069ecf17e473a489785c2008444b892c92db28544b64f6580be0ca27b1c74d15c53d86029815101253d7e0dd81f89ebb070c0e083e09eb717e441e4f5997da37ea7abcd0d107d28ae5168a2b107d257e10386ab0ded10a63d487ab0062257c2144f558c42373a7a9c4d50bd13d4613b83e09e9f186c71d4f4d86160f827a5c4670d913aee18c8eba9e9319544384f4783fa092a7a2c1890cf93d0e5ad86fa9e733ce437a4f418e0a20c2731c7df13b7398c4ed4f3f89b2119279ec6a715c53cee2b08adc9e73203c2cd4f378fc23cd641f8f3398ba280248ec3e907c2054c5bc48c3944a230c3d480308f2b1e2448e47938f26009c3ca4f3185c23cbe0188f0312553cb673286f693bf28744ef86f69e570bfc20e83c49e532d4454d4f27804a008c3cb4f25909a3c8e2f685e905523c660a98bb1005110fe0c08185179910f621f803308793c5624c881d1bfe1672765ca2f138e183c76588409e1728dc5a84ef790223a0c42c4ef5859e09ea778c025004e103275ac1850881371e2a387a10e9e1f7a6c0c81f180e1bea6a1c347068605640474d418a0a154261ec69f1a850cc63838ddc84bb3c6443c8c3d1e3221e419887c9058e21a43258f150e0e097249ec4750ab6350212ec8791e32097419887c9058e10dc434864b1e2a3bdc404893d1b0229fa49ec8791e3209745d683310f920b1c434864b1e2a3bdc404893d1502360664e8c518816213249ec8791e32097479183310f920b1c434864b1e2a2f3c77b880910360bfc49e8c509943282c40a4c518e963c2c64e8ef5109924f643c893d06fa0e1441985bb149924f61018331058e1f2443c88690c963c6478a8ef710121a7c3a5825d1036163c49e8a39139e35747784bf1894e19da198cf19066200e25e7c701159d28260f286e4866b28e45048d80866321e432f88690f3e06045e68d0b08723c645d684171e463ad42d585af0b76123466b84a108c2206417a8ca11b8e0cd419889d510621c1c567869f17e229bc53586f518a22f3a5f8ca4d158e11d40098bf099431e7c3a587850fce20c41be83a31e4e1a7c7858f25153a292423a80130d8a32842584f27954a2c5c53986a71e4b080c77286f49e473c6443c865510da21a43e48f2180723c7e0be85ec9337266c5e789cd1421097678c887904ba3c764f08f1b8f9210cc4354f198cba2ea278bc65f1e1b197401c425d90f209744264ef38ab637d24eac7010dd5097643c8f0d0f8e1f244ea8dc505521e143c587e7106220bc1be85bb04ba19542f68c6d82a600a24eac2f905ee3bca12ec81b107209743e083eb13aa2bfc52b8b1700de1a9c5e78c6d06513c4e150840c9e1b21e4434886b0c96197432f8f0d106220bc2dd8f13073a10ec1638f15900a202c3c585509e270c7478883a89e1b21e443588690cba197c32a87010e0e3bdc7868f11886e00e2786c3eb08760b1c404874b1dfa3bec7868f0f85f20bdc54c4f0d959e3c2c60c837f15353c2e34f8a6f171e29aa77dc5b30b0d2e3e23a8b8f179d3bde3fb88489de73bcc4f0c039175a2782779ca991c3f00e421c89e18cbe21b24eac8751b8a1f9c418837d0fda1d2c34f83eb08ea387c36289cf13aa28e4503893706520c9c03781cd148a005c1ce824f149207f449e425d8f8e1f24779825d1dee3bec6e28efd1e161f9c41785b3193a101c55a82f9007205742e08a5110620df43a5869f07d61e7c7868c1914da0e7454f89e11b0130660ec8c191c813c2e57b80391e16162a786c25d1de63bdc77d8dc51dfa1e2c3f3874b0d3e0fac3e487c71026162c64e84071e1a3c2c01c4f0d88ce0c7457b8831090a002c006845d10321b1418d89d5073a281c536893703b20df41934f0b8cbe335c784c86d1e03) (q (ReplayFast.packedGroup 6 0x41d603785f50af1114e229907521222b5a854cfd9083a0dfc10190a2a14f3a345955091a1222b62852c77b109142468488a82a147389480c50a18d4e3a1a84fc7010dc9424680d8ac921222b2a84ec11900ea2354477509b883a0d7a5f5c6a70f622faa84bca3b10ad4246848869d212d42666fd8aa8a12f158484a8ad30e021e1437184670932165c4d2892912ea290425688570a721e7c40150958ac23a32849c9a3147942462b082f9211f126477c508d8f4e2b4a83ad0751505422e3d88e96a0eb2b6483a8ac8a10f1ec4579507594d2406c83a9087147a41ce64b9072a11311fc232508795aa0e3442b880f1042285c67f86ed0b2d42162b09083930a34a2840c561159541fe3d88b0088a7114c567507d8d4e2c5a821c7b1162d114e1d9904308a541ee3638b4b0eae2dca83ad075159541e6210841f16e941d617c85611c1e285c83a881d14f141de40b8374a0eb0be42b08e0f142e41ce56a9071871a207a821d01b20862b22837c0d10cf1410e8218acaa0db20cc1cf8a4ca087410c566506b9132248c13150698b82419e1cf8832a087410c541505d822a2d9a821ca6920860be42b0869f130a28ec42d8ad8a087076417c85610ada1a7c7078905130a3be44e189311252259c51d859920862b6282cc8d51175410e0b6841f10ae147445e8f0311ae23f482c85df0cf2043c821505985f217ec2fb8d6907da0cb4775803d071601d2821c3b9031e0e2c775445388a62ac281cc96920b2177a229c453206640e45858af10c3a2bfa81cd03905f2410c5768aef0ab6418a821cacd0c3a2b2a81eca6f160a07641c6882120862862229d05d15c22c2c5468af115fe17d417c855908a6307c4b489850af215dc2ee845500d213ac833859719fe270c33b850d2079419e2fa857709d615e403484550a2a40f2229c55905f217d44d089c50b2e19dc2298e0f13264192229c5f50cee143c2299065132625942ef85dd022a13a481ec6ab0d4e40f2832c4a70aed4176563905d15da2a1c577855b05f2418e2fa90619bea264c82fc69f1c1d41765658acd150617d42ac82f90d3e241461685591be915d62ba832ca0b70be44c25049a09228f2813d027022d41662cc869f02ce261408b82fb113223ba82bc161008a04e408b5055873e20c2829c8dd118d41461898214a09f3f64826c9851475412e3a58848a0931a7c4814cef82c2043c08a818f19de02aa823c18f208b227c47e497f831e131c4bf88fca0870be460f8ca7130a0cac77586a30d4a01c403483ed112635a4820c60708ee15da81fc69f1c5140f6263889912f940ee40e9031143140e65459037951218745435035a046207a819cadf15ba187456d50318d3e2612817c8f9031d40b652a902914a540ae47b818ea053156c2fa86770cf232ac45e88fd031e04e40a085df0af2265c4d7502791da2d2a812c5610b3132be33c8caf0c0e2dd2811ca69071a2a0a810c81f203f407c1c3838d14fd407e531838314c9406e80d901d15fa18c4577501d8c42189c576501b962a2bec30e8b08a0330bfc1ae501784d21d1280acb110bf22c12809c277123940462a2853f16e9403e050859ca01b40345328391149140361c483871489402e5538755154940260bf812ea00f0e440098232a00b1e5401484810dd1400e16782d3039540065558ac11fb22cc27ffc2771f3e1d0a7fecf9f0e813fee01b852d1ff31d244d582789fef14c429684649feb371c52d4ff38306032a7f8c5270aa9368e3538da29fdf3fac5584fed883a2a6a7f5cfd915353f7e7ef8fe9964e1d5458f4fe79fb22aa46f38aa69fcb2c9c5968fe38f421c8a7f0c17f02593f7e5938fdb163d3f7634f87550d893f6e35086c49f7f3efc590875516313f6620e885a9faf151c00984b29fab14d43338fd380661f527e8c5350faa3f3e01986689f9b1ae4332c30d1031198633280350cc13f2e3f787f50e813f2635b88189f8f060c0634fc5830603327e1c7a116193f061868819037e0d0a7dfc74f0ebe2c5a7dec6b108fe13742c58741135617c43be8b349f6b2c2c2fc8afe9943294c0508aa0947300340e384df0e9128b635b8a278d72003a512c47f001d28760608374941f116c23d8a0e93e3002418789f0942b0fc43af89fb1427332c41f4a11804a04b2507c74113561e72506c743140f1ba44d3c1bb134d27ee0ec8bdc93e3020c4e6c347068a0a940fa49bf89ba1354242858293670c4c18a800e93631ac423f89ad89ba11924d5c741053a1d224d3c29903e526460eb8bd492c70b0c7da402192c60082003c963000d00c64df8030913b26fc44e4981937e260245ec9fb1179227e4fd889e913727ec44d497f93f625fa45ac9fb1169226650a8898929328544a4490b942a242a46eca1511b9235650a88d49167285445948ff944e23fa4c7ca2713e1263651389b292f7289c4bd4921944e2482484ca271211234e51388d291eb289447a491f944a247a46cca2511b1240e50e8902930b28b465048cf945a233a4b4ca2d13592536516894c919328e44644965947226aa14ac9650529232e4b288ca809f2594027495392ca254a474c96511d123ce4e688f2829b27340a64967939a26c2494c9cd134d1486503852088af281c22b41b7940e06da40aca131029241650888149207283440a4901941e20522b5c9910ad523fe4c7856a91eb) (ReplayFast.packedGroup 6 0xe3440f8a1716be0be47b588552079448e194813b078940f653d8b2f071a40f43cf87b1164a1ac440c8313062a003c26e87a70e821dcc59548ff91fe261281ecb8915593dae57c8a7b165e2ba41c6881f1432329c87e8a171816287c5cf894d0b9e0be442c8b51083e2ab45a590e714be40f41938329039e0184035911f112a1ab47b58984a07b2be45a88aad15d2439c52f8859083e2d2c53d8b2f194e43f4462838d05f2173c1f783b716e6448c1958061207a2c94358881906260c540078445112a23fc892c6ab130940f687a86ad2079448e5a88aad039a448c59286b110320c4c18a800f08fe1b9c37487730e21448e46286a721eb1c94277872aa00f189c315862d0c3629ec597838d103e286465390fd193e2c740ec911107de43d457c8a171816287c4538a0510b22d4420f8aad16963c0c5b9892b21ce445c171900714bd44866688b4aa23f23b44908263079200fc08c511d92422d2a88dc6b10efe1ba288cc0130969445e3b085450fbd43d60ec869f1c821ef487a507b8d421ee483d5115871a2b52889c77b1dfd44460ec8be31dd5443e0ec86cca21b28f4885cc9315a944268118c929e4b001c7928ad6a20f1e9c5954619804226dc30c4f259e4a2b1a645c2bb19153c8e4268f231091427601f909c9e4b0ecc783c84d10920aa47928f070ef61e3c014815302b217c42c591058a5a3bfa881c2db07893c1e426884905523c94783815900522ec42f880531fc13c1e154858b0a0e1214014845b1e0d001e0038a82a2031aa487cc6ab169940f635788951696107c3dc8858800f001c5664c278d4e383a229c7a316a10b6e4a98a42836f1e9c587400795b206dc2298a69000e0e3416d86210c5a18ac56e8b07207a2bfc4108a19142e288460f8ca71816272c6138b4b118e3c0c47b90f921fa43fc6af85770af201c45b984f121b943fe305860716e543f61c690c585f2431287ccadd071a0be42ae855f1132073c1958eeb00e201bc2b883ed031e2dcc83fc5410cfd0b6e534838d158e208450b8a211816272c42b82db207a2bfc58390a520fd40f61c688211432329c64f881b05f2076481e9029865615ce40785730d910b6e42d841f08420ee4814400795ae001c87782daa05b16ec41788330e020e7c5818e4f8f4e3ca2613c41f10b21ee48528b008a1b073c0ea8d8c85b72b2c56a885710b6107c21082f907662b1c2ad85f505b60ee487c85bb14ae40b485289c7138a296448189690e3e17721dcc5f50ab60be41c5806f1abe264c4ce89651276177c1dc832885b7076416d85bb0a1a40b44e38475132e15da286c38b05290b6e419837d052a41b47f7429580de309c6af40079482272c51d8969147a265c17c8e4f15ce2c142ad85f50c42240c6af85df0bba043c08a8113000e2c6c14a90a516450a5622a8a3b12d2290c69f86af097a130438c8895112635a45a583ed03aa0b6c14a400788aa1a843528895000e23e44c1818f0cf613a428684c69c9f43bc7278acaa1f715742af8892a1ef181c8674e4f947a265c72790f7158e156c2fa8d5f21f216ec52c90a514ad43e683690a9a1522a6a87bc2f9158e156c5f54e4f947a265c727837d071620cc2dd8a4f0ab617d46fa4e4f83b228f449a8eeb07d61a7c51e89d31c9e1b1a0dbc1b7159943ce3d88858836f06dc54150ed8ad2226247ac41d1b6106de56c81b708a623d453490ed159e0e3417c881f143243cc56b50f58d922d2c27c8b72a1e707641c68ca7191e0c9a878c76f004227da876cacf21da43be3108acaa1db2b5c56a869f03b20be42d9883306fa42f451d90b115a243ae3ba884891eb23d45344ea38e9a151c75150d7903e30347ec48f595b206dc22982f911ea435c30d862115fe2c1435081d90b66169c419848d06fa42f44ee8db8a1d316cc41750d7a1ae28ec6e750d7959e1a8417c8985129a2b2c3d888571482272c51e8e2121ad23d617c856d0b1e0e34866862115fe1a840ec881f1432327c65389850d8e1b24193832b00861d5c3ac844b07de23d46b450e383b242f2866c38d1ba142f664f8ca70d92391419541b7a17a43348718b15162629c457e8b11151642941c686350c6e06dc58650e78b6a439605d85aaa1c7433430d90bd08a6438c310862d0c5629bc5448b07160a4294580838d1042286450f8a21173e239c65382f90f621a9c6d186f5130a08040ff848d0926231c44c80490086169c19585b50446038452950e3a19a42f45988a7d16662c2454b90a5071a187c3118b27036f207c50c81b7143d438635690df8ace261286ec18f0cfd06de5cf82f90d4e26142b4856721b61bdc3da88c71132097c0e781b6a1b708040ff8b4ca19b433456c496b83163c0c4b550d98b6a160a866d0bd219a2b5a86bc5670ad21a9c3d882f91b461bd410081ff092e226485f8893118e10841e283ef07da35a486ac5f7219d433686690d3947a325c868c81d15a9433e2a08676a19b215c865c7b1214a2b42864c6e70dc60a9c0f94d399a721542859d0b30b0d431e05d8374a18b0fb40ea8326a17b114c85e8ad6a1872b2c860c621159942fe2b4856702262d3285ec5b3105e160c36d8848a17719dc2a38ad2a173151c59050b7898e42d62448d68a167160c02f86db06520fac42850b1a11a215a857cbeb15a142b644d88de9cd739ac71550ab8ab23a32848cbed10ad)))) (q (q (ReplayFast.packedGroup 6 0x3e5451e894f083e10848d691c32346215c8dace6f0c1a0fc441f8f9508420be45b981d5050e0a341e48119009a46d470751c5945e4702247c48f2217442c51747b78f6e098a247ce6f1f2a18348e289351d9a340464b848e895f161c573448f85f2431444f88d707e20ca402f8b73083e10844108ae7169618ac2c3858b08ce14ec8e48061002646fc24784aea3932b9c03a8a5d008600f42da859915ed47162e791c11276288c51e894f07e220fc737860d1f2a107c20e842110422b9c55591c310ae1e7c45c8b23238a1dac58d86b11f7a471e4d98818a38b28f420f842122432dcc89051c3883e108417c83f10c3618ac5a58b73050e454c1e451c1947a253c737860d1f2a107c21082f907e23bac86291b3039e2dcc45f83c91696249c31582631172215a8dcc41f084246e28dfceeb218a46f60e78b66a37715940228598a373208450c8ca7218a2dcc5a5862b234546de23f8582a36b1bbc11651b385f24314194889f007e46c647881188ad70004002856aa34728f44e388f923462d2a8d7cbe321f946b651e89c711e223ac45e88f70c56468e655818f0cf915ce56c80070ae6468c566472185f228bc51489351206252c1e283c3036a1c84131801b03aa0464034832ca33b0be41f891a9182e28f451d893518ba253480390c51cde0f14308919d235723ac6b451a985f20fc445e8f0311e246a4737883f0c22184c6b48bf9a18a0a1c5fc8930a3530be45178a29126a252c8ce83c4a34f467c56451a58e42098a8d1c6091cde28a4605885b0c5618b442c83f105f2252c1e182bb078a28bc49a89970b9e462c45e8b4b11e20464038832d0af2069c8b851a180e20cb28cfc5bb21c9460e0e79182a33b0be4803832900d204628cdc07123330cb42bc81cf22e1462e2af80690af115ce003918b0ae62b328cbcb9f120146562e38832990718e464151938a3a165a681c6391a0633422b9ca690c1239bc51989cb1452302c5178935083e108417c83f1230a0e2c7f68a4d23260764196806913a6432c2b951939bee415456491491b6915ce5a591790ae6240a89cd1391fd9462e8c58a7114f218244518e6ea317107c21085cf23162c448c8c38d103e463e1c682f907e2286450b8c5d194e2534737883f21fa3bac803832909f6073c03485711ad222ec44c8e0f11d6247c3568119231b098c1e4518ba22a46128c4c5af03fa461e24686fca30b18247378a33139628a46058a2f126a265c20f842105f20fc47759007218a0ca40e78069230711b4865c62b219511b6781846d1695001e0038a82a3031a84547517f8f4e2a428bec48d095945ee7818b4b21fe45ec8b88d50a2f701b4031846d9ad211b444a51798d4a1a8c44a51778c4e44a2003c007159945d63d88b0c800f001c56b5173a1fe357c8b8c55d0abe22528b2c045015d337649c88e7185a24dc4ba8b8d00de004c23a916519ba34d28aec6b10dc9428e10190a310b13c960e08278989b24fc51d835f10b6025c626467b9042286465390c5200e28844e58a171816073c620915d0842107c42a8cae800f3c94003867b15b145be5af8b88a2d7156457d4df78b76419a33dcdf70cf645ac8118a78a2db32e442d516b8cf637dc88a5169891a33128a6c69f17ad32be8a6818f195d459e17c88211432329c195806f218a401c51089cb142e302c50f88a710b2216c316862b22c63c0c5a588f71ad243fc83f516588ea15dc4078bd6a2c70ad415f822ca2bf0aec5ba4c419042285c605885b0c5618b442c8a19194e401c4a68c1f039e0be48af81d521fe31028afd15922be15742bb9161889a26128afc89b113223c4463811905760f2a8aec8211432329c8038a171816307c42b88590c5a18ac20f8f03118e2d2c6b490ff08da456444c515b9042286465390c5200e28844e58c1f05f2216420f8f03118e2d2c47b8d6921fe11b48ac8899039e0cac037907f831e41fa8acc55f00d23542236c55d08da15da8abcc97129d453e1af8f8f20a602b28a6c8f711f23c0c87f90cb995619da6fbca690cf60df41bf838b1536293489b8831159200643138559134628f442b914903b211d442688490e96453c366815902ae273c6fb80fe934715644d1467b94d219ec86582f9229a186c42a913b129e21341f59155878a454e08485eca29b29a48658849227628f48a9914d159d454e42683eb14d21d2c17c8c18a2a311d4366514f993a2d5c8a2514d8ef61e148a5cad11bce2b4a8a4cacf0e0242328a3cb190f462c5a865c1d921962b3a8a2cad10f462b4a8a1c6a115e54506037913f88ea15fa89eca3d227724d489e513583fa368a33dc67b0c363c8a33dca6910ae28f449a90c5226a44f42108857039e076451e8935218a401c17c8a41139628ec4a68acf10921dec3c2884d15a22b4c1f5912d06520f14034815f113222ec30385450cf544d65349135083e215c51e8935200e44ec89ecc8f1dd544ee51f8a0503b22b3c424874b0f0a2b4c80887dea2732b2489bca4d0b7641b289ac5cf10ae28f451d894d126a401c17c884d07d60ca41e2806900de046447888eb11ee063c52089cb113e181c33c5133a08e19e2898c7e10fbe0b74808512f8e0220c2896c55d0d5a240a895c6b904da1d0a894c5590b31449e0508a44a07b1564481500785f20fbc03883289ed72ba453d8b2f200e189c315862d0c36) (ReplayFast.packedGroup 6 0x107c2108841107a19dc86583f309ea2dd24bfc2ff0e3f107425cc20316c5123e27e855083af075c3b58bd4800f001c56c40af89721772003ca69015e123c003837f071a0e2c38f91b515fa2a8c5888a5520d2470456f885b0bfe25fa8dad1e315422c1452991cb23823dec8f0497f9a1a39ba38fcacd015e0e2c24780070e3e46d44bf51cb954241a4529497fa22a02ba38fcf7b1cde28bc5148a3312ca302c4e58acb0c42215c5638621132e108417c855b120617742ef85190e3e115408785770cf219dc278897ea38337dc80d4f7b8c123dea057ca69015e2b328c2c6a911312fe64a68bf8a05b17fc8ee40af891e001c057912323c6472c40f8b05205a24c449d8c0b146a473442d502da3c6448c8c2856d13f62bfc8168a53239e442e42d8a3b18ba4752816d1e3221628a46058cbd205a2bb2885d1e30ada4752057c0af127628d47378b498bf22b2a057d1851692107c21082f907e23bac8628329039e02bc2fc86211cde28a451989651816272c8e08e6f1466272c5148c0b2057432c33c8f03028240aa057c41d1542471483480af14a52d265a485f9221639ba8e0d1d100c22f8e31090cb0cee2d2c5b9889509d2159c2ee4b49960a2d245f18c932381461617c83f1230a478c56e86091cde28a44a58c0b0786216442d8c17057618b48d451e38bf218848f0ce6f1a1a216a8c2d185158d477e0b38045023147765a48e6e891f123c56c51db857a0acc11851d99696475e29d84950965474e0b491b297f300fc02183c9130a0ae48b2448f891e2b324dac2f907e239bc41f84fb17f2185409f8149078a0ca449a894e91c70be41f88e6f107e13ec4998615028a05247c488e301c9185630a889f136924ce0ea90c5051a24cc119515f829215ce5f18328897713ec30a89b7235e0082247c5730b9e0be400383f1091e12ec535915f06fa474c42d8a3d1476340464b8c5d129a39bc7ca883f078a0f0c3068287113e23c440e8a79106616cc53691bb0232059c8e451d386fa189c53687b718aa29e23dbd01f071e1edc522515f85f20fc4891915f10b628f451d893518ba253477583291cde0f141e18283034e00fc30688bb117e227c485892711e2077c08c8d850056098a8afd12305f20fc4316862b22be28bc51489351296302c19483c50786216401f8c8aa2bf189c536862b0c5a186c89182f907e239bc41f860d0cde457c4108a790b663bec2c185a700be119c24691ad865224dc4ba84aca2bf0be450c8a17194e25346058eeb07862164148915e89770be41f88ac723ae0df41bf838d071612ec42d8a3d147624d4680894d078a0f0c62e85cf05f20fc47378f95107e18341438ad51066474c8d644bb8c4e12ec8d6883289772aac25d8a5ca3af448c8eb51d5a3aa448e17c83f12245475e2e782f907e2475c5178a29126a252c6058329078a216c01f862d023223bc46a91cf00e9475e2e791d585f20fc4737883f0c1a2fe48e6885b147a28ec4728935129a0ca41e2889f007e46cc46b816702be01d400980e2a3a735a444f88bb11d6235c8dd807502320cb40b381cf0b3a16642288898a2473e545178a29126a252c89151d19f2a332c7c451cf8c5618b417c83f1239a28bc51489351296302c19483c5078621640308c8aa39b18ac31682f907e239bc41f860d17f22dcc45f8b4b13ea473442c8a3d147624d44a691b30789473617c83f10f720aec3d783c30eda253c49a89fa97f30be45fc5059a0b201d28e5c2f907e2286450b8c5d194e25346058e6f1f2a0f1442d860d0c5a46ca247c48f14d1472624c859ca19f183486745218b6a14828e1c59d0b2e012405547b78c36189c8738a6c891f15cc003848f0f6e2b1c1c591b59fda41b42e08a4ca3472d1c41f51398d621ba24a8c05f0b0d237e3d88b228f6f001c2b99115091d1be60ea832c8ce323e45a5818f0a7619f2290c0bb06ea34cc18983150b06116400744bb8c36189c8738af6891f123c2e7867112a202be1f882f9126a0ca40308f891dd6073c862841f084202bc5188a29146627b44a58c0b139612ec42b8521236635a41e4891f0f6e3c0a290c857083e108417c83f10c1a432c5a587b1223d12ee20f842105f20fc43158855118e2d2c44c8b73223e12ec3ad86ad0e4502be1f882f9126a0ca40308f8913f64314775841f083a1084737883f0c1a46cc6b488bf237e3c0c4fa862b015e0f244a98a4310ae22e43d6876c815f24d47c4860d1ad23c0c315891f113e237c0e78e2111ca4594131890311721c742b1845110ae02bc51f85210cea038c11186f892a324d41f882f90652173c4a88a331396468c30781410cf2189c89c51ad8b66170452851a392a228cc4e58a291816252c49a90c5083e10848d1862b219632ac30690470cf9468e1f889351dd6073c17c8329218a22f45a588d7223e01d40218cad8d4e240a4a8c3f1126a3bac0e782f90652431420f84211cde3e5441f860d236635a45b9889f123e23e446b818f00ea010c78189030c5645941e4895112a6272c5218caca2cb1c6c13146718b9e253c5178a3d238a24dc4988939114e239c8d18e6f0c1a0fc441f8f950b9e19c442b85cf1f43334420f8421117a2d2c47891b48ce3107c20e842105f218ac3138671117a2d2c47888df16e60a1c1e4811922ca3e828d1c5cf238a24dc4538931145e39bc30683f1107e)) (q (ReplayFast.packedGroup 6 0x2b3a30cc5cf0ada0be41d9838b1ade431488985b31592189c2a38e2b0c321f7a889c38b019e161c2c18c8b00be3dac19583290be207641f5852d159e444c42751f9800e47e41dc51318772001c8fd8a3d147e24d450291ff15ae0e2c21082f910fe293456985c10b0e017c3d386f9240a0cb41f583ef109e1d2c89852058452480e2a387e28df30be41f686f8a3ff001c1dc91fb147e281451e8ecd126a2b5c20f842105f221fc7f68ad323fe29342e0839f0b0e160c41a805f24030ca419583eb03b2213c36d8acea3ff431417c8d6f20221e9c898874b109e0fac194805f21ba162a8fdd1ff23f6186c3138855149a41cc79451ff819e47ec30d8627159247f677d8f6b0bd947ee42b8ad723f321fc84648ff91fe17a28fbc7730dc50ee600383b9107222228fac6e923e7269c3a351f18c1601c46ed450d8a1a15bc2a28676a3c315fc2bd86070a19434e18a88189d7317ec8f0496d871615b452089cb147a3b3449a80130a8e435488c88bb08ce25b42c5847900be3ae21dcd0d3077147be2a38e2b028a19f230cc4fb0c310ee61dc8acca3db150c3a887dea3d70c4c8f4c6b91031479e1898baaa3c3043c2ef43b987722b528e6c7b1164946e600984b0a2df3dac2f843b9877229a247fc17f0be10ee61dc916f10b60e3420f842120e228645108c97194e272c47f91b919a222f447e818f0cfa13cc33c516f90b62dbc51089cb071a28646538d6f143e25d48ad8cd123822dcc2a0911909ee19da892c315062643be26e800ea1bb119c88c507b84260dca7b5c15100a6023247fc85b083e108417c83ef195e40ac19443b987722b523c6c1510b150ee61dc878d0c422c1c2b68f6a8f1b29a43c6838f1042286450f8975114e18841dc915b21ba2164565838f194e35bc4a6861b05f217b408483cb078a0fac42782bb0c3617a42f68c9f0c4e18ac31688ff169641ec4908af50f462bcc13184dd16ae068c7c3c121001d23fe15d8c9f0c4e18ac31686210ada3e1c3d18b4b1242098c0008005036a23fa7c3c013071e18ac316861b169600c483d8b73125e3e1c1718aa9040608c286ed15b071e208450c8ca7143e25d43108acb071e35bc3138ac90c3617b420e862b153641e47c3c0cf0026150425984b5091a119c2d7858b018205440464c8b8b06161c2f685e900be0544029812d08b613fc194803507d613843dbcb57109d1e36313861b07720be43c68a7b14be2be41c6907121ce285c6458aac8f1b1e34310861b05f21edc80d8a6f14a6439c1c690711542285c645c41d22dd1ede645861b0bda04242f4862707661edc5368a451042439c2da8a1914ca160c2c3894d1e56116c27f808700fa0fac096884f006a2d5c2704c8b871a41c450c8ca7195e285c5af894d193e456c30d85ed0212189c315862d0ada0be48778859078a0f2c1f582bb109e2d2c469892120f6322c3d182630002073c03a832a995f0be47c3478d8c42186c3c6901b14de294c873838d20e232bc550478d8c4e186c3c68a7b14be2be41c6907121ce285c5568b5f11e91e3630d85ed0bd20424313862b0c5a186c17c91250f6e29b4522882121ce16d450c8a17144229942c38583129a2d7c4e58b511f1e3cac04384ff117a0fac1f783ed005223f4427878d21ba29da892c38d20e2286451089cb142e2d7c4a68c9f22b6189c315862d0c360be48928859078a0f2c1f583ef0576213c45e88fd21ba322c83dc7850eea2b3c56881d920f5322e6d88c8aa24b189c877c61b083a41fe54d8a4d20e7439c5644c8b949a2aa48738af487730ee456648f785f20ca41e283c300d205ac64548c1a38247342798b728cf7107c2108c1f08da22f44de863d0ab244921dcc67b21de29a48398ac710b60ee483f8b048cf7230433d8a6911ee478456351e58ef6213a8f0cad520ff216c20f842119a241fa47bc8f7158d3e1e1f78f8691ef182c56a885b083e10848ad88f68cf719ec5344c41a1fe2d2a33dcc410cf5473642a91c10fbe13ec5b9467b8cf62b1a8d7cb4b20032484131467b8b9e19ea657c41d23c119ee56a862b0cf525fe22f852b094119ee8ad90ff238219ea460c3b3118225fc7ec900114ca2a748e68cae92ff0be4316862b0c4e25fc53c8a6b14ca407c410841d16a2456450c8a17183e329c5af914f20323e3c0378d5f16960cac0d2917092ff31048d78ae7153a0e344bf51e1942e2d7c6d851af8b9e2b547f6867a918323048d78a69239b2b1c42d841f0842473456a51dd839e0caa8e6cb6f20fe28844e590caa35f310453451838ef61ba2620cc41158d35be17c83ef1add31062e7918315aa01bc1c582f916de28646538c410655460e20f862b0c5a41fc56a516785f2307c653918b218a460c195507f80de0e2c17c8b6f22b6286460f8ca70656073c8bd48c194d22304839cac715aa32be42d841f0842456c83f88f7a0e228844e58cae91832b1c46085cf15aa19ee1c6867b22cd230683988f70c4e41fc52e88c115ed41fe1c68821174a401a460c07107de105c30d801920fe02ec2d7813706ea0c4c18a809301fe062446081090be6117c00748f7938e23dc56a915b871a46ba86ed01121b941fe1be88550c5618b48ad8ad491ef107c315862d23823c0c5b988f720fd472e1f9883f050e0f0a8e0c421083e2d2a84dc2ff2135001e0038a82a36b02040ad4b6390b6) (q (ReplayFast.packedGroup 6 0x379a33dd1a70cf62b5a926c3b710b1492e5c68900a49328143ef524780be49162df8586a487107c920c7af10b131963c78c64a47f11d46bf523d92ee24e291dc471095948e63d18858a46f08cc11782b105c548d62f285dd022a043c2fe8b66a3430be41f791a0a45f11dc3b0910e8cf744549088ad3245e2b5440f8a19143e285c6538a051816431433d8c94a467439454d52318bfa15da33dc61b1fda293433d8ac9191716e4872467b949a0be4653861b0cda0ecc318867b15962b1c2df8c8aa45f2b4c88a8ad5103e286450f8a17194e28144ba8c0b218a35bc64a8013246248ba908d11515a6484456a52319956146c25945959ade004c862863b0c7248bc42c87af117a2d2c47e8d930322150c2ca80e2a45f215483c85430fbe13e488c48c1a1ca2b2233dc6310c72329c60f82f9200e23048c5867aa45b1264915c6f5101e165a90ac7af05ba4852914d21f244a35a4913c60d0eca20f2912c60f24470fd4420507b862641ea758c5471c56433c33e860f1d6148864e38ecb219e35a290fc3f3243b1d9c41f4dad99821d7c6d68bd4a4370ad415f8230a43308c4117828905c5485e3ae883ea42b3a7c42c52138d5607fc37b52119042483e6438a16a41b160c905c45b241313fc24251a7a34e2a0a903c5ed23f73dac2c551e3893212b28ecc5591aad47562cb91d39c9e12b2613c2f9184d47462a284f90fbd473e2ad8576a38b04241e451a7800e2b628b2c49123b1448e2da8586800f001c566510b836a459284ec6a911254006308861323c241e230cc8bf124e0fc417c86189d430fc4498893b181628d442b8e6f107e1eb430886130ece41e26a7c6b10b0e160c40c807d062628921dccb4b0f4640020afc5591d41001e534815f07e20ee417c80071a9e478c56386091cde28a44a58c0b078a216c60b885902d61c8283fca2918162164390c2f91452252c1e182bb078a28bc49a8031117a2d2c49388f10e42157c8b88119039e4682815c4830dd139166658e6e9a9f0fc417c8421083e2b1c7f686091cde28bc5148a33132e24d460589cb17c6293486591c1233240ac30d8627234d2f8e1c58d4e8ce3332c194461997ba474c338400782be0fc441c83b905f2001c2b6888b0c32186c310862d0c4e2f8c722907f224647545178a29126a252c194909d078941fe1bf907e9c8b0be41c591d10c42473a5f1cfed15962b2487391fc8c3315b41f882f917c618648f1885b147a28ec49a8c5d149a17048ea858706fa017c19681d9179e20d230cc3f105f2108420f8fed149a17041cf88350e022b3c0ec869f1f423c0c30c8a2f13a624d43648e4506593e863dd84971d0633425f1c56d07162f8c8f1910a97c70be41c591d107e2108420f8fa1159617e45f18e6e9f430e2c1f882f90b9e47ec7d08857147a28ec49a8c5d0652017c77d91c515913e8617c838b23a20fc490388350b662b247d08a2f146624d468089cb06524314867806120f246fc28e91d98ac6165a7d0c38b238a24dc49888a71296302c7d051c59cde1834009841f08420e2c8e28d931d9a4762903c3f105f2452460c876b0f761da483c51fb87e20be441591fb240b25441945201981647fe6e78ad0a3f724c463185cf126e24c449d88a71296302c51a8fa08df3000401f86f904c547e611487e2a3c30b7c3b387e0a2e717e48b3ce6f1caa19da5f1ca2f145228cc49a89651816272c1948bdd218a01840e78be29c9f33fc4b7493380360be40a08139065a19c61e481cf04c518661f88e6f1f2a20fc306876b1ad1057e53483b9000e18640af8ad68aeb16ec41a450d83fa3302115c5590b2d057e43f850d12662b4c51e894105f22b1c526815f0c36189c564919f0b7616ac7f68a9b012e0dfc1af415f9482272c51f8a05147a3b3449a82f91c9e057c3d385471c561f8c3ef822b04521d2c42784b507d615d20afca41139628fc5028a3b129a28f449a82f9218a401c3d385471c5619f43f187df21fe0b743a58671109e057c1f583c49ca702ec2dd8e529c9f108420f87a70a8e393a889d1711309393e71587e30c160b7c87f867092672b4c642861b0c4e2934564919f1c9d143617c838b15a624cc51e8a3f1482265c49a8a05139643146b78ac700de0cac0e791730a1a18b43158b4b0f5e0b74901450d80de0e2c49a8997065647840ec8acf06520fac28691e5215d24ce4998c9492db0c4c00749338842107c5638547126618ac42a91c12226151c037838b138e280c3f182df21fe19fc0c6916716e625c44b649338a8e004c1c588570f5a47044999113926a3b346c9896d88e24462499c547138e280c71590ff05be24cc3f246198c3225b456b4f4589322be26c9c38b1ade43145b9496d8772001c4b68d9310fe28f45698a41139628fc50282f91596293431090a90b8218847108935073e1e9c00c85470fc61f7c7a2874b00be444c196913187d6213a889c21f0dfa12642468b4115913d167a281069b27001c6c983b892db001c1dc887f1b262b2c3108ad3071628f449a90c51ade0be44b64be58d3a2f92758c18b16e9364e43f8acb1d622b4a30ccad722620ee417c800710fe47e442c8a3d147e29044e98935128228144e58ad30c3229342e085870b06017c8898a9b06fe0d741958329043e0fac6c987e0a227119c2e0839f106a4804902832d07d6213c3a586db221e) (ReplayFast.packedGroup 6 0x487c2ea83c50eca04fc30a402d84520fc417c802d077208a446089310c31230673785ff235118661148e6f0c26285430883f1107e1d2c2ff82f917ba0ca40e68571220605ac1e2894f12a6240c521869d10b22b3c8a486e4805b00b40178635233911b60e68e7084530fc417c866d045211b41dcca2f145224d44a58c0b17ba43141e183c5248621640e7816b077111b62ea89b4845318d460b8d0d1369007e56980af07e20be43368855003e170c2de85b708da0e2c527859524ca47045178a311452265c49a8a051296302c80091e1045246643b2926888db0be41f880650b2a46cc20f842107e20be48038bdd065243140e7806924c64994664846c8b2b18e428d851114a2004c5f1923d096501965278adb0c62004c4718a2f146228a447289351d9a28146058594803f02bc56980651a9e28bc4e9801f0ebe11d4887401f87e2353c51789351452302c4a58a31140a28cc30c841f0cda08a43b287670e9e321c00f8635238241e449080711266043c0a6401f8cda18646a78a2f14622814514894b181608a43b38765126a0e2c42a861b118218e400f91f8918329344608fec990f186c2ff8c8684530fc449a899710aa1f7c65591c12002007c2ad8e591e6e478411491a116e539662788576803f108420f88a11382231c17c83f1126a215480091c1132e18f42ac89031cb213c400f857d225a1abc03488989cb30fc480091e12335007e00f918c9a9f0fc441f875f1a9d186642a841f07e20be450a8d4f145e28c45148935140a252c605900717ba0ca486281cf00d2396475087df0eca1d3c83c86350c313a864cb841f084232ac2364e5985f20fc449a832900d2431480385ff0c22186489691be9a9f186c1f88e6f107e17fc3a78c87959e3fb45688acb17f31ac40dac819224a17a2032cad3015e06d442a83f105f22fe40ec875f107e3cdc5178a3114520b7c4e98935140a302c363910f065a1f7c65584f123822dcc032917897f30e2c42a83f105f229345638c87145e24d42c3805f065a08a45fc8f36990f2b1c1f8883f17f31d3c5678fed1a9e2b420dac0af15a60fc417c8ac7036a28bc49a9204836b2b1c42a841f0c360fc417c866d1cde20fc90f87650e9e1be409b8caf027e24dc4988b9f12960f245fc86392382248413181b5035a383c2c886fe97f32b2477d8bcd00a202348738fec8df3185431a9078815f0fc417c8ad3015e216c51e8a3b132e24d47108c5d129a39bc41f921f07860f143b2874f027e227c45f8b731ad223c44938bf90bfe1be4643826321f600ac3d782b7023201a437e90a9094e15ea643c935039e06d4196857112051be6016802f0df204625fcc13f1ad2388417c866d0c2a1e9c9098bf8815f2b4c72c841f07e20be4737883f243e1d943a780af0c0a498445f8d690f5a249c42b8a3d147638844a6921304c60f245fcc1150bb2495444940af87e220fc3a78765243e39bc057841f0842321c30992631d42227c45f88f1124e1eb442b8a3f140a28ec4a68a3d1c420be4909826307920464034832d044208a45fc4c8785f219b430a8149027e1e9c42b8a3d147624d4710894d065a484c1e491af045208843d68857147a28fc7108a0517f31f8c28786fc815f107c21083f105f22fe45178a29126a252c4b28c0b17ba0ca486288571bce073c3d68b4b1242098c1e4813b007e2dcc88f88950c0642fc0574bf987e220fc3a787651cde487c20f82f9190e41e445d88bf0f5a249c42b8a3d147624d44a68bdd065218640e78bf91132159c92a4c87995e321c498515b8cf6469c8ad9210a0ff41fc2ac83f105f239bc90f86130c22227c5b988f11696490c51e8a3b1a0225341e291df1b0d49a60389078a367332c93245d58c6e18d41f882f91cde487c2ea86030c0a0f145b989531696290c921510387e20be48ce91b32206490a8d4c3f105f2252c60583c52486305c0b591a8a3f341e48fc91a0a337470417c919b20f1463647682f9003a13c42be8069223e04640da83c8a2b7456c8c68ad4a4cf150c3ef518d87e20be41c6881f1432285c62e8ca7129a302c737883f243e0c9c92187650e9e073c64a8caf05f20fc46b48619123e17548c6515b87e20be43368b29071a4444838915b1432285c62e8ca7129a302c737883f195e13ec45f89f50eda463c1e1871710b1463e50c8c5d1cde0fc441f84fb194e0e346578421083e41e431a918f09754996737921f24c7184c3089078a4c3180c3029078a4bf28a44b285dca4bb254c51a52558d52240a33dc67b14d144f66168904991f1564535467b8cf6469c6478ad70c360ecc440913d0b6e495492dd1bd15914956424884d1de20aa4206815302ae17bc34b92158a46154a89ec8810766186c89e51bd8c622b2a89ec695109221340ab913b85521032859c459090942a65a591c1242935be466863c991f19ec8d38ad715a6323c2e185bd0b6e29345638ac91ade28f46424d6f80261564037838b05f2265c4728935120615ec070832b1ade4314238844d013646f2647c8810766323c56781d9215241b47f78a9b147a0dfc89d50a995a6323c56781d911020e2c89e8c84991f42a444086bd24aa28f449a82f9105e20cc1be906d21662b1c6478be2a4b3388492bcd012459495642b9149105d3a3e0ec8e8ea4a730942bd467b8cf629a2928c64d0c9200e2927cd7f19a6))))) (q (q (q (ReplayFast.packedGroup 6 0xf9a5f3c63917cd4c560c48100a62705d4066531188de2262987c6a712094c3630e8dfa9af701bc2ac8c23065224c449c8cff11ce35ea985c70707514c26419882f0e0a0ea26fcc55b1ac218c46fc4cdd80de3372470c0e111c20d82919c20324654c1e10184991ee94c168b88b4aa60710941af816f10b54c0627b883ca5ff00fc08b52fd859609ea90ec3f724394bee212809d06bd4be641092f79bfe166a4acc3fd113e256297ac69f1df14bce6ac8992a5e311d461152ef8c2220f247bc8f70c294bb63aa8a2aa5d71464974c44909894b9e4a38360a5b7156c96d52e581521662971c6091d5d4b8644f895907f54b7e32d85e8a5bb1a744c252db80de309296cce0f142d4b5e101838718eb31d440f52d58f4238a63538e289f1710847c552d3871e1652968c87710d14b3e27884f31be14b360a581471bb54b2e3d6862b10ad4b260e99170845318e411452c78c8a21b2962c8a3107d4b0e2118f8f10b14b0613a8742a57f15845a246bf98ba20f460f89850d7e15da95ec18d0cfd4aee1c681d90d42375295cc1d91ba94ade0c2817f07c94ad63278ba8a56711d42a38b511e1628f43b189d31c42240c364895f256343ec48381dc9cfb1a7c1019019127e250c64f88a712ea2e7c3628231096a1bdc3a582d90a7239f2957c6a30d4a224a66ec1d919ba0caa929c1d908ea2f5c195880f24a54ab62dd92ab874e20ca954cd3b006a128249bc499002601bc2ac8937126224e44ba8cff11ce12cc6ab8d350a72186c0c492a78d2e209c3494a1394260ca2952c61116cd4a8e48289291af137a62ac806f1bd237ea950c107020605d40ce4e158ab2385294fc7750e814a766ab903113414a6e37d809f21b54a668c581db03a601c494bc47708de2d9a94ace0f14512e162ac8dfb170a357a949c52d0be14a4625085aea51f06840cd868502ee21b2946c17903394a2e2d885869b9b076c6e652898efe1df4014528784061aa41b080a711314a160448344a5070094011879aa503166c93fceb70df549f624c80130df649ee67384b29c9f12640098d791c9e12ca93cc49b093a2d3293bc409081600a293ac9dd0df549ce2838848a4e33c1c937c84d24db2124202840724d7141c01452698b3649964c289a0a0eb156c83a5263824617c292aca2f107d308e2ac806f184615ea925c56112054926312900ea47b261449f523393ba1bda908c3e305360fa2214c2f70d3e390410189cf17b22d7c37b836106ba05b421451f98fbe301440f51b3856e06b413051af991a0f9c1668f9aa35307bc37251a18d3a3254362519d993e28028cdc9d3126a1b1c8ccc811064d46462c38f6b137e17c28c6c849109a0aa48c680290a0a463e348869b02f2066a8c6c1590b0d456e21883e0a25b492c362512583de447e3bf877d06860d1c888c15900512d960e98b64a1530fdc7d6c76b107d3ab635282fb130936b63af869f0f4e36b442c885702e242a47d686f519fa3ab44ee8e2109ee327c62e8a0317aa20fc3ef814b051e35a46558f02a21313dc0a5828f220543161cc83729b5b1e9c34f875f147a28ec51f89d31c4231745028bd50d8a33046d6883d107e1f8414784f70562052c44b4fad8f4e1a7c3af90c510ae28f451f89d3140a3eb436250c5a18a1e9c34f875f140628044ff89d318ba302c5ea86c5107a20fc42c828f08e6052c854910396e640b2862c7a70d3e1d7c3ef87e10a86129c36289cf171a302c5188859107a20fc854902d02960a2c5b950a98f4e1d7c15e82b31982276c3f0507f96be383c1af835d0d52026404e8b4e984b0fc42ff8329184a15e2825c17b018940b628d900182e22d2a7fcc35f057a0d82750c5630922166a745c06105fa0ca25b8c6a716e1353e36e86df0a11306e40b8ff88e2b18d466846f98ac2353a25dc4bb15aa0e3460d841f084240b48c844bb98360fc433d87d9234e19b488a8ad52222207c50c8a1718ba329c6058e6f107e431465784bb24c21be48c78fa08df313ec45f86f913ea215c38a876c9ce316b42988cd69cb314cc66b4d4f8c62355a60dc67b234e22a460d8ad6990f18e46684c1b85f21c841f58c871836170c2db8a4d159201bc5f18559126224e47078c2d0d3a15ec2338475159e1e1438086e2990f1c8464383eb110a0be47f6906d105e0e2c3808acf2096306264ac4670b05306e44282f91fda41b4417838b00de1c0456781d908ea306a643c5bd158d310e31a8856974b18c45784a438f0a365a50aca0b186d26d62ad85de915322a456a48c180a20232454c67b234e22a446049338f3e3292460c38d222219ec8d38ad711062302471c05f0ae523064248785159d22a61f58ad70e43220c426467b803e29a230cd109145d16560378b6f174a0ca21dcc1a70506098a114c7ad092a3a2a057d249146101960d581de805b1564454401f8cf6469c336915b015e2b4c00f802d0b8616f42db82f907e201941c58a4f14a2165431d863120fd019617c83f100ca16541148a2f145224d44a58c0b17c60f1442c8a5102d618c4390422987e20be473788c10bfe1844309893117c6294431d9102805b310c016837f071608a430d83f105f239bc90f86110c262dcc1dc863b0c722d2c3d79243147a28ec710894d07860adc2eac4990df90ee65269233159108a6336822914763252114c3f105f231744a68e6f107e) (ReplayFast.packedGroup 6 0x1eac62054f18612350c66f8009271d53be5b99000a9db182472d54eb87e2284aa74c06f07020ca2996c4172659539e256866f1aad539604494e387420d1aa70c3f1107d537e1888cf2a9bb4b9c4f2541d8d3e5072a6dc5591da953662ac8c3ca9af06ec0fa54d58806213aa69d0110fc9534602f834aa99f02242c554cd84ee1d0aa65c3eb2589532604483489f03307c64f8f80a98f083c1b944298ebe10a2a62c49d24913e067c08576a9870bdc1b054c188ea18246a454bf8d4a069436354bd8d421d346eb54bb8c563342a5cc7bd296f216415e93669f5b0fcc7d653afa75e160a4e8c81d13a228629d8d3b1103952d664f86c4922b24541b04f9185ee3e42a59c00b011952c6711885ca95f156470754ad9cc22162a55c4771a3552a627d84f50cfd529e18490c4a94b1d543508d850d8e528e1f594a1839a0d0aa4fc1b903e952763b18d68a93728f46809128a933080c4ef549784aa094c0dc81f8a92b117c25047af8f5e1f8aa49c6271716384c80754918e962e62a47ccd70b59523617b8328a91718143018b72941f11fc5075489801204b2a43c85b02da1662a42c6131081520e30884710aed52061cf8834a0a30dd4828837898f710c463d547f8ab2346aa3ec64b0d2551ee37186e9048a1c42a3cc499253625baa3bc097123551d60e083e8a8e71ebc2118858a8e3027c31d8598a8df1d9c41f828b0fc1464e28f9192990733fc6058c82a8db07a41a4546b8f7a2162907c81d0c62483aa34c4670dc5519e51e8a3b132e31742bb9465907a518e2338d22a8c3332499951cf8bfe473aa2fc8a3266950cea198a18a8bb144428f87dea8b713742f454598d3e3572a2bc7d50e85515612b94538d4e1c92a28c7a71975337e1a380511a8516561c7859500de337aa27c18b0cf1513623084a0a89721dc426544986f608fc1ba54478f421d3467e5445903a2e9c36454438eea365aa20c12b07cd50fe3aa86c6a87b03ec04a543b8c0620f250dc609143550e603e85caa86f17fc73a54358ab6346a6a4c75f1a913b4e304874f1da550ce62e94318bfe20f2a17c61b285b1564743542b8c4e2292a14c6091ce9509e09585f0a84b371c3048a012847317473a54218a8e11d43ef941fa33a1b12a0ec6091a95506e22e8484a833327c4d0541788ba4ef2a0ac985127e2e2aa09c561209a4d92a08c0591031477617d91dca81f302c640540d820e041402880cca8171ef437e82bd10b150260448586a80f00c4489820aa80b1df423e87410a661192a01c3091535500638393ff873a20c27a6c4031e994ff63a68722a4132d0c90453fb95322b147648abca71f4e3c1bb53f98016023a9fbc2770e8d4fbe1a3834302b24fba9fac30b06864fce1ff840100514fc618686b5068e0d0c37286e702b2141c9f7c2a9005127f645089fca7db0c5c9f5c319001d4fa613a83e105aa1d0a920c18500710ace1599240a7cf20f4420876507ea35a294dcbd919fe48ac2cb859d0f76203c2b18565253548ae5ec8cff24554f96091815aa7c71ad437453e18b66160a876c56721d94f7e1859284a04f17942ee8169027e409a9eec84d1092101c64e53db8ab62d12628cc5116ad4f662468499153e16c42d353d78ed2367a9ead0cf0cee19e429d814316e94f4e35986b5001d4f460c180c4a79f0c34187800ea79b00844fb876ca73b207c5d38d7ea5274a4c2f652f585ee4bd22a2c5450c0e4e729e5c60b0cf14f260ac808ca78f2a4454384991d0a4f163d08a8ea78721b47e3837aa78336c455a442986fe10a294cd2991bb54efe5ad8fbaa77b141c2424ec38f4242826bac6a7093235d476153bb903a282c50c53b98b1634c49d753b78c62215a9dac50109c14ece3509082a763286464f9340a75f119c9a053ad89fe137a9d5c2a105e14ea60a9812ca74f32e45a853a5853209e29d1c4751a354e861c182f7188940062889000a73f0d141a483a303e94e763138676a73721dc4244b6588ee11bc5b2539983361a5a479cbef0936132447953978b36146c2cc41d197aa26440e851638402458c37b41d183a22d9a9cac63119094e4e0e982fb06554e4605080dea71f4d2c1ba4c2b80de30aa9c6c0c306e94e2e3838bde9c8b39145ee538990ea21aa9c3c17b018d494e3188de68fd71fac34b4c2b88ea30ac929538589324e0e2b0861d0b2d4e0624c847523714dfe3028840a6fb18dc42d537b81860dea9bcc20119f54dde1fc806b065d4dd6169886aa63f0854169931ea6e7186c78a53718ac24dc2929c1d924a620445eb46a388d61a8c3644d11812e34429b8c6310b314dbe4578014a6db3884660536b886221aa9b4c5bd10f620ca9b3c69f0ded4d96318885aa6c721d443653618ac218742cc535f8c1237c29aec6a926b71aac44c53598bd24d5e29a8740a6ab1f2c32c8870a6a7058c0b2885aa6a321c43f7886ca69f02ec2dc8ca2a69b3adc2cd534b85a208529a4c1fd06f54d1e6938a02a68b05c467d51838d62460a9a1c3030abe26129a0c69f0d894cfe1448bd4a67b143c2a4533b88d22d9a99cc0a122514cde2018348a66b17fc42053338ab617fc2bc533188660f82997c069009d4cb61f583e2a657182473753298f82223a993c5b50b114c9613a83e8a647242c0ef53218a361bd298fc2cb0e854c7613a8748a6370b54221531984ea10cc1f4531784f6)) (q (ReplayFast.packedGroup 6 0xa7c178564786120e54a9b5645805212042c15643804a05542a98692ac83350c047802303e958fe62e8f5a99370e44009882519360382b1ec39100262fd2b1dc1e9068d58e600c85c5020558de0f893ef0dd158d678b85aeac6710c4438410d8c8e0432b18c7c505d6201ab17c1c3037a093ab16c30d001d58ae2ac8ef8a59f1d143a081c904f148ee967923aa1431ec485052f78ab24bdc40e56299e3621acb13c7c7007158960428344ac4717fc2f156218ffa1fd4155561f8ab617d46a8526b9df64f840ac926aac3b17b42f481232c3713540144d158e1a3452b0cc5b30b4d3e762028f9cac2f21dc7cb5615872a0c249f75613949a0e261c48a9aac230f2c1e38305060e0fd41f98b66ac1f1ec44528da2ac1b078c1a1560b909a33b442453c1953e4f0453656098e9636a2a45ca3d14762314481926187761c92621ca19142e31746059243291649843d68c42a4c3108490f92611e064f9aa45ca171816490c50c8c5d243e216c60b86371e062d2ca4593e6ac0f228c7be560584e600e2b01c66310e158061078710abff1fec34a55fd87ce05f409755fb909e57e620395f7880a00a2afac84d1092101c63255f3897a2dd27e9c0351fa557c643a93dcabdf10c4a7c887106f60e6c7e34e478686391c1a455ed91064f72af5c6a11b0a1d545de55e984d60f82af3c535007157961ee95a4abc71f0caf0c7c50071577e14992e0abbb15742af8b4eabb7076c5ea8293064d385e1cd8e16abb31dd43a255d783c6003aa1fc6a1287d575615281f8aba70c44625864b0b62030406188710b4e14cc01c8fa5059e0fa40a9812eaba30e6c86355cf8cb600e2ae6c86b2b9754841bd55c98a0e162aae3c1ef23521b9c28393ee8b4b16947f955c597b22d7c6c8881106c1570e1018aa2ab83192c7cb8869086a2f142d355bf85520a9c1a555bd8c123552addcb570e851fae3f487eaab7314bc2f455b78b5656d602880c49f4b10cc1f082cf10e125ae0c28fa488f311e44b5867ca2c7125c29d84b299530dfc101869f03b21b244e789d917b22d7c455893b26ce1bec1ae836122c608b4193832b0a3a05b414581471e0632a28e9d1d30b3556ce242858aab632174ad7ce2326cd56b63d394b1198156ae3a38741059e09e2ad3c7412b4e1d12ad4c7c11ffa1d1443595a78d725696166827898a3314442455a3854e00a2671cb9f147e338aad0c6271d19567e24c8fbb1d6f3adc2ce559d8a56117c26f410d89aa00a4033c11d0bd9013e5b9889500ce0434027559b81820deaaccc00b018d565e2a98696aa8305ecaa055958d2a1fe4349559382aa066aac8c74f151d563e0c28f1eab1b11d4256558b82460f9aac4ca91151a36b454a5587871229faac2c4391e21560e3538722ab03150c23984acaaff46cc48f8d68a5ff178c2ee816b25fd55f6040805caaf71f1c434557983fa4d9a96cc55905fe4b6205fc0bf001d55de51789971be155d63a58539100555ce30495718c4e3822ab7c523091d55b651d8b50aad7107417f8364816302c400755698aa61a42ab3d1a71501559614b82eeaac715642ad8a870caa2a22ab0c2570e4940462db85a69cbb11d467e46739cba35520a6c6091aaa28c44f68bc1177e28a44b28a05145e274c51987550d4235246c486c70fbe1f8423781a7050614fc1579011169624844bd9171112a2f2c262811500ce3ae41fa86730299557e15283e0836706cc131555d9ad2247c130555baaaa2a5aaacc63b10b605b42cf555789321ec467e55558f622a3aaa9c4752aa3126467e554f85fe551aaa6ca8105fe29faaa5cacd15a62b3c5638ac90d3e18243af95498ab2551e94a883caa8b2aec0ec8a66aa872afc3af8abaaa83015c096552590da5494434553f8ebe2b3a74dc4751d3554f65488ec115094f169e28a909ef73dec56f85ff15f92da62ae81d316d154ee31490daaa73465c728553784220dcaa9ac159082954ce1ce83e903820852a96c4372a5954c632e952f8f9621a2a96c7cd10d547562ac849908ea151c8ea552b85aa1f4aa94d425162d549e1638252aa4b06045e2552390f621a2a90c2d30071547e06185aaa80b1d543af8af30f822bd2832cf7b107922a618e88a89bd3203c83244bb863a12ea00fc21d003d33761c58cdc984b156c612467b90a619ea003c31d000d132e35b84ca9b9b0bdc6f44a1d8eb237323e8c31514391f3e3e780370fa140e62b09038a46b156c91a48a990a622a225dc21d0975352e34f8d4a803f214c00f4c2585f2309233dc31d0cf5001e42980068997132ca0252db85f24b6a95cc38d257137a61c08de8941f11745074a39902e28e29fec6a127f93fee29a8ffa9b731a9c6dc53f78d724fda8adc31122b5442e143910aa1131acc8444f2585963c92a0bc6d5282d4e960dd93a4a097015c825538780ae4e1aa8ec1f30dd123a6474899caa370bfc1b0551985fe282aa8bc41d20315456060938eaa2700240f48d42aa23189c24c84ad245625baa87c31710312fee24c8bfaaa03151ca80550d8c42215c52089cb2a0d542e9129078aa13210433c829326a64f52a83c6210bf219daa82cc1f1be1540e030832a8f5f0acc3d755018f4253fe9a387dea9fb34542e354fb8a8e1e847318fbaa9f30c442188372a9ef16745f68cbca9eb0c2405d839706ed53ce004808c98a7004c6298e2e9883) (q (ReplayFast.packedGroup 6 0x33ae40e8a19142e2534605885b158a33ac54b5157858e0b5420b88650c8a19542a888092dd65d7c55f8b29152220748ab8ceaaf2f0dacbcac88b10655db6004976d2d3d5e267df978916395e46bc897938d725de2bc8c033001a0024b4f812d2ee70094242570d9b760034bb9970d0d6a1b7cbc78039025206142f78eff09aa120abc7c31705a25e3613881caaf1710d401c5789964a1d345955787ac26207abc2c84f07a217c2bc1d16d15b15e065398b17154a43ccbbfce231d915df653e8b33164e2cb45578fdf0406273c5ec8b70aef7216c42c87a72e395de616a82cd0e855dde00f8a92aeeb0bfc54d5773801a120c01284ff2edf5dbcbb8c18502fa17babb7c009025a17c2bb6d75b0b0d5dae5628abb1b5a2afabadc151025936ee01a8dbb006e5d6c22057158e021c148d38ac5156a2af455c9715157d5da68d38ac2aecf302c87957659b4a2beabadcdbb006e00d432c85e9099a5d6abb1c2f919d55d6e006975b090935d62a38d74aebf5d7c40e8b2315ee2c44bb0cfbb13b7276c6e3575f9432287c4a68b9f2eba33ac55a8fbb15795d765438fbb151d5d6e35a843b2eb30c4c40c5757903a286462e8ab12eab2b44b378a82aea7040c082815501255d4635386f6ae9f2b942ac8af4ab87570c538574dac1e2b8aba5cab50ab22aca2f5c00d001217ac096802509055bce3538ad0addf1b1441e96cfade62b826ddc31717565bbc18b800d08ce5b3c242802709fe140c5a997071b755d2653e8b2716662c7c57d8aaf14c212647ee820301420e14ae289ce9b7717a432985350c364fdc94983d1109e0c5ca8781c51b755b464e98e212e8e5d126ddd07d0e0e00dc01a841708860bbc404882906ee0d0c04b96d110b628f44e98e212e8a5d1c57c8dbb16495d1e83e973eae8b2c5c5789743893236e2b9fc6c91fba2a3c0ec8a74ada32ccc57d84991fbe50642ce56cfa5260f44427841708ce5b44b67861b0a5a4fdcb9b916d2e7d5d06b9e8824ae7f2c8c58d8b2f21e6334c7ee573d942e5cee6059739a1e62b42b9bcb31166620745d38fdeae6b21f434857338c1215dab7fcb3116662bacb7f8b14ae5f216c51e89d3192e20745918fdd16355bbe18b8bab25260f4442796ef08ce5b3c30d86530a5a190c9fb972eae63080cb07572f990a5c5ab96c3a32c195c5eb8b8b2a990b41f47df97252e4e321451e89d31c421b1458b972b9f762bc2b94c3a306855c9e58a8b271fbe46746e357259f7e2cb45908b192aae2bd2b91cb1d14f62ab454a8ca985ee32a2b90cb3315f2189c589571f9b5a5bdeb7b8af0885329f458f8a9708522abab8ecb2d15ea189c587571b8dfa5c6624c8af2ae2f2ccc57c8b2516265c566718fbaae272cb48508b20ae232cb4b078b209feb3fd452c570f8432072ab86c00d090d5c2eb078b16ae132cac5998af9164a2c74589874d0d8a334c6db507d8d3e41f2b83c1bf10315c16599960f16495c06b808afa9da73b4c59457038d6a543ab80cb1526be2baa769cb2315ce3b4c58856ff8c12346ab7ecaf70c4e2c42b7dccd30d895be64468848adef189c58556f5838a2062b79c60916155bc65788af51afe2bcab77c3171756196418b85e910321334a0d56ed95de2b6c57a8ed315e55bae5958b2f15f24efc59256e9893254e2b73cac92dcb2b4cb71d3bf15a15b865438a9315224efc54756df95522a9c6e38aa29a8f18246a356dd85ee12e2b6dc6592db317a42978868adaf3efc62e96d5907a2b1cb69c60915995b2eb658a92ada31964b67c5e9001a133424256cd87062a6ab65ca7f15222a3c5468b3727395b262038028ad8f140c24156c585161852880c12302b20f9a83fd07f1c1e108c88056c389ea577ab60c65700715afe01484d51ff95af618587430eee3e7cac5d3f32b155aee0c0817b07d15ae61688442ad6f05ec02b80ccad6b1a8489656b389321564256897712095ac60838fb900312fde5fb9366ad5f0c641f456ad8832106c5a556ab861a0c5c54b83f115895aa62d685ab0a625132b53c18b0cf205bc07156a584021ed437b56a38a061a6aa9cc6a72a715a8623a8c9f183e36245b4cbd7231615fc5b48576a66f0c2c99b569fa5263bfc2f8569da79e0d22471c8e30b155a6e42688490ef631940a981592d334a4c2f88eff0b155a5e404880305860a5c38182eead2b37c42bb855b15d95a4e01980350fa55a4638195c6ad1f0c1c707568da79e2062b45c05f020d5a2640b8346ad0f07945e35463940a25d43ef946309595a162da9408ad0707ac1a5496191620052215c17128ba00c44b0842aad030224993505d821e4172b3fc153026159f643a960aacf702cc1d8567988721944438567782fe0c441f4896b053609ea92ec3f129c249741e2567591d6045ab39c3e905960dea9c4c7c9271159c622e8582acdf0fc47be566d84220deab35c439007159a678b966784220de2075c58b01d6160ab32c6830b05598e1cd965aacc3193c96856438b0e590c046565f83923e6a786d6530cbe3c32b2ec039093e58d2b2dc439016e0de2509c06f142530960378ab1184a2b5a786cf0d2ca54dee21c937aacb31a6c3248552acaf0b1c40456558a6a06145dd5653818216bab28c80b10060a8c177564f921622eab26c4dd2b555586ab083e0ac97223c43656278f92589a99ec4b1267a12d2b24c25304a2) (ReplayFast.packedGroup 6 0x2cbc594966f15255f7659897dd103d60b65938b2d277e2bea5f9cb3114fa2a5c57d8a6109322dbc0098bf2b02729d4579981314b15fd6ba785592fe960ae5928aad1d9229eac14c8410c122b8c7be8ae4b04f2c9c5998aeb165a509458a525d85f24972c12c5af0b4e16ec825581995ce2c8cc0c8b2e9a8f351c59950a18ab24282c11c34b2f3617c26a3cb2715d62cc45968d4716294fee9fd8a66b043155c29b577795822cc4bbb8a78b037606c561581f89fe116c24157c18b565f042d358159432285c62e8c0b10b22b145938b2d2cde2a5abf4cb0f161a2a8cbc98a7086d75fe420886d12fd210f422080371dfe0dac42785f102a6434c09657c995822a4c17c83c486d75fa46dd843d08221b441b5847f19d7434c00749a3855600a21b5d7c90c365fe4bf4844105a210f420886df082e119c1b587010e0a33acc0a89a2b03b2b0c599981b8cf62a524d1cac72f1e216cc0b89a31479605e55a867b150d60565f083990612025cbf2834300be0facc0a8ae916662be48558b2ab02b2b1cbc7885b147a28ec4cb8d0118ba15ec894883f2e9e5fd63a78af2af1f2c9c5968afb1c7312642ac86a70f423a12675c2d1087a1904bc78be12fe10daebe4861b2fd2105cc0a836b15b245b4bfa436bb02a5fa4be4861b2ff2110416382d5006e104432097bb111220241b58b2516662cbc71c8b2a86d7190430d97f9088200dc77f82c705a210f436f841706d6605c05d837705ea17c40848ceb15ce2c8cc0ccb11284a2ca2c0bc0170496523e8d38ab086d7190421e836b291e0e6c388548f8b9a523ac0ad7e908221b4473d843cb02712648dc58118612337c1bb57c9aff25fa4be48440b01f2cc45918af721e612647118db8b01b2af43a78abeb0032c9c3a78b2cafd310443688dbb2fd211fcb4f881900b6003abf4d7f908221b7c3688dbb2fd2186c43286590c8a19544248eff30021c0440c85f100b65e6c7f081532b0a0c6c1a583a52f32602ec03980995c62b6c54e8a4f2dd62b92c03cad1300b2b4cc01d42515996006bf484110da2219cbfc86590caa1914bdd8eff10ca21246dd88190be2016cbcd8fe102a66004788831ab0031b4436f84671cf610ec163880906963b4c1be97ff904a287c5cf97faaffb5d2c55a8dfb14955fee5688ac91f762b4abfcc0351dfe5dc2bfbcad92e825fd65738ac116462bdc54982f90ab24136353904d21e55fce3538dd2afe35da4bf697ef0cf62acc55e8abf284a2ae2bf7ca9115162a3ca128a84afdb469c56257eb806e10eabf4c4110da236ecbcbc8190bda17a402d910c882310446dd97972d3d5f9e3d8885eadf722244048708a21b116c00744118822563c20b96fb109e5a7c424979b02a6161c0969541104e016c90585e90c362194220843d05a20ddc1be8ad9221a216ab93cb332e4e2cb2bf2c309068d5516aa28a80af9b16c4be657e3947a5f864e98e210d8a5d12befd7d10bdd555e58d8b23165e2bdc3aa9556afbb2abc1c18a969fd32c7c5998afb1fd25542bedc65300715f362d585a700725f06060849f001d5beebe0958f082e1104be4861b2f9a5beabecc083001d5f5e060800eafab1ec456857cd8822563cbe0844105aa0b1cbe480372f9a5f3cbe9d69f2fa35e6c2c357cf8d021a0c40457cdaf7619a440488891df65f2ebcd969eaf9300dcbe3ceff0bd15f1602b80c6a1a3287c86857c3af7620244138888af831044b4f817d2f72186c32c886710ca191432a97bb007205f4bcd8467058e10dc40487090b0e1704bcc8fbf9f7e41f4bd4cad32f7e1b144e78ac92f522b42bdfcaa5162e2bc4b758a56af7b0e841a257bb8a061542bdcd20b0bd15ede3218038af6b2bdcbd9c7b128595ec62f897af8256003abd6c81d174f2e9c7ee579384062dc2208d793082236ec2f8979782560f6cbcb57ab96722b52bafcb27165a5d7c57d89cf2f532f647dd5793af261044bb8844108225e9e5a98038ae132c7459286a12e115e9658f8aeb164e2ccc5968b150d425302b15c4992c555e8e9d4884eaf432cc4698979caf3f054caa0579d963e2c9c6bf8b2caf37014cbad579388225e4c2f856fb88ce41f4b7d5797801e117440c4ed395ce2cbc57b85591da55e4e0198a10addf41f4bb7885b147a28ec4e98c5d1afa3efcb774d7d963a2c946be8b2aaf233efc41f578f806600dcbcb85a30cd15dbe58f8aeb16663fa4a0e8b14aedb36b4594575f9fbe2cca508c4870916002c508572f8a06122ab86c5031011455e0128027082536ee6dd958f0072455cb9797932e195cbe35a86df2f1d5c368ab8dbb2b1e00e4219969f07a2213c77f85e90c360c5c1d9842d058e0b5420b84672e1a5cbc83e975f0e0e5beebb68b1d16662c94595885b0e9a5beabb6cfbf15b2216c51e89d30d8a2b3abafd72315b2216cbc08a3d13a65d1ab97c00d2e5e5d7cb96870caebf20242818484ae5f20a47e0570da2ae5a7c1e8884f1b763bfc2f4958f007210cc20b8ad708ce186cb978ad8a2af36ecb86958f00720b3416a8cb5082e5e4435a86df09021d0c0e5976d1dfe0bd418683132d3e17a4bb7810902a6186c42791570e021c142e085b32ebe5e665928af91656297cb758aacaebf2a0c9838ad10e9e4974558530794ee2aa452d930715e9455e65a8039059a1ad40e582d506260c3417a874322ae10f2b75c0a12b3d)))) (q (q (ReplayFast.packedGroup 6 0x65d609696050a6a17bacb9cae1326f64dc574591db2e21354c94874304d26472cb8c741059e1d1acb7c383071e2922cb6cabb16a22a92cb5c7a715523f6455f5969af56207acb3c745006e09e2cb2d9530071658e10681cab2c32a9454683830651657e01c87cd32bb64a4007595b95f22ba454a8c7114bd65660f081cab2af00cc3ea9926b2ab2afc7378a90b2a71f341348742b2a300e4ca7c127001d65363af94e0a1a32e7c868594bb28e00e2ca4c6c5168e5382ca3c21106e60dec1cd97c4b28b21c4c7885e89b033604384594383d60d0aca0c6410b4d64fe443869702e6066ac9ecaa51b5a2aa2c9dcacf15ae63766d68ad299a7334cc6e5939a9c22a2ac9bcdad15c964d66d68b0eb26763dcbdc58f18a5e3bfabdbc6472f6d62d68ab8348b0975ee4b4f85870cb65e6a6c0c36b309636046e2870f316a009427f97b90be2645c47f884f0c3604247f0805707d63bc4af198f10e8a095c56c8ab105b73fb47f582db078d64c693b948eb25f0fc41e4592d8b5a64ae028800eb2531ae4b028742af871ae413687469b033604c25870f316a009401384ff090e5ee42f8991711fe3f8400495e30e8a09e42c3803705d65f3cbe15927823a049cc8d567b86f60dccb3d800eb24b189c652592395b264865648db51599647e1348038b23b641c014591bb22200a2c8cc5ad1032030451359178bd263d42f859159e4a0deac89d54517f96446895800eb21f161cc86c055001d642ebec8586b2135e6c1a459078102003ac82d54106f536061b5984b0f82482c24284872f721c3c3a087450be24b7c01280270c36191432a881704ae3c940848fe12a825e6c01d837b0b0e172c8ab97bd15aa207450c8a17192e327c653894d19fe3602c81cd5715f13606aa6990315322cdc6c059038792618c56b4d81aa9a2aec55a8ac315722a645408d812bb64594c80c20711264882aa6cf0f2a9963fe50f8b9f1b462b42c7ec373001e084c01c58fb883a2a72c7cc1d914c9612ebdc984b31e72b64c798ad4b1ef5a7c2c398f582fe5e6ac79c61b31d163c6387839530f208e41bc58ef90ae0dcc51e837d192552c657c98e3296233d2c76c6530cae1f4401c907b001d63aec73881eb1d32074c73d201142d639620e8aaab1c72b0c20e8aacb1bb636c20e98dca627041c4f89313020563865618b25155a637e3d88b50b1bb637455d58dbb1b62a92c6ecfdd1579636e553900b1fb5636610b827d05ad635e55d8abd2a8a1a8436458d5903a634e50c8c5d31922b5ac68c1d915295cd63229734b19f1aec0e48039038a1f2443587fd05ad632e58d8ae115e25b3ca3f584ba416121401285f125be612a257d8cd095e28bcbd58d8131962b426c0cac115762ad424c8d80b19b2c745978af90932584c6c044af992e207425758cbb0c6361456758c9959e631e6aa8ad0b18b10bcc61c42d00715f6ebed961883ef0c2c0fb58c18e021212c5fc2cd058e0aaac5ecad10e9e2b4a98bc42d06224c5ac5dc433170162e61378746b16f14dc01c573bae76273ac5ac703090962ce57986271619450e8a18af0b16329d4b6e8aa6b15f412c2d441f7862e07dac56c8170d726182c55c65531462f1443458a995f22a545568f9114bd629e9f688189f5719643e58faab14b1f043a158a38caa169ac26c30b30996286a3f8ac8b13f4fdc007589d84ee003ac4dcaa70e9e2aa2c4ccad1312f39d4569589584d6003ac49c30b1031605ec0b8afab1232b047378a92b11f0e1c25c588595de2bcca128af4b01b6214c06883cb11b3a64b16588bacae00e2c44cae90ab22be2c43cae321e62baac42ce6f31072a4473a8a8eb1030d241a18397011d61fe5738ac116462bdc54985591be21a9c17c913cb0fb0be4969587b945e28a464b8c0b103a21645985879872a5f92608d1a7157a2b045338ac515021ec41c68c109e672c8c5978b11165259bc7998dc6b0ef2ad40508a4ab0eb5d745485873964a2be47dd8b2ab0e30b54434586f8396003a61ccc391be161b61cb97e4b0d706040be800f062a0172c34ce99001d619e74c98659f9a003ac31c3f11505618602e800eb0bf1f2c01c585da0462b526d8c941192e207c5608a791b622aaab2bc2d52cad616e4458cb0b0b320ccc2bc39d0e19615640e8a1918ba210456b584b9c8604b2af3c0370881482617f912c9b772ba457c947f165d0dae6dd836b2412612c36897792bce11fcac79853b06a611ac27d84f10ce1d0cc28c3d91031613e2f683db19e561168f28405080e0f3c01484ff0e8d579ec22818524120dacc2586d12ef2607caf3584da7e60d22c25d209308a0dac905965530816126a9f8ad2885310a459658479722003ac22cdbb06d64824c21cb913079579eaf398418e8a0f742f8520986d6482436897791b7661040c28ffb007161061b592090da25de4c1fcf1f17d200e2c1bd81f306e120ac1ed45b001d4826904958f08820dacac7920930772d5401c520986d60b549049830aedb2c6c598976d165d60e66058fd8b06f009cad5583185aa405cad357a7af5e5a7a208ce2321e50dae6dd84110dbe0dacc1b97a6aecf2074bb38a16af4f5e9cbfc9831088560de01b82cd058e3bfca1385f1001e0f44091847d134560d60079833807214b4a1358318da23afac17cb91221a17a2bd3c433170610ccbfc8b91221a5e9ab37cac11646) (ReplayFast.packedGroup 6 0x5ec2f7516ba2d62baaaf0d96b10ad268e01a8eff11fd1fce6f38abe8387657c76940e78386360436889a326b222d407386df2bc1070ecdb8d810da2268c9ac8481116a039c36f96052f761c0c01982192c0a23fc44499b50f3e1fcc39e81c30bda186c32b98368387049c0e1800f081e0c340e555e1b23a5eecaf08889336964769ac95e10e8664a4c8f85ed3376161cc8e8038b3771a0c34099b4b23f3e1cc8f9004b36f360436891c6b36b5a5c3a15837b24628f46808e21192e20749168af6ac0b191c2f6992702e61fbc3f886969347360407386d1303e60dc3a087470f8623fcb0241c3b24e047439e89a281cf22d407399bb1b021b7c36884670e2265d42409359038554460a78ec49a670fc45a88a7e83875444cdb84a1337e19a440c93cf0386015402c8039338e34cc0cf41c3863600e40e381c332520b2415599b5005267562da99cf810e161acdfc4a12a2266dc2f6979b0b0e66fc2da904b0b5d66fe40c93cf15aa673ccdf59b7b32e154cc9f8819279e66dc02a80390b0e1a14ce359b7863600e40e381c332520b2415599b50052655e0439244b27f221cc9f85bf0d21544601a999f336e655c2f698670c365444cdfd7ab337d4d6626d9358b3a70bfc38fc3870e3d6746b02986eb39358140e540e781ce66ec45a8d810dbe1b441b584670e2265d424099c90b026744ce999d526af136c9ab59d58cd200e42da819f338d674e01a8033136605e40c1817f0faa01740ad991ab3a317b42f484db12fe655cce885cb073600e4801c21106f2015c0078313200664a2ce7c81d142e302cce78ad8b3a3594c4b6c96d1031673eb8e87a73245673655c8627156967262c3991709b625fcce485ed0c3667342d698ed06d26462ce6d9cd2a232c445988b2915ee151c3d39510b39b207450b8c0b339742c456c59c9b2ae5e6a073c8b5110e66ec6c086df0da20dac38899750902665cccf855301ce16042df993f0d0a00e4ce3d9710bce056c014826905ce0aaac9fc8870bda1a5c0a7993e81cf161c34d959301ea01f407383792c02003ace2c309072a0d0ace1cca515f612649155839966660e4556579f8c8216c4bcf5975b03e120cc1b87410e8e65c4012800932ea00d43ea59c182a63b12cdfc825142e66f66058fef15b166ee2078d810da25a32bcfc5ed2f3e16a2cdbc03532ae195c2f6599fb32e191ccab85ecb32f136c32185e8b0df1d0ca90986eb2bf207450c8c1f1f332b1cccb8ad6916b36043688f99109e22d4caf89072e33054cccf4f259f762ad266dd0b92e3212b2483c5ed0be2196477f48b59b023e6442783eb10924e6c6e286df0da2119c2e78b55120e196c32a8861103264a43a0874305ea13fc12b8963053649dc0148f25001e04dc01d831509061c442b6821d336a033c5698ad52f56209450f8975116a01d42b999b7150d22d650f89751432253446888d711d622d400a8cdb079266e61e181690231241e5aa87131b023e6442783eb2736371436886bd08ce17b42f4810902a613fcaa0802924ee09fcca98039024e003c40c81a305ea26cc38884a1043a300c56a97ab15a620945648a1f12ea241c74e8ab8920f286450f8ca7129a25d4cd68b37336e0c9c0ef8907123e4b7acdbce9d151566d600b83ad049566965798dfb14b15d5652d8e8915510a363f1828d0fbd4e4656f8aef151631c452a52df87920f1415c8262a37f4d7c55983f1244a2acc5278a6b1cde538424d83911d1613ec8df50d18a8e12649af8c2109593e66868865b0bda047496f84ff005209fc1b58d812eaa657cc93879f02f605cc01a86d10b9e206443698671366607c2b684a10aa6300c447866d0d2616fc56b8ad5103a286450f8a17144231746538b9f19fe239c9c88ab515323e645255391ac26618c515884115a61d9430a8caf029205145438a7f2722291acc6ca87150a4d7c545595f8cb600d4be357558cb600d496f85ed09fe3bfc3e09926a1a33604368836b331a1204baa86450bda5e6c94590d116aa657c01c812132a600a2868c6450bd2669486859b3b0c62ac2868d6e716462bdc59490d11f7566c63a78ad0b35f2aa455393bf153d6696322887d331e1f044375755b34a5d541b5888f3355336e66d8ab8b35b2a8c74e8a9eb35721b4ccd886ab34b5d546c086d10f8266345aa99290e061b7c1b5881926a23d2430d91c7001e00ec187803932a62b5c802813715aa408450c8a1718ba329c67f8ac91562408cc318a2b108213ec5418a6922ca46fabaacd8106d65a7ccd286d11032651402d8655001e0c34799881d1432287c62e8a05173e61cc5669755157a66a66e38abeaeab5d5456959a59b026634b4f979b0b0e1b441b599450caa66942e559a7973e3642cd2c70300325e6c40c8ec500b6053c4b696b701fe58b41d559a389323642cd0c3c50792106420d825f16996636cc686453315667e7628818b33b355c56d59999e2a2be2c3fcb1115ce1824c3f598d88ce6634ccc5965b2523e1ccb28028b3371f345c1599995ae2b5440e8a19183e2b1cccbcacd26be2b22ccacaef0c122b6acc9c7cd00716646cb88038b31f3bfcc78865910dd663632a998bb03e17a2cc4d64f03b9661e4ca81491a35661617f8984b307482c47f5981814e49e2cbfd20b322d65f640c944932f71ae4c9557fdaffa2a62cbcd8f70d062122cbbc3af1399)) (q (ReplayFast.packedGroup 6 0x40ac24358a1959a60b63048ad6a0571b44c0f86df20560094a738818a1a32b0c55c8ab3157e434455a579fb32a2be2b8ccb2b0c122c3ab1ec34906860e9404754e78be223fc76252c790f64b1a9ecc81d1432317445a8ad69b33628c7a485330941360657c8b2b1d3a2c4a45ad9b310812246c508ac681cf2b5445a88911b02039c424884f1b324f64240969f24ee054caa0888d0e06408cbf691a7103e2af450f87b10d4e2e7c6528db919ea186c24685af15694f66368981f0be223fcb8c52158ab22b1a801caeb103a285c67f8a1f12ea2bec8b5947f0932539a6ccc8b5112236040738849109e1b7c36885cf0cda220c3888d992d3e65e42f484b71dfe00d4ce08ad9228a207450c8a1f142e23145cf8c0b10ae67845684d998dbe607c2418ef133d260b4792991730f122466c088b501ce1b7c368836b1b321c0ccba848115aa2b645588849109e2234ccf935909425e7c93b88912f56207c40c8a173382302c2f6861b1fd5224640e927726b208741f58a19143e285c6538b9f181642c430d85ed2752054c01c9003007600a4134837d04fe56ec3cf8ac9150633d44488eea9b33212442786d10e22220c7e584ff3261304686d86fa93472b644b6cab10bd719ec54140e7916a360423380e7134625b438185eb1822366490a93d92c7a5e5ac5ad82b1c466382bfbd1a733764082b1ec4671b3248549ec90cd0f62207450f8a17173e302c79493faa7b32b145988b3314fa2abc58a91a72d0a0e1c10182ff103a298425c8a19143e004cb1e841b08323174453897522c608c425a8b4b244a0a242a08b729b3366dc6cc98e5103a287c50b8b9f18164fec86687b11b462d4442b995f2b853666cdb98e5336e4f64cd4901f2042287c5cf93fb1b3243329ecd9b7201a207450f8975173e604c6cc93faa0e3028484d4d99903a285c6058a1f173e36e487987b1083a670c30d93d8982317ac6c0896d0e06039c45a86df182241c46cc979795822c8c53c8aab0f623b24bb2ce2316a13666838981f1b3239e4866cabd14ea674c553507188ce607ccf48b312fda4f3cc5a4c1181ce36044b68703116a17ac5f9907118222fcc8389021143e2e7c9fd901f1fda5fda838cac1164629e45738aab15ee0bfc76486a70ab2465a608c8b501ce36044b687030bd62fcc4d18483303e1b7c36891572f2d2fce5628b2714fa2abc8b582ff04061a9cbb289008bd722d46c0896d0e06268c07386df06d60d345f985eb242a43348d38c1115822af45338ab9158a2a041c687b10d4e41c46528a1f02e218ac5cf96a519f543366c086d11cf517ae24185eb0c36190432984a133c6469cbf68ac1157a299c8668a80b3c70094184993f072e17348ab85ad01826202c9fc309218e53c2c5acb3315d62c54304881d1432307c62e857f327e21022f5c483004a607c2f585ef2a823b142d7837b0942351e01b821497e722d46c0896d1346039c6a38bf315aa2b6440e8a1718165f4e56887b132452fce2e784670e0667ac5f998b508ce1c0c2e799eb17e619b438184670b9e678c2df97d2a48f0dcc074837a97e72b145988b3314fa2a5c1f882f9071a15cc9238bf2b3d719b456c8ad53352678a603c7b1180e33d2cf1c81d143e285c4ba8b9f1816604c4decdb91b461ec487982bd092e215c0b888bd093226f431e59e18a1636e46d187b10d4e43cc0fe872b02e20af412b81ad117a072c4de800f0c7a00ec93c59a98b7e5022cb5d96b103a2c8c57390a115ed65ae50c8a17183e302c42b87b125e72c945798b0d26be2b8a6a3cd8112da120cc0f88b50e06268c07386df08ce351c97958b5958229e4c0784bb15254bce979981f15aa408c2f4861b31d54bce5628b31164e29f48b58a9705f20e3450a4d479a8e017cbcd85ef0c364bcc30d830922ae2b541a1881d06fa0e5c50f8ca512ea1ec4c0952f395d62bec8b58f33a5e615ea6a3c309316925b64d180e7116a36044b6996b1e66351acc5c5ab32d314c425057cba28a287c50b8a051816638442c96df083a2af4cd48ab8a42b5f2c9454f338902221c56c998b242a6784cb48f32a42b19042d89214b3174514cc599e133c62b045918b2f16522aac58885470e9e3c2acf1d6852f0d67868a299e2b3174a2c04499e09a8f65acc0f99e91a8e6064cc5861b19721fcacf4c6410bd1679e7be8aa8b3cb1d3c3f059e3942e302ccefcf2915615e5ec11837d103e285c6058fef0c3617bcc848fe7861a5e5a3f9cfe70fe62af2c9fc3eb00be0d2290ac691242a5f7a4b6cd810da20dacc9f871133be03044b659e1a51619042d895930d29677e4d99448b3b7329456a593f916a268c0738d8106d61c44ced8481327d67766d18abcb27f64748a28ad5103a285c605992310ae186cc9f92150bd1676ec0f84830a060094c8e914509461f3c56a8e3b0c3617bc29b95410bd2186c01c8ca504220df41bc59d9957e19ec54856c58e9e3df473a87a30fc21f7c0a584f32d89675e55e867b151d671e02b800eab23564454859bfa34e2ae2cdbca7d155e080ccdb59bb980e4feacdbcb31164e20743538a1f2ecb2e7cbb259af95862ae43048ab2adff45acb7f49a381ce268acb5d91d31ca3c968a299af103a287c50b8b9f18162d4455e8f25157d60de0c19836b2bf189c54f56fdadfa2cc2c8fcdb51571639656098e5301d6476c168b30b06f) (q (ReplayFast.packedGroup 6 0x5ec41b580e733f23b1cc0c589581ce0dac7a89895308d633e1ef8746b12b0dac0738f51319e5ec2c1ac74707be2062513d89501ce0dac51399f933f667dcc1a59fb86d6039cc4a8a2733f25ec4c4a836b01ce289cc6799f9a7ee179c12459f7af623b1e40b85e71d8d3d4618b8f50b19f179c9f583e2b0df633c2f3824927d60fa4137827500520564007986f306567aeb9385e733b74fb41f15835b19e13fc2f38249319e179c9f583e9306a09bc0c1800f0052056402e5835b19e179c1f482753069633e2f883d70e8d092618b8248b0df060c02e4a27b12a039c1b585e90bda587426d826f144e4fb41f04a2784de04a45c88baf054a289cc375895b12a63ccc67596b841a0b5a71dc79f1c75639658f8b271b5e2ccac67d8cf2f7122de81a8a19193e41f4567973f116e1b22c4ad8e501ce625411e836b32d637144838123062e2e0c3e4827107c2105417496f505ad65ae1b59944b1cb633c38458d196462cbc6d78b1ab19f039c368950f31295bfe30d86530c8665acb7f58c18bd217b427f989f824600a2c4ad7a701cd60669f58818b02700a4c02c405109d24561bf80130142245263bcde70f4631daad0cb212b422c32610d81318424bca5dec74f177a3df2673cd8119ce61cabdfc701300a2b1ab76c23905ad22dec688a7a8d5b286450f8c5d118a28147be8e750e9e052c3f087250e4e0a2c35688b6a8f35c6457251a1918a1c926ccd819103a286450f8c1f12ea4bcc6c096ed1b324efc5724d999a364efcb8c49338d4e1caa124c27707d108f6c7280e7061608f4c6082490b0220b490583471032509c0df800e849363942c380832812039c11e98c106160dac90597b90be224cc124800e9267194c25099eb209616b2124c23d08ce039cc7294d531820924a04836b0b0e5ee430d920b12664fdc6cc870701060c2c7f3891b2e92624c0e483e107d62b3c56490051b5e29ecb988aaca00b296453a94793025366638683a32f2924ce30d88ff0b0e020ca04830b1b32196440c99eb001e535418593f70392633c1f097992f120fac49991a1171a28c4bc84933af7e2c62124d8e5047a16f42c3808301160dac96399a901ce6304233920b090a5ee447f99e90a06186c3218fe71236003c00b94d506164fdc01c827107c20fac1a0833d231e221440c870d2f325e240e2824b2e4a0b64baf91451e6d08f607394d531ca119c11e8581200a482c24297b9284e140c499830b0e1e627caeb870f0c360d1ca71837d0492172c32a96fb2e6e1e7cced51adb3ea2b3a499c36b31ca039c11e8581200a0c2c90594272f72190c30d88ff29aa119c384870f235a206400781e327ee00e40e281c9068e5cdc175837d15aa24cc16b50058dbe301e240984c847b63942c38083001e039cc72846706d65354a0485870116020ccfc9005312a13fc2f4861b002e1c3c47f850333ee0c2c0f199fd27ee2d4c32985352e6e3f9c11e834304925bea11ecc070e1e0fac19e96fb047a0de456a9613194a28ac82199f58eaa2b42c4ac30b33e94016cfb830b0da21b7c240900527e66252cfbd9f70e1167e6c7280e706d6161ccfc8083281267ec905870f002e5ee447f8643001e67f618581e3007209c410682eb07c20cf412559fb8e1267e6041808b33ef0c2c24099f5a7e600a4c4ad89507c1301e5978b3315f22c9440e86a7180d6396c728486b3e718245714daf9b5e3f72bc6c03904265e32c65d8cb163967c630d91feb3df52e45ba59ed8252191c2f759eb92360e64c1b98fcb3c339947be578daf1a00e2cbfd427313d659e5cf8ec8ad7f1f04b5f58e581ce63063689892ae4f1d04cb887d4a35b19142f44fd19fa22b327f3d837018d3f463138ac881cf65fc07398e51fce46b47e898c12416009401399e30b6617a42f888ff1fc219a40048e43006e1f0ccf54fcf806e3f3ab8fd9e12fa53f46cbf80e731ca3f9c8d6920b090a00940138fd0990b5c9cb8b97252e3e32127e8d9e30b6617a42f888ff1fa23f84334800932ce390acf5c2790e89678ec8b8586b3c362d451e89d31c424fec5688fdd2f01674e33d8a8cb2ff039cc7285bd0b0e3f9ccbf59c3b2564e3abc0caa5083a5e02669ccd30fe566ee16b8038b33f080c5344cdb9d9a3884bf48cdb1b72368cccf99b789322bd2ccfcecd335a080c24c8a6caf1f5e3c575599baa9a2b0c5958a7b152a2ab4c7182030f4e2d441bf8e26b31f19ec5488a63148e29fc10187a7070a10747138b509fcf3f9c07387050e0246b44d15979b22e5a7c77f9975806a5e6a815c67b15b13f9e81580e70e021b448d68fe71c661b7cb4f88ff322e6524ce08587105a0d2a719d97126b238ca7f3c6d130ce3bfc2968fe732931b4440c5931926e0fc45f151ada35a039c4398848a35b2b5c073836b235a65d4c98846715622b4c5418acf0d3e1d7cca4597590f24d44cafc86b0cb6196461d5931a4161214386802522ae0e8ca7399170689623618483992fca5f1640c81bf13995bae7e697d8a60f4c1c54851ad81ce639436887010e0a20641b592c7311a119c8d688270b8216cc416993110da21aca7385f111fe186c32c81212f8a54840078379038e2a0c983874715362b2452696eb15a146b66cc858715622b5c8d68ad2b263209c436886b3336663a8d6d86300be2b3417a89b315062b245348a9b0932151c1bf91acb1cb) (ReplayFast.packedGroup 6 0x1c0430d98931f511a2607688851092039c076868908b6191c3808f33142217c2799c5bd33c538ee5368ec9153d1ffe570962b15e11a2607386470c8600e4076888508b617c40918e3b06d64b1c22e99710e021904383861b001a119c3ff86891fd2122c013819b20060c2c1d289cd00be2b1c56485591e65400e20a83e1076641f417a83112e462b3cb9f8ac7159252bc4e74fe98766221422e846708f63afc01482e910121e7c0cd99a92e463fa4b688e368fff116c2f8812307664b1c32086470c8600e444287070e02186c22e84670ffe5cbc34d85c310323afc18597491f535c8c6bbd6d118ef28f48ff47ff910a1c1c22e800d0b7a11ec75f869b0052085c3ff87f11f5103b6073845b01da17a25d3c2b3051653ba466c63d057a2332257d3a93211070eaff869281db039c22d800b01da070c2f888ff2f4509066058cff23fe2bec8b58d568387039c22e845b144e2e9c32a864504821c24233847f03850d9e54e8d77149d09065d386450cb2039c22d88ff00721954006845d144e03b400585f11fc2008c13e814f004a4ea4c8b836b06ce1f24245856d0e1e0bac16b81fd047208fc120821106965adc07f85cb095d0d9e3e4845d001a119c23f87030b8a0064ca4886b0ffa0b5c0fe821706de39ec1b38105184231dcc3f8b2e98ef207450c8a1f183e31746538b9f2722656c45a998d2f3e1a9c8df86fa974f039c22d845d144e63ca076c0e708b617c409180ed174e31dcaf8870898ef039c22d85f1024603b45d38c770e113b4e35087a3284139e654281d914d53666427847b2bed31de073845b0be2048c0768ba729aa117451388ff06d6119c63b847b0e1e36641f583d51cf200e4af6866915aa186c76982112ba20dcc1be881d1432307cc758aeb152e16545304ed38c363a1ec0c8ad89ba32b54bd5881f142e33fcd028dd115f645ac7434e79a0fa186c32986431cf22c8c59897b515cd39e6c7490031629366642780ec98ef039c22d85f10246604c0764ba788fa604a076c0e708b6117451385f1024623fc07686590caa191401c8c770e12039c22d85f10246117451380ed0caa191447f865900720dac63b861b08ce36645d38b2f15f22ba440e8559142e33fcc814ba7b1962e9c5918ae734062c425d3c81d174e681a6cccc770f92117423d870f00520b9cd0083d5103131de23386df08fe11f4014826718ee3b4c40e8a19183e4bcc62e8d990e22339cba782e71efa0fac1554c7784ce1b7c9ac48b7a7e60f82076c0ed01ce116c22e8a270c36119c45b976d1a4e28f48a597a0916f039c22d845d144e03b43e785f1024623fc1b5846708fe11f438896ff005200e41738c77340103b6073845b08ba289c47f85f101da1ff43f781230c360dac2338e7907d60f541eb994931a2639445b93f308f62224b7f86410072681c16b90a103fa36bcb8248b788ce0fac3fe87ef06d6634430d8889116e664432180392aaf084416b50a195e242845704e79ae1a1ff43f787fb06d6119cb8799ff00726804014847b2e6e186c44486412aae39e4d03cb5d340b2b8c8ec8af2b4071d54a0e5a0184ce5bb415559ff8c865beab87c70f2e1b119c36f847f08fa5bfc014803904ce5882af4ca9b283f0e1c5344e3b85865c32076c0e708b617c447f845d144e507c09180ed0616186c1b584670e1e5c3c01c82eb2e1a0f841f593f331a263942818e3a81db03b4073845b0be223fc22e8a27283e048c30d84670e1e5cdcaf483eb31a25c3c01c97bb05d638ee71d8808ae1f119cb7f944708f60bb401455e988ce507cb9b870f0246186c22e836b2e1e00a4281847b2dfe3afc01c82eb2bd22022b87c61b05da511c01c826707c20aac188970ea88f149c29a880881db039c22d85f111fe1174513941f0c36190c320803901ce116c22e8a270be2048c006800b06d6119c38782eb288e5c341f083eb2baa6344c72999105d6084416b879f0fe232941be837904963f9c07680f10d356646c7298d130335eacc75570d84ce0b3cb868028a88f1c3c175846707aa0c441ef97372e1e0aac014850310121e7ca239556ae1f08e416b95e98f3e2b54a23d7ab1949507e09184670dbe11fc23e80292dfe00e4133935985d20aac63bc3d532912ebe7108cf4944f23fc9ac9990847b2a4457a8ae528f22aa45c28a5a81cf289c07398192bd208f42f485ed305e63045d78eff07ae0a9401b97b90da21c14b87423dabd2606451380e706d6119c30d9105284e17c447f83d507ae08f4424887310fe220440c99490d3a003c0e287cf288e194c01c82d705b23a7c63b8b15163e2cb42a3874d0f42507c3f14c779d3e451442b8a3f140a2b4c63b87e30e9a151c5854e9f964e2c3485c8b21228a3a7c42b544788ce511ccfe59b795e22c6458f974519c62c2aa23d9b715f62c7c5968499288d66de8a28857147a274c71097451b723f6c3a699b6b3fb2c9c5798b0d16424514cfdcce319e908f607395e9303244142f883d5024608f4ca48fb3090967e643c8f1a9afb41f4c72914510ae28f451d89d318ba5e446be59f7954e2bcc6e68a58ae1f3afcb8755e9b032039c1b599f7305e630418b95e8b3ef4414bd8831707c267460e48818987f276417b837f187d62565868b152b86583ac0cc0e7312a60645c885e90bda58745d78129054a136c00786b933a160661b580e733f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c1430d86410ca6195c23c830b2a122b9c53c8b2f16462c4430487b12c1e215c0fe820314822aac4e586772e12222429c988b2b3511e623c8a791646583c0fe820315560c4475f93d33186566a23cd7a10d7a15b440e8a19143e285c5108c9718ba25d460588e71396215c42d8cd1058255543d88b2514ea2c3476590cf0b06162c2da805f14b2326c0098d3502da11e45a5867516e65e8e1fb8840af4354245738a79165e2c8c5498b110c121ec4b07885703fe28f451d8a41132e388462e89cb23165b446ca8f9521ee124c3ae8b66aa13207450c8a171442317460589cb10ae1ec442d885705822c945718b0d0c1254246ca578f8b06162c04485ca982305b4407856518215df63de8f02aedb07c4c26574daca64f4aba4cf0312560b8ab9fc7b11d0923260e782fb03fe2322b9ec4d7001d5cde26b8038ae4b04ac9e957058e06039c5c885e90bda12dc09197252e0a4f4c374572587662b6456a9023206a5c9450c8a1f118a2e7cc75885502e22b443538db91b461cac3918497057a06b4143911da23a0982b95c60925195c96b9e9034ae3f22844c15715991a0f9c166827aae231194007570f9132248ab86cb9f181626f2b6bd6d7103d5c269e98818ae0b07c40f4802909a2003ab7fc2a508295bbe9e98ebeadbf0a941f256d795a2285c60590f315b15b466dc8b22ad8300e409485f2ad6b1f2443755ff9fda2b62afbca6d15e62a7c1019750a9df151c56f51bfa37e2bcaa57d71d260d4e469f9830b2c794d663ff8a2ea51b29ac1018a9ca37f2c8ca3f8ae2a0072774bfd4fe9894662da45bd84d06160a6445b4fe18f822d0a7dfc4990d4e1bea7d4c70109153e665358a9d04065d32799ca771552080cb884eb799ee126475b4ed3961a38545714e9faf1e336e8a2885719a728f43ffce212ff507de3d8867281db228c45a40e781ce002c22d845d03ee03b42f4436b9572509455942f38b82502211ec5bd038507de42785f111fe20641ea93a881db07dc073845b08ba289c076800b06d608f417987ff120e3f8401286550cb61964963861b08ce122cc2585c1104e20b47e3886b2a42339c1bc8fbe8fff196c483800b27524b1c22d86550c36117400684670dbe11fcca48ce70ffe39ec8688ce72fde0fc46698c21b05230845864cd3945e265c7cc4c21b1323df4a3c47ff8636608c1d2980a85e708f40fb861b01ce116c22e8a2701da0dac3ff803700663084179866919b6119c245802529ce1c349ac97a51afa334cb774d7daf123b4c5954cdb8dbe1c1466d8d7d073264fa6bed827316a1fcc51e8a3f1c422814bf48ad11b8e2b4a66dc7052fe10bce610861b0c820bccbc484671f51321683e97e085e730843ff845d08b6003400587050c82186cbc7861b229628f471087cf0be23f84011827d05e60b5c0fe82172e22677473d867b2eb9308622d847f184211fc2de99328fff186c23397b7190a35dc66d97092f4a41f48a2914b2e4a35f486899fd2dde28ec1da83b7118a2f043ff4d778ca65b0266dc00d0e0a085466d94a72e293216bdb845908ce11fc64286572fb5308623399171df6321211ecf3301ce116c2f8812311fe07dc30d845d144e03b41b58467251a35dc32c865500723a7c11e8c2119ce400c7f483113295400ec4997ee9fd3339cb6b8a012dbe0bdc67396d713ba41f4bc48fe92daa28bc4e989970d8a5cac9794c218e1a08f622e84670dbe1c1423e99491d7e006401482f506160f541ef8ce705560b24435882710525034c048c21047a62143a785592daa1a9c94a4e9f8c361174233847f08f65e2475f881900520f541ef870d05ce6804155907d10c2091441985c12f5135de79980e708b617c409181f70c36117451380ed06d646fc6bb8e9f20054d661ce9536a0075e94bc48ad31da636b48014e9f88ba003438299491d7e1f3cc13821707be0b5c8a582d9147a3a7c71097bf305546fe22d88ff0c36119c01c8653237e321422e87051d7e336a8dfc46708fe3212887caa30c122a72769cb2515d22c747698b12a14367cc5865003962e5b3c3d18e5e99b7609c8a58a3d08ce336a7f4cb212e9e5ad458c4f3381ce116c47f864300721174513836b01da4b1c32085f1024607dc30d84671aee3ccc38297891f5341f4bc797e322953cce22d88ff0c8600e496386410be2048c30d845d08ce3ccc75f8fa894235e2451e89d3159e28447ed8a8e9f5364ecbbe4f3388ba003423e8ebf0f9e5e3c10b8029229645141338a3d147e0b5c7108a0505b261cc56999b10fc135de233847f08f600a438682e70f9e68041f58d7c94233f6c8878a748d1329d45798a8f15c629642ac8c2a83ef03b46c180e708b6117451381f70d1203b438387010c36003400584671422122c012802722ae539c7f081f5120e5dbcb1e91ff234e28f44e998d694230dac073800b08b603b422e8a270d1207dc38387010c36119c6bb85c10b66209c7e3995f15b25c7c48d8a109aef03b4073845b08ba289c0fb87013265284656c8d7715ad07de0768d8301da1c040fb80e708b623fc799845d144e1a24383861b08ce3afc1d98ac731262b3c83e97232e7e62545c686091462631a0fbc0e708b617c4091847b005211740768ebf11fe3ccc51387070e02116423381f714222b62799c65933f200e20fbd7db10320ba413383d503ee0aaa508c3b30e0e) (ReplayFast.packedGroup 6 0x13144bd91c0ae1b285c6058a1f173e2af43d88db919ee215c2468ab50c36326eba68e7a937b5e5c40e8a19143e285c5cf8c0b27f626f48668ec90f6236e46d190f319ee125c2498421153e436c1838a0b0abe010c024928d19365a0452450fd8db6039a4deca7531be299247bc2af0e06173c47b8b31158a5fb45998b2714fa2a5c17c83f10cda0e342b9881f143231746538a0b1cde538487e8571195e13ec30a48f78b9e23dc5978b2514f62a54bb4838d0cda26f440f48f791ee2c8c53c8a93158212ec8d383f1301e43cc3208a3b0bda253408497c891ef173c47b8a81151e469c336881d137b287cb868a1691ef2074c1485cf1432287c50b8c5d194e25345cf8c0b3166469c73794e10cda13ec47b89bd14e923de1f884bb21fa0e3442c885b182e32bc47b58b3942e302c50f8b9f1432299c55e99dd071a1ec48798db9194a33dc246851b0926186c0b88ab521b60bf42d78a0b012e02ec0218c9b149560a68108a1f142e2e7c60593fb30522a3c53f8ec914c560a686687b121e62d4425d8a648c33186445a4ee5aa9a2c8c53c8a9315562b041bf8ec90406107477242af88f21b3c157877d251262cc75f9828b167048cc4ac30b27e627a41f3582988f20abc3bf9829312962c641e8ad6b12b2b5456c97ab103e285c60590b10c365872c45c61b2161622640f8c0d31010abe157830b08f21b3c40c5881a28a2162c37c29d07c161765028dc6b0472e7c5b842af88f21b3c75f847930521d2c1d998230c362b54bd5881f142e302c8a58b33055e2a5ac11cad715aa17a425b97ab103e28644629823228a560c568582988f21b7436787730e061e1c3ca96dd305261349fa80851d7e0ebac14c61b15aa60a456c56dd824617b27a2d3510c8a195430d96dd0da61ad435988170d3a1c0c7a2978f30fe62041f597af07d209ec165837b012e61745978b1115ce2bdc304986eb0bb617478a979eb1031ad440b97252e2961fe011921107fe04acc40586f90823dcc894585d903a286462e884133313d1632286550c36003c09583e307d65e3c7a28b2f14f22c445558ae715ee12646c8860918b627727a2c81d1e8a287c50b979f173e33fcbc2c4991aae1bec2ac928c9e8b681c40e8a192f0a31744208f44adbb1ad4359869d0e0661fc20b8431175a1964007812b0be625fcc2e8ad52046208cb6e8a1f14c62a1c53f8b9f30de12e2c2ecc03012e617456a88232dba285c5318a7f16be080c1b1587fa6a21964359881727a604ac90883e3082a0094c19c4e1284d4faec198b90a6af624c07386e90e064fac9ab586f85ee668c53153eb8e06269c23c829f054a079c89c915b042e2d4c5d693eb26a261bc0bf886133752d4eb9e8b52b0df4fac9a8817f288e612e78d8038adbb29a4b6e8a9ab0571964abd5785943e2e7c50c8c5d108229ec55686a71b214d5ea8781f29a9f1f1c437447981ce11e46a786b10dd253544248dd12f423d3c8f2840700521354cbf4f4f854a47926e8c6b10e061fbc4d387429a9f2b6456a935708f25be47a78d4f0d3a4d5c8a2847901ce2124a6a884f080e1014014982b07a25e14ac785ed099a186c3209665007210b46e8582b8d6a205c34e914527a604ac5c883e90c361904b32827b1ba20844c774f4f9a9e11e4a6a982a9a9f2b5423c80e70dd24d5c8a2984b03ca07b442496f9109e101c0148d4f001e3d3c5c84d4faf6a13443438d4eb0971c449abcad915aa11e4a6a93570e0660aec09861b3053408cc7554418d66611a9abd70326ad31fe6058c7f21e662ca9abc70308f2039c37494d503e60a944275139863251027f2d8b1151d11e67f286b108f244e49ab98292ef24902c14d3572e4e137426a986f33d544e607384791fca44e43588b913052079cb0e582981ce003cbd0c4dd08ca1d0429997269fcb11e4bd08b31166660a435986b5001e34a459386a7300223147f284b7284d60a61d98b31055e2a5c07386e903de29f440e8b27165a1e8435398011432287c62e88c5140a2e7c73a8f7d1fca1c948f086f72aff052c276957e855f2c9c59687a10d4e60046948c5d118a39d47be921d1fca1c940a584ed117e249c49791b316e22e7c7108a1f1406207c3f0838d055e0b82c11cb270d4e600446297a91fc9343e6878858b03307c4bdf57e3b36220f2bd0c4792f425f8cc09cb9127a55e8623c97e32f41602ebd48722afe34d3c52657e38c36452c51e8a3f1c42325c502881d16522cbc5918fbb1b8e2bdc3208b10af435e840738819062e0c6437481ed2f7d5f865c897bf801e5ed62f685e9024613440144d07964a2cac01c800f277e135c6838af88e4f1d3c39397a9896e17a2bd2c6b3001d5bfe09196feaf4311e438856df81ce1ba2aafcc5d1ef94fae4d396df03e511e6aaf84790d621c0c07398930d624b044528a0727d55c16c449902a7d72db43a385e70072061412493eb07d1557e23c870301ce3aa435888a5258200e43748129134e2db4b0e82a503ce4fac1f355098ab2361a960c7c52581485e2118f029a6b557c0f94c1192fe16ba452c4db0f861d0223ccad908f25c1430d870318222c8c57b87b1114a33da608c61b103a287c50b8b9f181633fc42b885b19a21ec45798a7522ca126478a8c111aad19d61fb921688f35c1430d870301ce1904329865708f20c2c33a858b01065c2233ac0e70e06)) (q (ReplayFast.packedGroup 6 0x11e46e88be50d621ba40f881e92b56479426a927697cb2f9456a4ebd9fa247fa5f2c2210f0a11e46e88a430e063af440e8ad10f62287c50b8b9f181647fc566861b0c4e2f945644ebd95623fb4bb390cc9ba30884521878508f21c0c87e8dd11d7a469c5608a8114ce2af455c9023206a1ec43538a19143e285c6528ca7173e186c313862d0c5636e490996a5156a2d2c24684932ca64f4c44a86e905fa07347078043065537463c286b10dd237444244ebdafee3b92110c22115b1326e69389ea988b184c3088d68855f10846b7424398ba231464d8f7c84432b5412182af0612088487e8ebd072a3c94622881c9e4b07bc35891250dd1311650b8c0b143e2e7cc4084172ff6311473d4ebd84421c426d8c0b3001d34ce18486e9068e1acc35a99c297cb39ec5f2974c9a0f1b7488f4c0f810a0d2a506c6a90de91c9ea2e851b140638846dc42af84860abc11090fd0b9e1c440f787270d621ba43a59289137a283440e8a17181642347944a0d95862afc54c8ab30f4e207450c8a1f142e31745028b9f181633fc6ca87df10b2215ca39853d084a0d6c6b747278b9e28343938c0f228a4e9cc4d47278e4e303e65c98e08e4f3c942e78a0d103a451450c8a172f9631744628c0b0c8220fcc408b51076e2a9c3938aa8941b207455e8ac3157e1d3c54c91451432287c50b97cb18ba28145cf8c0b0cda39d47be91ed2d8a1f846dc914b310251cc309828b2205090e121881c88a3538454142438442090c2288a1718161ac440c89b309ba622c2f446ad994e3174a70949117b911461108243055e1144aa686b1103a3fb450b8c0b10b245fc88386199432317464b83f129c21d2c30c435b89320d6c79c4451855e2ac2121c2212dce0abc11087cf0e2211443568243043a45145068a9516560e3c52f934f1626151c40e8a1f142e2814605828d0fc6490c7c592cb1e612836157822108a21ab440e91451432285cc0a8c5d118a302c8a5861b317a2832121c81f143e2e7cbfd9145103e285c6058859082e28646538ca50c363114121874b181d311640b93d301825122121d0fd0486439c9034c0f8b1e207c50b8c0b10b2108420f8a1f140a28644628c5d194a186c2e78a0d165647e4a2e85471add2836a70883f15222a3c1db87268487206418a831321fa1ba4a3d81cd03da08e4121800f04fa0de416b80c31a0e00e45ee84d733d25fba356d1450b9e2b0c55f8abd15024efc55a86ad071e292c9a78ab9103a30146e346ad8e9e207c65291f9302a151c2a1853d02e21ab415c8d6e88a3173c228881d228a286450b8c5d181663846998b5133ce2a9a228d14515862afc55e8a8115324efc3a78383103e47e465298150a8e14f421284231add088615790fd08a21ac43b98221181e1ba40f88a0c981f2ccc56287030ee61ac487e8a9705f20fc43748b3114fa2a5c1c681cd1889088687e822108a21dcc35886e903e20abc506c1e914192e663588e7a941b56ac26e9868937b022c2c544b9824217b2110c2af08a21dcc38187d921fa12e45978ac10442469a4c5c8a1131626f2110ca9315820be41f88a790d621c4c35e84bb0c3224d47108c0f1b622bdc24c8b99141a2a4c56082f907e2216437e8a3b044231744a6832d3122472c41f814909f64f325ccc93517322f726d8d34f14ba0e2c5f1832915ce017c2c54c0f94f22aac1bf8db08c33253c51e83c310b2095c75e44b9855e11443b986b1114a1c0c87e86190972408440e8a17181628644a68c5d069a1ac42e790f514f6298c53683f11cde0be46438c0f0f3e1d0c12b9287079221548e0813f1e2a23b48ef4c0f8932287c5cf8c0f19ea1bf420f842126f31aaca0350f5903a1ac450690f4a50f0fc417c83c2a1eb303c25d8a82a0431ac48108a1718165e5a25cc6b114ce2a0455a838d103e287c50b8b9f18162d7c25c834d141a0e3440f8a171816321c67f8a1f173e126479c8859194a1bf40b793788973321c24c8a81071a553454c84b92606364421188c711531aac94346198c322b0c53d88a91529186687a858f0d62173c30c91a70cda19049a7980f2f921e7c3a084dd12fe594c2d780c332b9603e5318a4507e20be41c7857325a6017c9458a6aaf935fb440f8a1718165f2442c57ed871a0e4452357c9883e108425d8a470722004c4128ca5143e285c6b7897518165f2230cc6b1141a2a04533838d103e285c6058a1f12ea229c1a68ca510b2186cbf68ab9301e292c87399af0c31603e3158171071a207c50f88a70026476c67d57ed82e2163c2e7866d269e292c00991db1ade5f266558497096543d68108a17181643d43589797941a21645a88a65097629fa87ad54d203e408450c8ca7142e2d7c50f8b9f0d62299c5408a99040612e41b0842321ea28363cf8a0ca1eb329437b92130dfa40b43548895007a2e6419549bd896212cc278854891ef18ec42f445195b22b5c47b82af0e0643f44de845115a9326e1f983f5076e43d483c4451903a1c0c50f8a17173e302c2288a750f6236e442b8cf7091a186c64d8a6caed30c24b86ce7b0d661ad436999c32d111146b868a171816287c5cf8a1915a231742e787b10d4e36e46d190f32d4a215c28d842108a2210441f84fb0eba5da42c8849b14160c1c86d57698842228483c89c10c1e18f2228c51b0d4e1ec446283b5076e282c39590f508a2) (q (ReplayFast.packedGroup 6 0x51fc40e8a19193e31740e199f3107a5384cd741c3903a286464f8a171816287c5cf8c5d0c32070c41f883d07e655e4a2c8adeaaf318ac316860d33dd51fe34b814f0bd9019eac1957901ce6664389861b31ca08743ec819500ce2ba4561869f1bc2207450c8a17193e67cc1488619063a0be40e989f31c1e43ec27d89ef0edd1866574869f1bc2207450c8c9f33e60a4450f8b9f129a307c23a8ac30e261f642e78619162618ac31691b12082661c87851b19026157c95881a5034e4d9c42a87bd07960f0c45e813d23611866574869f1bc20a4438987d90b9e19b4be5947f005213ec09b90f0832b17b42f484d5166a162a033c81d333255e4b26861b31ca087450c8a1f142e31745cf8c0b032a019ccc899af2c36285c6058a1f173e286462e800f0d7268340ae86190c564894304860d150a52e47819637a15235a230cca1918ba173c56f9a0b05f242a4b1b8618b323210441e82933321019eb2680e70c365f2c01484b90c36003c0339a0c832b55e4ccc861b31ca0654cf3961b8bda17a4090961ab3cf0c740e18a192c9a0874d05862b0c5a679cd07c609158d679e50c8c5d043a593418e9a0b244a210441e82930ed2679ad06c6b9114a6632d05cc9f15be003c34f930108ea068c6ae8bd70ed60774958890d340f661c45f41c3943231745598ab9335e50740e18840a9a30734a68564d801a1adcb2659e7942e302c50f8b9f33dd070e3b48a19183e2acc23a857f028e577a0cac0e70c365f2c01484b90c36516c07397cb0052679c00781950fde1fc43488697033217220cac6b9114a0c340f19929032a070c2e4808529c522464488475158d679ea2d99e9332e0434007998d80721f14c945579844255e456756fb8d6e13742328deb1ff955e6110861b33325beccc680e731ca17b4abc9a0700a6162aabcc5e905da009cbad81eb2f1e1e7c39e858b2d022074155833d002e287c1258b9f2af16646420883d0ed2679c315862d33220fd4cf759e7957239bc5455991b3ce2a02cc6c0270bda516cb02979b2b655bee01199990c366634b7d97210bda17a4cacd54118215bee11098e5103a285c6058a1918ba516c176802732b25bec007595985da1ae4136912b33221e7c1f58841335e2d4488789b3041e6562b7dc5ed0bd2049c26d95e32df5682687d89eeb31b6664c72998d05da008c30d9a090bda665caa0812700b600e4af18269081e0aac11c824505ae0ddc21e5a098c36681ea2d82ed081e003ccc8c1e104da0aaacc6c81d143e2e7c30d945b331a003c35c826d061a6642cc6c1eb05da17b4ccb8053024e00e4af182690e865a24c3c823f087a0b5a4f9cae9152a1a7c23a8de1103a346c0e98a19143e157c2ae889921f6307c7c0897513e622bc2bf876f00de6632a3fcae915861a7c23a8de1103a51fc68d8a19143e204c4a68b9f256206940d3936710aa147c3de83cb02d635bac59c30f3165666630d999934071de4b0e59ff963a67cea2c8ae8b3330884ccc8aceb3d713549fb59e79f2a67bacccd8e50c36207450f8b9f33325872ceec41707d166ee35b84dd114a4b04b6056fb8aa25beaac5c30b2b1600a2cccd45b172209bc00786b9062e664689599590f3e55e2cc6c01509ea12d2be5c54f2f955b461ff82ed04de07ac155467396461ec433988571c465b42cbfc12b06322e4463583e932bf195ccaec2750071404e35c83172025656e3dd849d0de964fe9b381fd06e52d1e0eb876b168d63ce3b492e9168f2d1c6ca58ef993e25340eb88bf16e6249c5a5816b078e06cc1e258e584421c3ac70c1550b0d5d6e2f6945b17ca162cc93975ab1bf4fcc18584172fdd635e03e800eb1a3469c55d58cb8a1e1bd2b64d7ef1f3a5b22c63d277109d630e1fa9078b167014c1a458919572622e83c92238c26488ac14d3f306165fbe1f183e102465fbac0ac77701ce5f2a4d6c6b71359603e10087bd26cd602e57484771b765fde27d86c4afe35fc454d57ef84de00a2be5c7772f914c0662e8c9f0ed24c049a056378d3e286464f92e9142e302c50f8b9f2972317460f885502e21bd428d96371add5f2626a8508af2f13e441e548587f25212718c4671c62039aa6bc29929ad5be66ca86091d962d8cb62d5df108158de31d8b4b16e6585630992cd10814ba623b87690d8942d628b92e88ce7215c51d88c518ba28f44e98673287e3f746c28bbf09ee0a3c0a58515216a4ba2884ca19143e285c64f8c5d173e302ca1f8fdd1aaa36146dc94b9221243caa52cc9f18ba5292ac1c221159d557e0b9814f0335524617b8984a9170764a1f547b918a5ea45df53a79476522caaf5125a9c261d288fc0272c6d441eb0a9157338943d63d88abc8443088456c4be58106162a466d10723c911e6234953a84432b5487e8221119a1dec35886e917ca11e487a81e503da56ac26a91e50052054c65c908d1ba2215a883c2a50ef61ac40f4927709aa56aa466c8cd15a943d65f287109a4f286450f88c5140a560c692cb21161a42e43ef48cd97ca451469389eb147a47fc466861b15a21d2c353980a919b2f94c408ad10d4e47fc8a282212df2173c3368d2502e22e7c67a86f50dee125c46650cd9972677a810ca9b283e207a7e8cabf16a22aa2798cc3533bd3b9632385ec88f3088423c8c6502462f943bd8ad51972452c6e8c61b0bd92f9611090fd0f0a) (ReplayFast.packedGroup 6 0x63941108acf0eea039c34f88d3109e21242c587fb0fde056440e8a1f142e2e7c60596fb2f9200a4202829b0e86205c42d8fef082e65f2469d6c90eea039ca2197cf158e1dd4c63871311a55f2e14d884ead93207450b8c0b0eea039c42b885b0f3e105cbe596c92f9f135428487fb10915f2e40b874307a6213ab7cc40504de62e440b83e6a5930c8c4ca48d3903a285c605885b19a21a7c50c88390fb22ac48e088d3131e5be4545957d08ea4b22a54d013001d19ce3398ad4a593327c4c292c90d9119ce1108067159e186c339877501ce17b42f4884f28b621242c584d50fde2cd4c9384052f3519ce3ba80e70ce6510ca54577d956a0be4543557d95720be454554a9903a1a7c50b8c0b143e2e7c30d87750e2620e43ec85e92952135442c86f526ce3a44c638ac7057a2a1c5778de1205a076c469898f2af919ce30d87750ce617b42f485830b1613542da98c71ed519ce30d869f103a287c5cf8a19193e285c605858f0b9e19cca5488590dea4d9c0b882bd158e146c6b784751bc235740d28291169645c487f8d1aa953207434f8a19193e1c4c41c87d90a3e1ef4566862d158e37846ae8291117a22845a590ff11ae27dca5456f9903a286464f869f1bc23574148957da1fe52a634f881d143e286464f8a21139625d460f84751bc2357468d857f0ede157c8b8801d0a8252a40e984b501b201ca4f9d139001d19ce4418f2280cf08842e7806713e655f458d8673165d55f64f9806731d1531e18994c69a63327c62e93d72a1527ce56a8221159e32e4698806713e6639440e8a19193e216c20b871315ae3fbc34f8e312afa0c242c58fc932f955f66688a832df22ac29e5c5830b16022c7cf80292eb60bb4be74d3199724f2c69889f300ce1a7c40e8a19143e327c5cf8e312efa215c42d879f082e404c007812b06322e44cbf921107c63f3c9f581832afa1052bbec4dd24c65bea698c9f331ca0c2c698877709aa4fdca1396059f92003a9e5c9f300ce0884c7294b71a6232e456b93cb0b0616c42df881d1432287c50b8b9f19fe317442d869f26022a0c8548417332e52dc336856d0b9e5df418897ef07d620fc420874b0c2a04dc01496fb24225814ca5577d949a2b2454d961b8932403a9e5c0e72416498c7cf4d31a36660a4ac5802907ba26f4c4a80e693e727cc56a49f5842200e24f9c0670442639410e87d9279627d44f98b1d15c22aec54683f105f220749698a19142e295c62e8c0b19fe39bc7ec91d92d9e2a949a78af093e71c4c34f961b15d234c45618a951bc20a4417c881d03a627cc50c84fb130a68243b7561b8d3e1c4c7d0961b15662a1440e96f985f20fc450c8a1718ba329c4a69301181639bc7d6885b238241e44908149027e0cb40e992deac371a7c7d084751bc2207450c8a17193e307c62e93011816357442d876b2c36622c54056d1a7ae203ca4149f593ea2b8440e8a17181633fc42b885b0f3e105c80991d915e265fc00786b709ba26ac3a482751aee58724fac713043a1f6434f96d115d234c454a84751bc2076c0e989f309f61dbc4f789f521f6681ab68c81d1432285c5638c9f2602317460f869f08ea37846ae82911506586ea4281d31ad243ec70783230af54f2e56b8221159e4f2c18e80670d3e3e84b0d881d1432285c5108c9718ba4c0460589cb10b65b4456f8ab32a173eb4a8556d190b64c0462e8c9f0d3e35743b596f93121586e9e58067296e586c014813719721a7c7d0885b158e1a7c40e8a19193e4c046ae876b20f22ac2b0dccb904fe1a7c7d0885b15622b1c40e8a1918ba4c04c4554b78a9e60529e5c221296e2ba440e8a211396285c6058b1d1a621a7c6f082910e26019c3ec8fa110ae586c3de8b1321ee1dbc4f789f51e0622fc9a993caa96f019c11094b7063a2b8440e8a19142e288464b8c5d1816272c42d84173052139c3bb80e72f965be458554b780ce52dc563561b903a286450b8c9f181638c442d97cb31bd52de34f831d103a286450b8a21192e327c62e93011816272c718885b082e60a4b7c97cb159946c623a869f31e61824a0e876b296e44245178a2913a6265c710894b236152de23a869f147a28ec4e989971c4225348d8cbd70aee4ac42ae81a5034e4d9c42a851f2c2205ac8d8406780ce2b525b4c4750d3e18ac31698f30c125074a5b876b145e274c4cb8b68a96f1a7c85494851ad23c0c3de958313ba28eca5b558388ea327c60f8b689b1b15fc2bb80711b1955e617b8c4ca3671de4b6851098c5618b4912950b1ad25df442c40678442639410e85cf00ce41f48849043162e2c7440e8a19143e285c4628b9f1816368c6dc90f3057a146c816849302e2231c490897b122235c40d6820b083a0d448d9875d050a28aa884c067044241f4c72821d0b9e442459291cd103a51fe50c8a1f142e327c4628b9f1816368c6dc90f3057a146c816849302e2231c490897b122235c40d6820b083a46cc3ac82830d8d4426033910910394cf60cb979aa21344245684d319a6267ca50dcda31b7243cc15e851b02e235ba0e1c7550ed220ec57184750c2616545b988b11312005499e40678c360884033874b0fea1fdc7cf81c32af22c74570947f103a286c58541c380ce1ddc7cf87790fee1fd43a599990c360884c72821d038655e62f685e928b3054430cd20b0b15070e09b861b0916)))) (q (q (ReplayFast.packedGroup 6 0x3624cff9903093233d423a87590c521bec15f998716e966ee1d0834ab2c36324b6790a1319b2b1cade8accb167633403387f501ce26f42f68be5316604b2c66c06710ea1fd4073887d06ce207450c8c5d319a2b5cc6499af2d9e11443aa8a8f161a4cac57158cd8bda162cbcd98b382fa4d42448c83b33ea65821b3c06711221fd41b38f1b0f822e0c43454a9886652a21b3c8910eea1d2c1b3881d15ae614e50c8c5d308311445585621af7243bec2085ec912343bc03388912c42196c322865911e61f04387855110125bb61758038ac43019cad488919122039c1b380670f8221d43fd90ef081e1c3cc2986590cb62194d068a272f9200e40079621005202042c556218ffa588413496ecb0a743bc3fd889101ce019c3e0945b0bda5f24c29562184d25882c29d92730835e6c2c5517bab5219642a848f3804a009c8bd489180ce1f0444890ef0e1e23ccad486590cb600e4175880933e61544134802522f556a63e0886891e7019c3e09a51112343bc1b380670b9e21d443e881d1432287c50b8a2118ba2e7c67f889126a2186c32a8ac9225622d4cd796cf30c620fc3b588f3158d44ae8ec8ae8944f1adc26e8a269123019c3fd80e70f822194be4945b112244acd06489180ce21941b3870f21de21d443e87fd28b61fec07397c9082e207450c8a1716be329c64f840f316656a400780372ef20b3421b84a10bda1a74bd5954d1ec20484aa08029033a300c1558ac90b8a07341238101112266bcbad983f963a2f5c574575b97ba2a0a448ca4d1716224455250ef80ce1f04bad87c121de60fcd2f81232ffa09d45c1961cb07f10cc21a8865341a66ecc294ecf82563b3c89c57fd8e86205c1f4575bb0562eb443555a9b07e4d429e5c87d10d143be3e0826f0e861d1426d8bad1f573b1c9a8436780ce1f041b38fab0fea3e7c3bc8777137a27a4a0b920b090a1d2400695a89f570d9c073870f137a039c0338fab004e1354d2f9a449f571f0401491b327965e3c32a975a86670ccc7e4436780ce6974d2987c106ce1fd48e4881d1432317464f87770ef23e7c3fb874b0e1e1714bfe99ff107e0fac877800d061a078c35c84a31f5621ac434865b196a6722877d0ef23922b2443588692b4a186c32d8f15012e61040cf815b0bce04843a486b7001d61061d09841020543be03f90ef322d61561d081073083091c1a557fd8616048cc149319086a696ab5fc679159956a6ad2886aa3931954434517bb4ae00a21b3c0670f8261041b380250046593440e8a1719fe45ec007807f1f0e003c18785ed00ba186c32a809723922b228bdda0d0cb644aec9385ec86cf6104073806706ce00a426a97c90ff656a21b3c06734ba694cb5f881d1442285c67f8b5f143e2e7c50c8c5d30821f042e7827f22561a743878b5503d60bb4a2685cd314645ec9a8861b0cb600e413482d72c8e0aac0fe96132ffa0facc6688412f3e443c47982ff06cd45ee13f85cf316600e41568437317e0fac563881d1442584c50b8cff143e2e7c50c8c1f30aa5e7c24c950919ea476447986fb02de147c5568a5f1626081c8bd512b8f8244acd3158b38cb63c7ab5fd84100ce697438798b32d7e00a4209881709aa645cbde58b38f8244ac0f59a65114a1d0c3a09953053662cad32c3a10d6e6954b445a63914a1d0c3a0995305360a64c59c4dd001e62cc01c9a618cb617b2479c5592d9e23cccd7584180ce1f041859a61004a008c09198292b164c6421a984104ee4fac8775a6180ce697c8d9870eb4bf039c3e0802909aa5f24c2087fb10d5697643a8c50b4b760ac01c5a59816a003ad2bc4d52b51695603d800eabcb2194af285f2b4a7019c43e87c134a319144345a4f8ab22b22d26cb9f140a1eac9b382b10fc1692e3b08d6927260cac87d86c30af569260348b649b1b1d846c65a47909a212420192770a0e1404d22d9170b15088634f8220a12f0be484b905b1c1e28044c987df0cde357ad21cb7b109908865ea8b650d89019e11080670e1169062c38583347f3dacb4f587d94b22b8cc3e8abcb47b207cd1dc38f149968e66b08ac8b46f09bc89c5a358596070410d5097a0b6425ad19c74d15a168c64098578b45f0a94150824ab45b1354afc536da6da28f2d15c52f0fa927a609189e92b1568a640e8a17344f302c75e5a25909e5ef40428b56b4470c2487294f5218e194c32b8cb4b44326acb0e5a1f8fa2531c00749b7804226dc30b4d73870635cad0ec2770395686e35c81cab433285cd0bcc0b216168560aa81570689684e57a8dad15f1684664f8bd703b619cad05c8231bfe4762d04cefd1091681e0218074b3e720242478744b2b31ecc5d154e7a9ce65642f65991ad1e35a2479c69f130a0c141838c9f25d2184c6b484893322224c7ee88f2ad1f43ecb478892b3d7123466159e78f6a5572cccc77733d56646237856f130a0c1c1828892b2fb21343fa884eb1cb53543fa93dc80cf019c56c58df83fa2fdac4ac2752271624618b83e6b1170bdc34f81d906fe3b2481489dcb02b0b341f157cf85f2383ab7dc9931ac15b264a38362a8ff21348758849193a3bf40a99698a053327c65390291309363e70688d386322062033cad50442019c567467385f2074cac18d8f1309019e033822131ca41f410e86730b9e20743d88a17181651fc6e7467395a2019e56a867300ce) (ReplayFast.packedGroup 6 0x3d167a2984b00cd3d160338dc521fa1fd44328f4526ad281e0e180ed00ce3efc503981326ae1f9c5d6886e9f7f019c0e180ed3056281e3fa981326ad229635888a481db070c0338dc500ce03b40e186550c361c0c87e8a0733fd23ce35887c10ee623cc8bd99b4940f2b5c3228655140e1964bc7881d321256147df4a078c8a195435887c10ee6281c3a159ff903a285c67f8ac923b22b1ac84ca1918ba408c45a98532a9a20ecc80c8e315052cfe59f800e9f7f207450f8b9f1432317481188b530a620ec2c585830b9603ac07d837906ea07f417a88e3151e3efc5434a07af1e281a076c1c300ce03b46e2c7851b8903b603380ed26a163360b9979a8d5b1ab454157c182a6104aae1c7f10f921a5c0bb843a81db019c07695c303855e162668028ae572acc946901915394f069e08a6d070e2a7aae1d0fd1b926994564881d143e2e7c5688de519ed37263e08773301503b656b8067038643f438187f510fa1fbcc66980b103a285c5af841701da5f0401b82ad086e3724cd7910f283e0bfc1ae972b2b85372640e8a1918ba285c67f8a1f173e307c5668841107a0a4c568875b0d4e5e141f5881d142e2d7c2f48dc91822206404b82f52806507c1af57c1882e633403381c321fa1c0c3fa887d0fde602c076881d1432317450f8b9f129a5f04564990131a66424ce4cf1f08756426cd78ac9082e64241f5883f0bda04241e3871719ed640640e8a1f173e286462e8c1f108220f424c83eb05262b443ad86a719ee1bec3da87b33202642621c83091032639636999090bd95e16564849919ea5e1437d87b30c5263949464dc9902e1acc35a86d3289a003c6e48348b20310ec946815d31cb4b345ba57c180ce698c21d80391cf65da435a83970b9a5f02076c06710fa207450c80ed335e63945428609151563964a69153a2a65d8ac66c1c321fa627e2f6858b02fa5e6ac05c6b12ef21d0c9d286e89f573eac3fa8f1a9f5709d43e4843325823eac3a252eb993e317446292eaad43136cd10555d90ea56a296cc5650c522d3a0e1c1c315a936ee5718af3103a2af496c8aa699db105c437436785fe26142b1856517462d3c3148f1485770e344fd41c3959e5a8403382bb0cda33b4aae81c331ca627c18e9a6507660d9c83e85cf103a286462e8dbb193e602c62e8c9f1b0a50fc7ee84f7051e052c97058b395b62bbcade8af8ac5310c4b1456a186ce2b420e1c06719da0d9cc4f81c30c8a2b44af898b2857733b415d989f06ce695a15dd5f100cd070ec4f80672aba6994676836720fa1f642e7870f043a0aec33681c32be22074b508a1f142e2bc45cf8cf734ce1e7cb1956a1903a286462e8dbb193e5a84c05cae933fe2be4c0584750ab21d64cc389b6ad434f5c7ee8d85287e11d40a591bf851e18520e1d07d162e2a3c5718af3103a378423a85590932286450f81db237e661c64f8c1f12ea357491d81c3136d0aee0338ced2be2627c40e8a1719fe287c5cf8a19193e019caae9a6506ce41f456896a12f3e0aecce4589f80ce5574676989f0cb61964c25589faaba51fc40e836715a22b5c15dcced06ce41f456782bb14315576676836720fa019c2e788752aba2194c4f830b103a286464f8c5d118a2b4456b8acf25d735547ee8d850eaa50fc27b83eb02960a3c1f08d6904ae122439292eb0e5162ce56b881d14323174c668aceb13f019caae88650caa196c32c861b10ea1fd43fe87ef0ff621f46768367103a285c67f8a1f173e41f4033870f34e26404c4f8af1154a33d424c91651e2a1ecc5d186fab13f2b5cbd58a1918ba039c1d998b3096e14242f89a01313d69d65a786fab4031c3c6c283eb340200e2c80ca1719fe287c5cf8a1918ba325c83e8b17164a2a3c5868aa715e6126485491651aae1bec2b29900b4e30c44ca5921107c60fa401c8415059617c401295ef00161382aaecced06ce41f440e8ad1159e019c50c887515ae0aee62e8c9f1fba355427b8c5d1aaa361464f943f051e052c3aa88c5076651ec2f484b70e52069c15d955cb39367245895a6799fe2b845788aa509321564a849a118df60d6470758d3a1422c92c59ca83103e62cc50c88c518ba327c56b8a1d1fba36143aa8bbf287e13dc1fc87290f6a074caae4dbb9aaa2ba423a8dbaad4341f45678ad118ba327c6aa8ae933fe2a543ac96a0b167286462e8d5515ad43dec69881e99db019cc599a6719da19147914ced80ce62ccd33947f103a285c67f836720fa6994d38861b340a33b487b997d95c247645784ced9b8a33b4cbe50f7903a285c67f9a731432327c87b91651b8a1d2c64e8dd70d8a357409b8473150a667450e81d30aca2d9a87bc81d1442272c50c8adb15de2a1c87b9a10b4e72ad4ba58d56b4e362cc7919a66b4df3a4456d5a6d806a00dc3e3843b10dd3ace270800b001a118c7595a69b05669a2d33c0673166699c32285ed305621a49a887c902fa00e2d33c36734ce695ad35c43710d5699ed338ad6b4d321a49a887c92cd5699e03398b334ca0d9c83e881d1432327cd2d978f1c622b3ad32c655239260ac9a887c90072698e32a9a5f830205f4d2ecc110be562ce1b3806710ea21f4d2b806710ea2b5c03398b30caa0d9c3fa80e710fa5e3cd2dc81d235a614ac59c36700ce21d443e98b334af2074d29ca1934a33174cb08ad6b3932ba42ac8bef163a)) (q (ReplayFast.packedGroup 6 0x36d47d08a3b1a626aca3acc1950eb216f434885830fee039a3acc1950e02570c2e79ab70cda41f45639abd15f22ccc5928b1d0ab212648e6847519fa1bd43ab875913ba26de60f89b71be16af6d5e8aceb57f3bdc4c25abd958e2b4456484751fba273c5ec84991b722b62d5dc4752e8d261e88c968f09d2261c2a458cd8016031211ec5ed0b7a08f4c668586b5734a042cd81fd13420dcc17a8984b1f763ec55949b7936e15ead5bc5b7356b2db42d35087a10e2bead59d07d19ea27745cf8c9f147e2164c4384751fbd6ac68218b1eb55f2b8c3d88aeaab87065443c886d10d21f9c073989f2b8569a651798c8ab87570c0ca887910d26994383870134d21e7cd57979f35616abe83e9aaf1026402c55e8ab315862aeccd787551879570e0ca887910d221b4d3488792b85402e56382ff155a2a948059552b5631e7c57c8adb15e257dca0284751f022772d57d2151e096ab64349aa310d96aae3c78848936f05244db4d279a4e1622d54c2ff354b465c6c85aa3ab7254aad4cc2f92a716a0671086fcb493516cd4059c180e26922c72cfe30fc2279c4ff55498c1255220cac19515a954465588ad10d4e3eaebe78a82832b03b40ca8710984f5d3c5908c271521349ebcd85f28e172b1c5418e2f14990656033819501da1c2c9a78fab21fa6394b4990ef0f3e3c8c2f685e910c65e6c25b852f0fa654841649aa30b8a6a94d4c81ef3552205cce095110dd261543a596131a4e2092d54d4e3354f584cbff5aa5b2962074ce0884f0e96349ad51c0670bd225fc2f68c11314655042e680f301e2054c12586dd109d31e663c884eb1b30034c6c9736b543319442786e9054a1032d4fc02509c16a7617c8a82b1cb0654076870b1f566394b735a9b95e62e2c52c5a99af565ffad4bc1ef30f16a565699a9394d22a6cbc98ad0b1cb019c7a498e50bda17a4bcd8c113526550402b97eb209600940a993d309c2213c40c897f001a1b74c51831b01e60d2ad49cf49332203041b697371756003ad48d3fd159d6a3656994bd159d69f66e98ac8b4e33c9c4275991886e21c2c72da631e9161f601a800b09ae04b42f9580d896e207450c88c515a22b4c56787a127f95f0e1938a828e17065407697c30e161dec35890fd0dd223344d3874709aa5fde8f285ed18db0a9463657c3832a3eac87e877b0d6269f437481ef23ca5b8620694e782a617b29a7c8771e45454ebe1800e924b249408c51258d3e2b3a4a7c4f72fed065607681950e211ffe1cb80c6832b3eac87e80ed032a253cb4990ef0f3e1ffc5958ac3164a2ba49df86a7103a2be450c8a1f142e23145028b9f23da394424684930b5e17a425b85ed1fc61cacaa0875304be04dccc84dbb8a5e1f4a3ffc7ff01da0654b7347ff80ce03b40ca894f2d261ffc40c82f51f5643f4d3890ef31ca39ec9a789b3103a111450c8a1718ba2534462980d0bd217b4a7384b7021204dc6dd986308a20f2427d8287224a3df438d825f33222b92892d87d151d36ee55f8abd0e9e3f8a3ffc0ed032a3eac4a793d32dc26a3c35988170d3a43f487787ff1b7644942f4852f22a5449640e8a19143e31747df8b9f0e9e44923ffcfab01da06549e986d3102e253c3ff9879072a0144bcd83750be614bca9547ff9f5603b40ca894f27a65b84d4788170ffe105cd429448adc356e4d428ec5a89a16ba4a7cad700ce21c478f8fab34e2019c4a796e121fa105c0ca80ed103200e421b98e5094a6a3c3ff81ef061a0c3c374800f08ca13443cc80231d8a17b2c72c5e90bda25fc608805b314616e406256e19f56105c0ca80ed27a65134d4285af351e1ffc78f86b3102e17a48a9c4e122ae63924a7c067082e06540768035006e10ec4a78035006e10ec20b88191cf626cc1b6965d0ffe6a3a4a7c03500ce3eac0ca80ed0da64f4cd469a8f0ffe61e4bcd85ec8fff1ffcb70894f22a56a3e55f8ab5277e2af2d46c0371e1a2db64bf85e8832b019c0ca87cd34e23eac5f490fd00721ac440c85c90efe446c14c81bd16da6a020cac19515ad66eec29881e832b019c7d586b1032a43f4438980b0e9666ecd44d45b103217b402d9864b377614c81a4fb18f963ec20cac19515ad172608685e8832b019cd388fab0d6243f4d3e945b01da0654ccb84a1351217a42f684d5021a5e6c2a98029029e054c34985c9332621c4c059a8d0dba66ead46c81d14323174c059a8b8e966102d44d45b33d216bcc51810d1032016400785b906260312d43d8531039065687e81950e2169eea3c98d30bd21d3cd3d5a8580ae17b2d38da7101da6a14d43952b2c96019ad43d5b934e16a167d59a7100ce1f343e586b121fa00e4d3f86e9274a2db440c81bd35016a0e14c8b6cb503003c09385ecb4ff4a24397811d0bdd06560ca9a7d83da446ad3dc4b71fc569e6a3c979f1f76634ac06c83d0e961ba40f7980cb4ef36545665a7180ce03b47774fe38d4e3f8a4d5c4db13555fae01a97eab3ff67fc4365a6790da688616a966ab403126c5d159ff85aa698cadc8038b36b4e5c31f5909998a2b3ac25c17703020412c09cacf26af20f493ac75f15a545ee3b18dd705121f827dfd74f330a2aa27d5c0ed0e113d164628ad10e461e84569433595862ba457c8aad0ab20cd2503c2030d4e282c93a41c390ea51fa076cad50386019c0768a070cb2196c7a28fab0071) (q (ReplayFast.packedGroup 6 0x31744628a3f1efa493439258c395c61564114859b134226946808c1f18ba25d451e923b243e20fcc618858b5136a245685abda28a0c243a587670e9e1d946998abd14ea2b8c57981e92fea1264114938f012e166c4d289a91a022e7c51e921319ea216440886a9009e470267bd14507322bd4590974f093233dc353957713ba105cd5f5513aa264e3a121d8272e265684d4480970d4e4514121991eb5132f8448d81fd082e10445b842438e9e45141218e75015e28bc2a38d011c423ce457742438d4e4514bcf9a791d6e27745cf8639048628fc87955a1b3fa2bcc40795a0ae272bd4ba7971d2e255e861869512ad630e942e1808503325ac2aa5c14d0d626a22959c6b10dd25e840f498689cbb38846808adf15b6189c916414d847a06540a69a6335822ccc5958b1d15d21e9caa592b32f12397424690111af94ace0ca821d163a1a7c11e8b2b34c62ccc3d38ac3063a6af4d5b8aad16260bfc9595ac1829a6b04d31c195047a2eeed5a882710da6ab44349a632a622eead61d92b139964dec138dad326e50745875abd832a3f3418488190d6e003cb2980c112fe12845f085f3006a08e4bcd9878b5470a7c1508348829b053456b49b78ab211d4748955113ba1d8c3b089b6829b053411e9abd35466b067718aceb5470654963887b354621a2bafcaeb08ea5d7ad5ecacf029a065411e869f2a960e8c77192c710f62f4c434879f0f9a1f2cb359aa935662b1ad5cd55315696ace3af84752aa22b22d54cabf15ea5d3c24c8a5b155235e47df89a0b26308f456955779236025cd5c520988ea4822aa5c23d0e1902be057883c9dc708f4704cad31b0336b456c4c4196262be42ac869f165611d424c854723aa360477186250c5225c44b78c9f17b22f5c3628e91052231020a6cad7047a55dcbc48e09157e2af455a8ab32e962aec55c99af0f42053441e8629145e28cc68089cb0b32058433c4e09959e08f40ca95772f1241f4cb08a2f13a61b1c0e6954b07320c24bf2834300be0facc778ac7159a382456458ef95ea2b946d98b0ea46729dc5548fbf246555de11e819531de55dc5598abb08ea4342abbcacf074664c4abb954ab2632bd45778adb2d931d7ca0e5577958e5b249abd47908ea55dc9ab58ef956208f4c77954baeea552ac77c7f503295b265668e098c124d5c51789d3132e32246ed81cd00be5f92698cd3116322b8458596cf2dee38545784d3190a6684cc9b8dad2e325c7470449159b5a6acc590475992822e2211ec1950eb2342c56c8ad70eb206546858701122a08f4a858acf0e0e1c045588019234e1fd49898ac914d212647f68a4d1a622a6c1c2949315994c4e04483a50b824c4a9c0d0bd13b934c624c869f10260bfc6818aa30c4e34146ab8d311341485617c9930922b06543808915159d24de49b8be2930f35e405083852d9226a248ac1950eb2261cd5b921515622b1c34f88850e2611d456493812a9a2454b5985c329a314e434853818d3e221438987070932156468195c329a24e0453455c38b86419a90acab1032a1c043838759130e6adc3fa8ac90d3e221424c8ac7242a55c4ac18a65148a4a8e17f92a2ab0711d45268e7d153555c62e18d16922b1a7c3838499122a11d42ac8d0329a2383c9c0899318e2298a48aca6b153a4a345428e79122a293a9c0c55908ea1a7c9c0897112de327c60f8bd919fe4f5c3628df11d22603c6ab861310762154c7754d1948e291417c81d91c1e52c64e78bd6a3af11d466782f51c1e273c4c98bd729a215ea667c475068a0d0c02f81cd199d364e0dc800e930f261c6c991d71599341624c8d04a3af2b1cab98ac8a21329c45778adf154612642ac9aa8991f323c5364fdd892e2dd26c9c1950e021d646858707291e1fd45b6cb6d1b251fd61cc87f49dd32d1c34f98f308ea2da4ac18bd71dd23e844e289dd1476274c4098679301e216c7658cdd02c639fa6c9d8250bd933f68848b62930f2f3c0ca47f59f9a0c24c468819271e1adcc95475995ae1d643fa80e7032a22144138583130d1d667ee87592b860654380907d0e0e33f45618b33164a2c7453d8b13239a55c4b908af92962126467a906924563adc5cf8a5f126225bc04b8a3f0026217c25891d7082e4704239891b1b262a52ab8cb330b662f34b0c8833012e12341be8db913ca251c84d8aad1962469a67ed5c319fa2b62a3dccf528f62772a85cb6d2c3133f60ca87010e0e570c3ac8fdd2ae241f467e9abd157a2bcc58686271f42469c1798af30c4e126453a8a59200a4a6c23989cf1452075ca859225197a35a451e8d011c421674c07809f1e056af60ca87590e021c1cae18fdd2ae241f467e87b1324628f45d78ac8b23f2ad467a8b9f147e647ad59c7b1061251ec4ee8a3b1b4643cc0fe8417218933f6b0c848d15a21d543d88cfd2f03119c9f05571963e2c5c55d9781234e32c42d996f72e8a388c6e74fdd8eb22b5c4c3c1950e02570cbb78ac720fa1c1c3ec9571159e261c5684e7d802610741c28e7c930f11d43aa87b11fba39744e789d7171a123424b849317b2279c4bb8a310b4e368c5df87251b2a16ec0d68a711572261c52a5571b56641f4ab88b1f15e26ac4b7b942caae311d4d5e9ac115e62c34c699570b5831d543d88c852aa228bcbcf883cb57b5c046148fdeb56741f456f8adb15662b845759aaf0c4e) (ReplayFast.packedGroup 6 0x53bc0a64937b13e21b21b5d9e11f7508f69ac88b4829b08f40ca890f1b4a2eec0a6870506d624dc43d8fe7032a43f438292c710f621a43e586b105aa10ecd3f81770dd2269c3a384d52b2d24de43d95c315ae21ec434879f1a4e2fcc5418ab1158e0be449b8c8f14da379453a493787e20be45648559126e1264a9c8a5897e721ec5f9436b95ae08f40ca890f1b4a0dac0a6954d0e0a2b4c5418ab107e22eec0ca8acd158e18247378a2f1466265c49a8d011c42272c2a3867f031229a45f18a4d0032398c4148827020e017c6ed832906fe2a7a731c8690f3e3bdc54d436b95ae08f40ca890f0e0a36945dd836b17f2243a6d2c23d029a06546d2890e9bcb1a9c7824d279a4e2a426d2ca8315621c148154d27957e2bd45728a77242a296a487c23d121e2eecafb4c6997422e22487cad7159e64c40ca8de51dc608f4386814d121e2b24558954d0ebe1a7c8688451145e28c47108903349a158c2b28e91145e274c6448a2912961e7c3d0886910e220a420b8f47250e074c0ed906a921f64c43af869f032a379477190d1047a1c340a6890f156a2bbc2288547145e28c44e98a051c62371c3ef8af30f3e21a44388827086e10e42c480392f3631a2487c39d069a1d7c868890f1572151c6938e631d21349e3cf87a110d221c455e8827086e10e401c97b909b6349a487c75f0d3e08742288a2f1462274c7109a4d19123d1c17c81d31206158c2b28895121e082c6d24f47945e274c64481cd146228147108ecd0ebe1a7c54585471b4e126425982d90df600447a34ee3832a379411e8ee316562c745998af90d3e126466389dd19c6327c5898e31274d3b8e6f2823d032a43447718b19163e2bc4b7b9765161636d46719257147943469d399832c41379611e95f71bca2eee5dd81949bcb57dc0ca823d0b9e43445958b1d15d22be4620866d10f637944db50d1a1a22b3a6bdc0a11af54346afb8195029a08f49ab875f30ba2ad4559847521a2548caa8585db0ba2b1a9abcaf515ca64dc9ab95238f3e548acb6cac90ab2618c3af869f08a23cdc51789d31c42240c64486f705f2087c53157618f3e5d8421c843732da2c645708abb151a2bc424c82f90ab254e4c2f8b16b2db1e7c56399370ebe6174d5c59378d3e2afc57a974f15223a4417c9196b0bb1d7c2288a2f13a63b026bed85d304e51e46be8dad2d9d648e23a912caca7516c2f4881912fe1ae4b29800eb23f676459658c395ea2b94a6c8b18aebf5d7c58f587d96562c7457c9803136d606e56c99d930365dac6d699d2b0bb5e24c138d7d107a64dc5188b191616617458b586585a2086ac01cb2b0f4e2ccabb2cb190f4e2c7abb0cb2b163a2ba44db8af8abef08f4a9ecad728f72b4c6c08ace9a6354f454646d39a622cb45758b1f29b62bea0a6c195029a51ec87e94ef0da52ebe7108baf2bed245641685828da708f4a3d814d21fa26f40ca950b2ec21b4c38293a7122a2cfc3328be50b1617a425b800f0d66206419c86e932462b443a58a3b118a3f8a332c6b50cc956fe0f896892b7e1ba2bb0d0fd25124acaa3dc14d032a51ecbdc94ef8b06627c413886ca8f706540a6823d29de1e4c07393a72a1641f4cdb99fd2e2e5d848a2947b34255d865968afb167e51eaa77d7b9032a542c4de94ef2a972f94c3254ef935a61f425250c581ce160a7f3d4ef10d934cecb68b1e967f45143d08b26922b5c7479946d3829a06541cc8309122a43f438289bd0d9e447c01493e117ca160c2e08413068607a49c7800f09a23f9a367c6d30d9e34ca48ac309032a0e640a6823d122a698c40c8b3f1c1a552c35d81c5037e2f8486297e508720224063554b8612206493dc4630bd12cfe1848fcd1f925ee45f98827167d2fce43688692a5a1f2cb35491597e61e4c07393a7122a49ecb8b53a78b7a160a48ac91524f716ccc2d4915a0fa66dccfe8915165a2bec3d0947a97e70c247e68fc92f720abe5f2800e829b2b5c1578195029a08f45f9954b274e49ec963887b29df21a4bf5952aa74f0654d5a8827355949ee0ca8705047a0daa23cc47915c5493624c85592467080c4c34ef7959212642ac8e151e0a1894354859b17461bf21b5c36b15a2600c23ccadf2ec22b6a1b5cabf15ea2c84572974f14ee51e424c8b0f0d4e626451789971a023884481935f1aae2fbc37d830708f10abe0ca814d0e0a552c1578b3317e662d2157c2af2a9606540a68705047a2fcc56c914506d640442468cf715a239445cf8a3f33bd0dae8a28cf71dee0dac3a791451fa2509455197652fd13f4654e94ef1e153bde67b8abd14ea634c5868aa71a7a42e420e82ff16a2080c1fa8a3d147e29044a08e21140a272c1b290190dfa1f8c715867f02de0e1424b82dd1cfd33de5908a7715525dfc7e84bf3832a053438283992ed125f693d86f4855f2b5caa58195029a1c1487e823d0b9e25f467b8bf31562451477b866d336248cc57995f71c460aba919d24d15a13bde55f8b210d4e48ca67bd8272e264514ad086a70e9e647c884924d284a2b6a4becad9048633dc8a28399357a19b477b8ab515b629b457986a7055e28f451d8a3f274e38844628a050abe15746dc92131fc647b444c849712fa1312157c85710b2490c39382ae9def0e6424c98c3157a5d2c35395392aee105c77b58c389326a2404b98c3249b1a9c7dd89dd173e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d646104953958e2494a608952b3a707a45e359b783de516c5e359838dc665b6c0f9937b2e264d69d28746b2630e9c41858f3861231b2c2ec60915922a6c56c855928ce3472c0dca4d159215645688a9b15b21a9c3138e0aaed728a46568c0b05fe5f4c5575523924a05347684cad945e28a460597d322d632b45934ed1958e2b34304976b2a461ac43b9880f0dc6119c768576b8c125bcca91500797f2618c6108a2f1462265c4f69a7b15060be4d1c8a590d4e401a768ced111695d96b498f1f10e15d860ad8177033d254ec318953082e21c42f69761149a5d949aa9992aecb30845178a31132e27b45419a7b34715d860a69693023a049c358945b251245560078819146b06f4372495392a65534c31915492a7254c51a96d31169530643c886d17721f1c3e4966b232f21e44368bb90f926722704c8791e3e21b2492cad7124a2b3a5c6c5b70b56404443d9524924b24945c68e09232e24942db94c0a32f465c567554392820bfc79589030786477c88582092ad5465e5638b8d124a465caa1976b156a21ec434879f2aa5465e5c68925232e5d8443d947aaec32e34a3d814d2e56249433685cf258e5d84434572b873220c28cbcb8d124a38245638b8d124a05348cb85c32e55465e34f9aa91b5a465c434879f35655cae41b83a7074a2b4cc0d88690f3e65b2ad0c87b105d382643d8e08a98305344174b8d924a22140a68b8d201716dc4174b8da9822b1c5c68399073a0e7c8058abb2e962a0453395839856292a805cacf29822e341cc839f158e0df4ad08a82971b2ac456789252982402c564869f158e22140a685592b060e94aa68b8cab071a7c442814d1db6560a805c92529822b1c0a68ac9110a170c34f900b2b07465c951954d05fe0e8cac18a64a01722146858bb90f3e402c951c5590d3e2e32615c38b185548ce24c9232a32f45ac57d8a61155e12649514b8da32e2e32ad0c2f930c62b249788a4ca98324940a68885106144261c08a4c924b249456b4c418b763102492cacf159a1a7c563892529822b4a636cc6d0bd93b56aa48ac8924b2b5c492887910da60ac5dc87c9029a40f4418837d082e1e7c6858ed507320e8c83e9961145e28a44a08e2115925cac2ac8e0f2eea2a647168a669dab249443c886d30562ee43e4903d0f3e342c83e8ed532c140f6d2f80389dab59acaa6843b1daa05f425b85f29dab28bc518890313da3b542ac8af1177e2bca76acae1177e2b8a67ed03d147933de5898b0b326a2c525a3d4c1101e3b52492cacd15ae442467b8b47158e18244924b4787322db24a2cfed0c122b3c54d8a690d3e2d1c10198f3203224fc4a2894118ba272c51e922519f933de67b8accaaeb11d46d74cf795ae55d467b814d158e20d430485bb2b4155d6aba8ad6a0b7416c51d557599ee2b1c3048acf0d3e548c5584cf7aaea33dabadcd4d15a131b6b898345068e455c6365575829a20d42dd8b6d061217b440c97132d120d14c4681eb2f812e362ac869f12022e3423a8e912d661b143cf9574ae27014c0a8808eabef2b44a1f8aceab432b3cad08a82a9430bd44098b9d973a0d128d8c69f063a173c6a6941d23622b443a58feb1f9a593451e800f13a60c3ca508bd6aa472a0c17c9522924b173c5588ac706fa469c1ce8acf0d3e2492ad0cac715ae22d4517899722834504526552395ae401e45a8a2f349e240a492cad915ae3fb4aa688b530c628bc51489351206302c4a5855f21e63e2c42c83c3078a2a0cbad87bd0772401c4925109959a33de5638ad715b22b24ab98ace832b2c2c55c869f221105360ca814d19ee3c1c41385870bda160c0a880e716ae65e267bc14d032a33dca77c8731e45539e436843905aa617a67bc195029a33dca778881109a2124a738c64a9df05340ca8cf70e0a2ebcd5a88272056523a5d7c705291e1c0438290fd17764d5c56c91452b421a9c5d78a3d22963ca4ce653578ef64aca815c84d355649da5ddd0fd17753b8e54b8a7d19ba29826d2cae516321a7c8154cf7832a053490a8195029a36945678ee319ee1a7c77b8ac5152e2bec5758b1505f211d42a396b29dc70654771870715a540ae57a971d2c553b8e0ca814d0e1a398e43f8f229a4f44f42bb4cf7829a065492b8d271cc633dc815821d17e60c748358ee29cc7349c0ca814d17e62afc58c869f2056398a92bc881109a212493b85010bd13b8e77199b6a0d741ac18e8c5111023b8c58f96f715c242ac5784ee395b21e9c92b8ab51dc62ae292bc7a70d3e3ca451e8e2134de1bdc76689d308ea2f5ccd686c50522069417f92b1120541ae5f98abf16321a7c731502b96da0652731cbf315520bfc5968ae51f7e5d3c57a89a11e0a47648a2971d11023142693c195029a2fcc7318d27205641ac90ac8811e4541ae59f907d336e67f43a68ef715d6508458a502b9a4e33dc7318acf029a06541d1902b20d5434631391d4a0d71a7c184916b15d6333c7a9cf5324ed40ae62888811ded3d1ebe498c69def1e9c5648acd1dc7338c7484d2799ee398c0ca83a3029a2fcc6938b189cc706540a68da5b56a209c7914d278d3e06540a68bf315ca0c24ba78ccf24ee17a426a8bb111025c4a67bc195029a2fcc3864c8f965a451467b4bf390fe582a5ddc70507321b3c73d49db8e0a19ea487ca91151661d44ed8a8e829b06544878da521fa) (ReplayFast.packedGroup 6 0x156454d82ff184233f60509177159931b6ba78af514b65c7484c412d825a31b42f685e92e262db41cc8309311a5f9440c81e308c61aea636c12d18da0e6418485ed0bd22064b8984630d7606fc1a34c6d836a550c44094a11cc62b646368cc795722ad4ba58abf14962a6455e86271eb236da636ce63294241f456c91451e5228f451f8ad3158e2b245678e21198e34042ac849d0936240c17f8305060e2924553889528e21d34d268b4a825b06d47318c6d0bda17a472197650046550409685af006a5252636d4a1036a550c4408acf20fa398ca478ad9228a33f41ce85ed0bd2390cbb280232a8204b40be837505ea31b45699a33212d31b655c8ab52e9631b284bcad9158e2b4c5668a4d15062b242ac9096aecb5d944278153081933f656c954d15622b1c67e8f28aecb14043cb56e19dee2bc26d2cabf05f23692adfcacd2a462b4267eccfd1591495e92b884d10920aa4b7055439e4606d2771cee3163d548e3a69420a9df21fc87553f190fe4fc2a73c80d1f5e1542731ce6303695286a7781b4a7e31e14424492595b245145588f29147a250484d8a9a836b06d4d5b89252a460e64a504925aa4606d456b892510566ad2492d3f1036a24940a685cf13da1ac4a2d8819178e56fcbb253f1836a2494aa18869355a539c9f85543924a05344a997c110f2550abe0c14d124a254c0da85cf207a5dae4f68ad6a07b21a4436982b0f9240f2aa1d54315ad5d960de800eaa87173c4f6c9ed158d548e558814d124a06d441a85bb1062550ca91888b27fe5d94c799499802e38245688fed0d4e1ec48798a3d153652645345765aa462b62adfc05b00b231ac9485543924a053441885cf158e548c445895315ae27b65668ad90c1222d45188a29146627b460589cb219647fc568862d0d4e1ec45418ab118162164be7841f0aba2d2c4bd917104be35c2a91cad7029a20c443c8ac72942601c5fc8924a983465c56954a196da06d29f8c14d0d62516c40c8bc7037a0c6c02d805918d61284601498795662b6c5758a4f153a63ec535928d01421264ab589871286203ccd34e079c0e5282926c1ef3389366e2b28d9a9cbb07a49f84cad8f4e3972610ca5518422962636cabd1843189c5f541b5836a2b5a4a9c95326b108f62e19006836b08f40a681b518420e64184948118d93086558814d124a08f40da8cad249a2b1c5648a9b15b242342ac82ff16a228f451d8e2114162b446108a6904061752926ccad029a22146bd8ab11fcf5cac00b8e0915b23fb45638ac9153629349268a689c1307bc1d193f104aa0944175821a9af7170c1d28836995b0534963887b10d25cac16a8d7b1c1210ea0dacab11fce53045648cad15a62b1c5418ad9211a156417c84992a723c14568869d036952062e19480a98332b47f38ab10b9e618c5698ac715922a6c5418ad9211a15647f68f291a7a28f451d86130c2231744a6921d29c235a4475891f2a853f9e656823d124a4b1c43d886905aa35ec21c8ab115a62b1c5648a830072156424c82f90f9654e45684d7b829a21ec963886905aa3f9c21d86b134fe1b8c372981f326932b611e8925029a22146568d7b28024d645648ab1158e2a0c56c8ad10ab20be435387b11e094d663588773215b1b8c372981f23e535ee0a68d7b1591401e1d388369af755344428831105e0df42e18ab1158e293454d8a8330c635ea656c885258e2ee4c1587c92cd6672211ec23d15ad308635899b6847b08f46568c2115662ae4cd78ab5158a2afc3138e1498432b340a68925047a3084656888b2e564d645634cad984208f4492814d27fe32b455c8ab5158a189cbe98bed34e532b60a6892518424ffc11e900707320c2441a85c7158e2b345648609029a530435986b50bda32b442090ad001d32b63048a2f195a265ca50935f1bb6455c0a9846700be56fc01454c18ab21824a3397d315b1401e9ff8ac726b22bbc551855905fe401a9ffc6b10ee61b8c372981f03e207a4ad55359b0ba182440b86b10d661ad4bb5981b1082003c1d290ad87d601ec1a24c21847a053485691a726b2222c9ff823d26b242b4492814d158e308456686b130b94d6611e9523215b2ae4cd78ab5158a22d43138a2f1a0269ca803cb152fa62c345058a3a92a71ac43b986e30dca607c0f681e52b5508f6492814d12a6530411e8399061220d42e38e7b0d625d942f6979b30da0d140f897c0847b2ac4566814d124a254ca608ac70c1222d45179007019e08f434e86b1310a243c2ac82f9120508f630488b51466272c5178d01132e28c41a6814d047a2b24304935f08ce1b8c3a59289026e42b424c935923b142b62ac935f0c122a4424c82f923164764234859b2a9218a405586ab215908f6304823ca00f053449289532982401c56354c19db621e482a85c692a7254c55850459db621e4a7e4953958e53044a98acd019e2b243048ad31536126470a854705fe189431499d9138e28bc33f883d244a487c0c78765208967662ac89971a0238844818ddb0b361aa4355803d1746225437e87ab1695254e566814d12a6171c60e94c1158e2b4c5648a4d153629a42ac85471c9d465ea128ad092a72ac45638925029a254c067919718421ac45668ac90c1222d451789971466272c518935f08ce1b8c944813715a638ac24c93598a8e1894314867f28c61eac73f4c21b0c6)) (q (ReplayFast.packedGroup 6 0x23363bd88cd2dbe30424dbc25504a20b1410d42438d6247da0cacab1032a1a9c34f8811101e04b430d8da5136e2f3c5418243159e2ebc60890af164d090e34f880f15922b3c12195ff159a341456c42439732090cb8b4bcf936e2a0c5e7887318a240ac83e4bcf825a186c5648ac7159a2b5c56986091c2926de34f869d025a26dc7e78eb515062fcc5638acf0e022f3c1cc8309294e3974ae38214979f1a7c56787010d3a2b34c2e8ad6936f04b432c865b0d4e449434e8ad131da00e20cacab11b4a2b1c5e78ac9032a26dc0968fcf1d6a2a0c48d80970ab2186c2cc8d01147a672a887ca692f262a6a5e7cac7025a186c5e749b7832a04b4887861b10e62b2441c85cf23aa2a2c5878c5120563f0c4db8b0aa3ab2a0c81591d515a5443e096865b0cb2065430d910f2ac62be454a80391656156421b9647294e246c0fe80970b3226945cf8b712aee2c92ab1c12d0c3606548878ac9025a196c32c861b1506558c566557797321fd2ab1c3990ab2182401c84371236025c2cc89a11c0f307c62e8e071309443e56b8ac90ab2423c17f8aa31552443c70a4195825a06547e78eb51506558c1cc8ac90ab21264abb55638c362b24822c55915b23faccdb8a3c979f2b24bba962a832b06545f98a82832b21e4096865b0cb2558c19899e1032a2f3c82259e18072676621b9930832b21e456b86bd032a1824bad87c110d610ec16382cd33e61d2ca0e59b7aeea240aab1ca8b2ac600e454a99310c125614aa68c20b17708540f78cde9da30e6cb334da595aa254e6d28ed13176254c55859a78d3e203ccdb8af092a7191430d895311022124cd3880f0d3e1a9ccd08ac933b21dec7468b20b3b31a7c40799b79d1a2c62cd3d3f121d641f2cd0cb1f0ef62c9a4a9c61b0c8a2b1c407869d0c860c7434f86a712a62b64858867b159e28f43828d013342476457c59a1a16228ec62e831d08a21d2c371981f2e4e2c847468af292a72b3c380895315a1401e3839006b09f0bacc274ed19b4a3b44c5d50a7901e429c5994ed195623b4456459418ef6398c9d287429da36504768880f0c362b64cb6ce8d15a53b46ca0869f1da2651e9f894ef20f93b4618e91a70e0e0c745678ed115ad650632d8659328221cc353869f0d3a00e45688acf0ef61f34bbc886ab2832b1c30d8ab115922b5c566880f063a182445a9167145e265c6808de90b2d35064058d41100963b6c769930b26b17c472193a8b26729846fd8aaeb26321e43e4886aaa471e84a9151d5a3aa2b3ac97c3a71e8163de3d08ae2b17762ec55858f38d6263b63b99778b1cb2a7c9518aa4b1773694564861b05f258ac5634e0b9c162a6ac56c87f0e0e64c2c42d18b0441613e3838804b08b158c24d8ef8b03701c43058578b00f4104be98b7321fe5fd60388578afa71d8c0ed8bd491731ee445c53e7a43e4f9abbdc8532ef55f06c7685a6af1b1decc22518d91024632a8ac0092a291b3e36886ceaecb19b40035543830a550ab7cc7832df15d2e35b98acac47156cb11529585fa4a5259fc7d9167d566e18a959aae8f220cb05572d8ec6692a027d171009d5c5617f99a0adc364cc2c149e993d200a2b52c6b1309d59de35e974698a70e2c629540f8c72503a25dc853097546362de918c9a0712746815515862a5452b1dc30b2e29574e0199946ab8b63dc2c15543806659daaa0c2032b8946be18591ae803f0c7400f42058d56081245bc027116d53ae2b697f4a9530c4cbc654a18d4e5a926f6c5f51bd9525632a85e8a75b10c4ae9532f85f253aa94ac55f265d49ae1cb9a22a42b1f34a5448c98d5623228eec2f9325d45762d89940a1a30614c5d50b5861a5cb2855c2a924d542661c691dc9fff1ae47ff50978c822e32835c645269d13ae27590b49eb30c74bd54f53861a58ea794c45b27593bde5b98d69169608144494e638ef645726d2c12d15a908163d582050ded338e3d48b4a8f6b1ed41049750914b1dcc4524cc7807e4b7a610d295116906d6d3e8ad4825b06d40969215198e30845b683092ca5331e5588ce31cc606d4096814d242a52846108cc715a633f456791a7158e0e74566945b1b4a105cd0f4da5950619ce3d3869f28421d843b18859147a28ec4e9867317ad338e0da921516da3082656d04b0bd9308673181b5025a52846638ad3029a33f46d28ef7184232b418487f51ea66892656cad31dee1e9c7948a3d1d9a3884656906b159e1a7c23a8e2d3359308673181b5025a52846638ad3029a33f46d28ce318413bde5598ab9156a434455d4da59b4a5b8477b8ae12dee42aa6d2cda5152133f6358877b0dc665b43724ce3836a04b41cc83090bda17a4b8984d524ee0d12610cac715921e9c7948a3d1a02293467e8a9a98231ac43bd88cd0dc904b6a5081b5029a550c440812d182215d41d383a5291d30460da95431102398ca508ad915a62b345648ce32ff509f683e8984825b06d4a508e630f9e04b461085ed0bd22db425b8c112a82015c061802302a64f4c42788190e960c4c1b6836f136609f4b9b82d705b22b64569914531ca2b42610c1b52a8622040a68c21212e3d6455850978732416e2e388349eb32b24aa181b51102331c56396f30ab23af482d8a82998f528456c4c21836a550c4408e63294230846638ac498432b24a508e63036a550c44095ff15b25dec51e8d01158e) (q (ReplayFast.packedGroup 6 0x25ac2214ed382560c2c9f9833d09aa01747f985f29b671564b4493f500be13546ed85f31326186c6058cff216264ca620d4d703ea0a9489c46d38b3e33dc1d188330b8e310430486d29357100c4d59a37001d31066208b1c98db13549f94bb5976a1e724f4c4dd1c6526aea6a878113d111e640d819518da5b7c636881b032a02945c989ab1da6465435986b525fa11e49e9971727a60c2cb44834300be01ec1f58db31722186cbcc989b1fea3ec45874ff58ab218246ed8993133233fc5028dfb1fe94bf697e8ac6ae2f0e94b8b8027284e2e4429684e0a5fb465435a881b032a029463689ab17264f4c0f8881b032a0c2c0958b912c76186c1f5834100ba025c89489a1134a31745cf987334f221028cac81b032a624c0524db3959a36cc82dcb2b29f62c92769c81b032a029463689ab06160e6421894f912363b4c35986b527a664ac09588b725fa0fa2769c81b1d7e065223ccae508f22ba2703c6b1061607a4d0e4c6d90360654052830b336e31b43808ed31c0e416c8ca86b527a604acb8b92110f1207c41ff958f317e4faab8bc30b172204ac7f9963b067a01728cad717232a00340f48bc9004a1004091958b191a09c4221803509c25dc28cad717232a4a62b8bc02303e22f2294cd3f30052048cb1d505b9c0e31b4380905aa32b1e1c94c4e07958e31b440d8195014a66843c38701074a3974cdb8ed317261564b8b8b1516662c9c55786090d4e381c4ee91950dd607bccd18a7cae2f31b440d8195014a66843c38701074a3974cdb92990d3a5c5c56657b39c0e28eab8bc6272f662b4294cc6e3232b13fcd114ed38e02206c0ca8399106a171c38083991cba3afc359830b1da607bc94c938e9da71c041cc8e5d34aa61b2636d9b7103606540528b931116692c56c8ac7159a1564769888b0c4e452c51e8a3b1a02388462e8c6d232a0e8cb8b8dfb334a5e4c5225717955a626c6ca4ed3874a5c5cc138ed308f22b92769cacd0ab245146da8ed30c1228ec59086a71c0d692e5dd972a9da736d431386091476508c7695a2388fa5ec2cdbc0a510363aa40ca59a1874a38daa9dc7050746571a71bc30b27e64fd41a281f1010a00a25c9ce372a76668420194d518ca1e3c3c881232b1631f48d782711726110acd0d53b08060e645dd8e5d29aa319409191aeaa771deca6a51498dd2039c37240a595922b3440d8195014a54eccd08ac715ae2a0c8a496df13565dd656987a115a145263cf85590d7a2b6431387bd0f6242348a48ad10d621dcc452922f25821d043a18bcf0072119c4d0815d2eea4d7c2cb803b13261bb493c82fb1c1d27f64fe87beb3431e7c9f88e3733422cb48a286b10ef666dacd0ce370f3e1af43d087a7167e668435899b78e821d0cc0f826f04ee2df2a9dcac7014a206c0ca953b145e28f456699b715ae18246da8ad913562b44b6f9896abcb00e432d886c93571ac4c9e8bad0cb21f2c4d584db10d22f0caf28748b27b48549aa993d007166de5668e371b6a2b62c03d21104f555ce1888372aa772b1c052881b032a265c6808e21159a1564a9d8ad90c4e355aa9dca0d159a2a0c71b8ad70c1235848c58a4d2ae629a424c91d90dfa1894a9d5573941a0e9c24c91d91e721bf431281fd174653e454d4a0d893628327ebc4991fad3ec63a5874f161a1ac490a8fb1336d4a6605993d2a45f1c0412151778cb610d44364e3790e657d2052ca83159e2b1cab9929915922b645668ad3211a189cd118a691c6e189c34f85591d0a126c24e89d3132e340471097d3245e601cc0d9177301e484c45d8b4b014a2262d11cac92ae62b4c5638acd25322b6484686270d3e1564742849b093a206c0ca9a231c6d68e63059a25831a19e2d11cd011c4245dc6608097174607f4cfe8a9ab427126474d59fd8622378a94ccacf2532206c0ca88731092690c3a59573158e2b245698ad10f42554acf0ce0d21a54a66541929915ad66de01c843532794a6694c8aceb3032eb4c9e99738072485690a831902564c62c9ec129049264f294cd573158e2b4c3af9299145e5b52c9ec0330cb65b04c2352998ebe1a7c4e9899719121b145648acd0c124a62b60c4dd2d8148563e68275242a1adcc9ac4dd0e9155ce40d81952ae6617643f93dcaae72b5c564985d15b22b1c5679573159954ce18883752a660deac76c37506f60e7410a589d90b6215c20b879f2025617640d81952dbf67e443c982b2b9e5b7abc5c1290bd95dd626e989cadbf21e4cfc9563af1621b2a58da1315e14116c9e8aac9fcf02a4cc0459fb2e62baa120cab1150609042cf8d19910240aa2cfc12d0c36411468c86a71fce42c451e8d010b3e52c48ec8b9915e552c64078adb1d1a2b922cfcd191fce04b48228ac71592191456b95ff0c3642c451d894d18ba28f468089411022472c35586a915362b4c2cf80a7112622649f386110c2622ea2cfc80f0b3e1bc4ab54d19a08a04b430d8fe7216228f46808e211a3251968ec8ac8a3ef607cb934d1995b6346457251d58e0a46a27f3c12d0c8a22143808d7b1fcd090654182411102213493b8bb118a204b4323993484832b24892824132764112857d8dd159d4116096864515b10906563812d0c8a186c44290450732570ca0087f529e2073456782412961413e17f904e979f182460f8c5d28ca4d7a0cac19515a92ebe0f78e5d136d) (ReplayFast.packedGroup 6 0x1fd4a474ee3958a2bac58a8a9705f23b8a1b6c0a5012a04b432b8653073a0db44fac5a313ea3d3e1bb8379102e0c4c18a8441059a0b54c9a800e86db0e740528095085204b430d8835159e2b6456987a70d3e215c51e89d31c4238c437a848d135a16b4c8c836d2f8110a65cc86b10ef633f440c90fd06261ba47a78b7c812b10a404a8acd158e2b4c8cb8ad6ae1f0e747a049e993d22baaadfcac72b7e2b4a656ccad0b5557ae56c9549158d5586b078ad0aa9345145c9d07d172554de3a588472ac154a6188842d2a6d10462088db8812b0254563552395364f965418a6931162b4204ac429012a41f44f491451725316642785092bf12e4e56995bf159d28b65528aa70e9a2aa24f4d07d163e2c545969523164d025651689e90d6a1acc40b8b93085202942dd800f02562e44a1386530b46138402e8025012928b64f486b50d66205c5c98429014a003c516861b0ca6195c01c8c5927ca4ed60958e33018210b402e83e302b2025262cc0a5085227a435986b5001e28b4329861b17261c147dc837d073a0e9ca1393b5284e3bfc37581cd15b2452c51e8c5915360bdc5414c59926a1c2a5daca7f154e29246e78c591c5d28b6d4285aa93d32b1c052881906320bd475f8b93085227a451685bb01222db432b819f176a186c42488270dca07348808a97155e29f4530820318a528b6052842913d2206418b8319145a186c75f93e595b2440654d8ecf94d25cc45684c6b89a257e2516c00f0b4e117c2f449e9814a206418c8ebf17261c144f485bb01224fb45b68657033e28b45dacc65080e4f92516c6e3109e11f4afc49e98e0a206418c83171d7e3ee4417800f074e02444f48657033e03142d684590dc6319442393e493d3169c2d5845f1357412c2f94429814a10a41858fcd19e620647e489ab001e65fc0958db318d6195cc628039263609d489c93f307fe13545da874488532b1c36983b3014a28b441c8cf70c1244044f486b70d72003ccbf812b18d663142148b91025631ac30d86571d9e00e41f59894a5fb0a940fd5101945a20e43698cf7014a27a440b86b70d724654007812b18d6513497e85bb2936195c2d1803900ba09d48808094a9372db405252fd825631ac30485a70c36195c01c827522720fac56c8ecf9cc242c24f4ca2d0da6629c41c8cf713d21d2ca2d861b1d9e2b628cfc2a908293b3e6ca9a17145134ae05d8d2a945b02945168ad69c670c448cf839f218e194cc624a2d9c66205c516812b25fa31ac1f3995f1d9d38ce7198818a623690c42452fdabf21354a13519586223afc1ce8fc90d72003c3e8812b018210bc635913d996a0dda719c3170632003c26e8a2724c62d5a369ccf306320c5c00784dd0d6238cc36985f0a0b71decafd4e2788fa1b8a6dece2710b119c633888409b6b44f46af4b878c4e452a4cfc0a110bb526c6e746d382464a22052c0a5159111e60f7972883a3265c481857706060c0498840a5958e217440d81952dbe2e1c23c80a510ba2fcc369881b032a0c2c56b855920fa2b344cf83a5159e1824cfa9549107a28bc51489d3132e302c9af90411bb611bc0208db514fa298403681d09b6b377c5684b87814a21745e58b87158d2f2e43c8330970f029442e8bf30da60e8c23c881b032a0c2c566899fa0fa2e1c5e58ad70c1220f451789d3132e376c02f899f068d2f2e5c399f515ad2e1e2ac907d16162c7c58e9ab10c125ecc6da485d958e2f2c369881b032a029442e8dbd170e2b345698ad7305a333e5688e75145e38848874b8790360654052885d06160e64a7c96f5014a206c0ca885d0862246c04b839929f207f45e586d308f236f4bc4830b139a085402f82d3059658cc8ad861b07d62e1cc778b2a970f15642cc8b87134a608cc694bcb90ba029440d819507462b1c66790b51796390e21894c6999f156405283a30da611e440d819510ba36f483e830b1c862f2c6678f37a32a2c625e5c5590da611e440d8195014a21746de978920fa0ecc1f58acf3142416c5878fc3161a2a8c58995471a9257ac79b8303060211bcb878bcaa0b7206c0ca80a50da611e442e8dbd2f122b3cc50975b20b5390e40d8195061610c4b238e4304f60a64c3f4e4390360654218891b06160fa4b5d8e4316a6652a8cacb0b2a522c726dec40310e6213242ec6d308f2465456c847910ba029440d819508062b343698acf001241f418594d50e963c9cb1e81cd03763d3420b8dbd25f92176369847910ba4656bc48cf70b3e2b5c304883d1452302c8ca56bd86820f9a8cacad91da7189c858485d8da611e440d8195014a0c2c20191951c1a217476981232c7a07d415394d4a5fb189c7fa4fb79816620242ec6d308f2465435d881b032a0294201907d06165ca40e681eb29aa5ed43a5861b1f9e3edc56c8f4d228a105c42e8c7f147a273c68086c732f93fd68a2885c9da70c2cb1d83e7004e008ca6b93908da7206c0ca80a50da63fccb6f8ed29fe70c2c35c82771a2a5af43e1803902520f9cccc93f29da7029440d819506164654b028db31f9e206c0ca80a506164654b0293eb1b66061476394269b6704ac7678c6d0be534563e282752d791b4e40d81950da631065aa998092d721cc62846d388f2206c0ca80a50616465435b86b9135633dc445800f0b3e04ac36987f51a2a2b5c62086091b663b4c7678c8d1f9e)))) (q (q (ReplayFast.packedGroup 6 0x523c32b86530e0e0e744fa883493db0c2cb1e812305b11696185881913d2003c0958db30cae169401c805d08530cf416cd81507cd06fe9e9950f001d025635b84dd1aee1f1498e408f95b20b64052808f012a06fc21442c9901a200c16482ee8853526c30d910085b3029404a830b0126617421489e91f92323c329865715ae2b1c5668acf001e00e4a0e95e304ea1d2c89c8c6d0e8906fe18588191c660e64a8a94f1037e003c359988d29ae5c4cb5e409595b202544f68d43159a2b1c0478a9b14d22b446b3977f05b1350e04a809330ba3afc56380a5159a2b5c56886091a9a2b3c35986b5001e350c09580c134b927b604a808f014a16ec7198a9b14d22b4454187b10d4e0bdc1bf82031c5a3b3c4f2861b128e3dbc2d54095811e024c04a8ac7014a10a44f68acd1acf2a6c5268a69159e2a0c17b8cdc93db02941888fc913d227b46a1c6570ca60c4401c93b5001d27b605283112ca502560498095014a10a404783b31c66182c5668ac70c1229a45678a8303b23ba2305cae9163a11d4b91409590fe4c42047cad901261c1cc2e8095014a182c4f6830b183a0e8c28688191ace363c6a181eb03c64a6435d802508c61184047834507d62b5c6be861b1b0248045144d81908220fcc6987552d9d35f6c1285f29acf005c1858fcd1f9226dc64786530cae168c185800f007204ac02e82752d79323e1858fc91f9a20646d9800e93db182c04a89ed01252eeeade8ace93db2b1c05287070a1a61745668ad70c1227b451e8997159e45045414b69a2822b3a4f6ca9b159e2a0c7c68d4b22822da43b5899710b6334490b922093d30c5c8f447cf83f226da305cacd014a024c8ca809506da2b1c56b8acf0c125d6a1b6c87f2801025656c80a501261c1c28693f1012a005c704842905b228f452089cb16da186c710899706da2b3216cc093014a0b64214c6b1245e1dccc0f92c1306a35dc2f9436d88525f541b64429b05a2b1a1b6c6790cee2b1c54d8a4d15a22a0c29d8d5f03161a9c03795dd0afe129c37f42d9a3fe186ca4d4095873a3afca9486b30d6a003c3e8842f27d5024e56c842906da024c5668095025a186c7f78a3d147e29044e98a0513962b4c3d382d915623fb456795ad222e1a7c2a392031c562f5c14682b10c16087c44b409395b22b4c1b68095025a186c7f78a3d085228fc502948f1c421e9c04987cf21fa27a456387f30e964acc5dd4093812a10a4096861b06da3fbc04987a7147a029451f8a05291e388432985a1105640ac56387f30e9627b45ddd8b5232e5fa24f6cfcd0d6247dc4f647f38fbe151c56647cf8f9e20ba049c093014a02541b68429025a186c7f78a3d291e5e8471087f321fa27a444588330b4227b4c5a97e915a2509456349ed8d6226b4c3449e9a1fa4d5cd4947f390621f3e4458c1135250b66c7d8ae1251a56b2049cad908520db404a812d0c360294049870d05b21b261d2857485b33fbc51e89d3158e634423a91a73225024e1b68095085204b430d8fef147a28fc5028e2100323fc405285bb087a195c0498d17074a222c41a90fd0cca4d5c64787cf228a5fa42a387df0fc61d2c16c884f318e102c2048509033a6364083992b0209024e1b68095085204b430d8fef147a29044e58e2100320294329991f337e2b1c71586c901261824ccd40938b76024c3bd8cfd10522122364d1a727f5024e2a3867d0312041c0829917016a4f4c0498819004a056418d91e51acd19ce84d8ab08a1b0e9c2ba442986da0254096861b014a173c3648673002e27a43f986c90b9e029404a812d0c360db4339801713d235f42cf8cf7111642c451e89d3132e388456784291f9a0e8c41988310b4211d434f8bd71c6207344d6800f061e0d0c1a3915702b2017c014857f345e1434b8c49e991161c147858f4115b20df456b90b113da28f451d86b1126a317445a8a83335e2f7423696d48ce7222c2dd992f1a2e33dc33987f3965a2ccc6c08b1e8d930db404a812d0c361b243f98acd177657aa3f9c9e90fe62b32785c70507462eba3f9c21d15a62b6456387f31482272c51f8a05228a2934d1c8ad10a8e47b4901960f051a0ac444b4bbb812a27a4096821d06da186c5dd8ad9158e2b4c18e87a7159e1a7c5588a9b1fd63fb48279421147a56b43b189d3040e4ac45eb4bbb8ce62b62214cacf15a610a455849e98e0a33f2364c095025a3fc41b6861b014a16ec1d3857525563ee436489e9228a55245708ae515c62acc3a68fd08d9308745dd831d1f9a1b245758b15165a2c7c34f8f0b138e274c7668e311d3612342d689ad34b13c2e2a3867d03123c2c5ab8847010a6152785c0e71e8d1b265668ab1158e2b4c54d908d159e3fac7f684750a8e56c4785869f147a081c3b1904f13a64ac43644bbb95b22b34339cab1158e2b4c567842995063fb4339436d97760db404a812d014a10a42dd85a31e9e35f4a4783090732544a7a7cbbb012a55dca47442988522eee1b6888b014a025409686570ca60e74b8780391afa08447a785a310650db61b680a5012a04b432b86531776168ca479717ae622f825ddc36d08530254a47839908521c3441a442987322eec41a436d873a0db40528095025a195c32984290b76168c00b97170e0a57aa618cc312e6332d448d571780720844a93837888530e741b68fb92bd50db604a842906da) (ReplayFast.packedGroup 6 0x1a42406cac71592554c567478985de0a5c15083e08e17033405288850e0e08f400b870b0c86191c01c82eb0f120e8c41b82530d020b4c4054789819a029444294010e0e08f438586430c8e00e4175801700ba203498d880b0a722b1c54d8ac90ab21e249518ace901b0bac32386430e0e57b4442882f0d02202c406952112ee093c18b8953854e07e2385c0a5019a2214383823d002e254c175870b0746094c12a820d03d65f82385c0cd12a60bac01980a5110a1c1c11e801728020174af6870b26365ae4c278f79049e0a9cb0e879a8e1703344a982eb014a2214383823d28020174af6883106fa17b4091955f0e163e7c8cf87eb1e8e0f8416b82f503fa2b1cc72907d159215644c2893f06c20284526470b85d600cc01b80a5110a1c1c11e8017309e1f14a908977049e0bd40e6907d15922b1c2ac8e0f12621c2a4bbc033006e0b3ca9083e907c25bfc1274953814a03344428707047a22dc01c854d13d922de6a180a48f130bdc5238a8d0142126423a91d280bb029406688850e0201744bb86430c8e254c4cf80391a6222dc98d82c7059a333440287892b1522de50981232e261e5445b80290a9e34bc6664a13861632341f493f3058633324cfc0a518da03324a9c0a512ee191c321805d019a1c04442823d002e3c2c01c82eb199a254c091899f07d60b6418c882f01221a140ad499f819a0294af6805d12ee191c32188850e0208f400b8f0b00723a7c1758ccd12a6048c30d8bb51b9a4c6cb5c984f04a6093c3a5837d039a284c2f884b7133d373606680a500ba25dc4428701047a005c78586470c8600e474f82eb199a254c0918ebb0e9637324cfcac710223d3c17b8a47150e267c5474f4f953e2a9c8ec87b10e4623144d04dcd8c36221411e8bb52bda00e4175882f10621a041be880b059e54841f4824f05ea07345094bb595d62bec5578a971b9a2982509cad7158e2ed47a78a87142629427a7ca4d1b9a2a0a75dc2eb110a1c0411e880d0d024c2274fc7730d624b024bbc0cd014a22144bb854d18da27b634b955f0bd925de05280cd2f1601744bb8c6d1d3e00e44428b911d7627b40f498189e8f2e4413882672f7d3aee9f984010a9e4e6274fcc6d1a631c0444283a9106131b638088850b8620ba4bbc0a50e02221411e801700720bac66696dd12a70bac38087950052613c0f69521049d01760668701014a57b4442970f2e5620bc418935912a6190c3238039085a5bbc4bb8ebb00b925de1888ebf2dde1acc0958c6d284d254e5c896ee8da72be45748b25239a00e453d8a5f0ab2126435382ad002636e44be8e8513c6144431d897713150336052881b019a09064a98240848f34047a740cd819a186c1238e9e8d0f170c243d2ab0e1a20ba123c0cd0c361b4c7f680a51fa2173c336859f30fa40f469894b10ab238c48588a3d1a0237ec77483a50b860c2c3238fc9090e345c343868b106a503438682472e524fd41f597c90e963d1a81ecafb22d62cb458f8d5728323b02698ce310b3e42c4a588a3d0ab2274c69882f7334e240a7f6c0cd0c363fb474f502bae16583c3444fed8622029406686431f92631475f8ec70d725ec27e8c88126213d3e8ec8ae29e8f42c451e8a3b1a02317441f970498db13849088c6c8da7033430d86d31d3d38ce44095f496ef38cc5bb86e29e6f0bdca744ee994b636b452b40cd814a2db433685cf019a167cc3e8ee9215e5d7a774c9e930853b96605908d10b13ace24c8ac8819b2e44b779703305e17b409185e917225e2c05280cd001e1acc26b84d12f6a20642a98e3306161c149538f610032066c2e1810310521a42719c6e7054e1b8a718d045155d35f66be8129172209240074d7d806600d4b604d67874e3ee26a1c1291dc931b6012841496db22044268849080e57e42828bb10d2e1a44cf685c303350296052808f0caa2db443c903c96db0294047865516da02940478655025a350c63696331d7e1e7c34e978b1afa2d54adf8d669afb1954218886d2c665484a2694f91056628a6b3cf3715c1350e32a88731dba4c444369177086254ac5e2852f1af931b6052808f0caa04b45b697030caa510475f4c31ab122a5a4fac06f0659017618c812b0072017416c8159287925163d38dbc81270bac1088252811f023c096861b012602944fa8bf3186231b44a287011a861b246b34e09b33e2a6a6d9ce251fdd359e5588ad90e0252624a2c01915b225142dd83a51fde29044e58a3d132e2b5c5668ac70c122b3cb5f847503125a2c2bf4945958e2b5c5588acd1536293453483851289350e38093fe98db30c404989f517e60294047812d0c361c1c6a683a3002e2ebc56c8fef18da694451d4c6d958e005c5d78fef147a274c7e689b703d607346368acd1fde28ec62e821d0c122ac4567884107d646c2636d14d163930c604989f517e60294047812d0cae194c30d8399186231b46a1907d1ace53c40e68db323fe5dba6d9ca3d1476274c62e9961307d359e2dd926a9a870c241cc87011cba20d42d1938e98db0294049808f025a194c32b957718631c1c60e85a3186127d6052808f025a194c30d809313ea350c43f8c6d109a21247788c9d02a63acc2f84d4d8e0e14326a1cad915ae2b347f78a3b191f3174d0788b498db53bc04949f5811e173c4fa976b011e024c1b6948e93eb0294047812d0126)) (q (ReplayFast.packedGroup 6 0x43f42c5980b00be1d2c5588a4d14d22a6c1c2932e855f3c4448382af33553c4632a99ff10d10abebf589071f9a129415786b1136261a2157c907055e5ee4c4f42af9f9a196c433843b059a0abc48ad20b23621d12157c9ad055d23ce483982b0f82342c32d864511e61c1cb768d4091e75b7c48387c110d6342c32d982b1e22241c685864511e61f04435919d3056245416682c733e63e7c8d889bd0b061704aa691251f8146c690594170e91241eb6d8906a20317049554e0d95a644045684907920e38343e995cf10d14676d3290e8a32f59acaf24e0dadbe241c01c865b10da5fe4c4f4915977221ac32d843a920f24544838f1b0f9264c41638d410e0238342e096e09c1b24544838f1b33b21f248e49931058e3504383870120fa383440c82f51f8329345648a69207a2a6a706d47f0e02383475b91970b06162cc8b882d08c6003c27091571f81465e706858b322e02342319a9e9d6f505c0734915a74e1914be34907920e21a443591c9086624542e0858732f2160a48ac433086e3c1c75b4907922a241a8a3d2710b0524562e0882f2556243e38690fd0b05241e8a3881900661e7c16a9521059e241c8a0886d0caa3f1c8cb83112eb2246c1bc800f06fa0e7455889152f122b5c228890f145e4cbc56789d300be59dc233858a922b11fc48a90c8a32f450443691958caa3ada8a6c7051e1658bc18d514780661e7c16a9521059e241c8a0886d0caa205c9e18eb6a283691c42692712792162a75bc61b2281241e2458eb71032015402d89070b153ade40b8f0710da195430d91412b9a025c5648eb715a14506bcc913995a62b443a79101959a53ec5644eb189322d6480787ab0f5226846808c5d138e487c7585097a07a12644078d78a08b46743ef503d8932080c1c280a129ba3642815c881105d401644092569fe759044e64fed825269827d9da1503393ea669798329ef3110c75d4f4f9762509a774c033001e0c6475d4e619cc2215a75dd80707d13a7e2e18d669b9b2a345788aa51f22295a6c7cafb152e2abc7c88a609af72a44572974f1632296c6158a769a8709bc3bc87429a63451c58f4d2f804a3eca135c26b07cd2db654682f7154904b65758a9714fa29846158b1e80bb029402e8645025a5b7c052805d0c8a04b45b68d2f10f64b1c84b864510d21e7c5d687cb2f1220325e9c3a517a534be052805d0c8a04b4963887b10d22eb42978d158be604ac1ed970899ab126497a4c77942600e211ec8850e0e08f2509c39d2a510176052805d0c826ada4f9cee914bd27b60bb8698933f467c1f049778806213245bc30b27e661bc3cc47f794762314a298ad08e17134428446d3840636f2344c9411f222a0a340c9e9001d182e5638ac915364ce4526448b86323352120d3ab04a90176052881b00ba0902123caf1154a668c53940cd8d122c5a02ec0cd014a57b4442805d116e182c185848b0f8a0b3c16a907d07c20fac9f9854f12ee186c123448b814a0334442805d0e16182c45b95ed0916105c16382cd0d021b4c4cf854f0fee4fccac598bf039a2b6483e8acf158e5cec5eb499f819a0294af688b70c160174385888509160b3416386810da6595c3a5899f0c362b645678ac708ea321463b499f8616267c16c86910d2e170caaf499fa7e60f4428085ee8da734547f994b70d6e4fcc4f946819ef220149f9958b2272008c4f6448b806e1294052868107d64fcc2a7899f0c36122c697907d048f1b4c1238aeb163e55d45934247959e2b1c23a8ac923fe36bc1238a3c8da72be45748b33239a50b2245c0a50d024fcc2a7830b110a35ec2454681861632341f081230256535cb1e448b95b200dc2528033014a22143ec866d133e202c401861b0586122c1f083eb0da62b1c5678475159236bc802460b916e1c2c06680a52bda01741d988850d021e7c3e282cf05aa0b4c6a1860b158e2b3c56491ad2aa51a06509861b0d02105c56c8ac710b628f4680946498db3d5c42d46819426186c45b8037094a1c2c06680a52bda01741d9888518da14e4340882f1a5e34c402e907d0c361c2c06680a5110a0c44ae1883306fa363c7e3837b03fa40ac57d8a7d24fa2982636ca130c3622dc01b84a50e16033405295ed00ba0ecc4428dcd1a5e31b4698c60b15b22b1c8ff8d31147931b6af688850622570c6c78fc706f60b2c16283e107d231b44044d2f84ea52dc2458fa92ffa04ac6974dcd9016200c16182e909164a0c3cd919f0a02141c1f09139102e0c5cb88448b8eee3e7c24581232d5e34ba6a1c3112b860dec666d38707d1284e45b870b019a029402e8885199a3a7c21682cd15b237343fb8a9b1a8614e43a1869d158e2b3c23a8ac914262a0a6e6c42d15b23734b2b4e9f916e00dc252870b019a029402e8b91133e5cbc6978e9f15b22b1ca918ace9d3f0334052805d172222dc01988850622570c063837b1d7e084c93d86ba9a63274c7109abb2e89333645b870b019a029402e8885199a2b6469882c7100a373654d9a031a872b1c9f28ace9a6302944cf854f199a57b44428f470bda048c01482e9100a0b5c8cf8f5d042d34be80989ad001d333601995ed110a0c44ae1842d1722031c1bd82cb058a0f841f4880518db048c8cf49ed854e4e4245bc0cd116e02944f68bb58a9a00e2509c2f72d6527b605297b7133f22144bbc9ed0b86) (q (ReplayFast.packedGroup 6 0x154451a874b0f2a1b84090800f041a054c1868348841b2b5cc29882106fa408c10682eb049928d63e4880705d200a409093d322a922de2c58583322e172c043807d0f9f4f4c5bb431b837e0b9c0e180550caa191430d87cf08ce65e418d85870b9622dc56797ad15a122de83e8b1d103a287c50b9445173e33fc0e6986d14691f3ebc7831bb4b62b5a0dfc05515aa1f3c882969f284e0c6c23f81be8637119c173805501da070c32a865b0cb2186c2e7831b061620645c1941b282e117435d81c50f9210cc281880705d622dcc7e837b072e3f1a45bc81d143e285c67f8b9f1432327c83e8247146a4bac45b98da8637048c173805501da070c322865b0cb231ec18896290072218418d855117f600a263dc46705ce015407681c30c8a196c32c8b391042286464f8c3b063615440148b8305d2201c3a59341159d0c6e23d8d2f0636003a3e7c2e700aa03b432286550f9e5c0c2c585830b96021c03e87952f4a1b8a5fdc2e91a82201c432919f30dd28d683e8af9164a2c7455684991e2a33d48b2995919851f3e322865500aa5e3c17380ed0386196c32c858b0b06172c075808701f603e456b8c7b15361f3c01487cf0aa22ce44108a1f173e41f461d8a3505da095415388068f9f2ce44108a1f173e41f40138d2f06361f3c51ac247116e1d5451a48b795e6668c53a431b862e00e41388bad07c10b9e32a8645116e0b9c233913919cd0b9e1738fbd0b16645c32c831b001a1ad427088190a023a9a18dcfbd0b16195402a86450b06172c03e808701d60b9cc8b800f17061acc40c8b7706361c4421b8ed0916f0b9c7de80550caa1914ae285cb116e119c5fd8af716462c446ba8b2897f7015432a86451f7a0b9cae285cb116e5a7c32d8bfb2752213c3a58e0c97f7015432a86451f7a0b9cae285cb116e5a7c24084672d362184432865b0cb2048401c8c650052213c14d82a105ae2b4c8698af3161a42e45fd50d396b63fc60fe8b70916f5e3c2c5808700fa4f4cd5042e79f7a196c32c8ff105ce43f4882847f09025a7ca1381230052003c18b81e7007209c45d686b50dca0f8445b919ea1a32ce4bff42e79f7a3fc45c197030b16195402a86450b06172c03e80f9010e03ec32c84a50cb610cc00793d308ca13445bb888f00521c4443581ed05ce54841254ff19f7a19147f8865500aa5c0c868910508fe5ec2868c58b0b06172c043807d17ca003a84ecf2722753ef602a86550c8a5b9c5918b2916361d3457b8b23162253ec5944f35963a2a5495c8a7a9e23408c2b94e4fb2722ae2635c74d29fd2fe656b925d15610c6e005847f2f1e0c6a5f2cc65109e31ac62c4b81a872160a51acad5159e2b4454192bb14d11b2e55d95450d9501565c0805481b74e1c1bd405580aa21cc56b8be501b628d435890d323d601545fc88611f7a003a5fccbf901b52f9606d8a3500aa3ac45f2882b1e212f9651a8f3501b647ac02a887310f22f9432c88611c9e129484e920b141e17c40079387062a4e3a84ec9ad001e0c549c780510b152f9651a80db2f7247ac84e830917ca581284ed2071e6b036c75885c11e2326fccf14eb1886264f2727c6590cb6219401c821106f20dcc18a8fc681b701544398ad701b62e0632a950a96b327a43568038946b015443c887b2271243e2e08d668d13274c64440db81b6015443c887b227227a4c9e886510c61a245d646ad8cb21f2c344c4db2d4217cc35b97ae855f63840ce41cf8d3e0bdc6c881d92701036e06d950b055e036c0a685c1106a0e9c02a887b10f221cc1798a8315ae0df4aa68ad315622b345648a9b14d2618c24c85470b06119c256897112de31746538bd92a8248a419383291b2200f40e7909c855f036c15785b319590abe02a887315ae036c0a6805510f221ec00b8ad315622b3454d82ff0a8e1a2456786ad1e160abcc3188710f3e3cd43a78ad10d624d543e685ed1032243c01c46ad95362b245268a691f82203c727468980aa21e45698ab115360bfc564887b159a293400b80db0d3e1d7c7e08eb116b218a4312879f0f563c0c4389229082e1ab43448a2e855f3c7c157882b2fa217b2487c6b1023a049c9448a350635241e3588e990cca5fac25289b1001d23ce005800d06363f22356c14d07463c7c157d7eb087632d4a9340db80aa196432d886101b617042c1858733c6116c03e808732f2482c157800e84d309a417382d6855f4a24c9440db80aa195430d887910e621ec15788f30d62005c5698ab1149a2b345648ad71536151c24c900f134226946808975138e3f5c25684b30cfa29a423380db1e161ab2479cad3156229345668ac923922b5a2f3d20b0be10abe02a887b10e621e48ca4055920e243c15780552a5a0e744188b8302990abe868890680ab241c02a886d10d21f34ce44055920e196432d8b810c8a243c880865b033e3c1c157840f002e241c433843b11e60b3416386b110321d0c3a4914d2512179c02a815a91e73c1c56b86450c363c444798ad3156229345668ac923932a6c567869f0ebe3ac25c0d99310d5243e483890f2a5a2e0443693552b9d2e06a9684391702617c4344b8188722e02487c907121e4346c9e91b121a221a28d8c7cb1759243e48399ab055e46c40a688f3120e219c48751b1905e20c48cec5c10751243e8ce85c1121e20ba8cecf0715062b5c1d488310e1a) (ReplayFast.packedGroup 6 0x4dba461c81d143e25d45028a1918ba15b449b8d750a8e48a44838af10ebe1f7cd2688c29aeb487c5778b0b09321d7c7579581107e0fd430a4937903a287c4ba893697cb01540df805b03ce2d640a68c11103a287c5f2879f1ddd304660897b92f1d2d660f38a35037e016cb0e83ff004e0c2cbf7843516b11ab63e584db17861ab26b6d45b0bda12840bd8c0299cf151c14692030d3e2fdc88b86f505623f7263dd44d19ae1b8a5fdcaef1d222c2a5f2cb9f16262be4595849919ea3a442a3869d28c62c725c0cb55037d079e5c08be500b606fc02a888f17f61f2c63d81e710da516c0c084a1188d079e02d8b81037e2fec40e8a1f173e286462e8c7b0f3e05346738ab108a21d2ca2d85e90bda135408e81270052003c0f38acf1d225012673cb8117ca2b5a63dca35037e617c5fd446d98ba329c2364bfb97022f9402a805b1ddd2f9602d814d037e17b42f489b109aa0474d24802916ae1ae442781e707d6482c40c91eb05ea2ce4c804b81837e2e043e59980970301540df805b2c3a3bbc3c19804946b015402d81bf242a05343e680331dde26c687797b909025fdc73149ad8d52611249bcab9156a2afc483c4990a8e12b4365c4672f1d016e02a805b15a9078690584850e8a140c483405b8cb2196c40e80390caa186c50b8cff143e2e7c02d86cb08ce2b2424c8f15116e355c04b8a9b101e0c2421b93490df5070e0fe8cc280b71b2c23381bf0cb2016c0e18655094a196c30d81e1126e2b5c01c881d143e285cc298b9f19fe1d2cd06800f1592126478a8d57116e025c4078a9b0df610dc18a9348926f289c4d8874b103a2864c298c9f26822c72365c1bf0cb2191402d80550386195432d978f32e6207425289ad15ae614c3a59a0d0d96003a483c2c3100d1b2e5c0858a80b7015456a86450caa0154365978f00b624dc32c865b00aa1954322888f007206fc3e6952d141e21ac48382cd24164ef43a249378cb61964cb981be8d971b2c02a805b0caa19140df86590cb6223c30d8467126e54b401c46cb80aa195432286cb0b96160a365c1bf0caa196432d805b03c2691426a9993103a12944d6858b15ae01f4043985300521d2cc88405b837e016cb4d8849109a2d5c0a981590c3217c202dc64500aa195430d81bf10ca078402d978f08ce1b2c90599e30b962b2440e8a1f12ea3c5445b80970b0a0c244dfc39706e91b2e87e8c1080b706fc0f0886110ca191432c86550c36015402d84d50d96172c2c18587137e1ac48f290fd02b21552365c1bf00aa186c32a86590cb61914432886103c2016c26a84dd0d96119c90586b10ef62064c94800f062a24da365c58b00fa021c5ab991a80b7678c2e599170b16119c2528937159247ac1a6881d142e33fc50f8b9f12ea28644a68c9f019e645c2c584670be2042424c8f151aae12b49158097101e204c2b285130df607f415f837b06f23bb440b805b001e0e6c0b687410e9226c43a5825707961b2a49bc81d143e25d42c28ac9116f207450b8cff143e2e7c4ba84991e2a45946ab84ad24560124054880f0a2669d22c2d9ad1551078690a8b82837f06fc0f085e912fe457402a8ad5037e07842f485852dce21f445b854d1dfe24da2c2c1bf03c228d42c299a9061617a45f283ff354e58cc7d28dba97cb06fc0f08a350b0a66a42f693870616048c09485e900521334d5396330862572a51ac5ed025217a443e88b70a9e1534270973708665ad245bc87d0bda5cd434b85bf2abd161602a81bf03c217b42f4812921a20c44b1984310a5e63c4a90837332960dec1d880e90b7e16120f0c1e100aa2b52448c5391be51f3e0f3800e848f2ce487b420d95e63a4458b41e1837e17a42f6897f041a28d40f09ab50b5e16d402b817b0072412cb138b532c6643bc8f3920a83c3078402a81bf0bd2091ccbc920b1dfe161c2e587cf328a5fac73d86d930d91f3e02a81e1048e06fc2f4920b1dfe148c27f845b31e228d40e180ed0bda0424ca284172fd626cc8f3881916a6505c090880700520bb4811882114322b5c541894d2ec62ac2236c45108da2f72123c1e1037e627c02a8a3503865e3c07681e1116e06fc2f690ef0b16160c02f8f6b01f62b5c3e78b392a9a208450c8c5d194e091cc6447cfa0fa596c43881fd0f3e35b2123c8913081078602a8a3501da06fc2f685e902460784905982f31821e540f3c6b503ce1b920f0c1bf0bd217b40918b9100aa28d407687cf00aa28d40e1978f037e17a410685ed0252048c5c883b301da12dcb13963317ca105c1ed8039099a2d4c01481a304fe091c17681e10b16160c40c8f6b038a03e412742479672208450f8b9f1432231462e8c9f20fa091c56b98d5129e3f946c28755177e1ca40a599e697cb06fc4384a35841a06fc2f4897f0bda5b9cd5a85af0b6a015c0bd803920962d4cb9b852f136658cc5d5920b21dd15566328029109e0a94372431b87d65e42106c20d037e17a401b8eff006643bc3e4843310e1083602a820d111e06fc2f480371dfe00cc87782e7886621b2106c0370aaa06fc2f48eff006617b402a858b0b0643bc0a8805308663d1c7a6808d0b6a08345f28c6527a6003c37486e303ca1c42106c43320fa207450f8b9f10e21e7c75986f4837f015456a82e700aa03b40df81c30caa191418d88b732f25a7c23f84810cb6196401c86450cb2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dd26edc81d1432317460f855907664efc5959719141621046ed883d259a0c846ddc75b2bbd366e4628c5d16262c3c7d88b0d1f86366ca298a0b07d6095c17a83e09b372c4c5878fb1107d30561568c1503ba2c9459092e3162d077640e8a1918ba077459595bd1631077640e8a19143e2e7c62e87a116e250a40ee8b1c982b30545874d89979207b4014435986b21bea6bac62925c906fe50c8a1718ba65840df8334921301542c7812b0a1e24240a681951aea150cb724d758256143c56980550b1e2f944848195103a287c4ba8acd1a73684c5674c27903a122c50b49098256143c90a96e515a9077640e8a1f140a286460f8c9f297a1d346c481a50fc2087c14482e1112e24b48f8890903b9305640e8a19193e2c2c91f8b0c8fff2afc40e8b210d4e00cc01b80551432285c7df87ff184d150e01980370f9a1ac43bd8fa732a659342a147ffb32210dc18495210ffd2e0e18487ff8caa6a141bd465586120dcc3ff837a8a1f21d479144b9897256ea095c12b1705091e1568247103a03463048a19142e288464b8c1f19fe272c7658ddb045644a433b86790a1e0342123cac3155a0bfc40e85591432285c4c28cff0d5608ac7f3912882572f9409592150caa01540ca861b048e2b22608c37d2cce408a385c87521d510667df8abe8257015402e812a81a305840688e7e83cf286450b8c5d03ce2c3455e8a8f26562c920f3c6a703ce106432dc60911691966353848b9f562ac220cca8b2f9e2ae2095c6551592015430d86550256065456382478ab2356a095cad50caa2b245f2812b061610cc1d98055083259f418e865501da196c32c861b0ab2091c6ba882106fa3974608848b07c24f4c00793f31a721e1c23e870a982310cc16582c329f25e1c60a8c109aeb156450c8a171442325c60f8c5d19fe272c4e099030c124d7c7658841107a0d9caef4247903a286450b8c5d19fe68144e099032b7a65f2095c65500aa186c0958195158e091c56b93d91592634c304855909321a9cabe8ef8848f106407687c90cb221d46a082c7271104ae56a84190caa1964564812b083219543e48247206a20846ba8b38848f196420c82471b760154af8861b0caa2b1c0768a19142e33fc6cd89c09b7704ac9e94d9b8caa186c2ac8bcf3205091e56a8055083257c483e861b0caa10cc56387c90b9e091c18899e11aea40d450c8a1718ba33fcd02997d25d644acc594d7586220844af74247848e2ce4d05979e9adb2b9c5718ae125da2ba2095c00b086604ac18c93891f520b62608c0190b8a50340ce814f02aa055cb1c8c1107c5106602a805d0832186c02a865515ee2b9c5948e391645106632a841915913106bcf8e7515f110665688ad30832186c5f28d6d0d4e31026b6c559103a285c67f8599012e287c5cf8309086e3fc41bd4c4197ca186c54d881d142e33fc11585590b32287c5cf8bef34022dc2608c0591f89106656a8ad30caa2b246088055158e156430d881d1432287c50b8b9f19fe08ac894809718822a3c9e28a0d2ea21a9c24e81fd1746261453f82f50831310656885590d4e5f3c5584c1195a21954564861b17ca207450b8cff143e2e7c219822b2252025c5b8849d093607f45d18ed715352f9602a8ac697032c345858a8b1d1e29c25acc84d213a212251acadb1f762b924e0cadf23b22bba4d8c121236924de13d915a920f10d443848c383e21baa45bc43704260c4c1bd48a585d6555a3e7c7cd1ddd1ce621b966c8d9765bcac38a468cdf2b3c569939d15a11726b49817d10e116160f493e289ef3d1c99844af8a124fca20cc43706f50d9e27b84f10ced079e56197cf152906fe59286a11639049e778884e80b72a3c5488f7d1529015602a8ad500b606fc0f381270f824f2a093c1bf00b6079ca2d85ed08320d9c2c2814d024e16140df805b0bd21354a2d8b550bda43bc2e487cd095d1726c1d81be895f1ac4cb292890dc20484b1684ae8b0b06fc02d85e909aa5874c14877f2d490d9e20c81bf00b6079ca2d85ed06ce05342c281278b92049c3bf87ce8b0b06fc5aa999303ce016c2f483670bda10649a781bf16aa1354a2d8ad7103a286462e86b13516659220cc1bf00b6516c2f68419024e003c7e6805b03ce06fc5aa85e909aa154c2f6841902e61a4c2df8511af72481a20cc05b06ce58820f3c05b037e01540f387c101da144420c86b10ee622941218fa71fc2150ecb285ec8833079c20c805b2c411446a2d85e90bda135408e8f9f324d10660df805b0f821ab45d6887086cf31040df41e780b606fc51a81e716b20d9c20c80351ad910660df805b029a3f3420c80550072223ca984419b49226c21b3c1e700aa06fc02d8b59029a304451a8b8117ca00e439c815d10a61c4c2e783670d621b2c35e881d143e25d450c8c5d0b0a106457a8b0f157e126445b9225095a19bc2a08841107a0fcc9e64419903a287c4ba8a1716be281450c8c5d118614442a39229095a126424b8f030f5610643ef93c10e9646a2288c2ff103a286462e921f143e25d44a68aef23c622dc28885430c7e26ec4e089b916e622849f383f5027e10641e248c395723a7455a473980b606fc02a8eef061247ac7e49867001e1ce409385f286cf207450f8975142e33fc5cf8a1911862bd45878abf09322c645548cc30d3e0bfc1b38203040e26148b192491b36) (ReplayFast.packedGroup 6 0x28c0df848f1e9221b45aac7c7111d123e0958d152e06135c247449d837e2d5402a80a334ad123e0959846814706fc0958be9025606d40df849d091e479c0518be50bd23c34b9e4be58256123c051848d103a287c5cf8ad11ca238e2247c1bf036a04ac2478b53ab725fac7a4448f836a04ac0df849d17ca300cb81848f016a2d4a5f2c5330a5634547a4449d837e06d424e84db292912760df812b175260342f4448f80aa173465641bf8256028c01c81bf091e3c7c483448f814600e4ac7812b014606fc247814d00aa33f409581b5014600e424e81b51e921e7c2469125181106fe0da812b014600e40df849d988e0d660bd85ec837f04ac0da80a300723c7c4368f490fa606fc3f4814d0f3e123463d907d181106fe05181be836b01541ac8195036a04ac5f4849c979f20845ddca1918ba5b5456b48cd8232069c1e446bfa43e31149f3449d836a23343588055093a0d640958ac9158e053456b86bf1599233609580a3036a233424e966b120f21c4994886c919b01541ac862491871eac60a462595922b1c2ac8a9b159e2ac417f903a893b06d424e812b17d1127656481b502560d6424e8055029a33f224ec49d103a287c5cf86251d262b3a312c12b0146376a24ec1b502560d640a6849d0d622334731954d167207344108a19194e47941f597c2893b06d4095955d0c4a0d645f2879f1536207450c8c1f0ab2285c67f8a1f173e28145118acd1aea2ac417f8ad3159e12744af8a0d26ce08245d1869f20822d2c8bd804e8c4b0d640da80a302562f940a686250d626502312c1b50256557440e8a1f12ea2b3469c8ad286b306d4051812b06b21f2c247cbad1afa00e21acc12b0146241cc1d41e782320f220dacad5159206d440e407b80f66a5a0dacbe50ab2230c247812b029a0d640da8a1903ce2eecb69805518ba658460f812b313237c423386249777015462e9961014604ac5668bcf0d661ad4ca885ec91870d6456b46259cf64f4c2f685e9024213343ca88c30051123e0da8359014604acb19843110da223c3e381bf9fda00e20dac05506b2189456980ed17762b445648ac70ab206fc56b86a7159a2a6c5588609091e0bfc3a581b51a4e3084a0f8467188307bc3754bbb95922a6c1ac8be517760ecc051812b159a2b5c56886a70c1231041be8b392c260c2c7f680391c6e13346cd4c41904206d450c82f7183e3174420883d259a36ea312c05506b2207450c8c5d2dc63104579435995aa0d64051812b0c4a38e656993631be72ea4b354ddbacd621c26cdc8192e4a17ca691c29904f50d661ac8ad4883307bc1d0834286b32b44564862506b22f9469186a700aa208450c84192cfa55346e943598c4a0d64af88aa886b318941ac8d23967259f4569435997ca2b344108a1f173e1ed42ac8821142e33fc6ba8a1f173e1a9cbf98303060249e41ac859a8c4b348c568449d893a1892691d3bf159130561049366972707348a449bf861202dc4df47ff860a5a3a314c75305be1f82312c6250455150e4848ad08a1f11d44ca44b988e22dd2051c05500ba028a247cad715360bfc76a40a381462b520eecb9f1985028e40e8a1918ba04ac3ff80a309721f3428781dd15923d245f2814d058e00dc56b9a770e9660c424788068a1f04ac25c87cd01463bba25cc81d02562e4c3e4999115362e4c3ff812b029a1f2402a81dd01462b247a48037082e2b1c5588a1918ba12e456b9a770e960bfcc478acd14d2182445a91a90a864f4a25cc81d00aa694a051c12b0a1e2b4c09580370ffe143c5c9862917ca028cc1e84b90a870154a269ab50b9a02d460140a382561f347a482cd082e05342a19991006600dc35c99292b761d2c09b88191f9a0bd45668b39103e286450b8b5f143e281464f82ad15362b3c541835f311e4d04be9822108ee225c05194d289731f3443882cd09712e4e5698ad1103a1ffc3148a1f173e2864462812b006e05345c98e51091a17a460184b71dfe6a149e98d231fc52e4e50c88c502561e842f484b73521242691f8ace8fff077421987ff0f923d2456447ff8ffe10cc095964a8fff2f94095850f0c522e443ff9703001e5ed401387912bf51ffe2198f490f3e48545c946299592077656a8055121204ac60a814d03ba2b1c2ac86290f92664456b8acd1562207450c8c1f0f9e4d7c3b986b128d11f3e5689519153518a609589090f9e18a235fcbcf1a5118a602a812b121230542c78ac7055a3bbc3cf8ad70ffe15642c7881d1432287c60f8c5d140a1afc58692f3157a489406891d1243e18a235fc8c518ba1a9ca14874f14163df49308ab8866b2ae45869519154507760958c1512122f940ee87c933222b5c2ac881d1432366c3048acf1562091e54d82ff0d7d06fe0df881c83bb2f942ac812b182a015448482ad103a286450b8c5d19fe07743e69991066a366c3048ddb16322aec55293e7048e35d43128f029bb7207450c858f0d3e4b8c20c4d9b95722c2c551869f33090cd62c7881d142e2c7434f833483bb207450c8c5d118a156483e9789130a0774bc8883d2e32634ccd796cf0f420eec5e041dd855a2c940ee8b12982b04ac2198c150f9221c25ddcad1103a286462e8acd17762b5a60ac055121248542198be5182a1564156881d1432307c62e8d9b1bb6634c5928b21107a210406887650ece4b34314c6290c4a)) (q (ReplayFast.packedGroup 6 0xdbc5968b15163e2c9c2a38b3f0e9a41149a0412793d2049a1b7cad3228a2b347908547140627fc7668c0b2296186c8be9618816b21cc44085b31daa16b42d380b50172186c1b78f0d228a452c51f8a0515a62b34790cacf346636a2786cb2d162a3c3458f436f80462d5c862802316ae4024333852d2df20dba786c547164e2cfc3a687df1406274cbc08fda9dab009c85993e084d70c5c135436f91e6454a060d3e11ce23b541b785b31dde21cc38288291ce203040618f0d0b4e0c244408efb01163c8493b994300513c86283847b01ce53540078667298e00dc75a4f0da166116466b800f0a0e00dca6394d508810dbe73887051daa03041b79619216600940468efa86df16cc382920b1e1a39c476a80c31dde20a444088731d5e199c01b836f0b0d3c7e4e9934086df030400b808d004a008c242941b05e200340fc824b06de2062786d16f0b0d39c62d98e709ddf16cc4199101073a3b5e2c18ed51ce339c45e64ed58b663ac4759c0350306335cb0c4eb1ab6a161a757c70710fe43a2753cbcd32d216b2752d24b16113a4e3b0949c9c7333fc9c24ddb8b7a40aa6ddc1f1005136960e6832e892f124c24b8b4c9b3717ecd124d8b9ef62c1c58985f515d1219643296689afb3ab417d876d1aab1abc4c24d398306198a68acaeb22d615ea334c81708c9198e331804f0cd1019e0278066988b31ec622857898f7156c2ac8aec988f2c0c587936115e931167bd85f5160d3086a588afa9807078c107825097d30e3c17e9502943b327ca1f81d3143a31743508d551b0a253c18f83f9130a22ec8768614978b2124282869a971b022c1cc8cd92fca1b7c2c649bd937a022c012927124ee20ac1a24b838ab62c225a9c881109128e6185834527ea022cad149b98d621dec4dc85330faa25fccb849b98d6225fc3a049ab9fde343445a48618ada0172405c64b17191ffe54c94e114fd1ab62b0930c8c8b2b049978a928c7f2184431818689ef013c3a481c71836569401b80332c0512762d385ad0cba197c02c800f00721f3451c424d8f961282095da832c9904460b1816106bd03b60278ad880ab2bac23a8b1e809f015402e804e81472a6c5678a4d05fe04aa027cad501da028c32281112a5e03b4088804f01461914ad48ad2837f2f54567404f81da044402a84f7037e0934cc0804e85cf07c4372424daa5a465a0dfc0a30c8a3e5c24e8039030205f4601897f0be50446051887d15a603b408884db0d5a028ca4a850b00aa19b442985cf037e2b245588ac7103a286450b8c5d19fe1afc4dc863e8223028c43e8ad301da093417380a30c8a0d6443b8eb100aa2b5c5648ab1158e00e4b3c881d0f3e286450f8a1718ba2e7c35f8a0d022220443ff411180aa2b1c40e8a1719fe286462e80a30ab21c4c33688530b9e261434f8acf1732618c541948502210b9e051864506b20b9c06180388223317490f855902221afa1acc7cd33210936051887d01da2b4c54d80550146191443b9981029a013c17385e909ba025c55882ff06b200e43e68f49082e32d4163988f14d2362c1be8b392c26093405a95d686b3028c322835885cf028c3228c0328b61282027cad7009e2a6a088c9b9123e23ac4a689850d521aac44992df23be46ec08899b4809f2b245588ac70ab20bfc40e8a19142e288c62e898516be33fc90f86bf17221aa43558893014e4bdc027939705cd03b60768ad485cf1bc4b56836481db028c3228b832db22e0c17380a30c8a03b47908f9681db2b4456480ed05ce2e0c02a9197158e15645588a9b05fe4eea076cb8305ce028c322917717ca03b47cb886900722f14c55852f180616e44d540ed95a22d4c5c18be9101603b4569480b97060b9c8bb803881db028c32280ed0a9a1f1c401880b05461a5c2f485ed029e5e1260ac75b0eba22ea5f4c0a30c8a2f941d980550e9e2b1c5648a9b0ab21e8440e8a1918ba23145058e751efa2e44a2982f702960a149704be5886221b25c1cad1014621f45a98b8315a50e465348391149918fe8ec863f2a112e463b292ee8c7f05bc31f46558f4247e218dc1e90dc90b9e05186450636195424e82e715a91276c388f9685cf0b9c02a849c970734a43a780a30c8a2314bd48fe285cf028c322831b05cd2d4e27b8ad68cab00dcd33999089ef41ac051431b86362b5220aca2f1c42394218dc31b014621dc43e8ad715a62b443a786a71a52028c7a284b733d10c6e02a80a310ee21f418d841509ee19546d28a928cab2b5cbab8ad289ef028c322999105a610dc0198b82882b028c322831b33220b4c167843710ee21f401983111722456ca7c837b07d219541f5837d012e0424091841504fe2b5456b8ac900aa2b1c2ac882125f228645118c5d00b64a5424d8ad118ba282c420948505f64a9218dcad500aa0c6c24ecac9158e2a6c2ac8ad1103a2864247ca0b05fe2ac218dcac915360154051887d10ee2b1c322831b17224f4cc4981bf15a22ce44108a190ab21274505848f05ee564224ec2f506162ce4bf9431b903a286450b8c5d20fa156456b849d06363e9224ec2f51c1d123e051864514560fac27b41bf814621dc56b41b58f9269aa051c05500ba028a095cac915a22e2c350923c81472b540da812b037e56e47a480a3093a123c601974d1d49123e095852b0bd1028e09581b5037e2d4c0da812b093a) (q (ReplayFast.packedGroup 6 0xa9c0fa52578c422b7a92acafb1cc22be2925c5ff15d94926c258cb49e030614780523d80aa5c0208ec11d0be148a62ff9694a443052cb96521595ce17fc5825209a4a216ba47bd1c111ee2d2a8fcc04f15d9412663d885320362b3c78790491fdd47dead38870a3eb0e5c86351f18c423e348ec93d4a3d321f4325886ea0b3156caa34ba1a6ca2fb49b848f59d922e8447a502b83a600049c98327028e4162717cad91997013c56546738e321772236c7051f720e8c541837d20d62a6c6b382f5102e568481591f115b22b5c3398ac919962ac47d8846d1899332e8158ad71506293417a881706320c5c8f4800f159646dc22c8ac70dc61b9c3a581cd2862332c71746739f720e8c38295a115b240ac56b906b1ace29341be8a9b014219cc84691f48ce72a0c40b8ab10ce611b449f51f19f721c14ad08ad91536359c526837d23e2423456480a123ea19cc71299dea3eb2b648f49091159547c680885ad0c9a34ea8f4c3170632003c8db805ca3b3215c160885aa3a7151c2fc80aea39b00e4327952ea39318c4b9f51b5955e4edc54f51af8b6e40aa8cdcf371535465e8928902a32b63dc572517dafd621ac29a886ca2f704d40cf815a995b141c2c149bd806e110a3fbc3990689020e4bb808322f653543bd8403061632b43a5897710fe21cc4de971307ce323412b841715b245143fb8858a2f70c2ca6a93370dae2062656d4d512ee100c6568c650f1e022c51c933710561b842c64cad810625da5bfc5830b0e141c59a49f18d6620624dec403109a0e94201830b068a02140418c6529a9020e43f887311020c2c2018acd15b2020c1d293df068a0174563805f159617d4310855b211a2dfa041c87f15a621cc56c8881159a45ec4de8acb29aa020c4f8839910562a6c65690b58116161a656c87315b22204566862116ae3b3a4f8c30b08060d0c1a289f129ae022cafe8f4c81070c2c20183a3216a650c1a28a390106022c3c091af025e00cc0be827b1e9926f62018881159a21cc56c887f15a645eca6a874b137a0e8c03e8a390f0238324dec881159a21cc56c887f15a645eca6a874b061632b4564862722fa26f45ab8e0ca2fb53544398ad90806161c2c1808b0a0e2d5c51c8ecf22f932b6a6a887315b2100c2d993e11df6141c0458a3916ae0e6454d8cad0c363b3a8bdcacf00ba2b1c565862122f545f61cc8a9aa2f717d4670ce2b19c23bca8bbcaa7247e2a92607c6dd181d45be3af8f5a9ec73d8c570516b8c22458e3ad883c92b30cac1938147052625621b3c3670aed455604d8894a2a7004c4c548f5870e23d28a6c203228733443dd851b0df944f6409880f1c5a2154c47513b8ef61ac48fa5139942e2d7c1018387143e2e7c37b881106ba0d6e67f835a85470a8c178512b8bc613bc41e5117a19639fc33c42958bea156c14a4ba38c5e15846ab84991b0e18cc5d14dff9b0e37fc5b750f98c363a12773cee70df942469b88631212143be3d3950ca1a70bdc9325097804e0b22709c20306fe0bdc05090971c26530a080c08703320402867d44b05524e6a862c833106a1c1c4454bd183062f440634ba3814e2e8c37e86fb0f5643e285cc5bf236d42ce64b9786a13b2bac3048b32a12b0c24ae34fb3874a0c2472990c702ee3eca835c39d1f7135f626087b30e4527de23f858a8083317460f855b266a20f42bb8293028e13e46b4889f0042235c4fb8c1f0ab615dc27c896908ea11a43b68d7d00e6010401f89850e32588a6becc1f0aee13e48c58d7d1125000e001803f2c4626d428b84c6a08b189c30e8aaf009e2a8281dce990cca46dc007500b8b664f842c38e711dde56d432b85a69d1b1e9c7f68627101e3a32804c63121293fc687e93a69fdb50ac67a4fe7a33649527f2c5bd0b0d3f865998621160d3f760dc80509f8b2bbc57c85f915d901464e680511fe53f0e577855915bd3efe5788a9f228648227ded16b009e31ea79dc3e707c205f498d4c7b9e7631ec56d4fb1abfe2ac21b1d01930ee0d8a650cca115d93eae999857b1f5311d458e4fa58a9e0b2279dcc7b1e753e5e56b8f498bfe2b1a7a3d5ff20313d1601b82ee9e4722148054f218c9a16dc2d548e991d2039260ec70718393c3632586909ddf39c466b80352b693b5e1cf90e70a4202ec72483130a6210fc89e49ff9666600c42b4939a65e2ac21b7d2112a6a0f8a0b9c15702e60672046c5b30b0e16cc1b7861b2c322f340288583011a1164bb9436f80fa2b5c1b78935145e24e44e5893116be302c6538ad91ed616cc41a837d15062a6cabc8a9b08462b3c8548a9b159a0bdc98189ff1dab4f54420436f80fa16cc41a837d21d2017c1b78f6b11162b645418ad7149a2a6c5678acd05ee4e4c19583291f120a3c4ff8ed5138e27144e18c5d181620f442d91ad0ed21b0420b88bb12063b5c8768aca9daf27a42f6997f012a003a76ac07d15ae433c33c8d6903163b5421193d49dab16cc41a837d10b628f44a0835f012e02645e685ad112614c422284a09d630bdc54d49ff8bf24f842f3c5e715950dbe56c8fef147a24d456b954d15060ca41f88ab0818316b406085a6824f57e4ced407d80fa14342d98835073a02d2060c1831d6102d62d98ed680fb3bbc75785b30e0a0304b42807d017639c42c1407d910221cc05a93e11df6119c043807d0052141c23d800f024e) (ReplayFast.packedGroup 6 0xdb442683eb2c164f749f88fb1159e415498b85b7269231ec97893812713299c17c8a62a5e34e045228a6b14da4bc45315381949a2a0c6158ac6a69337ec02e5317959e214c5349317011e2b2a98bca4d15064c5c5634dfb90fe20bc418837d06da360c42683eb2c164f743ba93f128fe16cc5678acb15922b443508561150629a455881d92f9e24c4775481594ea5d0c536436d90fe50046c1884d1dfa582c9ee878b27e24e0443f93dd2c1650046fd8815011e4fc41b65255959a49545634815902a21fc41785b70b7a017463d48159b0621fc9ee94011bf61dd4417883106fa62b49f888150b6e3ec405148159b0621fc9ee94010eea582c3a593f1102a41f4567954d1d5f648c56348159b0621fc9ee94011bf63ec43ba883106fa62b4b05954d27e251fc757901b20fa4e249c88903102a28f44a38d8f26926a6a6fdc87f10620df4c56960b27ba50046c1884d1dfa0fac3c5877527e24e046fd539195022ad455d8ab9156e187466a538995462a7c24c90451df14e062c593bd283635aa8c0d3890d864d8a6fdc85304ba3ef4aa693f120fa2054482893b12522b1c0518417149a4d8c8cd861b150e37ec53f40a381462ac2824d18115190db61b68a8320922b629afc86b030a21a29acc0390cc61f245dc480d8f3e20329abca4d185629a29aac2f92b062aca9a7c18510d502f605e800ea69b4b945634b8397062baa9a4c41d2fcd2e961d1834493032e9457f451785a60b1440244eb8a2e09844938981006218dc275533b804a55a2998c00904294cae8ec8eec835f1aac4c281af0df52ebe1868baea65354c4a968e1ea06f2a1c81b8627009e2a5a802c61b0c62401454453258c3a385298ec835106216dc445468b8b7638f472980bb1f661a2c2d54c0f981e4a2292ac5f5159510ee628808308763b72910c00d0d6a674a903c6211c6902ce0599708a3c7102c632510d90e638f26eec7051bb910ee43682d508760e648be87d288770b5441896932ed210ea84fd44b081631949cd505b810a0e5c1a2505980fe003a361c64f0d85405e439886d10d65a4c752c5350cc51b76ae183992e562d4ca7886dd0e193846380972a9a1b189c04b94f6975f0c2c187910d2b552d263588773213d26f63828017175d1fae358905b326d1b0e328803886331b642c540e5965a151c18e80e51a023b345308499096612b406b84670b3a186c90340e59d9a24d456283f105f20ca402f858b08ce478a071c6b113d233cc8648319144901de07180e5007a01da086c10d11fd16565b78a19194e307c037838f0ec61b0c4ca859510264882361c06f071e4e4c3618be9065e052c94b47c38f52632c3ef4451806a26f207bc77501ee2b5a200c30b07cd03de07b87c115b103de3e087751f3e1dcc39787c50f8600e4200845102ee06140be87ed0fd21f9c398879f0e96105c21e929507ce086c18585f312a603dc41888591a1e28f464b815b0fd6362c80a80872f0d03de07b882f049e0ea407d815a849f0e9c00b824e81ef0eac1d6824f01ee056a422c2ff1c211146228842f1561114656b8ad90f3e1d2c20b884510b23434228484582ee06140be879f0e96105c687815b2ee21fac0458f7a880305dc0c287e90fce1e7c3a5841707d65dc43f58401085e103cb95987b107e2ccc65d8b2e88030fac20b8ea5202e100420b88451b162d22200c4010879405e5998b0716262c74556862110be1a7c51d9017130a0bfc17b8ac308022a5280bc5610ab62be48748ae89d4b0fac20b843d08023a9441f8a2f1452325c60588592fb93a965998b07165e2c4c3108b3919492d26a568b1f152e2abc5848aeb0d3e0bdc82c4845882e10fc80d8acd15ae2d24a56884524aa2c7c54b8aaf145e1a7c17b8ea48d031d0c29787468b4b4c74185803704ea0b641f0842d05aa412c3408349068a27a440c85a503ea0a9c35b85b3004e405c02e84de8b4b00dc18589e9103216b40fa82a70d6e169401384df202d1a0618582d900a63f24340531d86164c941a1834529ae0f841f3817d263a00e2992c30b07324ca4a6b82770692206435b800f3256014c1f19325007251347805325806a4c94221532987c20f9c65b817d209600e4992c65d2a6220ac2d5531d80a60544b89812f0b66194c3fa95b6a62f156c615524190d221ac78d9240a61f10b4992530d806a579a735ce6b27094b4658c8a57162e2a9424c8fbb01424d32953cb530b864b444369a210f9614a4793928f254d0c8e4e9899712062f5c191857ca5f34c5c1f152f7b42e264a979cef316314bbe84693b6a2ff45fc9db4cb787ce0f840be8442970b32dc977499d95922b3470a8ad290972b245418a9b170a29321b6cac7255a0db45668a8315962a6c52682f70ab641d44c9899d1c1e24ec79b83eb10961dd43c2907ca5df38ac57a4d5f9abe307c976c9c51c554bae64f8c1f31094b962ad8acaa58f29249638a58a5c72a6c56892b38d4e4aca966caa916424b1e17b930ea577357c52650c380ba430a959c2f71b694ac63108e5e988b16f4b228587236e641a4e0cd01132e31ec4e08c4533394a96a309430a5470c241cc938f0066060410a94a6a533156c9998577290601b4031933aa52b09dcc48527d8f7a107c42c527b8bf2497c7ad50df8d52437a938da8f158149ae0ba815aa4c305d43494c738dca1b8c0f88c72854f)))) (q (q (ReplayFast.packedGroup 6 0x17408986b3002e059c2608abb1506203452985f52575203683a8aca89831c148d78acd00fa01745658c1f138a30b408986b30e0a143400b8167019a17d4541880d14b64b1c715970f0c421302406c1130d661c14286801702ce17d4541880d2e1e4b8a0b3c7051e160e8c84a4113822621fc382807d0d62398c6c988d319f9044e4cd811310fe1c1403e892530ca059a492c6b52d0d059e42989251f721c14089887f00fa01748d7821b001e00dc01982cb0942199cc1296af02cd2496089887f00fa033402e8705235e0df411a8bc70d6a086cc32800f006e00cc16584a10cce16bcc1280972d5e24924cdc11317722aec43f807d00ba1c14286899b10e620c411a8bc70d6a086cc32937493372abc5758b0914c22e0c5938a970bea4aca089d70f10e62b641ce887f041e003c3e88417062a33cc835807d019a451442c8113147521fe38291af133621fc566499b8a1a03341ce801704a65924163907b2b36003a43fca9b0e0a14345dc8d3f10fe2eccaa6807d00ba2fcc0e68bc70d3a29345418acb133641d269fd10915052fceaa68a4d15060a54565416790a6059a5dcc7050a1a005c7854bb380fa2b1a43fc07d0e0a1434afa8abb10fe2b1a55dc705235e2b3243fc07d00ba020c541887f159641d4526487f80fa0174565880d819a130431092f6898321cc56c443ba8a62b8a0b3c0cd1536044c56c8ab1147645145a84113819a2b4c2db8acd0b7629345638c1f12d2231402e8acb0ab641d42fa8a830af23bcc041806d159e2ac426088730876314430d865f0cba2b442ee85df1a7e00e43d0811328a60ab43a9816689832b342fa8ad3240e2b6221dc0cd10e6377421d41cf80ba2b2a0b3c4c12be50336066816710fe073c4068cb10b662b1a406d85d10fe03340e7816727e22b1c2d988332092160a0e7c87f27ba2ac44068acb27e2073c5f98ac910fe033455d81b517662ee49ac8ba90c36355c4948acf0d3e2a0c66ac2f912092ee624c935f08721e7c3e0936320fa43e25d9d2b52cd6460255dd3f1039e2b2424c887f15b243ac83e91c915a112a624c927f1aad033655d84a9019a2b2212eca6f0c6229f2066c80d15962aec066870727e2006412e84a92626335430d887f0c622b645dc87e710912aee0b38ac68953401412ecbf330ba553412e8167039e0334383869f157629ac5278a851cf24a341c584a89577033405a825d0d3e55343838fc08953004c5d9425d82ce033438393f1151a29cc5708aa514ae02d47098af084470dd41b993311f8d059ec2e816704ba073c066870727e221fc5f984a9328e2b240da84991be61e7c434861b1df2088c54682f9157537cea16861b1be64d42254c25d039e4fc466a954d0c362ee4685879f20fa3c145644167901a2b2c2b684a9019a1c1c9f881671e8e39f41cc830929e25454b838ff29cfb2b640b3887f0952415423a8083019a1c1c5348a9b156239f45264f4782ce12a482a8083210215b443f8f471961059e2549055010621fc71e816721032a6c56c8ac915620bfc34f86312c55059e43f84a91c7a033c82a81cf101a0d34ae1901b15b242042fa816715914206577869f093247246288b0ca0ab4fc45674f47ae8e171a6accb9f2e8912a69f88acf019a1c1c53481cf0ada21fc2548d591bee4e026acc4a9039e2034066870727e221fc6ac8f4715b1356657f8aed14de2a2423a8c2b03b2294c5fe95c3139e406c6ac4f4790fe4f747a3416788ea15dc4c98965136a33fc6058be726e246ec0b3932a9e8f03340e7870727e22b243188acf0447355c4d28b9f12ea268464f849908ea1a7c94e8cc309622f5c1119388995318c456444a9819a1c1c9f88839159e29a454d8a8308ea080c1bf84a91e8e32a20e7c80d25ca073c5634adda4ae2b72771ca4f0ab6294a0e7c1cf1dc616cc43f93f11962160cc2e8833209339c41b4884d10323bc4a0d503dac1e2bca771c80d0b23420456441cf901a0334383801927e23b8c2e0900515924c4c2b08cd515fe29bc5448aa10b220dfc0e750058b8221fc71e883319aa186c5e680e90b0d3b8e0668707101a3abc05a8ac89d5f204c407856114de294c81e8aa09bf72a7c2b08aa09b0763ec5754cdd9aae29b266ad3f1159e03343838cd504ba33745418a691536080c1bf8f4730ba2ac266eca83019a1c1c254c943173e229c49f8c9f0d3e29a454d82031b2207641bf822f09522ff266ad3f1159e2b2454d80cd0e0e2034c2e8cdd09321a7c6c88a6f14c6158466a4cdda1022e7c34f954d120107760ee89a4901b21fca3f805c8f732134d04858686db1a7c7e0412d806a00cc3eb40cd9bf621fc417883106da360cb0593dd0e96033409685c30b760e7c56c93f110fe45f49ac880d26bd04b69f8887f07521ee47de85c7025a2a0695a9181036a59aa3dcd3f10b6e097477140cd9bf621fc417836d2c164f749f880cd0b6e2b342dd8acf14d229345418ac715620be466e40cd90fe20c4b05836d1b061dd49f88dfb10a620bc9ee874b019a170c1cf98d12a9a1ee4757808f18f51ee682486a1000e2af2066d05510fe20c41be884d07d6582c1b68d830eea4fc46fd882f27ba1d2c06685c726922b3c1be8c7b25e21a84bbe938926aa2a145408a47200a11d418283070d8a273c6058cff10be51c45f391650f722d3282ac8531bf621fc418837d105e) (ReplayFast.packedGroup 6 0x3963bd92b501ca2b5c3a59a8681cb013c3bd877301024ad43a586b101ca2cac5968b29157e2a4404794e1000e4b8c514870521f2302cb8e95e123ce33aa072c08125120394086805d15a9043602799cf0b8216d45988b111d1a2bda072c0e5009e1dec3b98081256a1d2c02e819515ce2cbc5988ac116225ddc5498a5d0f4e182403783f11cc252b469e86450c36105c555837d28b6687a072c77b0ee6020495a92890e964b8c0908ad501ca35dc8fe40e5809e04345628b33162a2bec54b94e101ca28ba086c04f0d0a04340d84121a56a4b8c027877b0ee6020401b8ad50942053c7e7812116661a16589972130062be485399fa82434ad497192890bda048400791e70212013c040874b0362043454b8fb124b906c65628ab91d1a2ad20a7c5b31df6402c8f5992c821b1e9c0868a3b147e31745028da91c9d043642b8b510c3617b48fe81211e0e479c00740818ef6013c95a877f25121dcc3a58b35029e2e9ccab999715a64c2c0868039055a02045498b2f16622b0457b8a5d29c21e9c24c8a2f145234047108c0b281e283437e8cf51e7223dc0d8915481032e9c3bd930b25124ad4971871f001e048404085ed0b0e1a1420789b08e3f1dfc5d39997021a00e498587730ef64a2495a8b35029e655c5698067009e1d2c67981bd002e0c4c38f83ad1a591c7ec0e831305ea605c80f881d14562864b558c5d0f4e1c7c3ff913914cd4c2e95a8ba725ef4b8c3588e990cca003a5d3c77315a62cd456a877b256a4a2407688a315ae1e9c09b874b107e4bdc559881d1722287c50b8e57140a302c3ef87e1174e216297bc74b107a1e9c90f92f709e653fa97bc7a7026e1d2c5b9881d143e285c5028c0b0fbe490c6c1c857200221624a2cab315ca2bac6c18a9d05fe25120a7cb35009e4a243be877b0ee61904ccb85ed029e221cacb52f183ca658a38fc67b14fe1c7c53152e389ba11fcd224b358efe2cd4622805c966b4a2459a92e300ba4b960458fe4966b1dfc3be8b351fca0172971d2890bda186c32091e700ba655c7f2805f256a013c3bd87730e962b6454195e11f6234fc51e8939128262a295ad28902464ad295dc77b15ad4ad62f884dd25674fb46794da5909e1bac1f58da4a56318848a5456f901e20f42b786c4a347163c336861d23465c726c8c81706ee07149c740d1942e034460591d89153208c1c3c387143e285c89c8b9f16be33fcaa08d910152203c40888a923263e3c463529d8286052c33c527f85ee41827d9c0bb073e0064a8a8fb32ea5495e04b94c2a3e712642b08a06a3931a5434d864f0aa537962b08de4a3771a9c8e451a3809e2c0a8c0c08930d9450e9059142a2eb17e49585143941e4ef43a050e385ee1a7c1bf90e2a283080c48b893f13ba28ec1169303301e450cba4513b809e21ec58185f9161d04ee2ef85dd027611245b3410381760e7c188801906ea0414081984b010e0672884c5c1187e161c04387b6927b17d449e50f980fa4422718c05d106a30fc02788331fe21c044454db78f261c325c3d175162927ce2d98c1c8f27017461f879313e6039c0278c3f274e33dc5c393e1184132166e790f91b712e1ebc48b8693e7017464283a7074627cc6db8fe493e730fc0278c85073a017488489f2990b30fc02e9789009e44ec67b910918422e1e8a08b87147a38846428e8d163132168a28e9093e7013c61f8c2119ee5e248a08627170e28f468089f30b82160c2338c8493e738c4b0d89f2a2832c9ca7d8b2ca27701742de8834a213222c87450f98c361234b0c50558b664312822d1a30d9934fe69f8a9a9e0f2a8c8228a9e9b6f68fc9d34c3f987e0172669c159054a0d042064c3f987e3c1c44080cd009e2b4c5688ad9159a36dccbc8efb19a536de61f8f07019a013c56c8881159a2b4456993e119a530fe066804f1e9e22045698ad115b22b3461f8cd39592334c6db4c3f95a203345698083150601f42d993e11df629a4d20805f010e415487c8acf1536076461f8e8ea1f30e7c75f90819d6e20d282ac48118ca57ea7a7c05d228e21342e095f91e9e45023e9c3e705b209ea02bc31108622f9443585352d261f4cae682cf22b60fa42038057025d3dbe5018a0512823dbc82a4ff395060bdc7f9507b85a2086282ac999139215e433f805f262941260668ad2a00b1c0476d4ff394d24b545684c2b8c9621a225cc2dd09724462492c7051249297e52f8c2b15d13f5625b99369f8f37cc7a3c5290d2139f66f98e7982ee1a524f9c9f314c139664cd8e55949a2a0c1c58a6898572a5453d8c2b163937ce34a933b0335364e2508c258a4a1a425f9c82f261620ca5e3c65d2af52ece72a93349707362c55dc99713734aec563499b958e29345418c251595234e3a791d290ff1f2ccc9480dacb21a52260c5f5240d059e08980cd0d621dec0b384c100ba20348528873104e220443f877b0d6225fc89d8e590e8121fe2d385ad03063f54333852d0e8120360b386b1019a31444398827137233cc73d85a70b5a0c3c9e844c18ef603348528cf310e64f84358847f1ce201640078313038e03143a38743006668aa0b3c1131cc6059c26085b319e61fae0de990e89831ac43bd86e31cc633f4c0f808323e5059e35884c082271c1408986b302ce13063bd8e630dc611f422d87ea82cf01f4563807d00ba4b94382850d00fa)) (q (ReplayFast.packedGroup 6 0x24099465f801204ba062c0090189031e00480c680ff01fc32f865d196a1bb203fc07f0da61bb63e893d31cf51b4e21c8cb480ff00dc03d97a1061262ec03f466594de17fc53542419f2e2b2a03fc07b002e00dc01a81fd2f420c241ba965d0b5616bc218848d271e07bc1a1807f1e822f2c413824080ff0c240f7834307d65e840079a9700fe017c02785cd213e455c2098483223e1a747a18b0515ce2cbca30933480f70c248fa80bb29ea10e421b965d0cca085403d800e8c8b079431fc017049517f6325888e8afb156c2fe84711a3513de9458155101911b69a38da882af00dc019866306b10486040877b0ee61d2c057812101222b5c5698ad90f4e2b2c5648f970c62397a048c7730ef602040728091015e04840ab87052b4221ec4c385c32e1e103e69f899a82431dec0908ad685bb3f844ff412181221c14286874b0ef6020407280af02422b1c5418acb159a156c7ad8b83145d048604885b70ee611b467940af81221c14040877d0ee61ac4057850d0b66160c835847f1ce2048487c928b1dde56d4326961882432064954849c815f024448780910e0a0394040877f25121dec3b9874b05ba16f4622858716fe41acad0805f02b24a5469f812115b224e431f80af0ac22a1a16ec0810ef61dcc5698acd15922b2c2b0861d1aae34044e381959bde03f62fc8ad6815f2b248de996c81231dec56b86b10ee64a240408091015e0b740ca8ebf01fa03943bf874b09ee31142be840e89ef605c27b8631151219ec55b440f801216f4945840f1dae5864b2181550a4a19122bec0af0d621dcc75f80fd01ca1d2c30d84f7b3663d5c85841958ee61dec04882dd01fa1d2c445819515a62b248468f771599103e2d985830db620d216ec77b15ae03945418ac70ee603f405780810e961ac456585ff286228c45148a05181619ec56982dd1d7e299a16ec7a7069a1f8416e87150cf6343c9a28856862b017c99940fd81222b62057c09115b21dec048874b0ee60204072808f015e2b5c7d88ad3082e2b2c3d38a691536080c8ba8acd01fa2b249db84991ccd03f63bf90ab1ea23112057cad9211a2a0c5348a9b05ee0dfc369408f95a6023c07e8ad715b22b2c3d38ac714d22a6c7cb9431040602bc51784a7350103f656b8a8315b21e9c5658ac714d22a6c9a68f972862108c17b820306fe397caa380af145e1aac3549001132e250444a857d007a530a048c31501221dec04080fd09ee039494481370ee61d2c358881905ea4d3420745758ab62b1a207cd8b081e2b5c5668ad300322b2c5418ac714d22a6c7ad837f0406151c51795471ede1f944cb86ab0d520b7ca41918b16cd103e56b8d8b159a2b2c5418f5b199226e21b4cf170b4d0c5604080fd09ee1dcc1b485bb0d62206417a877b0dd9024618a877b010203f427b80e525121ac41b493290b7620ac75f9515081e02421b4c4f701fa02043bd877302ad0c563bd808101fa13dc3b9815726521dec04080fd09ee039494486b11d7e20648f5840f062a003c1b490c910523ecc048c09122f600cc21c80c320a10da636d8459106a0da42d644f78d6215d427b88190b660c4c4b944f7933a15d407e80e50efe1ac475f881923d60c54007847f2192209c27b87cb0e5e129484444f789ee21ac26c9584933b15d4358881923d625ce2c18315144918fe544932f156d15d6040877d0d6215d440c85b30b0639c423f8059001e12740e3959d049a1d222bad28901ca15d42e099ce8aeb15d456440c9a82203222baca83149a29a47098a9a81fb0394944877d0ee621ec4a2810d01fa4da42de83a903324722086d52d0872473207ec87b25121df43b980fd0332170c8e440fd81ca251420b887b261216dc2ba40e58efe03946798309061a03f40868bd3128a202c20b8c450aeb214c7de87fe820f34046ab8ac881fb33cc185830901ca1dfc94486b1020e0e8c78581ef137a3ee46ee8705177203f407880f90696243c3738153303e13dc187c7cd0f9618fc01c410799e60c34187800f2512041c04589f6820f02043bd877312e6006408381579592362c5638acb159a18744ce4107874a4a2404285bb0aea041c0ab8c0e92e71dec0408cf305ea1dcc376c74b15a6362c5658ad7149a2b1c5668a690ab65b542a391d30026551c51786ed12e52a4e5268a69070a2a6a4d8c05f138234224c3c87b128a10d421991cc928b21ec436886b0f9a1b0a3ffcac9149a29a49198a9a8e3f265c51798b08d0b3a64b0246458d2620ac34b41b1a8622b1a072cea901ca4a243bd877303620c241cc8b8d1a0e16f4445883083632b643a58fb125ca222c0ca977b15a628fc3d38a050fe506562d990e90db6160a0a7d365159103963bd80810ee61d2c07283091f62023e56c8ad7011e3d24565410d874626f42e18fb881cb1dec04087730e961ac4a9d80e51a0e54ec072931d021a04865958b3315f24024583410daa760394418888b106a170c98e8e7b1f622b644c3810d011d03961be83991f622b6456b808f01ca04362ff8aca81cb4a344a2408fa11a343a040c04f256a0204072810d25ee023a086c0e50d6239ec086804f01ca1dec3b98081256a1d2c35892f71d321994007945b0c36048440e8b2916622c4457386091c69048650c8a1718ba302c41e95e1213a2c52086c04f0ef61dcc95a8b33165e638c59998031975) (q (ReplayFast.packedGroup 6 0x60242a1830b10321a74a16454390a63ef4436861b1aae26945cf89a1183e24a4c04854330ea61cc96395f518e211d4968454390a63ef46ab89a1183e24a4c04804f1bb24b349638d610bfe3284acf8b0089c70c4466695cc83e74c244a288530b6e16f47de85c310f6013c558866503e6138c2a18d1914be2a3cbae8a851bca291a52fc2f91a321264a9c8f11185217fcb878a5e9a332a2417c8d189e232b8cd4c8a849bcb29ec4ee45439562214c7de804f2a9a150cb748c229a335ba45804c2996022b8c52c8a8f14ea0e2c96d4b2b8bfe30a2271c1f30cca2ac4984894510a616dc2de8fbd0b8621ec02784e30a86355c30d886f0f3e308c59589dd1f75308e52c8e89154d2cae4628c1f0d4e1d3c505872505fe0c1412d8aa114922a7454ac5ff2531150e4d28b9f1f7626945cf89a118ba307c5808ae314b217fc24c81af25320fcc3b3884289c74c240f98665128a214c2db85bd1f7a170c43d804f294e5cac1cc8309123607f404b8cdf047206e495182152b320b4cc95886f068a186c1f58599158e26844d28c5d173e2dc499a8b0083e719943ec8ab12612251442985b70b7a3ef40f99873164a27744f18a0b093224a417c82ff0b362a54a3b8aac83e74c2433287d9128a214c2db85bd1f7a170c43d8ac510da186c361864f05a621341f581f31aae60244d08c9f09c634642a144e3aa9a37644c286a733ed07ce426884905520fac252886d0c361f6456296930f3e2ac44298fbd009e529c5ac8ef123ce5c3c27181f31caa2cac4168dd918460be4ae680970b32206496e89a09847205c17a86e708ce308c52c8de514a5308e6118ec315c5376654786a7278d2cae418837306f21b6c33480588ccb2ac43328b2a985311d43aa969518523f6a595c04f160616f4572894516424c242db887b0d4e37647888b2b2f1217fcc614f11958a21b43cf942e9bb3251459086a72612170c52d804f160616f457288530b6e3ef443d8dd9141629ec17c8b2b1a322a426ecc9a113ba355c30d8dd910dd29ee2ff8c1f18ba282c182929907e61d744214665928a19945684a5f962e46b4a6c4665819a4c242db85bd0b8621ec0278fc126164c24353866d10f616dc2de85c3128a3f04332821d019a2ac44298fbd009e29ec3808f1114be529c184891b1fba53c252fca5f15122a1454691ad0bfe5362788c6a7043a0c7417c97cf14be26144e7948b15fe3c4452b4a7b90f620c2332c0cd15624c242e188530b6e16f47de887b009e4c2c79c80cd14f629ac5228665261e5f3cb7d530f94c620c4a7894a70612246c3808fdca6170df41cc899a9f831a9c4298fbd1f824c2c558954d05fe2f2c532530b920a24a46ab861b10de1e7c7824fc1956208743538a9b05fe3f02608c87b33f23042984c5b71591455683e9ab1163e45545854f1180263c4297bcc9f25cb5e043624f1193ba3c4241bc8850b7a20da95ac10315354aa63d88fec820717041cf9069106a21e4442907d0e0e0bcc9548ad1159a2b643d880071fda2ac40818ac8a5531704aad8a8b2ace2a5c7f68103150d4a762b08633013e1662946c64d2a3d0afe37d82bf0de949761cb928493c321e4cfc8bc713c13536012854f231d023638389f31a9a0232919c2f703b2438c8a051fd86ae26128fac61d0bf2286450b8a2118ba33fc4e58841052625a42b08599253a19e44c285df02c2011c6b483bd2ce93e4e3ae8dcf21e6440c6dc4f378c0a3e4a637c2f718de3cda0cbc87d1e361b0c4344105832e04128e6c8051f5e1f5a8bdc5ff008135561808d54a2eb18eca4351559fda2bc288fd1ad15ad4426361886e981b303462750f9a1f205ec32f50f9b38e05ec09750c999a21eec9904c5f903a317ca4250c58b722d02853c38305ee4c0a84ec7bb17fd416e34f8c9f18ba26146449051863e20fa814c16d10b5407e1cc830906e62f840c09598a02f0604063500b8b8252ca640c639190140065c488111c593c46a508f109f6716ec7d94fe18bea4c927bbc10d12892f7e3808bde9edf5f5c7384d119b9e28f46808e210b3a344464c4f57a12a6a5c72e8f438d665f627a0c5f91c053ce643c94009c07187470193849e2312642b089711342166c317809f1315088e7e78eb504453c1e1ce90c49dd321ec3434ed78b8220d274cc5c1339e30fc88485830b0e678c5ab8cd301ce398c90546f190221bc41b04e67936633ca675c1d319d63ab2727c94f295536de2a38da90fca517415a8f029afb53d4645821124a134f63098d2d80da354261cc821143231743089797187134ae98099ee9a1f18b49a986789a1318b4a274041983e01049994d0785fa01a41954ceb901e204c8144cc990ee0434a968c118d8621b2607d28918e52ee62d88ca30c8260dcbef4ba78b7e161c8db98d6971b154c29286490b4d2e0e7f185d310792cd630d85a6958b21cc43548e991d215e202bc04f00ad1276027849c958326ccb3d47c38d3e1f0a55fc0cd202d2ade18e8f1083c31f140f04a259366646240dc81b097517260bf85c893ff4f3cd6149bd9b6e019a492c00d124926763538d7c92e7304459c480d862634aa3e8c1251dd11bb6184905a8da7013c9d6413386224c3a08fc30923e9003e08f800e824b0494007407980f2003a02cc059001d014e029800e807700ec007400b801604ca097c00b025d04d600581348013) (ReplayFast.packedGroup 6 0x1a2c3ac4829848252b23acc05d1d522b5c34dc241199d167e02e808f0b6e345c4408ad30146167cc9d8b33163e0154584869f0bfe3522047c08f0d362204343469b811e07ce051953c811f2b4c2db8d6703e65204047454982b20f92047c5b7235e028c4d1808f0c826ad2047c549011e1d2c34d86b12159152656b80e315b22b2c568910f15363b3c7f989dd0ba2508a0f9c5b71ace00642a488290b22025c05d80a315b22a0c8468a691536080c1bf82f706c207cc4a1861b173e461c808469bb3622b5a2c8cd210b5515262db8d6715a6028c41995c306fa152465185ab1e4216b4b54861b0c9225fc66b84a1001a164434d819901ea04bc993886f0dd22df44d382a510a2023c4d198b907ca2b5c56c914b2b22626c20b874f147a0bdc3ac8a7490df1d2c632808e8b23154c282802716f915262db883301de152430d86948a932a0c05185b71ace570c04b883306fa2a6c17b8ad903e742c451e8941333e0d82051c87b03e620cc2a480a3189203bc43740a38b222b24051887b0a92570cab881f32b421c140278acb14d22a6c54182f723e516462c88ad0928b181445d4591814621ec2a495c303e6261c4a280910d6245f4bbc859090df192c34a480b918a175c7f14549814607cc43d8bdf0a92261c4a28f7701221ac4bf597790d8639f22a4c0a303e621ec5ef85490c96202c4b8886f2d263f1a4b8c64b014607cc43d8bdf251a40446128df2901707cc43d95c08a935bcc05181f32b421c1443d8bdf009e2b4c5658ac915a2293453487a1093215840098e8512fa186ca68436d8f56338a051c54910f607cc41983a32b4232c45e9880b01462b3c38687c90f8e1fc436180390d3205dc608836d153516463618e790071152605181f310f656842a4886d05aa16443e387f113da00e22c8c87b03e6028c7748f471cf9152643d81f31016028c30d86510d861f343e48ee912e2376443d81f310665684386839d1dd241f440580a30f3e2b3c4c4980908ea15242c8498990f607cc41995a10e1a0e74774907d1016028c3cf8acf231a5e2464a85918d8a44b44e78bd90b2125c60278c7b0b0e160cac996a32391164617b8e91153d15263a588492f11028e43d8c2b0145144ec6684a081472b3c4b8887b03e6164465880a3155a013c54f8bd3149220cc1d18a65002637ecad089e3156219b438688690fb21a7c24c861b1df2165c7428307060a26844d28c9f12ea4f5c6ce84b3112a144c4c485488147013c43d81f30b2232c44b88bd31bf620cc1d189e3158a314420b80a292e3164443d81f310660e8c6588bd313c62b3c1b6cab105fe0db22c8ca83159e21ec0f995a1140e25c44f1804f146a1c1c343886f0c96164434f8a9b149a24144948e89159121be43797eb1cf928d6567887b03e620cc1be95a1140e25c44f1870d075228d4027887b13c62b2c0f988330ab61584564864b1892169cd3680e919ae16245634a358d3e1c340668ad71562383c49889fb14d1281e4b8887b03e6013c7bb95a110660e74503843710de186c3258ac91596158483e908e940f1b0c884843900721a442a6870c92e321ec4f189712a99278e435886908661b0a4b8c87b0dbb21a4d3586c28ccb59849af9a6b0071138eafc858d01ea2f12051ca93014509f634f8475185e33520f9c5b7159207cc43d827d086e1b0c33280cd09c65c3c1ce92a71061138e0f9827d086e1b0c43d866510d21e7c0668f7709c62ac442985b70b7a3ef436e96f3353a3c12332c1f304fa10dc21c80390d8621ec7bb84e30b6e16f42e1957b1562214c7de804f158e2b5c8018a4d159629ec568427d953612642db88530b7a3ef42e1827d1af2293213ec1f304fa16dc2de88531f7a170c20b887b1352251c5268f910ffe3774541427d959e16dc2718ab10b7a170c027866d0cca03344b88c1f04fa2a745508aad08ea48a213ec66d0b6e16f42e184e3156219944b8869f10a63ef417f89e3146a09f24b8c0cd0fb2214c7de804f12e226844ee8d570c36342c6118d570d3e12642cd82bf17de32840b788c7131622cc5038a9d16562ab2503c49905fe281c6bc8014946b342c30d8d568ccb16dc2e185bd10a63ef42718ab10cca21ec34f8a3514be0bfc4c284e3156221ec2db85bd0b86214c7de8665146a355c30d89dd1d29297e34f8a9d149211d424c859b14be25c44ee84ad09623a4406987db1b81297e34f8c9f130a3b048bb954d18a22ab251ac69f0b7a26844d28c9f12ea2e7c4f18a9d08ea126474884ad0fb61b124f1c9a109c62ac442985b70b7a3ef4cc24665955228d434f82ff24c9138e4c389e309c607cc21a8433007221ec36188690f8e1e7c294843110a616dc2de8fbd0b86013c33292d114be2d4c793928f0d2d297e57497891f5255424f1c4e31c662b5a332c5b70b7a19b45768adb15e62a7c57c808316a638cc543874b1a6e0bdc5c744e383e610d4219803910f61b0c43487c7130e10c442985b70b7a3ef42e1804f09c619944ee89e318ba24a451a8a5f15da2b6ca1b8af294bf317451a88c518461d3c7f18a350932166c65085d31ce928d6baa8af48ccb07cc21a8433007221ec36188690f8e261c2db97fa8a8728d457144e3aff660244ee89e318ba24a46ab8aed15e650dc57a41f38b6e16f42e1887b128a4c240f9886b182221b43cf96930c361b0c32782cf09c6))))) (q (q (q (ReplayFast.packedGroup 6 0x53843a58f05047a2b54790884109f6013c56589850d5e2b445a488390482193c361952d1e5236b2357c6af0eba2752790c7c11e23282c5684f0598ba0fc442085eb10fa013c4a6883905f2090456585610bb22b241e2864b0b62312c20b8f0d0d2a47a42a6817518753ba634f8af09d2b15845644e4d8d6262924eac94d21c21c6c4ea4afd8bb243b40d391dc8bd7013c62e83f1107217ac57e80fd108136b67ac88e296931d1412b8e4d0785275682e83c88bd731741f88c0115990e2e148964f00c908f60f08c5d07e220e456c80ed1082028c07e8acc83c308f474a81e10b7a329c62e83f1063a2b4ca708f7d0ebe1d2c5688acf236e1ac41c5867b0e0a41ac3728d3f03ca32821c5c31d17ba073437287050bd508f674a81e1047a098c567423d83c23a5444285bd194e0fc417c823d14d227ec1c5837f20da2a6a11ec8850b7a0c7411e94011a7e4812131c5bd17bd07865668ee9129a31741f8883905f23e54a7088410e9613ec0f086bd04c6073414889d5169222fc4868007043a077c07e81a7238a5a7a131cee903c20fc474a8ca705f23bac196805f04c61c041be8c57063a162c2c3847f0b8234fc56489b30c4e344624c8d1084c73ba40f08e9507e20be435e8c5d1082538427d8f950fb225349e691cb083a2b44917847f1cce2a6a0f0cacf18ba0fc46008acb18ba53848d683f10e963ba474a8ca705f20ecc5138263065a017c2c58efb01ce121490581e12f7200940138dad0be223fc29a948904f22452131cc5d29c21d2c1f88841144e42a438984fb1f2a30044a682f903a61b0445f889f124e23c496f81090bda186c7828a9b23d600ec08c802b0842098c9434f05883a413c943804d1e0939de1c08e769dd33174774994d15a53c161dc8eef80560462774cc5d107253843a583f110823a541d98acd15a62b3c07e8f7d02562b4274ac05d15963a545634ec1839a2d2274acc5d07e24cd2745c8350b0e0df47b24e8980be0cb40e691490dd61ac4cbc40658d820192742c44b22c139f63028c609cf30c24a7a934b218d39be7e497d89c1360bc88285f086430c84d18453f8a7e187c33b4dfb87de4b7a6f9c54718093796d2c98609bb33174a424dad91fe198c2f44c05903a30143f24d9d8d4a31ae1828e0e8f4b14fc3d28c6a9b1b307c6c68f809737205c17a8b9a823b056408e84dd30c131c600686b918e136663ad8f928fd70a94888412b8d6245240958d990fd620626ccc5b30d624524c9b812b156213540278d991b5a2b6433d8a8303e207a46ce4dad83ca07b46cec0291f0e17b26ccc6b1229264dc26d804f1f9e4e94a2b4d37af5e17c4d168a348c172b248de860a9a43496c42b49819302295c552933915e12c1e61089810c6236b45834d19aa9a663a68bca931f6229a454d908d21451a268b78689145d338e23f92b2999f161c2c1808716ae3662666d17b1341331e0748e708b3f16ccb0c85ad0306167a651d0e313b93286c6b8586992b0a6c3a24c7982fa197a638c7430e8e14bc26f4c49a28e0172617d8c507c130a61d18fb8813f027c04d8b4c984b08aca8289a097272bbc5518afd15162e4c52a4c23873e3b5a608d7d906892f4e0378dc0978b21cc41742df85be1d9c6d344e38b7a2204419926f109a138c8c64b958bea4bca5c9c56107020bdca0a44a9960612a457a40fd81fa2b2a254c56109512e3e4be86d10b112cfe59f8b2c96730c447e48ebf23d6610cbd781330be24a4c01c958f1d8d2cae5548e51154d2c262db90110b5a1934c664b0195962b4c5808ad90a8e43ba580c5b7159929ee82c9860946b28d416c8a5f8bda17c42968038946b04a45ca4a078f464ff24fbcf6b06dd105620a8e7492e325c41a342b58fbe1f9414482b5112d278e30e86271c5d113617c881d1432329c62e856d1cde53847be921d0e961d7c3b28ad1159e1ac422681490c0a0cb45c98aca889b2b3c56886b105f2207450b8cff143e25d450c894d194e35a445d891f11aa242c4fb89ed13c6158c226908293ef2b3c17c881d1432329c194832d071a07340ef91490356421456549ed80ea000466349e385f20e3c7458327112607340d59149257e2b2a226c491089a3a8406984b093474db49ca49898f5a18d4652480d86fa502494591b716722034c6b47f786121fda4c3cad315b229a43d38a9b1f62428a4b8c9f7279d250e4a18c650116102c2c586e108fe5a724a1c971128631e44bec6b51e8525c62c589438902631a43dc47f0dd10c6618594d518ca1e3c045984d06322062437c61d20de4d82428c5f92f4520a6013878f2a3910ce434886b08663c5a3acc6c32ac51b268598a3c8d171accbeb41f383e6023c2db868b202216b432686c92b6a3bea364c5b730b243a2345c5b7106643a477d9857011e3bbc2db85828b3f56d4c6684850b1116469f985a483e722040f9408f8b6e023ca04808f0d9216dc68b8881074a2b4c051859f1ace5ac400c805d0d161d6456c8ad70d361ac42c8882903d207c436f9a590052134c232848d0f4e677c51e8e211c121bf2414cad3011e16dc68b88810b3e359cb58805d00321a2c05187591f622b6456b869b024220a41d286b106861ba49e7981f16861164cb890110c921f52414c3eb082607c488d829b303e1d143cf88288eb30e9405d891b29ea4c34924468b8b6e359c68b888115a6) (ReplayFast.packedGroup 6 0x25f42c5444d853a2dfa1f8c01f186d0e4e2e090e71ca605e415743819cc61dec371993709fe631a173c6390c6a2bb2170c2b305c10ad635882e684fb01bc13e41ed8dca07960f281ed1889042e14482b505c224ac2448f03098e042c31185e0865b1c147ab42bb8c361442143c4dd27d9046624c80a107022d7c67f94c31af23a84b0d94c525b10136cab8794808702842b08dfe807f125c661401f889a2b6462e801f043a00fca42804c803f33b462e83f11082329c18e97652046001c00f8042807f33b462e83f1047a2104a70874b007e253465382f907660874026860f027e32bc30283c523ba0df41c78f591596105c0d38a4d158e2b3403385bf0a422b2415d832d159d013662e94e107e2210427d803f0522253417c889f071623c44c2811908420a1c02680011199046662e83f1108200fc4a692872ec6069c2ec804d807e3174a70829107e2210427d88bf124e22ec485889f11e2253417c81df1b0a4b7c0268119005605a4357432d9d12161a15dc291129a31746c286c125be261449385650ac62272032c21d234d010e65782f9007e31741f8884129c213ec1c58985052219b465383290ae20a1c30a401f807e3174a70829107e2210427d801f129a329c17c82bb10360e34bb18329195e4f34032857100850a1e01f8c5d29c20a441f8884109f620344a240d5b38e16ba021c5d90c2900fe17c8043003e31741f8884129c213ec653832d01aa1af40a4803f13a9019662e94e1047a253417c898509761c6c943403f994e0be41f8832d18ba21040a494e11dd6113411e894d050e472c1e48169007e01942ff89f5023223bc4a4889b166210741c9489b994e0be41f8832d18ba21040a4894d29c20a1c1e4803f239605a403285ff023223b44fa875d00861d2c775844d063a0e0c81196cd149a15b441c889b15b20904bf891c11a062b2244dc6090ada105c41c8b151b162c3451391c113665744681999480cb329c17c83f1065a253462e94e1050e0f24084804301aa1d2c032805f1dd60c746768383071e2614811869d15362b1c38186e50dc6079423f89b330c236c4526439389760e4a021c0d5194e0be41f8832d18ba21040a494e11dd608f44a683b30ae2010c44d875d050e472c1e481690bb2046447788d500ea0e3c1c08b2315ce2c1455586b125c6471a44dc0430ae2052427d889f11ae226a0f3d7d730c1035665382f907e20cb462e884102923bac11e80d50ae2010c0f3889b80ea0e3c56a41e798ba0fc442094e109f611344a682f911a2235c475889f21520a1c8e58b1f079210842ec811881ab329c17c83f1065a3174420814929c213ec775823d130a03541c7806116364abcb1b40d585f2261462e94e1235a1c4c65383f1065a21040a484fb003e11344a680d5163e4f3414391cb079200fc35586a91136227447888d7124e079c99a807481ab31741f888410292538427d894d05f242a4756889f117e23c446b892713da4b7c2ff8bdc80cb2b4c00fc44d047a25346538c5d07e20be4a7088411efa487427d8afd0ada36b42e78605003e3bac196805f16e6227c45f88d7124e27b41c780d5166240545a48af70ac208a48e08ba0803f36b44a68c5d07e211343ec8f7d243a2104a7084fb0c0a22fc4938f050bb2243417c898500ca007c56c4dad95fa15b462e83f1089a2104a7084fb243a329c18e8eef1b5a08741c691a7195e19b430a4dad9dde36b462e94e10ebe0fc4420921d1efa25347a14f218d624522777c3b3063a20e462e823d0fb253843a5875f07e2210457e856d09f648747be894d194e0be4582966f1636289c35880670dca0734775832d0292227c45f88d7124e27b41c091c715552bf662e823d1e4211343ec8ae70d7e247c475948516622bf41f8884129c2253465382f9003e3bbc196857100d22f744c281e707893c8657e8c5d089a1f64a70875f243a0fc47be8841129a36b47908aeb003e3d0e777813f23ba3c140d3932312453bbe62e94e10ebe0fc442084fb243a3df44a682f9113e22fc1c588f1121a249c4c281df1e0a01347774f219b5a3174a70875f07e2210427d921d1efa253465382f9290a1afc45f88eb123e24347828bdd06520e340ef80011ddf069ccdc4bdd98ba52141f8884129c2253417c857100d2261408c816917b936b662e83f11082538427d921d1efa253465382f91dd60cb41c78149113e22fc45d88d7124e27b42b8806926ba26120f3c41f0842442c0f34bdda50e5d8c777910a95fb31741f8823d089a1f6442094e109f648747be894d194e0be42e793350c0a4854575889f117e22ec46b8927003e2034775832d071e27b2406cc5d07e2210430294e109f6253417c8afd1b59113662e83f11072013c420844d04811abe1dc9286889b1abc5698c5d07e21abc4208ca7009e17ac676844d195e538427d8bdd052222fc493894d1efa2034782c3f105f20f148ee82b90771203662e86af29c2329c02785eb19da11345ee829107e2210465782f909f615b433686150bb226140d586a920b911361f8884129c220e418e9023071e2b4c1208a4d0ebe16fc567880d089a2b226d6c38b130933b611e8ad496934a2c90a49d594164f32357cf0518ba0fc442094e109f61d2c2f5887d009e253417c8acb130a1a7479086af15a21d0c12b89d519da0f0a4eac2f907e225342f5887d18ba)) (q (ReplayFast.packedGroup 6 0x7646195119825e014a129c251053e094a88bc69f23ad3b5e1cc8885195e55c4a784c1983b20bdc1bf83271832329c3b5914096032c04c2d4e71a7c23bec7389143141e65ea1d3c3a71dad44465b9836ca21f56bc42c50b388be42ca3ccc705124a0e8c0f78c2921de005c07c94e32d120d2c9e791d50dce0aa423e80e50f3144263588705015e1b8c23f98a69f6716ec835801907263eca69ac9a71a6943be0f787050746094412a82c5275636ac4db50e3858e350285bc43133b258a40c1817f2a6542ce24f9726a15b19a49f650a3806e00cc331507faea25c6a712c38520e238942294e11a31e066ca3e8886939312648dd496f90f23842254d1a3095117be30d85ef20350b7688c896f12ea302c4e4950705b941be7e68e6e995f16f44428cb086270c4c657503793665f5c9c75017afb24a8cacc4eb39d6639c25e1c30b17864fcc9cf5003ae3e131a64acc952b4d31a66349792841b1d341064fcf9f9e11fc9f04fdd81462afc43980cd1eee54ac9af4fcfa7c2479c7b74fc7a426224a7e0d29d1e053c860408f209f771ac46074fa983c661e27c9c30924b93e461d0968281b710c406d8cbe9f03673c5ab4f7d88fe4fb27bbc663007261c4436497181120e840f789709e8b0b24a738f450aa137462408dd09ecb3c2c7abc703072a3d5a786c5b11e19326e1079a2e927f1ac4c9b86e88e4f334c3744515810e056a276c6b90e8d0d4673d907706f60e5410a4225844a1a9c3d3872710ae28f451d8e21118a1bd428a8fe2844b32e46f38c9b127e51440b888c712222d2c3d38fe328a613b45178a311c42325c5028da3103e1f841a881ad044a082a276c83f107a052c14284ed16e524fe35387a71eca28fc91c82b3057224fccf24f658f4e28145cf87e10562368a7a3c7a7143e285c5028c0b05661f82743c6b30d6a6952704c3111d0e00e26e8c7870dd535e60ea83f7274123fe9f982d88c2b052c30a411d806604a408e800d1e8e23fc1858ebb030a17cc231881891ff3d1c08e800d025223fc704858291ff5e2c6e885c111fe3d1c08e80351dfe162c6bc8023296537466e88f47823a137447f4dd1823a003409480331ba20c44743c42f1d75374602781291ba23a1c56a4f43a3fe2b62795c0f301d2162208ec1290bda3cac9f681850306047447f4f2ba7da5e2c0c2812907d267443e84d85965e361458d411d82520f8c90884d5049204740144d79801a00cc13d88ff0b164adc26895f92a693466b8192b30fa132f623f92b32d3d31ee13b9a1a96a302fcc304b058eba1d6c6b44a0196222bdcb7e861d009e2c1249fd1a1140117962f285e121da17ec45d46ad942e33fc50f8b9f3422166a0d5c5f903562a0a03ac56d0b8201d452a4353a1c624fa0d5c2f70ac22fac05086ad16a242444d0869f0f4e31744b488cc80eb17e403a89a11a0231744e38a3d108221448f8407585ee17e45a8856122ca2f9c9b08d7500ea28ec5208c5d13963e5442890d5226501d605382f7197a47644f68353118e24d446a88990356466419583f900e927b64e389ec96a31584a098985120610944d089c514761ab44f64aed92d231746c58e75107a21042ef85dd0ece1d9409e844f0a2a42da544c341067a0952470ca870ac22a22173c8390d3e3caa12ec203043a31ec173825d15da2a1c52885ff0c6e0bdc037801311c215e404c907f13252c1e10e8b07260d294e68c8ab084bb18c412e8d7914a5280e14497489233080c0098385132e2464710822f0462257c1448a9493eb0e145018a2f147a47844208b5113ea050c03688e8960f1e9c5834f2b9632033458e4f0588ea2f5c362829133113b9e56987a718f62b245658a690c62080c24c8ee69ddf40245644e13950e1be45444d798932080c05083851af24a044d4881125cd20de38383a3106d291617b8e1314ae291424c869f3549384e17b8e130d3e26144d0961a9c27384c5394dbd995a00a2537ca7714da40245374b078406215c51e89411a02388437b895f0dfa203c4088d5714a20e146de92fb0de2108c04c8496960730843188b0716053bae56689e31591388e7118e909d4328f4744ce211a02586c7488a569ca73dac51a4dffa16236b65208d4f939642ea639c7010f2a31ca6a6d65519d91f263e491e899db2024b2b82ee995f0ddc80b8372989331242c1410d8f8254b4086910891531264a0f88a8989335342424c4597c2529cae1901697bb21ac1f4817f1d492a865f094a70872031a49ecaa1154a24f45514b498e1a20c257ed3cf15f92cc6b1280288093253417f8b511fb2107484d92c32606147c8a780310092011449389851e560f2c14291a495fb69541a249f590822e4497049eda3b23b2c88b49d5960617fc5724953801a56aa4a4c3c3079604f48ef49458d661df42699936925716fc43b90cf289666a42c199cf24da1032485c86b10d25de478b41b5836a3c5a32ec65d1a9d23be3248c8a91db1b9c37588170d6a1acc3ca90590691235eb818f6e91a322143588121245e200c2a68f290e8123362fc8f5b108217742ef829309de04f49e6489d80ba16f44408c4891372b6c2fa8aee90373e1cc30480da06e2a2a3acc033006a30bc65b471ba9b62b3a360c2412a7e20f2357c05d1a4115c67af89530e8514863af8b0a8a23162c240847f24ee5a7227dc87d032e3c6c3e387588977) (q (ReplayFast.packedGroup 6 0x156c56686090ada20e46848ad31c56271c4e28e21138231748328aed052606bc4e44d098fb22d1c5674b958e3e3bac020804f1596156c56686091de6264c4cb8965145e177c8b78ad308aa2ac442083bd20c12d1e1cf8ad310f244ba492cb9500821c7c5a38eeb009e2b2c566860907d6342449299b3159e32fc08489b512ca2b4c514916e924b0fac0278acb124a36aa684c0411dd6013c565855b159a18246a789c51a11353e1f5804f159631744b4883d0bba177c3a584b7021232fccd9989919b236ac36f893e9a133bac566860921752e565a380410e3e3bac0278acb159a182499a8d4f146508ae1158de91bd92d1e0208455008221e4658804f0ada20e479c90671cb124960e6868995a61a24567471f924a0104566871f10f2276e3048ad3168e2b3a38fc0410e3e67645e38e1e8e3f24940209329235a013c5658acd0c1220e4bba871f172a63245188a051b5124967d980410ada20e44ed94df124a1ac40278e7b1cb12e7635880911739249635880910e0a24945ced9831469276e56689db298124962188311073a24941ba868b8d163afa4edc041009e21e44b78701106237dc1be84550ada20e44cd445590f2276a1e0c31110ae33ccaaa40418ada073c5668ad90c12156c310804107662e74605896510b6215c8ec8f8b0bba177c28c811507822d2c70784550d5622525cec95b159a18244c98a29108222d41f58309173901065668ad90c42156c4ad834d0c122ac46a58311132628a442083eb00822a0c5cec39917390106566860915b228a441e88410526270c4c986210ab634243ec90751f2a520c020867914764d4c8234d4b9816259442d8d4b10ad376e3108c0b12ca216c8ec94bb0bbe05a467d4d4ba3b217742ef81690a3233ea5e9cbd315b134265668ad90ada017456586210c1237fa5f8cd091e052f4e5658ad30c4238aa4adc56d039e2b343048ad917a628ec62e86210ab625a452089cb147a38844ad86bd1a9638ac5f88db91199352e5e98a3d132e2b342ad973297a72b3456c86210ab6256c3048bd30aee119cce5922f23fd2f4e56c86210ab618244c9899712ca28bc41e884116a70a4c2ef813d0bba13bc42d885723b205a428c8b7492b72b3456c860910c22b2c2ad862112b62a946e0869f1a96264c4cb8ecb1f421da43b58c0b12ca2dcc42d91d90bbe05a45a5495b959a2b64310855b0c122d4c51e8a3b148231744b489cb107a632442085dd0bbe13bc389813d05262f4c45f869f12b6240c82782f707f52d4e5668ad90c42156c304885b10ae3f6420b879f15622d4c4c9899712ca28bc2ee85df107a38ccc644b5395b22b343108fd91562215c3cf885b082e156c3048ddb1c162d4c4d78a2f0bba177c41e8e33908212dc084874b07d639b2705c7a717292d4e566860915b2188442b8ddb0e263e348ec855b0fb22d4ca4194bb0aee2d2c234897b131e131c2ee927b12ce1db4519829310812d4e7c6862123b2156c34f94bb16a5376e77990429b833bcc5524be3947a29044cb89cb1c562e525e9ce2b27992d9e51d8c5d108228f41de919696a707444634a5780de45ea52ac69f07ee2a6c53482f706fe07644c2914090972b343048eeb1095276e85b8be49393156c60f8c5d12d2520c2bb88411cea11a40a388bb1ad22264244800292db4024577489da426478454a4881907a39d4c4d8a59123229d2343ca4f14ae3b8c8318a548cb352cc9de44c382aa068213ecad70d0e220413e80831fa22d4c7a78e3309c61d2c5658a4d15062b445678ac70d422f4a13ecad7113a1a1c55880a311020334565827d18a22b4432c8acf1bba250c9a684c3152631a2261c0a315b232c42db89c91591096e4f38e0f0e461c9418284c3097a096a32cc88118a22b44066977501462b2c3438a4d15a62b6435e874d0d4219649a68ac7121237044e7806300da279c5038bc1098612f412f825b84b62d9a32cc88118a22b4435086bd019a1a1c52680a315b207cc2de8ac9196215843188e0a84fb2b2c343827d15a21964440884c8cb32ac45418687149a028c56c80cd07d625b45678659158e276c6ed4659959e2ac454182f91102156c5f1865912612f8e8cd8be32e1e29a24b6ca830d0e29340668ad30e9a1a844b68bd38ab62f4a4b6c687231a2b1a13eca83149a2ac4440918d214a4d34563827d159d1a1e34388810b86028c06692ab2ae22b64afa896c8d0f2204066868698d33ec45688ad3153629a417f8c6898f7083c63d49ffa03e27fa686c5831f923dba129c39d0b1e0c4c129825103f22f84a5384171a19328e34f8ca31c5932d60c28cb486a70bdc1a98b8885bb003cc3040e788ce1b6c07382dd159546eed4b938ea35f2e7c8b451a5814642dc43451a383720852759c431202539c6bc48e710f961f3401c8eb327c139c67389788a3435dd43cf8e70a333466477d86b70d72635a8ccd3e122863acc43f4bbd965e2c8c59486a70f422ef28c3d0a310e145de359989297071acc22d86e2861b0c34a3649eb8e9e27ac5178b82a2c3054c87c4a358d620244372412b9e062c12040c081025521a64368869086a1f1c7bb4355a4d227741aa8cc2850f1edc0919263050e28d28a4d59d094214cc3a04f3f893e3cfa8a3cb1f164e4e745964c33871a30ca899d39d161d44b61cd8db106ed446e57c8af115ea30848b791f89867) (ReplayFast.packedGroup 6 0x6bc020813b110a1f6454182190ada028c56c85c3200e01745678acb0d3e156c2ff8a55108228bc23a832282772a0c10c88390ada01040518ad915a609ac047805d0d8228a4605813a84d715b4569805d107215b456586c10bfe28bc4cb8b68835f2fcc2db81af039d09764428bf2843301040518ad910c22b2c2ff825d0b6e2f7c56982192fc628a460591ff0c362b44808848d0829086610c825d008216dc5ef808f05be34fc3828861159617fc0518ad90d62048413586e5156222d4aa68fb1039a391462e8c4d14fd0b7e12e80410b6e2f7c047821910c22b2c2ff80a315b2294c135914505be18dc31a8303145e28f499a883d3106620414983f93136108c7818369160a2c821b4cb9116e90c0e020825d0b6e028c56c88390ada2184565821917be023c529826b228a0b7c30d9011091a3884595869b14b6246453b42df8bfe452c7998a3d14763174440426b8b6e2f7c05186b10242629c8598b0884bb218456585ff0ab601040518ad904ba18c46ab89a11a0231744b48a3d266a2d4c41e425d84d61c04020888510620df45ef85c30ada08644308acb05be028c56c8a87153e29b452882f7040609746298ec1207909ae1358ac885bf01040518ad91d3e06ba135c86115a62b2c02080a320122b6210cc0410146086416f870110c22b2c1358ad885bf0864382870110c22b2c020856d1072023c72a8a8305be266a10cc8611596086454180411e46028c2db906b29022b6433d8ab105bf0c446798a4d00de2b4c568874f254908660209481069a218456580a315b20864b87888504d73bbc569421990c239545418acb0bfe156c02080a315b208645268ac90c6235846a58992843315b441c83b3133506be5418a4d0bfe2b246fc8a9a82772c0c8584091842e086483d82d320250106020813b15a50106135804106d20c0c30d8acd02760b7c0d7856d13b602443588ea9173a20649e7838b0b5e169c2dd88271e1234ea1c5c97f08b224fa1b4cacd02765302181c2df060604ec56696c9159e45dc95994c0868f31e41f34303959a04ec020804f15961824715855b138e27144cb8c5d12d215dc41e989930261774233874b096e24fa135c13b15a63bac56686091c2a2b220e4c87922fa4d3c9ac413b808221e416f856d06d204ec802870129f904ee1b481af1dd601040278acb071641f48d6893d039204ec55841c9a35a156c7df82ff211d04ee1c58369008221e416f830b10d23c6c09d8bdd10d63a940bf99d11d7504ee1b4804110f221a416f830b035e2f2c027838b235a41f449e856d1dd62b2c2ad8acd0c1220e443392410a4e0d1c0d18819039209ac6a6879b2506139c63c83e707d6210c5178a2913a6265c68089c1120625942bb997d19ba0c0c0eb813a84d7008c1ff8c7904d50d1e1b4804110f221a443392410a4e0b7c185838b1dd62f2c0278acd068e009c207805f309a6a8c1538808881f15b43048839138269a21a3c369008221e443488672482149c0c2841705be0c2c1c591ad1dd62f2c0278acd0c1215b441c8ced25060d1c02f89c1103228bc35d8843025e0fac3e9434783ea0b7c1858041035e013c565855b068e0e943ff438b86d23bac02082df10f206bc0278acd0c1215b441c8d0b0f8221ac0c293590a5a0e2c3a587791f3e1ddc2078fcd1ff626c45e1440f8d721adc82c8bc32fd50e2e68585270a5a21e43e0886b17961d14a23829719d90da602082df179621e40d7804f1596278471e8ab106d2342c3e08a931e2e21ac20b98f3115a29a42ad8203224a21121b4c04113c22ac40d7804f1596156c566860906d241f48d6954f12790da602082df179621e471e81af15262784558804f1596156c1b4869d153621e417f8a691202080c5cf8e4b10890da638082df008221e471e89e115622f2c0d7804f1596156c5668609115a0bfc1b481cd0dce119cb798d2686d32a4c2ad838b06d229a21c5c2ff1e22245a1b4c203045e004c52642df9506212c38f81af0082013c2b6883905be40144f085bb081d0b7e425871f0082013c5658acd0716033c2dd8ad31ace22b416f837f14d10b7e17b855b0c120b7c7ca8851107a2e44a608a690e962dcc2a386b111f226e42bb857908ce11a45b586e90d56269cd528743091a1f341b449b984060bdc4c98c1f16be27145c494c30cfe05b40c742df85ee156c3048a2f1462265c4818a050d521aac534948305be2dac2bc438b909606bc020804f15962b3469f8a9b05ee0e2c4e48a2e871715b42ad86091f2a20f456994c1149a26e43a587650a8e1ac46da8295133207341c5897521ba1ba24e4c041009e2b2c2ad8acd0c1215b455d48ad835e2a6a425cacd0082013c56581af109622b4567855b0c121a7c4e48a2f22de49fc55449c98ab6265c48182f71b8124964b289b4915b212c38f81af0082013c565855b159a182449288ad13c23c3a492c879009e2b2c34e907d1a161f0430d8f170866242c43582cd33661d2c3a48843096e497a456c041009e2b2c2ad8acd0c12383c4c98ef3159d212e38f81af0082013c565855b159a182454696c915222784aa690608e3f2b24566871f019e01040278acb270a3f84666471f909606be38f81af0ada171c49241af8e3e3bac020804f15962b34304856d172a06bc4e48b47115a65f24e4c609176638aa0d7cb950e3e3bac020804f1596)))) (q (q (ReplayFast.packedGroup 6 0x2774498822f213a603c4a58e0f03fe42fcbb140dd8b7a2214419837d280229a41318acf03b2028c56c831d03ea03743d88fe715a206bccd941f5910a500453485bd20da004c419837d04c62b3c0ec869f0fb2028c56c91ad0ed606bc558823d083e108448b89dd04664274ba440dd910a500453485bd20da004c419837d04c62b3c0ec869f069a028c56c8e41139e275c4ec8bd913ce239c455893b1d22427490986f5301e08cc4fd9377159212342498cfb156245740b68163035e2b2c06e8ad100c22efca298893097a0a046b441d181462b6402885bd15360744534837f03ea1f641318acf18320fdc91941f59536074417b80a315b201442de8839327619ec55880bf1596073c0f6d1b72565075e13b8f511a5e31c20e8ca9b05ee01442de80a315b20c7441c938b15a664ec487812d1a7e2b443a781cf1596161c05f805f1271073e568908d15a6074431881cf159107463a7914b17d6397c4058a3a839f1a9c30d86370c6a27ac2d38e211206123437f85670ad22d3a0d7c3111f922214ae185bd189104ee5f68f84825b1c1405786b103d9031677d90e711822f3205fc5bd274e32f48db97032f5d01465638041808215b402881af15a6023c0968041035e170c09d83a5106a0314028856d10721e6436780be835f15b402e8acb0bfe06bc0289813035e15b402e81d1159506be2b6805d159606bc517933507d6075a0d7c8390ada010409d80510f32073c062805d15961acc35a80a315b2265c71081d707d64cd45188a05017e0e6481b81af14dd075e06286b30d6a205c09d8479017e0e646c8992b0fed073e2b680c500ba2b2c2ad804101462b6402886b1228a18c484993b6835f2bd452887a7113903162b681cf018a06bc0e8ca2f132e2b3c2ad85ff1be906be2ff8051018a604a096c05d0082028c028883918422b2c2ff871a818b031405fc839027615b402887990082028c56c805d159602fc569808f1dce402454f40c59cf604ea05fc56d00ba2b2c2ff855b107204ec0288799063a01040518ad914d2293454d908d15a6004c48c89f480a315b402080a315b20174565855b0bfe01445ef87010b6e02fca3386af0f3e23448ff8631210d02fe09d8041110a0144380972b106215b491095710662028c40b86b10d6602fc062812d035e0744214986083a35c4c007879503ae36ecc2641af8072110c7bc8789001e1e547d7412d806604b4b28854f2d8e4fcc65b812511da0a64b1d40c58082028c09d805117be16dc44287012e5615b402e8acb0ab655c41988246817f014435888170082028c09d8bdf0b6e2214380972b0ada488402e8acb0ab655c419896b7019600cc0c08ebb048d0146020813b110a55c40d780510b6e32c40e880bf018a00d4326944d202107462d685ab0c92513205fc13b0082028c44280510b6e32c40d788170ada0174565957115b2412c0e880bf006e00cca2695b5319a169c1a486bb0c360fac99a8a29181666f442d817584ea677205fc5b7110a05d42a680be83a322142db8cb12ae2412c198821710663c8c40b80a30676535c0fa83e700460a7c21e918f0fe2153416b80bfa89a00e458480be80a306bc40b804102762214ab883310ada07441b4839900a236420e8c56d00ba2b2c2ff855b0d7208620d7c38b008204ec4429571066215b40d785b703a23b5c184839923462f84622805083a30104051813b0b6e15b402e8acb0bfe156c442957106622b6441c821906061d2c19181d703a2091e7d887fe83af009c7d241d18616156c198856d15b24fcc65b94d704de6134177805f100a3eac3cf899318161aba0d7c38b0276010444283312ae232c40d7854f0a9a00e40ae836904d6274c0e881d70b2241f46ae8ace83af01040518ad90ada04ec02e8acb110a32c40d7854f0716153401c815d06d209ac4e981d128623174514899710660df4ab8833115623ec4123855b154a29245328d9d03ae2a52123c2ff1899074609d80410ada017456585ff0ab62214ab88331235a164455881d11476091c56741d18082028c7d88ad9182e677c02080a315b21ef413588c70ada017456585ff0ab62b3c54d869f03a109ae09d8041014615b402e8acb0bfe2214ab8833115b228bc51e9431266a63241f582930b4a2ac47d88acf33be0fd460b87690f7a2dd20d7c38b04d604ec02080a3110a32c42b6805d159617fc2ad957106622b640ba821906061d2c0d7426b827601040518885196220bc2b6805d2ae22b643cf87f102ea1abc1358a3c82eb103c326869902ea16aa207c0390c921a421c5c033006e04ec02088852ae20e2c2db8cb1081e186c80885130b55103e02080a302762b6420798931fdd103e2b6805d159617fc2ad813b147625a42ef989316ce2ac21c5c033006e010409d88852ae20cc42b6836906120e64b8b80c700a10da602080a3027622142b6805d159617fcab88ad9159e11d4b4a899319fe182a191c041027622142b6805d159655c4416826b145e4cd41f58acf0ab6445a135cacb0bfe156c02080a304d62b62181c5ff0ab650c4517826b932e34042bb8475130108668d68c3d159d06be3a19565101104ee10c8acf1506218409d81af00822214a00826b1596156c9ab42df88ea3f6a135c1af043220e42b6804101462b64ae1888515a6023c02e8acb201252c20d7c56d0082028c56c813b110a) (ReplayFast.packedGroup 6 0x20261cb8c7d2e264cda3ffcccf31ad1fc61888c2f0fd745841f447d3a1364bec04c8b4e8f370bdc9614799a9421a9c8648ec921e64d146e746ad8d5a208a3c4c11103211de60138dbd0b0613fc276471f98ce642a38dd2431e061afa37fc28f25c11bbe3048d628d8335941a146af903a286450f8a1718ba2e7c60592251f5a1a6e7c586998d3e43246954673813a3c0a326c6c3111d183ea5f830106b9182e0a392e08b870f841f4840721f1169618882cf05a604cc1f0916106f516468b083e08a9f21dc664805685231f8c3f0829109ea2dca297d36317525612131c43106221f1c7528d3902fe098a289caff009e2c7a27bc821142e320c61c8b74897b0c5cd0e449d945e28a44a08c0b10b6363a23ccf6b0fd60f9a239c7470e863f4c297952088d700942d884f68853060c93044159442272c08c90cb19f50e9e08e8a2727da5ebc1f4929332b90a1e988828707274fb469b438b992e04644f6437f8a2216044be86e884b72614183825a86d35a9c09541c7943225a462e85f91eb619cc8fa4059903221c43a183d90e861d04c0581c712fe11fc02c85ae86a73df45cd43238d3e330c15f94068467180c119430388ce46e2177d17d1fb90a1e1438847144d0b5e23586c4853f46dc2c3858331ae021c24086b50aa90a664e38a2f147a3b2c33b883d10822d8cb61426b8902533a131d54328ea0dea123cbc71e3908f61be9613212a0e42119c9af145e44aa117d24b15b508667439688842f07bc6b299c483eb1f3478b41d185ee3fe20d5c58b00be3692042c0851d0e2f2208cca211396285c6058d0e8217017495a85c1073e38c2071c9f70b0d024e3069162811b03840208ac701ba0c7404685c10b66005c7758ac90932038c56c810b1596046455891a7047a1c1c4d08a3b0b3a3fbc42d992123fe025c1ce84170f3e024ca6383751366137460d411981c60374566810b15962b640208ac7011a16cc56484991dd6170452681192c36355c54d880f16724aa45684119949a0c744d48d01128e28f46688dcf10ae2b4459c8a9b1a7e0bdc9818f75135a1bbc5a785651df1042e0718ad901ba0104563808d0b662b2477585c1149a2b3418e8561270a3d040d58d051a062684680818b047a28f48ec8cfa81c70104563808d0b662b2406e8eeb0b820384566831d009e21e45658561270a042c4d08acf0bd61c045588831234a2a6c1d482f722123c42046c0e100822b1c06e8acd011a29a4071804f10f240145658833159e0df40ec81192bee273c4ec8cff12764e144fd8ac913c22ac208cc87910660df48028acf1a161f0430d886b082e042c99483531535042e34f804f15962b242b0849925ea3be454d82f908aa2ac2071c08d003229a407087d901ba2b3441c8ad902162b2c07e862102321c4c0718ac90ac24e147a08d0513422694680816318ba25a45cf89c710a22104466980f27a9038e04680dd10722b640038ab10032042c5658acd01fa04640208ac701c627a454d83111a19046606e8acd0c4229a40208ac715a23b3cab08f550d4e1ec454d8201147629047d08fed1cc231744e58ac907f23d6c1c98b0517e22932085c08d01ba2b640038ab114d201045638acd01c62a6c75f869d16722b443d88fed1592039c64f85832916117446b8ace81cf277451d8c8481c7037456c8007156229a407087d900822b1c18e810b01c62b3c60c83f701cd038e38080e2821729a4101837f15b203745688ecf1d92186c77589e50b56251c92b40e786fe48ca046c0e100822b1c06e8acd063a20e43838edb074e2b647838a4d1a7e2a6c17b808d0c1a183c05a8eeb1592126408c961b1eea524c4988d01041210947458a3d07ee4482046c041158e03843838edb01ba20e4783808d01ce160a046ca9b05ee2b340208ac70e0e0e9c5268ad9063a34fc567808d0d3e3bac5648fed093204643de94931452270c21290a91da9039e0208ac715360bdc06e8acd01c21c1c1d38a4d15b20c7469f847f01ce3bac56489ab093204647ba92b3292628a44e1820915a21094420867527a9039e38383a70169038606e8acd10722b4c0708ad9009e2b2c07e80e7159e1a248b7869f0ebe35240ec8a31145228144b2854723a6369c239846b1b8e1eac3d4810a81cf037441c8ad301c22b640278acb159a03f407381cf80822b1c56685b3039d039e41c80dd159a038456c804f01fa2b2c56980e7039f3bac7358ac881cf038456c80dd159a039c0278acb15a6010456380af15a25dd446940af890211fc02780af0d6220648a4849c81cf01042c18ac681c32b4c41c8041158e037456688533276222c2a38e8d159216cc8748705000e29a455880e115360bdc2c1883932760104563847f21fa4acc0e78aca81c343a42d9885320da039c9f040dd863a20e40518ad900a216f40e880dd15a664ec835867b156202fc56594df15a206bcbfd808f1caa028c56c80dd00a216f40e88839327641ac33d8ab1017e537c5688ad314d22b2c0d78db9091a5fec04785ad149a025c00980e0835f2e7c7108a3f13d6452a070cad9190a28f4472895101c103760e880a315b201442de8263110a5004567906d14d2076400980dd035e2b44afb87b1139e302c5ec885f1d2236e430d8f71159106be2de888510660df40ec869f2b86098c0518ad9063a46440d78acb156208f417c89fb122e)) (q (ReplayFast.packedGroup 6 0x2b6239ad07d235a2c2c2548b0c8a972b2c77591ad15b20d343678a291816215c44d8b8688f30f04173883900ae0c447e489a31d7e1ae423c8d2f0a96482c2818f6f0cc2128c39a83e107c609d4ce398ec8e6b10bc21687348a97015c2c1883905ce268c23c8d2f00ae3afc1888fc90b66170433084a30b163dac4fb813307ce10bc01c873f0e76152a39ad5e3316d11e602b89a30e6a3afc35c82e7135e160c4e185c1002e162c02b83111f92641cc958029271e09bc176870708f209524e1c0570b060c447e4839d105a20aca738f45054209bc1f380530b1526be1888fc90782121239ac3c100ae0c447e482e715961d2c7cf86cf1452302c39a93bd27c11cd61888fc915b23bacc4e885b1032003c20b873507d1268e1e089a31d7d26a69f98a389347015c1888fc905ce1ae4b7587f51df62e9433084a327e6268c05e8c772bc6133c2a5c54b0a6d268e188891b13370f44c3043c1a9be0b9c1e08163907224740b1896c923b2b645658acd0c42336a1e0c2e7159a2b6456586210e02015c48e8f57073a315c1e0491d80ae1c0448e85b319b225b60468a82923b015c3808c23062224741cc8e5d271e405c1a293f30902162a48ecad9159618841e0c08d07822fb4709489b8bf22b242b08d4a8d9f3d6c56645c39596424456442e781ba0b9c54180570b7a41ac1cc8cd90d9e3afa2d2c6312ac10b9e1738ace89534bdc07342e795b20b9c44298dc85cf015c2de8cb1036f0374541416396022b5a02bc057136102ce0b18cfa80af20e413e8acd158e0b9c0599049107209f402e8acb0bea015c56c901b1c6904ee01a80331c1102ce17394df23d6169409d80cd016620e413e808300ba2b2c1888ac515b2406c44d85c3036e55cc1cf87a71af506de0db80b300ba0c440fe821504ea247434e87a70951170e565889b2122215c04b8a3d06ea0dec680839f03fa65f44d18d7a8b4b017417391eb29be02cc18885a5042a04ec2e1837a827720e413e80cd00ba2b2c20b843115b2406c44d84990275169621685a48b87170c39d881891372bd45778af115b6226c670413b82764d92286c5f515990b9e17380b31d7e5c0c35997d7206e5aa441595f486e71adc39a800f07cd0b9e06680b30a1a0b9c38683728a1b20e413e80cd00ba2b2c02b8ad9159a18848a58a411396266c5e942e79d7e02cc4e082e7105621221b9c74b06e61434988882b13811436066883904fa5dd4059808300ba2b2c4dc8ad9159a18848a58a3d1352274c58c8ae505be2c821b9cebf019a02cc02e83111062211c6c882e71e4e43e41f382d92cbd0b9e4f486b7206d02ce02e839d142626c40668083137226bc98882e7104e02cc089850d002e03c43db884f00460a8ca4b40f1880a4eaca4b40b3936220e413e89b900ba406c4d7931105ce209c56c8083019a284c1ce83110b8e02cc1ba89c325761ac4bc686e281670c44078964906e23e7417880b3292d0b9e4d8883904fa26e4563805d135e2b64066839d15960c447dc89c12036270c04b896d107209f40668acb1392105c1b981fd13ae0b9c2548af493af17d471a49c98bea5dec5d08b8493870e746f1837503fa105cbbd8a3d1a0265f4ad68ad293833afc4f486b72fae662c51249b990e64c4402b49b180a22b5a4b6c96d161d26be41c827d159a2b1c56c8acb0c420334bba85f51b5a215a1a3c0cd2eea30fc188884f0e960d1c12b872515a10d1e1a383e0935b206422e89ab8b06402c2c54057819a21cc02b49a7947a496456440c5819a2b4c2e780cd107209f404189a7109e101c4d580c5135926ae42795f9019a5dd456c883904fa020c51e8a3b147e26a471088c5140a01f469287df203614e483e97450e46493c25b84670a11269e066977506222b6441c827d0b9e020c79389ab203626b451e8a3b147e38844628a051a4a26bcba2924f08ce269a4d7c83904fa26ac80d8847019a3c9cbba831115b2170483e97450e4a54dc9278257085e119c1f3858d18f244624d6c5cf2036452c56c49aba7c23afca0d847b2779269e4d3858a935328fc5028a3d13a636a45c047f38fe62b4a4d3d4f3296636fa4cdc5f5158d14464be8510932720840e98a1720be285c60585670ad2225456c89818c42313c42b87bb23822ac23ffc7ff0b0d25862a386548a23162c28884810dc2631a4aac7730d621d0c3a0956f2d2d254635c94cc8417082c0d680051ae120a67d387031051252e01a8ec4809316bc0fe99ea8003305c17f80490002453a36cc97d0db2301a25dc481097524f635a8e871b620e5c8dd493b99be512249cd177338d24c6185839708621bb465f90f906e9246615f87bf1989245e04497bc9203213c1f588e290f71acc43d48ed85fa2262472ca1716be35cc04b85ae8b2b11d434f881d0a8e37849d88a19143e07640ed81d312ea363425a859521fe25823b6c2bd19f510568ec841487f7108ca35401d852625544f783fb003a051c89f876c81ab1ae435b873f0a5a14ac06a8400807b00f444a48d78c1a1d6c72d48d38eba0fcc51548d18b06362a466cb5b1ca122b68ad963304ea3c5a455c2ff276522760a9865e90cf285c6058a1f173e219a440c1fd26f521a69f984810dd20d042c548678f4e320424c8cf526f21bf2430cf0326de262a425c0250b7e021c2c68ccf09092116c6b97d90761202e13a86b11239) (q (ReplayFast.packedGroup 6 0x14c679810b122a162a062c9e900ae07147e486b707b2031421f810b0e92116c9f040c5838a3f241ec83cd02060314565841701ee138c164901b02ee138c1648ad900ae216c51d8969147a250449a8fc905ea1adc2228a9b07661edc8f2815b0a2a017c69f8acd050e2a0c194832b051e0d7c3a4879f01e22b221afc4b7055f3a542ee417782ee0abc2e0819e850f04dc0ad851500be34fc5668dcd06be2a0c2fb832927260cac14788bb1132029c04c8a5081ef07147e483d90d6e040c0628acb082e015c56b839f0e921d1c3cf810b0e9603dc01a8177030a10d456c82871a4228ec62e858308f6154c0ab86ce873f07147e483d90d6e040c0628acb082e116c26c8bad0b060a1e02b8ad915ae0ecc2de85c11dd61274367874b159a1d0c2fc8a830f3e2b2442880f0838b040c20b93ed314e071439f83e7073e0a1c1f580571536033427182c92bf22b6427f81f72ef6162c69f8a3d00be2a0c49a948c873f4fb4c5381c50e7e0f9c14395f909fe4f820e2c103038a075c164c873262107160e298a727da015c2288287059200e40c0974b320e2d5c3db83cf0e890b2616682d916f61d12143c10303af25b456b41c5b14e1a749f68103018a105c02b879f0e76042c1f3843f086a0604ba58fd307d62b64c6b80cd15ae07142de825c838b2b2c5c985f92959055e2de869282070c2c7e4805713d2624c75496eb30c20604081810b02ae09bc1e7939e82af10043a295c927e5042e43f931a82071cfc20093f309fe162a062c057009e047422180c5059a10049f984d50be103164f4828715ae013c02b84510bda17c426e92b303ee03142de80dd04ba30c2062c11d00ae02d43314057818a2ce40628057062230fc0818399073e042c4fb9699018a30fc18880571032040c1cf8399021627dc77d8123270e0dec0e289ad2f5d042e0818399018a30fc0ab839f02160c4402b8819009e2b6408e8417085a00e494981231ed63f9477d8eeb0b0e26b42c5882b105a119c2429417004e140c1648a111fe9055e062831100ae206405f8fcf02ae1acc35a97af1d76428ca204157818a015c18888190d661ad4bd7811d085a297a081c311018a015c40c810318ae3adc9f0410380ae0314188881902ae042c08186b50d663644c9597a70b16015a0abc5bd21024e9a081c10b018a0c4402b8819023a36440ab84172ae6071435d95991846040c4de4157818a30fc56b804f22aa3bac8d6831100ae206434e8ad918fe31b44e783eb0d8e1b140e684671b56162c0758e528217042c20b8057073a03140ab8c57106a16f40278ad90622047463b8c2303ae31fc4e7881933fa071461f8ad71dd61a7494981232f5e0f4435989ad235a67140e686c715e2344458b41d7a70e4a4a0abc7050e0e26f2085ca13073a03141888057103204741a694c706ea3aecbd786b308c21e4cbed810b270d031618880c50862055c1ce8a131c860dd40eb8ebb21f209260118153126d075e56581d715ae031422a84310622055c1ce8375012e015c72180a31f92442417399c71b6202f4c958eeb07d232fc00b887f12c60fac435858b0b0e119c4138255039a092489d8fb50ebe4112124c841145e3404106d0251591075e4dc80c482af03142188311137208340ab8eb31ea2092413b887f02a65aec48d919f03ad055e02b80c5062208347e489b90862028c40c81f719e61fd44fb8efb0b16055ca0d82151a5e036a106c0c50862028c02b8311041a20641e084792fae11749f0447988f2671c9c3845d01d511e61f492111d763bd48c343c1818a015c1888819137210c4051891b06ea0e7c4fb80e31df6162c415845d17ca21ac3e88ea4841b031422a8431062208341bd88b71eba54cc0a985c90cbd083606289b908aa10c402b831103f653e4a53839f13ee083477d80c6841b5a4c0c1963283f707043f58f5c83ef170465040f18c4215849db8a4112ce17742ef89cb212219e433b813920ae13a48d540c580ae07dc56b8311018a07ec1e08fc9103203c43db884f320e505c2c540f180ae08342d981f715ae09f406281fb06220f047e484a32622209c41585c1002e198456c95f901e24e3c04b9387017a64ac2e181330072162c3cf84cf0a0614da078c083019a284c07843c180ae0c4440c8083019a1aec4d6840734e108360fd80570622031440c820d078207dc56b827d018a07ec56c805706223f24509807d10321a7406685870b06641cc9587b731da67f420b83cf03fa5dec48a8a3d0f3e277a1e0c1f715ae09f406281fb00ae020c0668ad906221c346118e5507823f244e0858700be3dacc83992b02661edcc7683eb082e5dec51e893515062b3c7028a688783015c1888819041b59c435d41fb80ae3f3c0fb8ad706220334679827d123903161888bab0782015c0fb8ad7019a09f45658ad903f601f41ce901b0cc20c4c23c906915a628f471091eb15ae033456c80572eea0314106974483f707dc13e8ad915962b3431083c103ee2b5c04180cd15b211e451d81fb193e4bf41a38acf14d22b4c5418e8f15a10d1e35c84bc83f728ec4628083109e0d1c3c186b903f612f223cd89d22950d1e83e80cd109e3c9c1a343c186225bd2173c3111f9227a4beb41f790722b641e0993b07820b9c56c8acb00ae0ecc23c854b0e6a18845658ad9235a58fc51d885735622b4456585f903ee) (ReplayFast.packedGroup 6 0x4c444398ad9216229044e580cb95a638ac56640c5807e017430d901b01733b7443991b110d901d640b8372807f00fc4f480e90196049443f8ad92bc64acc03a8083327501d64f480cb03ee03a402998a70b0e005c05c97af007e049443f85bd2036162c2338acb15b203149f6873b07c2015caf192b30f3e2a6caea8075262220ac4138d21136e28f458394af1d9a29c474e8a6c80eb2b6403a8ad6819703a47e486b707be032c3a3845b0f1a03a47e483df0d6e032c3a3845b061626aa065cfc9061603a4065858b0b06054480540cb8e963f2423f80cb16ae3e7c078858702060c2c0748109017200fc07b8ad70f3e3bac445804f15961b3c5178a291c4225945fd85f90bbe023447041039f920c2c24394b281e303a44f480b9007e1e7c06280570b7a170477580f102060474752984282072b5c565812f02fe1b3c4368a2918c62b62078cad71536222c0278acb15921b3c7448a2e819700fc397874b01d202e43cf92630196046c2de887f2bc62b6480d8857147e28143f940e993d200fc0628057050e3f2418580e90e620f941548b7b01e211ec23f80290f3a07e40ac87c50fd21fb43f38587043620c4127919c81e3162c2c18159201503a6062803f050e3f2407481030b1611ec07880288207031401f828701d23f2418594b30b82040c1378c670051040e35b874708b6160a07bc0f704f903a6062803f050e3f2418586b713d202e402b810302b2021c0aa83e5074e213c064873d02ae119c23f858101d2028c0bb825d2e4d05de29a85290d2503a656b8acb0f3e05dc3e080e90bf23ed47e28b0f0ebe55420bbceeb0f3e2a6c56c8661030e578c42b8ea11841055e062803f050e3f2405c90ad0a661292081c0c5007e0a1c081845b0b15040e01180c5007e0a1c7e4830b0d6e27a405c805715361d1ccb8810307a62b2c2c385bd0b82005c0bb887f0f821f2c2528eeb21123d7c0ad817902ae21b20bbc0b9018a00fc14386b70b0e16f44f4874702062b2c7e483d30f3e2b6480d884f02b62b5c0c488570306290203acc2100ea4242074cad715961e7c3e08ad302ee03a45174177aa7e1b3a074c9d31c422fec0748a33139639cc6f78af081d345bc56740b9807e031402b89e9017203a4007828681d316cc2c1802508fe1164ce7859e817303a44f4803f018a05dc0148efb038a02e4143d3ed1c7e629a05cc9e901d205dc0148efb007e1e7c7e486b708f6134c18590ad1e7e2df4cb894b3091a00e405c8bcd0c3607d456c8857147a3884c8441c580a63f2435b84d3319d05de07489e90b66031413785831df605dc078c81727da116cc5c40e98b6600fc062872d0e6242acc4998a707ca032c5ab8f9f251216cc2c18efb08b23dac0f985ad0b4e03a40fa97948197008c5bf403f80ae03c4137803f27da032c2d98193195a00a42c1847f08b267542cf41939686160a065c0f1007e0f7c9f6830b102e0314809810304ea09bc02b80cb0e822d0c5be84d309b215c401480390b0616f42e080c91dd6064c330818702aa162a0c9cacb002e015c54d886b10f2055e415882705e209545648a830ac22912065c157019612920abc0f104ea032c01c87370e9600fc1ef83d327da0c2c40b80c52026040c1378057211219a423d802902ae2b5c8a181c5032614520e2cacb019207145f9825d0b0e21e40aa8661030d07162de85811dd6056c0c486cf1466060e4e58cb31599055e01f93ed01e21cdc844866908ce1d2c1ef80c5019a138c56285ef15b22b3c8588f1f1479032e065803f27da055c22c858a82af032c0788737007e4fb41858817018a404c0818057211219a423d81571072450c0e2818310f221aa0e2c5bd110a49145f9418395b22b2c3a586610a6e1b3c29c8a331396541c566415795ae09f40668ac50cc26082065c0f10e6e00fc1ef93ed0616205c062901302062b2c13a826f00ae017c0ab80cd09c62b14988877b16ae1e0417885ef0cc22b642b8808730422a6c2468459002e160cd1a90b1105628f41258d011f0a032a0abc0f10e6e00fc9f6830b102e0314809810300ae2b5c0ab8a0f1fee21c456c8121215d055e56b874b102e2b2c7fe808702aa060c0ab8ac8830719a42c08bf304ba21e43fc86610a6d055e24685310a4a21c40ab8ad91f0a3dcc36740cb950e2bc45368ee917b500fe06290131f92206467981c507c600fcc858583283634bc06290131032015c7e481f701e200fc05a84a30b0e64acc838cf30b06506c28181c50e7e040c13a84e3158a19840d08537030e00e201fc0c520260714078805710321cfc34e810315962a6c2d985bd007e03340418ac515b217bc8588a83147a0bdc74a8902807f03148098fc9038a00fc143986080eb16f40508075148d00fe2de85b31dd6031480980f102062b2c40c80571f9207dc34e803b19e6025c065818302ba21c456c805715362b242b0859905922e844d2830106ae108c5cf803f159d0b262b092650b310a1eb75836e838b0314809881900ae3f2402980f104de3bec67983d7273e1a740818acb1536161c2de8eeb15922a0c2b090d31aad040e13a826f023a587401c852d25265ec41ef8fc881e3031480980f1020605de7e4805307d1040e07880c5102e0c2c9f6874908b6160c2e094b31ed6152207bc30b036d03c62c58ce31229031602b80c507b60f740be8fc913d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c01f85870986022c0e28dab068602bc40b93cf0192002c1878a0f0b050716045804f007e455c19b84131f924fbc14d8c712fb106ee17981ba837b21cc4d841bb837625ac4d841bb85e626c41798ac702ae2b64179805d019a2b4c5658621216229044e585f51c5506de0ab8acb0c42215c52089cb158e17d485d41af8bca17dc2f04179b4662b3a0abc05b1599055618489cd202e4e3a096cbe1154227fa090c05b00fa4152073c873214902360278acb00b62b345348a83159202349c28ad7134a0334439897515a641a47eb8a4c81bb013c565805700b600fc5588ad314d22a0c2a382f9011a2b5c4398df72652037489b8e552eea2b1c9a680e9002641d403782951abe23a44cc81d50c3e188c0c68a0512ea12e490140dda1d23f3c38640a380ae2b4c1cc805b00ae03740278acb011e03f456b89b1039e028a06ec05700b62b6405a8c5718aa1c344a1888a816b2b1c02e84c11595028e62b870d171e39ea047c39910e65cacbb48b4880af033456b8051011e1c0401f8ab10b66401462b805b234e0e6402b408f819a2b5c0208ac7019a023c0518c5510f22b6405a80dd01ce55dc56840dd95ae1fd48d6907d25ee2b3a05ac0a318aa21e402d805780ae2a6a051c08f0b1e016c1cc8a9b0106015a047ca83019a055a02dc27d00822b1c01f8ab101462b642de805b110a02d4417883306fa023c65783a515363ec409080bf128228f47f5861b029a496a05fc03f15622a6c17f8b892136449c564408f836e09f202dc08f017e055413e803f1562028c56c85bd01ba41acaa68fb11536243c69f8ac9189a0784cd98c5d107204b402d40dd811e02fc06e81558b7a09f441c80a3185207cc61040bf84fa20e40518ad90b7a023c05f80dd011e16f40518ad904fa00fc558906b121e2a6c7d8954d1a7e05545659365147a28ec4a081e11716291a0aac5bd007e161c9d381e51e4265e2047cad302aa023c565415594d22b4c0aa85bd01462b6401f8ab10b0e3fc40bc8ac90cf62a0c17990b519b225f45268c0f153638945684179807e45744bf8bb8811f055401f8ab101462b648048ac9011e345c13e896d0b7a0c2466c83992e19037613e8839014603746184121910a31541a6817880af00fc558805705e6469a05ac5bd2715020e1a68083159202be06280af016a01f448791988107020c0908ac8830705e462a4121824201f453441798b66161c9f08cc70169048609080b995ae5dd4051804f15962b44569874f017104862d98edb0e0e29a2065c03f10e60bba041c21d069a020c56480af807e16cc06586b1024202bc40c85890dd206f481d88f33219032e2d980c50e1a2f1462b91991df60ea419996ea818b028c01f8d0b10f21f040e4895510d616cc78b82cd122a160a041c0a3069a00fc0418ad7018a2afcbf58fdc818b0334bba8ad1019a087443990e90e1a16cc6898203007e2ac417f834d2ea227944a3894306c2025c06296a91ad5020e5648083011a29341798a828107033c02bc34d016900fe02b81570106032c01f80cd187e2b2c09ccac91dd62b4456985611d85020e02b80dd04f9015e041827d00822a0c563813905e6015a09cc08304fa010456385bd150620e40518ad9106e02fe614993a80af020c0658ac901462b6402b803f153629a410180bf0b4a2b2a05fc08304fa010456385bd15060c2c41c80a315b24e9c05f881908ba64ec4428c488107032c04180cd15ae3bac020803f00ae2a6c5648a83158e04e40278ad905e647fc5268a3d1a02586a09ccacd007e2b440658ac90106033456b8eeb07662b2c07e8561270a380c4d08c5d12d258fc2ef875b02725b12041c0cb007e2b4c5688a8301062b5c3a78e0c82a306ec69140f7811625f463940cb81962b3c0a8803f019603dc0668ad7235a278456c907d09522b420a8c0f7023703344d840f782a216cc01f97750236015c54d80f715ae020c0bc8a83194629a20bcc0cb159d03de0bc803f0236032c02b8a9b0306013c5658acd035e2c5c58c80f714e506be01f80cb20fa05448d68183009e2b2c7ad8a2f13a64b920c1c0cb28f505e60658155814651ec13e415182a2046e065811b00fa05540bc803f0f262b2c56b9775235a02e20bcc179023616cc60e8a8282f3046c03e8157811a2b5a0aac5b3271607ca08dcac700ba2b2c01f80cb20fa015c54d855b00822b5c13e808302362c5c5478b0d05ee17d44828c2d1de5046e0208ad704fa020c02e803f019641f402b8a9b023621cc956884d07d62a0c565855b05ee31bc343411b80ae2a6c020827d00ba2b2c2ad8ad902360bdc8608bea8237010456b80831505032e065805d159600fc02b8a9b02360554051827d0b6e2b640208bdf15c63cf45358ae5355e06bc71641558236032c02e803f00ae054406689e115ae2b644ad8add1f31054602e8acb007e015c54d97751362020c54182f7023a2b945908a770ab638a208ecac70ab63fca08dc0cb0207044c4d840f79ece3994bc940f1b4b25aa2065c5b3236e5c0c2d980c53256161a062c5b31d4d02e656691d315a500fe05c803f04f902e605c8ad7007f010401f8ac68173031407b8ad901e2033405c90b11482272c06680ca81ef21cc21991b103ea21b205cc61b01ee02e456c40f7807e430a078c03f00ba4952062c03f00ba495406240e98a1a2b1a062c0c5019a) (ReplayFast.packedGroup 6 0x2ac402d805715b2347452089cb01462b4c0058a831476151c775867d23de253451e8d011f62033caa685590a8a35d411490471cfe0fb412c83c280af013c56580511592015c02d805d10e64404c978849158e03a4567874b29b101760ab805101462b4c2a3805b1dd6002c541803f15622b5c07e916680af029400581d700822a6c01f804f1596002c028805b2a9a21cc02b917d1eee4d7c3cf8ac914d22b3c2b0903e80af014402080e701950146005805b007e2ac402b8051234d015e03e80570205014603e805700ba2b2c00580411536028c0288ad710e6429408e8ad280fb00fc02b805d1596002c020954d00b62b1c9a680e903b9015e2c780411536028c02d808300ae01f4445818280af00fc55880411536163c041805b0016469a020c08d02ae15b402e8acb0bea015c00580410102481c06e8ad88083015c04681570ada017456585f5014601042dd8ad321ca02fc30d8e3515b10106046804115ae015c089839d0ada028c005805b007e02bc43980c4811b028c569808f011a2b1c02b804f1596028c0ab85b300fa41ac56b8e712342474a062c1d516b102fe1ce80bb0b7643944328832811f02341ce805702422b1a046c00b00b600fc55891a700ae002c06e81568103028c569405780ae2b1c564805700ba2b2c0ab80a31fc22b4a02bc00b1506028c569803f011a028c0ab805b00ae44040408ad911163a64565901d032a42c2040c08d00ae4404051887301c22b5a02bc03f156202340ab8057009e2b2c05f970f159215849c28929159e1a7c66a40578146002c02d803f15b2015c0478acb187e020415d81c8817f055c02d803f1562013c565887315ae3bac2fc801f25d902e601f8ab1009e2b2c439917315ad02d682e81ae811b002c04680a58016016c01f948e8147033402bcad712da002e00580cd15ae015c028408f9dde2b62005c0571362015c569805d1596002c0ab8ac7016a3f8456c910d1591015e179800b8016015c1d1808f014a028c05780bf00fa02e205fc05700160294051879300b62b2c563934d01d22b445678ad30e9a30f2057c121019102960478057019a27cc4d8408f80ae005c005805b011e2b6406291ff147a340471080a5183a1c1c2e38f6503862b22052c00b011e2b640628cda8147015c1d180170e0a3974877408f80ae002c02d804f15962f2c09c405780b6002c0478ad70146015c057803f15622a6c052804f00a23bac0418eaf1aae1f3c4d040af8016023c56b80a3014a25bc8d68157009e2b2c2fc805b00ae01441cc8155025a06e46d583eb108628a44b28c5b138a00fcbf2808b082609fc0d18eeb15622b2456786770ac22b446d784f10bba177c224905c814b002c0478ad70146015c56c805b01ca02bc184803f1dd647fc51d8a3d1c422b443d881c5014a41fca5281fd22aa2f84a53901f01ee4e1c98687f71a72455c6e540a3811e2b5c020800b00b600fc5588ac70146222c05f85b318aa32c41be8c68817f016c04780a3111600fc56b800b015e0e6418481632e56088c0a640a3811e2b5c0278acb00822b1c05f81570016016c0518138817f2b5c0ab804f159617e454d808313c6073a047c00b007e2ac40668c3f011e2a6c17f80bf0196163c041934d15a229a496a8ad2817f00fc558808f1526002c0668c68811f002c61f8acb023621cc04780cd128602fa08dc30907320334b95970d0e19023e00580cd2eea30fc04781b715b102fe00597750732173c83e815700b600fc56c8621216228f471086f70dea07f42468be1294e4c340c086672c32031c0aa400b807e2ac408d8a9b05fe002c02e8acb02ae06f42fa855b03ba06ec00b800b00ba046c4d8805b02ce3c2c8528873203602fa0eed061159d06f60058ac68237002c08d8399001606ec02d8b99019206f40eac8332652171a064c05d1596016c074815700ba2b2c56c8621158e2f8c85840af80b63bac05f400b8376002c06680af00fa059c7e6870d1df6315c19997d8815f055c00580af03760334628887301922b641d1832d06123f240ea81c92091075630d901d2f72552a0e4c7a7134e42c2064c03f15b2005c02d8a9b1e163ec4bbd8a3d15a61e9c0628e891591031602d8eea815f00fc558800b18a221cc56c80cd037655dc68b400b815e002c0e480c903aa03144b787f483ab2b5c0278acb1592016c77581570bf2073e7358ad281932b5c0ab804f159617e402d8eeb1bba2f2c06441c9815e002c56c81c91bba0cc4c9d40af801600fc55885b318aa32c41be83a3015e015c4c3400b8376016c005888b01ca073c0908056839f2b240058ad900b63bac44581bb002e07247b281cf147a388468087070387005c0ab8a4d159e586c24c8a9b0386094a0e7c03f1fde216c5648acf082e126448d94a7012e07f40ee859c8393016c77581bb2aee02fa0e2c1571596065651e8d01020f4e1456440bf95b200fc7d88a93017d039656c803f00b60df41d1839900ae3ec477580bf9b6602fa005c15700b6013c565887900160e640578ad315923bac0ca8561020e271a005c8790016039441a81c50e1a078c2c383391cdd071636f858281cb073443c804f1596209c0e280e50d6207a40f886e3175e1a120e2cad70d12055a005cad702ae013c56585f910f2016c00585b3104e3bac51a80c9b02628bc6808da11591002e43c804f0376)) (q (ReplayFast.packedGroup 6 0x1ab205fc98506a9028e005961315a9016602c887d0d621f043b987410146013cb4b854d1e5202fcc798039086a372205fc05910fa1f0443540b9903a285c67f80b7820e2b3202cc7c10d621dcc3a080592ade02bc25b80a32d2e21d4775804f1596207450c8a1712d233fc157804f159636847e240598f821ac405180b710e261443e080b710e263cc3b986b10e82028c9d286e900b2607a05bc7730f821ac44858875015e1d040278acb0e26186c25b87d9103a28645108c5d12d2272c56b86bd014a358c41e85e1159a0a4c09e86770a824f32052c5f91599028e3b98e4c80a721f4086404b8622491c4fb402d806a10c4188804f009600cc016837b116e0b2c1f083e91b7e054c097402d809600dc01a8431009e1fc416582cf04e253e4b19837d005a5f5c75f85a30c96117405788d121ed00b60058ad5001600d4025804f006e10c43f882cf2c66428c27d978900a61a0c30d82cb29f20df404b831101460e5c5e880db07d600b2051c00b009600d4027803708621fc41679633214613ecbc480530d06186c16594f906fa025c18880a32ba60f8c1b783eb0b0e00b66b68a2b005a2be2051c00b0622012c40c803520fa013c01b84310fe20b3cb1990a309f65e2416594f906fa09c412b8acb15820ec479a881f08ba2b3c5648a1900fa3cac6ea8561130a4f1418f80be80a700cc01b84310622013c9b595cd059e1fc2025c311009e10c4025805333a2028a046ca1719fe409203ed07d103e2864462872514ea2c5c95c8a8e80a73aec0528590809700d42188311009e0dec025820f1d76014c2e48dbf049204ba029c311086200d41ba839506f6083c046823b289213ec03e95431e2e098c0298662811b4a0c7cd899e80fb13ec188843106ea0df401a804f159658cc03e91ad0d9e28bc64b881f015d01f603e8b1c8097002c188843106ea0df41bd81fd006a013c10a907d03823d7404683e907d605fcb19879f00962c8c7968d84809741f463a40358016012c188843106f600d47ae915b05963e6c13d802700460a5c05b8cbf06ea0df42e4805d15aa00e429a85330b5e5ffa05bc31108620dec10a94491b121acc68c80390f8e58cc029c527100d00d6188843100960dec01a81c105960f5c75d4035816e0c4421883e907d6012c1ba837d06f607f456b80350e72172402e80390f3e14d429985af0016014c5918af706d62ca2029c821143e2e7c83f4035801602dc188843107d2054c1f5804b06ea0df41bd8ad7009e02e401a85c9011a04bca9095cd00a658cc33186830b0e02fc56a403588620c440278035006e023410a40b9862210c41f4837b009e17240468d4700160c44218837b2a4257342fe9632816f0c4421883e902a6012c1bd8ad7009e1e5405b80b9018a085478b800d011a00d494840c5848e2b5c02580b702a61e5427d810907d60c44218837506f6013c01b8033116e0b4c162812f2c66139430d80c501921fecca484a1095e002c0278acb076239247bd88411ac628a44928ae68193201cbdd86ea818b0cec69a40b989f60c44218837b0172085416990a32c6502e6188843107d20dec02786b5037202340bf93510dc902de00581530f2a13ec08483eb062210c41ba837b0e720e54a24839b046a1bac23380b70172172c07140b9809e2b2c4298f7b1f7a21045178a29132e25942bb90330bbd02de78b96330b5e1f1c66b404b88620c44027804b0fd60f82025c04b08620c4402780a5059e58cc05b81970d16428a05bc00b0622013c218804b014a0b3c9b582cb016e0f8c1f594f906fa58cc30d8257012e2b5c429888f0d06192c05c964706de2ef42c38fbd1042286450b8c5d19fe21042cc822e8173002c1be804f017236c48db8bbd017f207c50c8c5d0482210205cc00b06fa00cc04b804f159656641d8990b177a207c50c8a1718ba33fc4209025045d02de188804b13e2671a057c00b15a9029675d827b004643e2025c4310622013c05182710095028eb5d808c811f32fcb89830c8097095c02586c32c660c44027843103f653e404780b701de03cc0bb8038811f095c02584fb0d8658cc188804f086207eca7c837d15ae5a4c04786d3018d023e005879f15aa208450c8ad1118a31740278acb312e17fc4ea874f0875012e005808f2c662f9402580c316aa00e2025cad7011e58cc188804f086207eca7c837d0346025c02588211432285c62e88c519fe02945798fc5014502963cf8097009e2b2c8129361161a028c2e989328147025c02788411cea0fac6238cbf0f8e05ec01c404b8016013c5658b2315ee40545008b110ac240944d08d0112d258fc2ef85dd0eba1c644c28ecb009625e2047c00b0622013c21881fb29f20df404b861b1e2e2b540278acb1042285c67f820c811b0f8444e83e8810708e412294f88103119ca5a407d80161e7c597837506f60df4c6f407980f2618202ec00b10d61934438405b84ea10b44524057a3d2197461d40518aee15e403692968083002c56c908d19762b5201fc82134762a0a005c0a315a6055c2a380511592015c526804115360284005805b1dd62a0c01f8ab11cee2b640278acb017201749b089a522fa28147bb935f0f3e5824424405780a22b240518ad300162a0c0208a9b02ae00fc558805715b2347451d801f15ae01f45638e9920122b2a03ec0411536055c0288ac9007e) (q (ReplayFast.packedGroup 6 0x207450b8c0b1b9e2b443ba8a21139633fc1a683b327ee059433b86790a7602cc0c7d843159502ce74b8c4f0f7a02ca0b2cacd30862b2c9c2907301d103f60b0801115062b3440e8a17181628641c781e11072007c558816515b20e2c6e780fd15a26274c214165805600b20b0ca83103a287c5cf8a1918ba307c1c78a4d03c20df430d8eeb21ce02ec56385af091a25fc0fc816115ae358c45a8325062215e41bb880f1db1058630d8a831dd607841c78a4d017616bc4bf8011159a14bc56c8621031100465418acd103a28844e58a1f173e25d45028a19071e2934811821d03c22b4c2a381610176004430d90e70b5e2b1c246897f1d36394425684b308e2005445788b11166263c47d81f90cfe05940c78db7003637643b841f981d206262f48aca80230784541838f149a2b4c0b080bb159a151c40e8a211396287c4ba902306fa33a4715818903f212344bf84b30022385c07f85b50b423d8407481f283f32a0c5668ad3103a28844e5838f1c56058450b8c0b149a078472480e91596013cce54161959a207451089cb142e33fc50f8b9f15923bac78a922d23de33a43d587a902c239fa0c2c1850a6200e20fbd02303c2084405d85af1e2e35dc40e8ad9181a2b2a0f9c5f31595075e40e8499142e33fc91591c30f761ef482940e58176322c862925104223b4406e82cd05aa205c4d9845f0e91038e29995210fae0b541bd40e18b5e149425040dd81760e6c1bb40d58d661ad4beb409581763b42033c0d5156202540338f9f24c61cccc53406781ba35dc3e28641009e019c07080e325823b1c16381f881c7035455840e19aee1f1406a874504ea2ac206ec0d501c62ac206dd7d706f503566bb87c50cae194c06a87753252186c06d8067009e19046bb80d50eea194cc6391a70aa258c206dc775009e289c1d984d50be2671c0728ad881ab35dc3e286530c82013c06a86b709ba1d24161806703ad035606e91eb1aee1f1406e8273009e19041d980db01aa5a140f940d581aa1d2c02786410c362b5cb6a8a2918163fac56c40db9aee1f1405780dd04e607dc35c80d51f3e1dcc3a5864101c2036c8068bcf00a7022c02940e1809e02bc30d80e083ef013c32083b31aee4f3c0f9d1a705d610f4cb541d78242350206ec0d51f3e1dcc06e80ae80f3696403c40dd8e960374c83805281ab35dc3e286570ca664a4027864103e6205c35b86b100ce07dc090880505860bac1748745234e135401480d520b269640eb41f982422012070c6cb01c2208450c8a17003e60e20fbd7d70242145c40282c706f507ce6bb87c50e86019c1618805009e1904090400b8016237a0f2c00b1089078600597aa83bb002c50041d7801665da0eac00b1c21073e00592708393002c48340678016019a0e2c00b2f1d070e0058e46837b002cbbb41bb801664720dcc00b2d9506de0059600832f002c88a4195801617120c1c00b075d05ee00583b082ef002c4434167801629e20b1c00b1621055e005888c82ab002c591414d80160eb20a1c00b075504e60058aaa825b002c59441218016222208ec00b111d046e00585ca8227002c57b410d80161732081c00b14b903de005871081e7002c38440ef80162c6a073c00b0e1d03963ba87c5253e1d142f89831102e095c1658109109e0dec1f582da81c7195c3298d770f8a1dd4c9480950725038654b90d714fd03763208bbb103903569e780d481b7078ccb140d5a0b2206a066c059186d032e7e6804f072a0c247e497d72dd661841ba834502fa59fa02ccc5d009e2b2ccd98c01157217ac5454053a77a162a015c00b0e162b5402c804f15961c4c3ec802b019a2b3c56b80fd00a60c7434f80cb01aa2b2405f881d1ac60c7c06d89d081ab1f04b1988ad1e2e0fac02d902318c1032e005869f009e2b2c4298a9b1eb20bdc6308e5b103e0fe41fb87691432287c50b8d69117626145cf8b5f13f243b4103895f198614747c787be80a703340298059159e00ac3e0804f01fa2b5c1d98acb019603546b288ac81ab013c56b80fd153635140278acb07662b5c07e80cb15060c2c3a587690ed625446b1881d07d64b8450c8a1f1442051c0a180dd193e307c5cf89cb0c36187c31193330cfe21c45638539175a3f24342803b2dd603541a48537039a12343518b4f1985037640e8c971d95032e775881d1432325c62e963f1d96032c42040db8ed247d2066c0531599032e3b495de8057016402987d9009e2b3407e8ab115ae2b3c0158a9b01964d34066881f18c2396c50f83eb33660fd41f994030ed2229c92e8fc916e62934b75892d068a0d241ca81cd14d2004c91b40cb8d3e2ac4566804f1596214c38980cb158e033440f8c611cb6286450f8a1707ea0fcc3b48969130a2e7c6ce8d69060e0ef44fc88930bc6113c25f8918819b0df46b183eb3366500c7e496eb0689032e34f881d1a361bbc8418a1908ee11bc1dd83bd076a2534b08402b959e1a7c558804f1596214c17f9083159e1a7c55882ff017e163c56680fd15ae1c4c2b3856905fe0d346b1881d07ea0fcc50c8a1f142e31745cf8b5f1eb61da46b48b7311b227e4449820712be330c28e87bf2d5a00ac7c78365071202b205fd0851591014e00580590f82013c565805310fa30ac27d8ad515362ac45648acf05fe1a7c2b092bf093202fa064c91f11260ee435140c58932) (ReplayFast.packedGroup 6 0xbd440c43cf955a00b456143cda4a212842a9803924c216a21e5c55b03110f060f7839530210ebe43e83ae8777322c2d8928b251a46dc2d395930942153434943b58c9216c49458583236e335c8f3992c85d71c0c175880487630b0c16443af90da1b743e39584875b1d2c6cb43ab872e38da1d4cc6b2d1d0e9e2508cd710f616240f894b2874b56143e443a3af360b221c2c013070a08c21cfc6a7093249a20f2c9b303ca670a1cec9b32fae1ce4b1a439b8dd23afc4278cd30b150e661a2834903de060a1c9c3971cba08a216ac703070d095e35388532bea055c38183870726186c1388dcf05d628ec4628399109e0b34afc84b7170613f439593ed100e095c16a83e887330b0c42786b31c4e57e21c9c703070e0b24161838b970606221c3c6b514110e0e15c911c87031acc23f86e286e71c0c0f78cf90db21baa1b5c2c330c10d9616182cc86330c64201834506865c4c1a8435f8112206436c932686b31d4c3a88d6884c721d4297826326d50d5e43d97d88533188414c4355896e06221a8c40105b2054219ec4031e9a31f4b89834506920e54a6b433b969625ec3508bb71ae2113c6dc4271852e09c401c43398d42097c0e98207119502d64b488c50672176c2ec80b4867325a44a683c90e3a097c0d7433782fe04c2199c18931ea0b32187d1051dfe65d4164400b82aa002c7118dde842b43b445d40b58e56177412f85670169068624d846f184900261998a8300121d2c0d08179086e591c01980370612332c3e6992910321adcbeb903706f60b2c7a6874505b60094098884f067a61820d0d78926520d64325811c80130ccc541800930922b5a004c74b001205e60bc8ad280133c5c1848ccb265200247e491eb2dd65f5cc3083510b5e05f4ac2843110c614ac098802323ed002666493290612332c19b87cb10fe218c9bd89bf01860dd41ca91a3042a202400686b903821d1c16d802503420024187433799923c5c43895852c660c248f588190d6e5f5c2d785ab0a56043464a91f7045269547c84333805606d488f43318a8e33a42e8867e836b21d40da852e865b158406243258d4e1ecc5ff41ed8b6207b2168ca1904b6285a0e3d433103902c60588038832f285c3548cff17b22e8a055c5611432071c3ad963e812b53d4168811e80cf2a0c00881e120460e3c526809500ce2b240728c8b01760c5c568861b0c9625cc3538ad9082e1ec4741885e80cf00440f08a83071e29340338095032e02aa18fc5bf048102ae3ec866d103a287c50b8975173e302c67f80ab15b20c7c40790c9057e218431d90291e290c7e6ab8d8717ce05bca0588608157332c015856109f65442033ca83071e29340f0801100ce02562468499218a2b22033ca83071e29340cb9023166e0784008837d015600dc0338ac9012a039420b958515a2104456c406786fa2a0c00881e1166e408c0cb838f01560ab45698067103a287c50b8b9f19fe0c7c6ad8d870c3605bc1ac886715b102ae5698a4d062e2b249df881d15a2286450f8a17140a25d45cf8c0b19fe0c7c6ad8d87065a00e405586390c5e38ba055c16f129a293405588af002a12cc1928cf50dfa1aac0fe94072cc60af442c8ad8865b025c0b7894d0a1602ac4578015096612c4233832519ea331437e86ab159e07f4a03837905620af43f088590e962b643e594f930150c960b7861b0f3e1e9c3d587db15b210ac776963301da01145fc40ab812e236478180ab0f560bf402286fd03fa0adc15e837907962164558843115b10c7e40785610dea332c3d38ad8862f494464542e595922b1c2ac90828457187411542e185c20b92180c2fb2055034631380d085e712641c342258e9e089210dc6b304350bbe2e7866a85d3173c33340098b9e0022097c5cf025d04d62e7813485b7173c26f42d38b9e1392098c5cf02610b3e2e78660859b17c456542c98bda2b2a162d94f15950b0ebd78aca85773e1c56542b589ae2b2a091c123159504a60948aca855f134456542978cae2b2a14ac647159509f63218aca84f71904565427389b62b2a138c653159509762668aca84b31374565425389aa2b2a115c5f50455093e1c1879a800717fc001424990723602122cb8d0aad090644187b884735614ae642358e063622027c04f126108be4d9912c84530e5c73c4223a4a25f3210dd3cf1279083618b8c7a83f757b42a741f78d620e020c2c311185d059e1ca8c0282c31ad497841018b7e040207ec77f056903b643b866481bb21d454040b3a046059a033c8cd15a10046541838f149a078440e8a19142e25a4605801102c202cc0768ac90176392406e85af102e0c4407e84b7030a013c0338f42830b2b2c9a680e90bb903b60b08acd103a285c67f8a1f173e4e14916818515961eec07640dd95060e3c5268acd20460784ae880dd082e07da0c2c16115062b3440e8a1719fe302c50f8b9f071e07841a684991e2a4e146ab8acb101e159402782bf15b240a47764165aba232d406e40b382c20044541881d142e302c50c838f149a408c0f0837d12fe02cc29884a5289a03f41889529030a574207ecab1003e2b5c07e8ad910ea06d207ed1ff10ae1e7c94f40b382c200445418acd103a285c605838f149a07841a6837d01fa2b5c2978ad91b9e2b443ba80b31562216c7c58857082e075c3cf8ac90e82205c86340b3959a)))) (q (q (ReplayFast.packedGroup 6 0x253464f87131996139c54d8ad3159e2b34558854720320bfc1e183c5035a0adc08a810f019235a474982810fc9130625d80532cfa008c16380af01962b3225dc0532cfa008c93b840b015e023443b939b18a214148c785b12ffd014e25d8023080602bc0298ad91f625e1c50b8c0b189e2b32029c053004649dc2018fb1015e094c0c4861b2f0512ee01180532886100c057808d1f622b4c6098ad887a749dc201825306660f4a029c08d015e008c201805282b7056c2c343d38b16135c939437f95924d8404b9861021233921b8ce9513090d8e9db88570c422bba19bc2cd220a0b22187c4bb15990a9e1e98c9d109d09e650b8c0b04a30f7c56c422faf0e285c10fcc0b033f620456c415b86660c3c2c14135866e252c09840cb95a22b4c0bc950080a73ec4b6b4033959a3d0c3108ad880470dc48f280230196014c01986b71cf5032e011944b2d0a07141b891e5109e1d2c057808d0046512cb4288251432327c50b8cff1996119c1bf934100eb4e145784033a896332c3db808b23ca014c03a822f0b161adc22c8819019658d4019819f026a056a011c37123ca213c3db808b004a008c1848349068a0e54153800d2b65008e1b891e5109e31443ba815733521edc045928b0e96008c09b8025015e023418e82510b0e162cad9868f0d06505c905815b0312624c0848467104a285c5af8c0b143e281450c8969193e3ec45698135006609e448a879f1a6646d43f087df0d9a183c1b182890d8a087ccc4880f09d213cc2f1437186e2213cb3e8943289602bc046874b097b209450f8b9f097a2b444b08ad2897b13045868b0f1ca2129c32a44bb8c4247fa254cc352295118e281824488bb30d41efcad11592494c56942b5856a0f7a22acc4f26ca2bba21bc45523fd0dfe9d88b0a86e302bc0468943159e2b64568884d109e1a843a5881f1432285c64f88c518161b14233837115920dfc4418ad32296281c929861b06a90dfe0e283718b16160c04585b10a150bc6184906f2515014e42780530f6d0b1e93b84030f1e120425d87270b1509ae38f80288017002c0b14251801a4f3c3db808b06920d140f1818282e7094c19941679f925bac1a440cba09649ac69d407588060c2ca6a87b70f0226a40458183309a078c03a8818814f16aca9285a6811b0df404680af09be0dfc0b9839104d6137c1be808d015e05cc1c880a706122064288967d004e032cd0f96471f920bc456884a9039a6a32065c0af02e60e4404684df002e029cb3e837d0612206428880f302ce332c2188439086e032c1289649097a0dc4b2e4251804a0c2423140a782e6137c28684f1002e02341be80af0722009418482c71032144422e82510f16582c05384639f52162c23d97d7343e6184c3581308153578caec40a786120d0405380a92fb2118c28487fb10022a22128c4df06fa02340578173072213c418488190a220b1c1bf8157109257241a082508a1b137c1bf802508065354426850b993a055a278c37d011a02bc0b9839106fe09ac26f44e59dd61394564426b802e046c0e2871f195a120410781e302ce092c07987fd109108be08d858682e7137c1bf808d06120df48c080891f2609ac0f1858b08f636c4c30817301fe08dc11744e596ba4092135c4df04d602348c0830901120df4be2437fb3521394201974709be02bc1c8837f039a334c0f7858b08ce13fc2838acf351a5114568869d326d0dfe26f8025004e0df404680af07221394ba382510f1e0dfcb224251802e03cc254825104224eaa272d74709be0094057808d06120df47c983430f6e0734568839103de6a3226fc0af011a0c241be92771f260d141a1808b005207ac1c844a9802e03cc12a4313841e0c4a22ec08d06120df4b428017058e100c93b845d0b163ea4905847b2fae06241bb821104e111761848cd30666029c15797d8858f0234184881906fa0d14254884d109e022c22e8c9d0b0616c40ab40a7841e029ca6340a98612160423d871f343e083c053c377049606041638440811b02bc05199a92d0a3bac1be84df014e139456c8ac909ba023466540a789e2028cb4299a91dd60df426f80cf12862b3c56c8ac9159a2a6c26e8ab1199659f405480a7069e286451080bf0ac22b4c4b489cb22f23ae48178ce889e3028cb4299a906fa137c05784e590a6138e7d88eeb22d9137e20193de89bb207405744db8d3e1ea45ff44d989ae3dac16682c909fe599226bc5870b161a0c27f818889ab188465244d18dd207346e144cd94b635fc52c44c1961a44cc58544bf959e05e436244bdb21a36fa25cc0290b0e056442744b38f6e4794a2c42a99092213415481891e320b22258c273031112be3818c4089534f3cb0697d8894b205c35c86b7182112861298746893b048c24b8fff0585126e5a788c72ad62374056449784b21adc3a0420988461ef4104910e890f007cab6448584a65c9a23cc95f230a257c37b86f50412125a230c95f092e1bf222fd4731b05116ecb88039052a0622017c02f0c79115630d8188887b10f43a0443f8e82350c21ec253005110ee1c08387076110d642b88910ced10ae36286cd0d4a0a3ccc444118a7a1eb451b8c8087ef00a41f4c12305910f9613983df84fa06221eed645010e4a2a170c62d0c5621543f1828d05663cbc17043db84a606221ecc12305990f4e0ab884c87a3) (ReplayFast.packedGroup 6 0x27e64f979d2de218c49db93711f0a15848ec8d3123261244756809f099900de427840700123dac2c094b329e6316401b82d2824f2a1c54b8a8f24a62a42081cf2700460c440048103011a211cafc926f0a0a162c7b594f30276564c34b82ef006f00dc75d84170319040e1888103004e141c2c58f6b29e64be2081c31100520a741f381850eb23dacad9812f0569008e0118877014e049ca218009125608bc0818138845f008c43b80a7024e37149cd944b1dfa2b3c3a593b8814f16c432580a6824f049c05741038226040c0508ccb02aa158454182f7073d049e011939b0e96512c0938b570ef605649dc8ace824f00248684023824e0c7c0114127815e008c2df8009024e448c86c8087046e1edc5ab822f1de2103414d826d21721ac43a3868105b6154c13d8693267a0b22136d20b28361d1a11bcad9046e3ec400481e1311108de011812721b2119c2df800903c2053c337412795b2008c2df8127046e053c00491e51de21dec35890b90b7e078492284b931ae09b43a182418f3e3cc211bcad90012078440f8a1716be302c50c8127004616fc06782371f623fbc42c861b04724d9431b8a9f00022ad211cd20d031108de425822f8f6e57e42df87ff04ee1de20dcc25309ae067e9fb98d6824f008c2df8127037600240f0814f08ba056a0a7c583053e120436d95fa824f00240f0881f142e302c56c80230b7e0f7c2c1920b031203ce30d914a8183160c2c38f6b066d008e01188832bda03cc06080ae81e716c412040c19f6200240f08821142e302c5af8d8f10b6186c0a782a8804702bc0118127033e4a2c2d8858301824794358877b236e12040ac802905361d1c34082da8183017c00b8009029a0784bc38a19194e03041f5815929e6575407989b715062adc19782f731f22db2060c583109e4ef422c80c0833f00240118ad903c2208450b8c0b25de2b22093c023001207840cf81b9251616c402f85830902049c1f595f92a9a3ec4bc38573142e3edc54b41278046067c0dc800925163dac0938fb1045d049e2d88583090246dc09393ed08a20b641e641b98012078413c8820833f008c00481e12f0e286464f819f251616c402f8583046e119c0dc884f07d615cc17b8b6d154e28b47ed42379e4e19620cfd787142e302c0f083df152e2c7c5938aaf15f61a8417b92be804700240f08821142e302c011819f23ca1ac43bd808d15b23fbccef861b0f3e0b243a18153053610320cfc00903c2208450b8c0b033e023456c8fef0c360b2410fc18903473dac30c419f804600240f08821142e302c42687b7033a2b647f7861b059212cc0c4419d87b2048c905819bacca0b22011c00903c2208450b8023011a3ec410f40238046002400b814d03c2213442784d918ca1e4409a8f6b02462dfc2c58fb10d0611fc36d86e10312138401b82a304aa209450b8c0b15b22b4c91c99d6826b0b2419b966480470024bc38a171816008c0468fb1033d0236afc84d9176249b48fd82cc8047002409a884d109e02347d88022826b4a2c13d80c79ed60b22046c4d90f2e09fc3a583b32f0e285c5af8c0b143223140f08a83159e2b645648ad315362b448a286a11baa074c85384110046014e1c18bc080472b44bc38a1716be302c6c7923915a5002604680af0046102420582c700120224b428053199666a44128a19142e327c67f80c7061246041cb81cd026a025c0cd93611599066e5788e7b0b161a747a5413586ea0ddc21c949f033a08dc07f40c7815e023401192770012014cb3e96853352209451089cb142e33fc5af8a1f140a28644b48ccb019e139c2018ab115922b4c5668eeb153615849c185471d7233a417f8111092a39fc8238f8f0519014e01180af00125a140678403011a2b645588ac9104a285c6058053159a3bac7c58d1d03ad014ecd4800880672bec9c28b148013008c16380af011a0c740298033199659f4063819b001204d425e419b8046014c01980c7199602bc0468acd1592208471c8a16818f0c2493b840b10ee4e6c28385051e1a463c94786970c9e194411c9599018e64ac2c54173b39a47fa019c19b00a6008c057808d02e6068c4108a17181600cc09ac3090816100c8f58fc92dd62064beb813530c1068e029817305020c2401192770816102420180af011a208450f8a17173e302c0d18ad915a25ce420b97d523fe5d4430d81fd320a0b220d1c8190f16094c35c8fc903125f5c14b8271015260c4c8a41738336008c93b8403015e023408d871f034605cc4108a17181633fc56c8a4d159a2ac45648eeb08aa107c2b093611906459404f417382b605cc2c342818336008c16380af011a2b640ab882518a2287c5028ad3228a2b340bc8da883375d1c01182c7080602bc046819b104a287c50b8b9f181633fc1408acf15b229345698ab11592503c921856126e23e146ce8491013d0a0601183d32ff5066e0119277058e014c20580af011a16c41788583251a119c281819b228e1a4c30d84a8831b053c56c410f94a24d9453040c9965a4d9457a4053804649dc26084bb00a659f466582c708060fac057808d104a28844e580c9159a2b3c5268ad315362ac417f841b0d3e420c087818d0661043e2a38825143e2e7c5028a19193e139c0878ce706da1f7499f8b72821f139c60287e30ec64442064c825142e2d7c50f8a051432)) (q (ReplayFast.packedGroup 6 0x327c51089cb143e2e7c01f8a8319962b3456980cb0a8e1a7c26d97d30162021c52680a91536230c05c8b731696188c0c58ce8817317ec95e40b18b6a27a43ff40a988623afc18889e905ce3f2483b837b02f608441ce8f17049a58ca035c5690d3e231c77b90ed00d64e4a01fc03f015d021e3b08d9e807f008c00580b9199500de98881570eea213c06495f88067049c410400b95b202bc00580370012008c41c801121822b345418acf1562137417c8a19142e288464f8ca71816272c86a98e70e2642c44c087d91326263c34f95db0ede375a005c0af0012008c008800b006e208450b8c0b006600fc043861b04e22ac48b691a7194a105c108879f04d242c43ba884f02761032043c0090046037201fc0af001200dc00580330c363ec48b6403795b202bc04380232622055c3ba803700160024008803f0b6a02a4652879f12a21ffa054c5b50c36188431a863721ca2c2c5458aa3103e0bdc34f82091432285c85e8e0f118e074c876403f8012008c00880872622055c3ba87d90e2600dc1d9800b1072208450c8a171442329c4b48c0b139600fc8ec885b10ae627420b879f109e0facafc84e701de4fb401d8acd01520b9c1bd837502f608fc11d8435100e17ec29c85030cfa162c567935300be2a0c9c98dc303b6227c6b488f11e06045c28c81ae815300445418acf149a208451089cb1432327c6cd8a9b05ee4e8447181db08ce35a487892af0d89021e05780090046004461a91ff007f008c860803795b2008c005800900660a5c138803f006e02ba01fd31104ea055c054877504a657ea01bc0230016002406e803384720b240c485b50345002e56c80af006e00fc3ba800b0066008c00480111506208450c8a17194e302c67f836308aa2b3c42a8acd010e264c8988326810f204c6ab977c807f008c004800b015e0044060400b807e002c56c403f806600dc011800921d61dd44278ef102761034789829b054a09b42c585830666046c12c80f901f6635c35c8b790fde0954a47400b8046002c011803302b6046c01b80090022208450b8c0b007e162c9058436807f0024011801102b616040438c9d23fe2034ce682f9120100ce01b8023001200fc3ba884f2bf2101c05780c9059e00444108a1719fe00cc0088821142e302c064845506c6105c3cf901301de4fb407585870b16046c9058503122a09d41eb84a330c214dc05840eba026635c07540ef8d6e134c3a040eb8236130c7b594b31182160c0c3920b0a06245413a8fe88193094c16680c7893a04a4af1403f804600fc56c800b8226002c077403f95b2008c00480111042285c605803f08aa0d8c42a80c8807f002401180111042285c01f858b2416062430d9200807f008c01f82a707d60024063920b0312037630d80c9802263aa063c0c70022208450f8b9f142e160c07580fb019231fc20b837903fa5584b7b885526cd032602f8011104228646538a831d620ca2063c11b1ed60cdc2c1403f82460cdc2c58583010e046a01bc0370046055c004803f109a21245ab815902a6162c90585ef015e2b64008808c807f00245ac40378046055c56c9311006e008c0ab931115b200240088821142e302c01f914506c500fe004802302ae4c44154861b027100de09680ef02aa058c0ee8ea280470024011803701ba512c0fd90cf2736332477880290f2e05642c5847f0daa471a01bc037148600fa060c821142e302c65491fe807f02bc0048067007e119c4108a19193e00dca218acf15a20eb47ed403f806e162c3908efd1b2d00de0118037007e02ec2d88583168211644d9928d11de00e494598d704260ddc1be9247085a43940b28009037a2b642d5809f8c36023201fc023006e4a2c2d8928d2b26160c23186930c3602bc004803f15b10236d0c881e807f42c451e8c9700ce207a01bc0af006e008c01f85bf2172491414f85831366635c04386db0dbe1b440db96452f96072a01fc08d15b2002401f8a171816027c06090b110aa0322046c009007e285c6058ad9004600dc06386b1011a42940978273001213648f2877b002e0d34858861b0592054c2aa802901ee0a6c10e84730e8668bc3cf87d506fa2164156882102e22b244338ad2818f002403397fe811b00dc04685bf029d0236011803700120234063877b23ca1014afc840709025914087858a818f094451e8e21192e68f4c3a408dabea02348f2884f026a048c6324037806e16fc00492450b06021c90580c70666040c5ab87b71de2103414d826c818f00dc2df85832416491406381031f02333c0cf40c7806e16fc2c1926f0046482c0048239059a186c13e80c72bf2211c23d81b9027306ec8a280671949031e427844d0309027e9db8ac8806f2b6404f8ac9006e031c40e8127824e285a063c009027204ec778840d16ae0a6c424826d0b165994063413b82b2054c2f3858a82732134097920b0966066a097c33303121a0c2c3409f801200dc04f881d142e2b64564812799fe1be2087d3110d1e1a3434181268193043c1c780c8824f213c20395f91ed61604460813318b2133c01c842f030d032660980c881832a5c8bf8a86813f4c44046819d0f6d00de00480370206030201bc037013e040e13c881c813f00245ac8683043e04d201bc009103a285c67f8c0b1432008c18881031092213c346808d024e027c23380370b15) (q (ReplayFast.packedGroup 6 0x13aa07ccacd228a2b445698acf15621e9440e8a19142e23146058bc11f16490c42c83bf04be2d2c8b893b281b32b648a29920801302bc004944301b102fe2388469017d03ae0b7886081b32b640048a430012001c83e80eb01b22b1c2ad9747184d03ce03588ba81df156c30097f481d720740048883142e302c8ff861b0551039657186a115c10376094829505910366af6800881a70bdc50a40cb82e21db2060c27b0b4d02fe1d48d6881532d5c0548027318d02e61298508810f11bc5a64069a41e2b22029c61b02bd0026057800915b1008e12998c6801300240038ac7103a285c605805301a6105c0118cfd1f622ac4846885700d203042be80f701ca293406580671506021c17c83ed25a501a650b8c0b156210845699243069a001c67e8ac901ee087443340238012014c3588ebf0012014c0118007158e207450b8c0b211a215c31a80d302e2156c3bd8a1f173e28646538a9b0846231c23c80b908ce265403494d5150502e6358877b000e2b1c8c186e3039a03dc0f780671a0e2a0a029c007158e2b4c40e8a171816287c5028a19183e327c3368839159e11d406980531562490c210908d10ae02fc05c80b10ab618d4cc38f0301b241e205ccab10842207450b8c0b2486287c5cf80b8817f207450b8c0b248611d450f8a051432307c2ac940f1be24edc47b99871e06263430b8e9324cd00f667f855922ca44a42878d9d0079014e56780d3082e001c5638ad3103a285c6058a1f173e25d41d980dd069a02fc033908d10ae014c0b88cfb057a330206ec0d3000e2b1c5698475103a285c6058a1f173e281450c8c1f193e2a6c2118425211a215c74880b90162156c31a99871e0635a406cce930fc20a248a840b98cda02e2069c81d1dca285a065c309072a07bc49d40c18016096473340bf8622100c19e86ed0f6d02e626d8d6e816b04cc01c40b18ab611dc91840a996ae10f204cc1ef01ed014e6528cab0a365632011c6b10ef60f94427845b04a657e2004cad115b2008c0048ad3015e163c3d1866d000e2b1c558881d1432287c50b8a05173e302c8f6923910ae677c2299243082e05c4029867b14d22a0c314811f0722293404383251add021e2ad863520f21804696405382e2163c10e86a7213a5d446b794070ab60c145054009801202ba005c27b031100265688ad915a600240438007158e001c40e8a171816379c30d800b00ce207450b8c0b1bce18d491c8171143e2e7c3d183b300a60d3467d82bd2ea1014e40e8a19183e285c6058de70c6a156c91c81710f46287c50291ed16be329c5418a9b05ee093c6aa90e11696231c7818899231601a4683860106520a441458d688017002c4278189059257e420383d507ae607c094825d055e00e41d886b502c203dc5bb400995b2001c1d98ad3010e014c7b18ae1150a1a84033881f1baa286450f8a1703b6074c4628a0518160022043cad315b21e8c40e8a19142e2314605923929aa105c3a594551e99014e40e8a19193e242201bc007158d008eb7380ae80170fa463240099bce48e43d1945d02e2014a003c0af0016021c568877b0d6233cc00389b308fe0e6a003c0090016008c008800719962b345418821142e33fc9c2808715a200dc55886b107a22b243bd8dc515a6151c51089cb16be287c4ba8a19194e2a6c8f2890107d6119c19484b5095a017c8918a4d01b2034c19886f12f9d021e0118acd0016001c6658009150600444108a171b8a2b4c2a38a211396287c5cf8a051432329c35380871562122c2b485670f422dc41988655240647b414682b101320d647e3889681330be41f781410651021e00480071506008c0088acd10422864653800b2be22b4c2a386550e9657c442783eb2bf20d4c240858b120206ac02f82f701ee134454d86b30d6a10c4c959448806f2a0c358877b109e0facafc84810b16017c2684007804600245418ad9006e2ac40038acd0022002c4108a171816021c3108fef10ae423418787850e060e047334087806e2ac40118acd15b2002454180111042285c6058f8b143e2e7c50c88c5194e001c10e82f90016021c3c28703109e0fac93e94bb064e231c5a581cd122225ec73186e515a25ce434e87b11b46107410540878016008c0ab90a501e60aa201bc023001657d40ab8785159a2b640048011103a285c605803709aa313c7aa879f082e2b44809884f0d6257e42408828806f008c00595f502ae2b3440e8a171816287c5cf878515b200245418011006e213c56897392bf252ec6d18dcf1b720af40b88481118e124c043406180c2026406f4087920201ae17d88ec807f1be4577400b815e2b3c0048023002200fc0058a83199615b40548ab1159a0be434f881f017e286450f8a21036a327c653894d21be26145cf89cb15a6576c06587130662021c26d80b1040a0c040c5806a81630be4876905d124637ec45d40a98012008c008803f00162a0c665856d2a9a2b3454d869f103e286450f8a171442327c65390df130a2e7c5af89cb2bb602a40158ad311860cc404384db022201ac463830121d902a600480230022002c541803f2a9a207c50c8c9f194e576c50f8b9f15621a7c4c28ccb21be23144a68a2315362b3456883390f6a032c43a884d07d602a430f87b3133a1d5c05a40a98ad242fcb8a403f815e2b3c00595f10012008c008881f1432) (ReplayFast.packedGroup 6 0x15d44c2407f8036002403388771996214c003807f1046286450f8b9f01a6553407196171856042c3cf9125130a156c780916915c1038e4118fbd143244944c240d390ee4c4203fc01b00122a0c03388771996001c83e80e30c96585c61584170f3e01fcaa693db153a2b8470d8a1f235e03b203fc00901c6585c20b88771856192c83e801b1506019c665800700fe2eb429988231432327c60f80ed0ab603bc069898481db239454e40e3a0fa006c0048a8300ce332c42980071f7a038caf6954d1689038e83e80671046286450b8c9f183e023c0778e0f01a72db417b82fd145a0882047cae301a62a7203fc875048d0146b498b96809f193c36195852c8d006e00d80ae807b29ac79e919525ad006e00d803d061233cc40e8009003600f402881b5009e0c2484f8ccb1432307c01b855b159a17d42bc857700be119c0718e7b0d660354c3085c90262102c1a486d7109d01961ca81ef00fe53d4c084051903a28844e58a1719fe28644b48c1f006e001c00488531f7a006c01e804f069a427c66580650bea15e40288ab0809f0c240048007080610c4027915b197e023c18c880902a20b2c49c837a807b002400d8ccb007a00ac35880370ab6624c0fb80650bea346c2338099230500f640e803d0012332c01b8a1915a2156c2478a9a807b002466580370ab600f400d840306163a0459d88211aa2287c02f8b9f266e07bcd4a40e3861a478c2c240658012006c84f8acc807b002400d909f007901467758ac909ca19e44da886f19dd006e5678009199600dc2ad93a30012006c01ecccb000e03a200dc00910ee3144004939b0e965d1c6658007007a2ac403280ed0f3e006c58c8ae1162e156c40e8a1f140a2e7c83e82d10fbe3944253998680371e7c563881d1432285c64f801b247e2b4200dcccb183e156c6ce8b210d42096c4c2801b0c020c1c2bc80511bae017c52d81cd30d901965678009199600dc2ad803d15622b444558a9a807b21dc4bb40238bea00f2004c0af15b2008c07187130012001c5638acd01d2207401ec6210ab6286450b8a210232307c4b48c0b139603e42bb85dd23b21c5422490028047001c03280e3007a043c01180091562469c3818cfc80471ac43ba8c5103ee008c7e5403d807a02ba087c06501c61dd406480e300ca1dd4afd40a9818e0b2201ec0e300ca0024003810f025a2b1c56c8acd159e2ac440e8a1718163e2c93e803d00222a0c17c8126807b001c03280e30d3e207450f8b9f15b2285c60590c9158e0d343ba830901520df409784170272215c01e879f1592125c0249a1f072104e620b8855327d02a6184806501c62b640048007103a285c605869f143e2e7c8648ac7069a1dd409784170272215c01e879f1592125c7e697d706f607f4661848d015216ba09cc41706123bac42a8138825f01940718ad90eea45b430d812e81531dd4c638253004e04b405492cf0596576206dc51f13f902a6c638253004e0094184849701524b3c35c80db214504e65fb81fd1f9a20641bd86b72fad04be1ed98c6825b1dd406380c902660c44afc83e307ce10bc1378039005209cc1ec411787d60b62087cad90012001c08780111042285c6058b5f022e3ec4aa68ac7159a2b3c54d8a8315621a7c1ae97cf1f1652ecaee4117800e002408780111042285c60580e300ca2b1c5668acf15362a0c17b811708461094093c69f1042285c6058a19297633ac9829082822f1dd442c885b0f3e186c24b89510761043e07180650012001c0878ac71f622b345678a9b1562207434f82ff041245b48418a170c56189c316855d0abe2d7caee849b0712545a087c77529a9038e07180ae81f3181c1b340e395b2038c07c908b15a1040e2ad8c4f0bea3872071cad10d4e2b6408781030012045c09380111042285c605812d23fe186ca47806502061e1438180e3071626ca071c06502061e141648703025a479c40c86b301aa5d3407082bb058a038c4038f13109d04b68f383111d7e1acc06a82c3076209c42169672824f040c0048007061239ec10d80d5024e186c13891ff147a325c410837d072208441bb41279cf6035410d810d0b55045e0049a28821f2b6401b806502061e14004810f022e00444108a19143e285c5cf8c0b23fe2a6c541973905ee1ec47d8898504ae44f453441178012040c01b810f00ca1e1454d87b1022e2ac4cef88f5147a29a464b8cf903de5e1c40b8e8729c5045e3d88a9b00ca040c3c280090616100c12b8b3b14d2044e4109967143d043e7758a9b159247fc2ac885d147a28ec4c2834f1925040e057810315b10126024809504e1040e08198e8807b302c8ec8cff0ab245d45a5803d19f5040e00490c1000e03e4315862d20fa2b1c5688acf0f6220746048a19143e285c4628b9f18165d44b9c82bd205a03ec67d833b077e097c88940fbabba47f2024d4f50176012207cc0091599019605780650012055c85280650012055c0038ac7159a2b4c5678c510b2a2a0a032c0af103a03e40048ad9228a055c50c8a1f142e23145cf8c0b159a2b4456980d92e724ac48a592cb0d4e39445b882bd2bea186c316848d205a677c55880312e9a25ec1a689131cf6019410540f9903a41f40048ad9228a001c50c8a1f142e327c4628b9f18162b1c5688ad3159e05e425f80f922962f049fe9a8d1e8e1bdc1d981ad0506))))) (q (q (q (ReplayFast.packedGroup 6 0xd7200ac00715ae00540b4881f1432016c5418ccb021e15b4035801b025a2c3a00dc7131506332c40f8a1918ba3cdc34f8c9f02ca007c50b8b5f143e2e7c2fc819d1eb645bccaa8841117622fc8fa83eb124e2bd40c5801b1552204c87681d3040e257c1ae88cf058209920c5c311115a1e7c43f888126cd05a6003805b00562a0c6658015021e15b440f8a1915ae01ae62e91ad1eb62874586405b800e54f400a810f15b22a0c0038ad7103e285c6058a1f173e1a7c50c8c5d193e0594035869900b604bc564405b80d615b402d406b903e286462e8f951599016e566881f1432317434f8c9f02ca4c040108983117e249c45d88d5142e2d7c6058a1f173e1a648538d69003e52e48648969194e18b4652885b1b9e2b445588a9b0f3e105c0b48265313a01ac0c5819b14d2016c041406b800e007c5588a9b062226140c6806b018e11141b781e6833b1da43068e5a8337159c2fc84c70bc1062e4098c330316681a064c777019106362fc8dda831707644648bfd17d2112c449418784e205ee13981f2802b043c2b6866d15060054088812d15a505d621895d32631006e00d875f20b5005600a802b10fa05d48d6817b048e66ea0c2d5850a9a3c320bdca83199630dc34f8c9f18ba2f54828837082eb005443e810f1506029c003802b0d3e332c57c856102df0584411416d8ac2524200ac0070cda043c2b68111002a30c409690af165904b634f881f143231748548c9f0ebe39a482d8c89107e253c0e9814b042a185200ac111002a043c56c881f142e302c50c866d0ada04b4541801f143a2ac456880dd018e0b24166861b04fa096442d803927da05d2096c81f142e302c50f8b9f0d3e432450c8c9f18ba059467f8b5f0cda15b40548a83156228740968f3715a22b24695815d0c6e429caf1989d1536016c11141658ed620fc14786c68153207c50b8c0b143e2e7c50c807d07ea39f203ecc5d1f5a1a7c86493011a5641e49be404b994e282c7c48214802b2b640888a8300fa42bc40f8a19142e2d7c6058a1f173e229c087801514d2001c2d8930129721f6462e90a9003e327c0ec8e4117fa1d2c2338ab101521a645b9815d214e24b4af18a9b05c62544116822303fa10b40258588802b1f643368ac90d3e0052096c69f0ac2261417e812c816702cc9b2416390260c1c8ba927911422d2c7c28983112a132422b407d822219b4087856d00fa46b483e881f2572286450e8a7480fb46b454b8a8f14c6555440f8bf7194a01f450c8a17040207fc64f8c5d118a302c9a08991107e2efc42c83b709d505860038a19142e2614be782f7079d057e3b286031cb5056e401956f0e81055e41081559432007c558415190764bfa0a7c14b0d8e253c8df41418ab6034a09dc75f161d04e652b8a188263001ca9e410f821e02ba038c3f90c2601c433841279b72368c87982bd24f102a609b8f371f3e09ec0544015903a287c5cf8a17181652e48648a1918ba42a44ba8499024e158c2b28cc3102604bc6958f031316436c09488af071e0052097c63b22da05b478a410f821e2b1a096cead297231748549301003e25a43188f3726ca35a469590271126113caac412987f2457c6304127903a287c5cf8a17181652e48648a1918ba42a467f8ca721063ab48ba82f705fa49e4695859b06463bb40ec838d26ed031e0918f9f018d043e5678a8300ce043c088c00715ad043e40e8a1919d61a7c40e8a1918ba42a464f8c5f25d235a487d908305fa4a5c964944481f303e440e410b904203e68bd8a1881e702849b8407580ea2c2a01ec03d153903be04a91a329e903a617f869f24fa420c9a1855d0935038e2a382e0810709c404140b3a53a33ea058c25903e5020e25882c9025200e203fc189059225fcc574037afda02ca00dcaa915220bdc81840098ab63e8a003c0af000e00dc6e28008800f006c0048a8300ce00dc6658007016219b44108a19143e285c60f8ca712d228145cf8ac701d22b4c2ad961f303645642bb846700fe2a6c0718ad10ef61ac48c186e3039a03bc19383eb01062ac449f97cf07da12dc86f86ab16d648d444a91d10c460db2077c03701db0bd467940e394161e8472882fb088e224c1ac846c80ff001c00d80091506019c058866d1042286460f8ccb158e156c074857708ce28844e58ad30a7e456483a8a1719fe2d7c653803710720bdc5058ad12306073419380ad01c62ac4be790df04561aac44a807e81c7208450c8ccb0ab60ecc60f981b20ea28844e58a1719fe2d7c071807f12ae0ff4149828b1be5038e17b822b1ba5020e188843101063d4469a40b1803600245418067006e332c0038ac7159a156c43b95f51562208c17c8a1914162b443bd939a815b188c088867880ff236c5a580ad03a100de05780b1003601fc00880091506332c00388391042286450b8c9f183e329c67f80370ab603bc56680e9159e41048c5857701c61a7c9758b6508de2b4cbe78edf01e62562071c00900362a0c60f8ccb01de156c01581b50a5e1a7c131861b130a0be4abe82fd2efa17d40d090388163006c03f8009000e20e40088a83199602c456740d3a1be4d6c4c240b19042286460f8ac701de156c6538a1701622b340748a9b2c3e15dc17b869f25d66704be7895880ff02bc00d80671046002400d8a8300fe33240fd8ab105f241f466580071432) (ReplayFast.packedGroup 6 0x3c40fb801b005603340a68a8319961c0c00b8ad11042286450f8a1718ba01645cf8b5f0d9e3cdc54d874b182a0bdcb818381136e00ec0e68a4d0d4e437c44c8207119e0d741b087170572027423040f18222006c5418ccb0fb2042c0788143019e006c541802b199615b4568815ba06a286462e8ca70d9e3cdc54d82f7182a282c46a90ed340e426453440f181e204420aac19f0ab605ba078c01b1506332c3ec810b03ee16d486c848108fe675407840cd800e03320a1c01b0056001c4108a1900b20442095c499044104165798aa714ea0bcc411404395e62a9c0218a5880df17fc03740ab961a2bcc2fc861d0ac2208450c8c9718ba25a4b1f8ecb10a2177427793cc8127004c09540619432007c55c8abd156a1874055405780ae16c494640338bfe3862016c42f2719006e057809300362b64011c0331591006e56c8a830036024c08887d90215006e5418023005a16c494680930fb2006c0888143103e285c6058715103e285c5af8c0b143e229c00c815d153629a46bc820307f65d24a618385012e0414526401b804600b42d8928d02aa024c33681f7009a006c088402d95b22a0c03081550126008c0fb81110fb207ec40f8a1902b600b4563415b8766056c0c9ca4d14d2044c700834d143e285c5cf8c0b0195056e2d887732bc6056c4a8928b2c8a064cc8341fb8fb2033c0fd821f81f22b1a0fdc5b907ba07ec0ad811394d22a6c0898ad082b71ac4af18d4280c30554049802302221f64030810b9042286410f8ac680c3042c33681f703f6006e0fb8a4d15362dbc17b8a19143e285c510812921be2e7c6058b5f11ce1c541fd90a7118e22f447e878900c2006c0ad91fe821707dc3ec80cf009a042c5634221a2a6004c100921b0df9087e60f8a57266508563ca8703046a1ac48e64213903e396c6308a1f142e0fd45cf8c0b24fa36620fdc3b5077501e61f880791565024e04980ae826b23141aa872281272b64541811103f605541d98135158e208450f8a1701262e7c605834d0197032c5684093942e302c8ff8a1918ba52145af8a1f173e2a6c568973905ee093c8b586751416440c0498d6883f7008c0fb81fb02a9032e35390c9019505560aa80ae83cf09ec1f2818912fe09642d780c3331a5f5a09ac0af15b2008c0fb815503f604d40f3881f0766285c6058a1f173e20543cc8ad083fb07f4c7f420b9b462bca0fdc0dd0d621dccaf18497314d04d64108a171816056c09a8795024667c416441358e06037421d82d50702186c13e82c310ae00e409a879f05d5055640f8a8302aa0442026c04d05aa2e9a09cc0d1159102c6582943b1ad101e62ff855b00df208409c8d50805b17fc2ad8d5322f5008e0578ad9159a01e40588ac7022220840fb86bd29da2a0c50c8c5d0c1221041f58293142e302c51089cb2196046460f88c50766376419080d11592008c56897390d4e1ec47aa802c804728844e58a19183e1f643898023279a031c27a84f9252a19dc2bf861b00be01bc0f98a4d04b24fb46f240b18162208450c8c5d150607ec32d811083f7067c00f8ab2812743ec1038c98805b282c016809319f6157424482b91ae102c6545819d07e22ae203cc079015d024e7ca809303f500b650c8a1718ba302c7ca802c80f32b645668079234e2ac40fb881f0242285c60580b10222285c60591ff15a2286462e8093142e302c50f8b9f0d4e1ec487986f515065d447ca8675057a440a0ffc3111d7e5c0c35980d503ca0daa058c9550f3e215c42c861b0c42105c06380b1050d05ce8fa8f5a825717e41b48f5a805b19d4049802d1ad101e60fb812100f204ac54b8a8b150e64943cf89552aa904ae56c811100f2208450b8c0b143204840fb801f02563af40adc7030ee633cc1c093ec825764840b981178f3e255203cca8302222b640fb81210256055c08b8acd090211fc0ad80790e961e540ff86212c7e28ec8ff4079890211fc0ad93ed0e060e1ca7382ed005207fc007862100f21b248ff415ba7da1c0c358877302b608d41c395e3001e641c5a841178e06090c86c9787142e302c56691ff0c36188408b83e90f29045e1c383810dd64fb40e6811682572b640fb81211042286462e83f115620c446798acd0256120423f820b0e961e547ad81fe84170c44381838729ce5f5c1768029320e0b72095c703062233cc4108a171816286462e83f1069a04ac3a5879514563d6c091932d2e7104ae4108a1718160e1c1c086eb039a045c62786210bf21052056cf5b0bf202b409541ff82460cda078c7030f2a08d41c380f0822f0b0c2c5843b00be09c408b8dc283f719d46b440cba1e6373c0658da283ef005405740a790fa029a05ac0dd018e0f9405a41e78b62030613d80c112fe06220eecbb5081d076ea988433175a07d40e4402d9f1a22e442b88590c56485a003c007005900d6003803480bb001c02e41d9800e446a0eac00703a9074e003993a83a3001c7cb41cb800e30820e4c007039106f60038cf68377001cc6941b9800e441a0dbc0072e4106d60039478835f001cc7141ab800e455a0bbc00702ed068e0038b248243001c09041a1800e2ab208ec0070239067e0038ae8833b001c589419b800e2cca0c6c00715f1062e003841282d3001c58e412d800e2b0a00ac015159d01ae9b08d1f20ae339202dc2b32405006e5a7847910aa)) (q (ReplayFast.packedGroup 6 0x3fe420d8207169e49e437a900f0f66036a017c82516c241c2000cacf15b201bc0178ab10b1e207c50c8a1f142e31745cf8c0b16be3eb40008035013e2a6a017c06f005e163c096819b02d200dc0cf81a10d3e19b417f881f1432285c4c2855b013f107417f8c0b16be3f649618c17013d02c630992e08157005499a860b2665027e9818d6e80df04445678ad900de19b440f8a1926022ac4054808d235a074c054866d103e2864980808d0e96079a046c81f1432327c34f8c5d02ca285c72d883f26820fd430a846f1ad215bc1d4406f822200bc40f8acf15b2286462e96d50ed6285c6058a1f173e01ba038c76b00df2ac401a8acc80b316c402c8586805f00bc0884067802207ac0f1826a80c31d7c9d7400182aa02a438a8aa51a660bfc20e95170002437c3e9402f956200bc56c80a9159d00be01785b10b0609ec905818880b309ec94683a2806f04b40cd8169033a06840d7869f05fe082440f8a19142e25346058b5f189e216460b90f31f16545c84d8031117a00043e9892711e23a144a483b9288900be00d8110803f17e414c401b959e2ac456c86af1599005618e8011815e00bc0f080111506332c00d811115a62a6c40f82f702be28640948c5d243a22ec00a8061158d0056088801b15a600bc54d81e1103e286446280111506007c50f8b9f18ba487417b81291996057c6b4891f00ce2b445588015006e0162033c7a10e9e514c3da895f04c101660088a8300362b4c01781e115360bdc665810b159100de0f6801b006704740ed402f815e00445418067002a044440f8a19003e02745584011815e2b6401781e1002219b400d8a83022200cc0b68a9b211a2b1c01b881f05ee44e461c807100b100de0f0801b15364234563848702a2038a019c037005e078400d8ac915364234020881f143e285c5cf835a805f2b64088806700de0d34541802f103e2a0c0b680110cda304c50c801f18ba307c08786bd15922b1c058961501e100be40f816d00de004450b8c0b069a19b43d388570c36322c6098a1918ba285c6058a1f173e007c5638a4d019a00cc017406f82222a0c01b8067103e286400f801b103e285c6058a1f173e00541a6801115a62b2455880230196304c6408311025e105c05580ac806f00442d88067002a006c0bb846b2c8a009c122809f0d210046057811100362b64008803715062b4c40f8a19142e3174605921d21622b347ca862d0286016ea398a9a806f05740468ad900de016c10e8011104228640b083b3069a05b401b8acc80b72b64008816d00b62b32037c11115b201bc8d3801b002200544108a1918ba05bc5588ca503fe537c31086cf161a1d3c587406f8022208450b8c0b043a2b640b78859159a0044037816c811b02340aecad9159200444108a1718162b3400d8ed2811b004456c808d022202ec008881f14320574188881f142e302c50f8b9f02de216465284170c3646241bd416f80364232046d0e70c36006c046416d80362b4a0b0c11102bb2a0c00f8c8f1571056e358877d04a60f9422d415784f60f6c1fb415588424df20a8c81f1312286450b8c5d18162d7c0669473214e2d2a0a6cf5b107a17fc56f4143a5962d2c9138b7282174afc0cb88228163207c50c8c5d1e6e057c90e8a171816287c5cf88a7140a25a465382250f4e304c4c4885702e22dcc6b488bf117625745a588eb09122434a398f47040a0af405890ed0dee077c40886a9064e0cac263815081e3285c60587a710ae05c450c8c5d243a287c5cf802f019a2dcc56d8765190e3d1c67d402f8f4e215c0b8895d005e109c15e85d480b3207c50c8c5d243a285c6058a1f140a0162071cc130f4e32940b8881f1432317490e8a171816287c5cf8a051722521407184231ade453402c40e3819a00ba019c55b0065033690e8b91290a2dca017c17112ba26ec017842681631e9c6098ca50c6e109c3d7820123b612ac37e40598f4e51cc02c40ad81ba0f9401c40ab87660ab44058cfb1d55029e31d842110b50276a6f8006811f081c4af8361013a0db203ec7b5064a02b202dc06f182500de01b881f0f4e304c50f8a17194a2814605862d0c56016c67d406f9042285c6058a1f140a038c72b40618bfe45640a0405996e6225c22f87e28037006c03380ae809b06dc0c6812f03ad010e03e83f526fd00ee1078644806b3174912869a803702bc02c801b150600ac01a8061104100d602c801b150600ac66581f70fb200ec0048157006a01bc047403b8036332c5418059007600ac0268043104228645648a9b0d4e05b2026c00702ad00ee01d801b09f6013203ccac9153622a4534404d807607dc02c801b150600ac66599b3009a20845158a19143e285c62e801f173e33fc79b8abd156a299c58284990c5e3e0ca5086331e05016600d8a8300b200ac0d18ccb0d4e055400d80a70075016600d803b10fa091c5418ccb00b21f6403c4059814e006a01dc01b150600ac0fb87d90076208402c8061999606340d185610d4e058202cc8211432317466586bd015601843678f37006a1d7454d80b105ee01642b48a0a80b30bdc87088931d2a355201dc11100362a0c66587d90076042a025c5f915bd00ee00d8a830056332c2b680cd00762b444108a19143e285c5cf8b5f18ba2a6c17b86cf1e6e2c143ad875d02b61ed4025820712be0d843d986728077) (q (ReplayFast.packedGroup 6 0xbc0008ccb01262b342fc807f1042286462e96d531321d2c358807b03de1ba42339435158d01ee049802f0002332c56685f900f601fc4108a1918ba626435896d50e96285c5af8a1f173e047453480a12652242c54d879f03ea400420b81c8814317e44108a4d1442272c50b8cff15922b1c4378dfc80ff0044049802f0002332c2fc881f1cb628643a58c5d31321ac440c93cf0702026443d407d80221ac4184924d0d0a03dc18d407b8222004401780010142024c07b881f1432285c62e896919fe02dc91096d50e9601ec03e86b101fa56ac37184ff00fd02de0088ccb2d0a02da03dc0112daa1d2c4298309072e086c03d8fbd159a004466585f91802626477583eb0bba3f541a140cd81f22b92049c02f0002332c40f8a1918ba024a05fca1719fe01d402b813a81430044017800119960e8440f8a19183e317404981ef12e20864b6a874b01b61ba2049c0a5302501962908b0e80af285c67f8a1918ba4e140ec404f903e286462e80379e92604a017c111000200ac3ec8ccb10a60284017805700ca013c01b8abd0d4e0332032c0a1005e000401580570cda1f646658823142e33fc50f8b9f12ea2b445348ac9149a528424c862f253a454a01bcad10d4e00da02bc0011996207c50c8c5d15a22b3456488d70d4e05ca017c011014200bc000806510fa192c04985b10b4e015c85a9a6d0f2a0e9cb2240938002028401587d919962ac44118a19183e285c0718ad1158e074435388d30ab634f405f857680af21f40c2805680cb028401780010056332c40f8a19143e288462e8b9f11ce272c03e806515622934566922515a2024c534406580223d5c032407d8002332c40f8a1918ba28844e58a1716be287c5cf8ab1159a489454d807d15a1036e23391cf158d0316067800119961a9c0668823143e285c5cf8cff1592158424c862f1aae4afc0628d87057e18cc1838eec8143004400080a1019e1f6466599a9043d028600880cf005e00040158ccb103e286450b8cff02520284b42810701b504a600880cf0fb2332c184821b072e043c10f812780220e5c1849181011207a49c781158b1611fc6d8410fad22004203dc07b002103c68bd8ac681c703e452740db95de158419a4093864a5284049407d85fe01f2050c00100561f6466580db104628844e58a1716be287c5cf8a1918ba03e45718a9d15be0bfc912807c805f000401591ad005e00040508cca81b703e455940a183a2396a017c81f143e2e7c07180db000200ac050866d20fa46b43ec8ccb005e285c67f8a1f173e25d44538a19118a2b445268a691592267494e812a81c7000401580a90141037eb42801081b7207c000802b20fa028405487d91996214c50f8b9f005e013c0668037806e2a6a066ca99065a2ad2027c011009e0eba017c87d0c9616c462585a7005e364c0c0849f319a0e940ee4037959200dc52640a9b3520042050c001199646b40528e5a80b3208c022ca1918ba0532017c64b0b6247a46f585a68003044456c8001005e2ac45698c43103d00060008ad8808333c45684001802201047d8800115622a6c17f988f14d233c4ba04041805e01140208ab115a207441094041802200047ab8040808b1f6401780010d7a1c4c0228ab1158e07442ad8c611cb6207c1f983f51432285c64b93cd181608cc38a815524fa04541de8141118d0116008800119e201063ec8011005e207c50b8c0b0e2a287c5cf8975114e325c558802314d2055493e9685006229344978013003e088490c8acd091a1bcc2d88b35194900be56c802f008a3ec40204045805e0114023cad1044a2b4a022c09f000100be56c8059005e000412080110ee61ac424b968c805f0044066834d014200bc3ec8001103e286450f8a17183e31744a68975181633fc02c8cf10152033c558927d15922b1c64380a70932542491d96151dda00c47818d69008e011449383f305ca0f248858a2a80b3207c50b8c0b143e2e7c50c88c518ba307c050866d005e016456891ff190e1ec43538da321e618ec5638a0d057a22848b59615130636642628722819b028433680010b1e027c02cc81f143e285c5cf8c0b23fe286c568402f95b2004405099a9000201644108a1718161f640548f5719e23ec4cef90f3210e43d4553802f14b102a64108a171816287c4ba866d156249f45648a69149a321c053849922a5028656c80a11f620484000881f142e302c87988590f3e255456840a18002027c40f8a19143e285c62e88c5173e302c8ff8ad10f621a9c6dc8da321e643245668171057a235c24988a100623c0c4c189271ae213140d687230eba2c149128260813f1ac4046409b8436023203fd81f12a6120a00fc015003d01662d8827b00b201fa046ce7b002100060008110810f00440c4825904a65bacad9400195b22b3c000869f103e286450f8a17193e31745cf8c0b02ca021c5588ac9014e1a649118ac6810f004440f8a1718161a7c50f8b9f219252e450c8c9f18ba059451088e7260225340008ab1015200d404687551592029c5a5869912420fd46308149027e051456699a9149a037c04d80871026164c96f83c9035a330a043ccff129a1a7c4c28d9d036649e41e386f510aa165a037cd9d0d3e2e7ccad830722ea393c93e8127010e058a01bc2ff0142208c50c8a1f142e26145cf8b5f19fe15942b18b8b2a36) (ReplayFast.packedGroup 6 0xc52020c217002100de0888045006e0044088804515a62b3c3af8040808b0444002802b00c2004408891ad008366a408880050082332a021c8a30361010645186ce806f207450c8c5d000a00dc6654035a35a006e022881c802f207450b8cff00ea286464f8a1f173e02fc02b869f161e2a8c57782d71745003600892c52946375a002c01b158e0014569811115b20034564881d1cae286450b863b0c723174605871b156100360008017001a57a200dc001002e0e44af481110152010200bc01100020df400d80a315b20c24021803503de6a5c92681ab02b2062c9fc82a1002e120c125881d1e4a07f2021c0110002006c051837d006a07bcd4b924d037221ec04580172fb2326c0c5401b80362b640028ad30f4e433200dc011000a006c01a81ef352e086c0dc805f0dd2119cc0f80431afa207450c8a17183e302c68a8ac72162265430d83ca8087001456c881d1432285c60f8c0b158e42c42bf861b03f100d60028130803700441a680cf01be25c4cd48ad900360132018c0110a060712013ca7b00210016008800106fa0014af480a31f622b640138031006a18943818cf103de086459e8bc915a202141a5810f02a60bd419b8009209900d600899a9014500c62718ad8804f00440008111014657a41be80310b7200d438181ef043246a4042834b17921d2c1f58199004e31b201ac001006257a40518111015201c2018c58f022200c401a8011000200c405195e906fa1c0c67881ef04322cf40428bc90696119c5668153066e040c5634035958e00041c48ab1159e2b3454d881d0c1245b450c8a17023218ac6058b5f01d100c600080df014500160008035000a0e4456c8043159202a40888001103a285c6058c8719fe287c5cf89751432253462e8c1f0722033c336834d0fb22ac45638a6924fa029c07c85592c2a00c445e8b4b124e23c424c95092906262c77691df16e6089c18383f30df620fc88583c88087004404a8316800b0444021807d000a2b64008800106fa207450c8a1f142e2e7c605808719e207bc56891353021021e60f8c5d15622b3c5648ac71f5a029cb0a8698800b01f4021821d006a1f64000837d019e001400883090436043a002c81d142e33fc50f8b9f12ea19b40028afb163e3ef457584992a121a7c6ab8bef057e03aa03ec011008600d4184800106fa35f403e810f07821acc06a8211343e4824986944c80fb2b640218071843a001600a881d142e302c50f8b9f1432253462e8c1f193e2ac45678ac70d3e2f5cb688fad2446427434c8f0520f200140d3916d02d65842021c011006a2b647ab8071103a286450f8a1718ba2e7c6058ab100862b3a038c01100020df40388f57061266a4008881d142e302c50f8975143219b43ec800106fa2ac45678ac9149a49f405394a5190e12644c58ad101ae4dcc043407180220c24cd485b1251a42d4033834303160bb431f820f0422088a01ac111006a2b64006804100e101ee3a0874304a609cc2a8969680e32b2440e8acd01a22b1a020c01100020e44184837d01123e4c8c082a50316685400d8f530032045407f400d802200041c88229012a047c006930d1d6a0102037c02f0d81010605d9290806b0444008803502420c24000837d00f60104087924d352e086c1e081ab02b208440c582ed0429010640e8a19143e285c62e8b9f181606c456c8071159d00d603d807d0022207450b8c0b15b2648401a87b100822b3a01ac81d14323174b6a8a1719fe302c50f8b9f193e1a7c3b58ab1006a2bbc56f8fc300de420a03ec07b00fa006c008830900020df40f78703047a337c08696a880fb004404a811f017609c422085af02fa25fc0f9406180c234a203dc0111eae006a036c81d142e33fc07c86f915b5018e7b4814e803b3c0c00e4061a35a327c5688acf00ab0b7c563404b80aa3f7a017c5ff0095009e30d959480030444013802f103e00046658ad302be286462e806100fa17fc2ad93351aa26264526883d00da018c14988bb01da0502013c011005e207c50c8c5d183e018401380011996214c03d8fbd00fa17fc2bb9899107a119c358874b0dd20264371407b805e00046658027019e03340af881f143225a462e806100f601f42ff855b266a39d441e829300fe2a6c55892230d7e0bfc45d848901a6000c6a8407f802235f407b839280fb009c5634077a2f62b92030c027005e00040278cca804f01ec01780011996018403b807d15a6009c5588a9b15920bfc0854027802216c462590b52c8a009c122842903a901f60088077005e207c50b8cff00c201ec0008ccb12e203dc00c80df159215840628d8715a2025c0808fba80ef0044017881f1442239c50b8cff143e25d450c8c5d00c201ec3368001199666a4049815f014202dc03f8077005e207c50c8c5d00c2396c63098990e960fac03e4077a43e15b4665860516e622ec47c88d5002a29345348ac900264a740c8807680ff00440f79a9700fe06e41ab40a1802266a405040b78022292c1848ab5039e1264358868503d201fc07b8a6706061b9a050c0110b62312c0618583216a118c0ea40618002332c017881f14323174c0986050c0601ec05480931562487c6b48a19149a327c6658061159e285c67f8a1f173e28143af87c3349a3f0456440618b6201845674093805e2b4a03fc011072a0c4a03dc1110022)))) (q (q (ReplayFast.packedGroup 6 0x54215401186a200420a8c585002105361b980108293059c0084145894a00420a1c393002105069268010827f0e64008413b8756004209cd90b002104bea648010825b33c4008412b8db20042094c21b0021049e20c8010823f086400841198e3e004208bd6eb002104564b8801082273ea4008410d861a0042085ce370021041e4be8010820b3e4c0084103a3020042080da55002103fe85a801081fb488400840f988020042077c015331103b6a72801081d76a5c00840e9937e0042072daa30021038ec49801081b7381c00840d7802a4b8206ad1b30021034ea71801081a35ef400840cbb09a0042062c1c30021030e9f980108183337c00840bfa7ea0042045c08b00210226044801081770d0c00840b78692004205ac345002102c6185801080e7005403940ad87fe0042055c3410021029e19f8010814307c4008409b83d2004204cc1ef0021025e0f18010812b0e540084087872e0042042c3a1002101b6008801d19960004025830b06be0212025c01d000213ec0888011003a00ac8d68001000e332c1858035007657a440f8e5b145628642fc83eb193e2c2c77094c880770044000830b2996245a00ec11115b2004400e8001061600ec01f87d9009601b4af4881f143e285c5cf8c0b00c201bc03e810523fe18c471d407d80220c2c35880911c0e1a12037c0110b720224b4083dd09025db2036c01100960074000830b007600fc3ec80cf072e086c1d599a90f0e01b411480ef29ea431c01683432952070420b83eb0d0201bc51d8c5d00f34cd4563406f81f2621a025c011003a0004185803b007e1f64090804b2bd2207c50b8c0b00c25a14d13811706c5012e0088001061600fc3ec80cf04360eac3c3804b00da21a47c9404b80220e5c000830b2d0a03bc037401d80220004185803b007e0074025807500f101ee754801080eb004440e8a171816287c5cf8001069a0eac0ad804d80020ecc065404b8022007401d8001103a285c7549a26803b0044000830b007600fc02495e9103e285c605801d009621643cf97390d62350c0ab404babd2000420b811300220c2c063921102ad00760088001061600ec01f80492bd2207c50b8c0b0fb2048406f801d10b21e7cb9c87730d6201ea00ecac7002a57a440f8a211396285c6058a1f173e286460f800107662b3454d8a690f3253b430481192196108c00e8c608093026c008403f80220e840f78219021d00ee088804b009200ec01f87d900c201d2025c0a9007d00ee01f80490fb200ec0308011072e000418580890b7e46047c989cd29ae0fac9f9858d2416141c276804c8077012401f8001010e207450c8c9f007602d4025403b903a286462e8c9f0cda000401d80b5235a20fc0a5807d0c222b3c00a800107661bfc8a8403b903a286462e803b000101d6af4882114323174000807500c6632203ac0152bd2208450c8c9f18ba00041d98063159e46b483e8ac7129e4b140b280b08077358cc6483eb018e04cc01d403f8fb2033c03a821f00220124049881d011200fc53e8aaf05e6448c57d403f802201240738075012657a440e8a1719fe0484000830b007e31841f594c929ae0f8465b8f3b08a2438a01fc0110bf25a1401f409380220224000830b072e46047c989cd29ae0fac962874b235a162c90584ec80eb01240498ad9008a024c03a8ad881270044000804906160044073808902425a140e2920b10320624166941b2b9205fc3318527212d021e008808900020c2c1cb8f93139a0fac01b804c808b57a45638045235a53b4566405582722b32024c11100aa012400899a9010901560248055010b1f64030405580220e84000830b250a0fac0528d6280930444024805515b101f657080e5029d0156008800100c666a433680550b720302031c0110616031c16680ad04a623fa02ad1ad258a207450c8c5d3192287c5cf8c9f20fa5d146ae80628093012403e8ad900aa01160008027006f00440638044804f004440e8a1718160004063830b006e100416c8c8d082e3244221885903e606043cf802680fb00441d0800106164a141f593f3019201368d692c480930044000804d103a286450f8c1f173e01d458f8049247901d602b8055a35a207450c8c9f18ba6324b678055037501c600881e30419015e00080c7026600dc01d404d802202247c98fa927e603242c5833708f60b0a013c73f04b21cdc013843e808b09dc94a86b927e61ddc250403b802200040638c8d082e10bc8b680390c3605ea01bc011103a286462e800107d64fcc0648248800b307c62e80aa80030044000837d006e0e440518309022200140f79a97249a06e40ac83eb03160a8401d8cf315a20114026960715a501360089a97249a05649fc81ab03de06e424184ae808b0d5c008400582222b3c022804d15a61d7c002404d802204440008037159e028c184837d103a2864a528ad1011a3f2425296eb035656ca002c0050086332a022c005005646b45678011000200dc002802b15a21a84051830906fa003201bc011000201340388ad300ae0df400280372bd2332c0888ac70bfe0c246b181c7008a0fac3a781f103d22cc457e894515a101c600287d900ae332c0888061958e033c07c405780020134af48127006d01360888011006e25c40f78ac7008b00440028ccb0bfe00041be8d63103a0fac50c834b183e) (ReplayFast.packedGroup 6 0x40588095103a003450f8d59163d002e0988015003a002a00ac011002a005c0018001000e028c6658e5b0bf22b3432585b109f64a2c02895b6802f000405888190d6e006c08b928a802b04c40088003002a41f400b8acf004a028c72d80210bf2007a012c095000202c40064021903e28640408582802f41f42c780110ada087400180172f0e028c50c8e5b159e317441f814b193e1b1c0b2894f01de227c2b581a91309005e000907d002202c404a952904e220740068a190a262c5c8218134802b004410e80030002005c00497870146286464f8c5d107e2b3c72d86050c0617e400a84670b06007e2d88acc802354fc8d6801100562b4a00dc02b0065004600891ad0036007c00ec81d143e285c5cf8c0b19fe007200fc0030002005c051401b8022207c50f8a17173e302c67f801b003b000c56c8a4d159203cc001800107662b645268acf15921c54a5c80b28037004400091ad002e207c50b8c0b143e2e7c64b8a1901622b645678a9b0e2a1dac00c8d2b026e181463083eb003e2b342d8928b00ce02ec00080b1014e052200cc637084a216a00bc0b1012a01c475f82e70d6e05141ba8117133500468d68ad30017000400180b100c6035406480c7018600a41f1808b2ec1002605880c9018e030c16c80828007044400c8ac70012000c0e3400999962b64008801900160024810802514d257a450f8a05006242348f0400b8002332c00d80190006002c00b80b1010e04a409d815b003a0084017881d258a285c1f58cff017602d404d810108fa0abc2328053031100be57d822515e50086575822515c5007600b801b0022332c03a8b2c801300bc001c00b0042006400e95e9204228644b48035001201840e8874f0eca1d9c630800300322b1a01ac0190042007481095e9199600943b38a6915b200c60058a19183e285c6058c5d002242c40188ac92c2a18ec2ac805b09ed00c654e8adb1eda44e2012c01115a5007600c801d0002009404e8ad900c2002c03440258002007409d80170022332c0ad80753001008600e874b0016004400080b1010a045404c810b023e034c374805f08ce11f4c0f881d0202286450f93f7183e2e7c2a194eb0af5002e0008011002e006c03f802500de00c4af48e5b103e286462e883f07d63d242dc80b1199609ec010800b059205dc34a85010246042c01480f5014202da018c025005f000400d80b12996049a012c0cf0002004400b801b0e9601fc010806f019a1d943a780252bd2207c50c896903a231841498ac70ab6000a012c0010022005c00d874b004201bc06780b1010a0264093810b023e034c1f580cd0dd21d3c23e981f02024fdca2f8ae28043332c0bb827b0b7202c400582c901ba1a54348812309fa148c061810b005200e407a80a104ce0394155401b803a006c00c8042803b006400d8011019e54fc066401b8022332c09840198152005e00880cf003a005c00c8025005e002400d95e92042016450c8c5d12d201dc42087650e9e1d9c5638003819e35440a380211176260c46a800300e5006e00d80170069006e00b8025003a004440e801b1432285c510806518ba25a467f89cb0075009600c8017003a332c56c8025204201545634025999600fc00080850132047c0714019802e0074008811d019e000401e8ad9103a285c5108c0b13962b340128019019a0d8c3ed95068033005c00c8025903a286462e80488033004400e8017010e000408e803d007e04ec01880191972010200cc02508fa00640ca80f7254203f408040499b2a2b1a020c01d0022000408e803d15b25dec20b803f006204ec3a5815101b204a4043931f090a0de42658db0807b10c45f2936b01d23a92018c017002200040a080eb025204ec04c804107d606d4962874b0e9e1ba4850847d00e2040200bc01d0022000402480172bd2208450b8031007a012c53881091545012e00880f71042285c67f8a1912d231740448001016217e47ad88410e960fac1c0810d06fd00f60008011003a012400b95e91042285c0188a21139633fc50c896918ba2b3401dc01100020ecc2fc81d91eb6339403588410c3a158409e88f105261774277889e8063332c56c9a2700fa2b4c0de8e8d0395005e0248089003a004400080b1022a00ec06880ed012e1d2c0bc80c3002e00c4129803d017101260248001020a030c044858b0902024a024c001020a030c1f581030112004404c803b022605e40328d630bf2162c129803d88f60d9200ec04b003a57a406f803d005e00041d9882100b22b1c6308a190ab60a4c60f85790aee051c27c80d6803b012c00e801101ee050a01ec04b01be007400880492bd2207c0368a1f007a2e7cbf498bd29d901b6000801d0096012404880db2bd200446658ad9103e285c60590b10c36063a025c0df003a00d6008800101620214093809902160fac08f80d3258a358c3a581b50dd21d3cc0f847d21424fdc080401d8022047400080df003a00fc0ed8034807f0044a3d401d8022332ca3d40118222007400084fb0002007401580070162012c01f95e919961f640678821143203c40258001016200fc00e802b000e57a40368821142e33fc6658153002229c4084c8a915dd004600e8ccb000200ac003806d0162012c01f95e9104228644b48c5d0bf221041f5812f002204246728ac882a72a8c9c28a9e802b)) (q (ReplayFast.packedGroup 5 0xeccc008b27165a2cfc72d883f16e2514c7f1946f2afd0026002809f008d001e003800d00122b64005881e80130024006c00500f60002005ca171816287c5cf8a1915a25ce454d86a71b46432421280fa800f001c56380050002002c56c800300020ecc0c9400b81321c0c0a68dd10f2a022c0654009869a2b6440f8a171816287c5cf804c800f001c40f8a17000a04b4001800115b229a45268ac9004612640318eeb2535001e002812d0fb2207c50b8c0b143e229c001800115b229a4526800929be1c5454d801300320fec101823114062fd2002c111001600340028ccb000e000c0078391009d003e000881d1432327c62e800f107e0fac00881cd037d00460588148801f2b3c93a800d800a00ac0054005800a002e003800307222b3c4118a19193e317483e91ad00020ecc72d92c502ca253c0a580d6800b04c4005800f001a000c00083b3103a001450f8a17149e2bac5708f6915b62e7c6058cff32b652e407980b2801b0004031800c801f002c00a8001018e00340ab80ad04de03e2006cad90016001c02b804480170004003800b003a02c406480c7018603e4a6b81488017000400380b1001a16c407f8f9f001e0244945858300161ae41a38277258202ac65b400f800202c48f58fc9027100360008009000e003405280070006060c1c880010162396c630874b07d605149f48cb729ae0312006c1210002002405891eb05ce3f240f29861001e04947cf95e301ce200c070852705d1002e08c802904de09b2003c00b199600140038ac680170034003800b158d00360988007001a000400e8063006e0044003800100c6015c56c400d8262001c0068015800a2b1a006c001000e031c0318037001a00460138ad8801b02c404a802d0266061c01c400ba0fa46b400083b3103a4b1450c8c9f18ba2314c6486130c22002a002c81d143231742ff80051079002e06b8165050a2c7c58b904328a500162ad85ff00020ecc40e8d631a36286414984f90009001e0058ccb002a004410e80030002003483e800701465e1c72d8a19142e327c62e88c5159e181430186c702ca03bc0d481a71c1e15842eb872915e50036005801500220874000802b001a2b3c00197871432327c0518a17143e2e7c62e869f1996396c302860316be000c363816501de2dcc0d48e0f0ac22a6c528808f15e9003601580b1012a01c4046843102ea1adc1ba805d017a21fa005c01500220874005800d20fa15b400180a32f0e396c50c8a1f142e327c62e8b9f107e052c567894f02ca1b1c07781a50352383c00b866d029e15841058afa802f000c051907d159e000c08d8020801b002c83e80150022) (q (ReplayFast.packedGroup 2 0x27400040098002001405888190256041c2c540078222002c003800315b2028c004800506fa000405880030722026406080a3021e04b483b8ad1082e5d9a005c00706fa001400180010722028c04c80eb028202fc08383eb09023dfc9624007800e0034023800d000e207c50f8b9f140a28644628c5d0002) (ReplayFast.packedGroup 1 0x2bc08880090002001c6658005000602c400597871432307c006813f00be4ccc563400d800e000c0059787143231740048ccb07d601e2005c007000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h100 h105 h110 h115 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2905,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u51 Z905 51),Z3827,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1513,Z2336⟩,⟨⟨Z454,Z3302,Z454,Z454⟩,⟨(R u6 Z1060 6),Z4049,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1736,Z2466⟩,⟨⟨Z575,Z3479,Z575,Z575⟩,⟨(R u57 Z1231 57),Z4135,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1941 70),Z2684⟩,⟨⟨(R u71 Z729 71),Z3668,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1378,Z2158,Z2787⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z953,Z3863,Z953,Z953⟩,Z1550,Z2385⟩,⟨⟨Z484,Z3328,Z484,Z484⟩,⟨(R u70 Z1097 70),Z4068,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R (R Z1795 u67 67) u100 100) u115 115),(R u57 Z2493 57)⟩,⟨⟨Z613,Z3519,Z613,Z613⟩,⟨Z1275,Z4158,Z1275,Z1275⟩,Z1979,Z2713⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3718,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1415,Z2201,(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z987,Z3885,Z987,Z987⟩,(R Z1584 u96 96),Z2409⟩,⟨⟨Z516,Z3380,Z516,Z516⟩,⟨(R u7 Z1130 7),Z4087,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1866,Z2548⟩,⟨⟨(R u6 Z644 6),Z3575,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1312,(R u36 Z2022 36),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3757,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1440,Z2265,Z2834⟩⟩,⟨⟨⟨Z424,Z3245,Z424,Z424⟩,⟨(R Z1025 u5 5),Z4031,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1682 65),Z2429⟩,⟨⟨(R Z551 u44 44),Z3432,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1184 u8 8) u32 32),Z4116,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R Z1901 u69 69),Z2586⟩,⟨⟨(R u7 Z691 7),Z3611,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1346 u59 59),(R u57 Z2076 57),Z2765⟩,⟨⟨Z872,Z3789,Z872,Z872⟩,(R Z1476 u125 125),(R Z2300 u61 61),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2909,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 Z916 51),Z3833,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1525,Z2341⟩,⟨⟨Z463,(R Z3313 u96 96),Z463,Z463⟩,⟨(R u6 Z1069 6),Z4054,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1744 u66 66),Z2470⟩,⟨⟨Z580,Z3489,Z580,Z580⟩,⟨(R u121 Z1246 121),Z4139,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1952 u110 110),(R (R Z2694 u100 100) u115 115)⟩,⟨⟨Z739,Z3690,Z739,Z739⟩,Z1385,(R (R Z2167 u105 105) u122 122),Z2792⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3096,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z962,Z3873,Z962,Z962⟩,(R Z1558 u32 32),Z2389⟩,⟨⟨Z493,Z3337,Z493,Z493⟩,⟨(R u70 Z1103 70),Z4073,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u36 Z1803 36),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z622,Z3534,Z622,Z622⟩,⟨(R Z1292 u58 58),Z4162,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1994 71),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3724,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1422 u96 96),(R Z2218 u105 105),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z995,Z4017,Z995,Z995⟩,(R u1 Z1647 1),Z2413⟩,⟨⟨(R Z524 u67 67),Z3386,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1146 71),(R (R Z4092 u32 32) u96 96),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1876 u5 5),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u6 Z651 6),Z3583,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1320 u122 122),(R Z2035 u8 8),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z837 65),Z3761,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1453 u61 61),(R Z2273 u100 100),Z2841⟩⟩,⟨⟨⟨Z431,(R (R Z3258 u123 123) u125 125),Z431,Z431⟩,⟨Z1034,(R (R Z4035 u32 32) u96 96),Z1034,Z1034⟩,(R u36 Z1695 36),Z2433⟩,⟨⟨Z556,Z3439,Z556,Z556⟩,⟨Z1193,Z4121,Z1193,Z1193⟩,(R u6 Z1909 6),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3629,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1351,(R u57 Z2083 57),Z2770⟩,⟨⟨Z880,Z3803,Z880,Z880⟩,(R Z1480 u125 125),(R (R (R Z2323 u105 105) u110 110) u125 125),Z2887⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z2927 57),Z141,Z141⟩,⟨Z929,Z3840,Z929,Z929⟩,(R Z1530 u96 96),Z2346⟩,⟨⟨(R Z471 u66 66),Z3317,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u6 Z1076 6),Z4059,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u36 Z1748 36),(R Z2482 u110 110)⟩,⟨⟨Z592,Z3501,Z592,Z592⟩,⟨(R u121 Z1255 121),Z4144,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1967 7),(R (R Z2698 u100 100) u115 115)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3703,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1395,Z2181,Z2797⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3100 u122 122) u123 123),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z976 u52 52),Z3877,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1573,Z2394⟩,⟨⟨Z501,Z3352,Z501,Z501⟩,⟨(R u7 Z1116 7),(R (R Z4077 u32 32) u96 96),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R (R u36 Z1823 36) u44 44) u52 52),(R u121 Z2519 121)⟩,⟨⟨(R Z630 u69 69),Z3563,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1296,Z4166,Z1296,Z1296⟩,(R u71 Z2002 71),Z2730⟩,⟨⟨(R u1 Z808 1),Z3739,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1427 u96 96),Z2250,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3210 u110 110) u122 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1001,Z4022,Z1001,Z1001⟩,(R u1 Z1655 1),Z2418⟩,⟨⟨Z528,Z3412,Z528,Z528⟩,⟨(R u71 Z1153 71),(R (R Z4097 u32 32) u96 96),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1883,Z2570⟩,⟨⟨(R u70 Z664 70),Z3595,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1327,(R (R Z2059 u72 72) u100 100),Z2756⟩,⟨⟨Z849,Z3776,Z849,Z849⟩,Z1457,Z2277,(R Z2854 u115 115)⟩⟩,⟨⟨⟨Z440,(R (R Z3263 u123 123) u125 125),Z440,Z440⟩,⟨Z1041,Z4040,Z1041,Z1041⟩,(R u36 Z1704 36),Z2439⟩,⟨⟨Z562,Z3446,Z562,Z562⟩,⟨(R (R Z1213 u72 72) u96 96),Z4125,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u6 Z1918 6),(R u51 Z2610 51)⟩,⟨⟨(R u7 Z706 7),Z3653,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1365,Z2124,Z2778⟩,⟨⟨Z889,Z3811,Z889,Z889⟩,Z1488,(R (R (R Z2327 u105 105) u110 110) u125 125),Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R (R Z949 u67 67) u115 115),Z3859,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1545,Z2354⟩,⟨⟨Z477,Z3321,Z477,Z477⟩,⟨(R u70 Z1089 70),Z4063,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u51 (R u36 Z1754 36) 51),Z2486⟩,⟨⟨(R Z602 u5 5),Z3510,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),Z4149,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1974 7),Z2706⟩,⟨⟨Z778,Z3712,Z778,Z778⟩,Z1405,(R (R Z2193 u44 44) u59 59),Z2803⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3158,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z981,Z3881,Z981,Z981⟩,Z1579,Z2399⟩,⟨⟨Z507,Z3373,Z507,Z507⟩,⟨(R u7 Z1124 7),Z4082,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1857,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z635 6),Z3569,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1303,Z2011,Z2738⟩,⟨⟨(R u65 Z821 65),Z3750,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1431,Z2256,Z2821⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1006,Z4027,Z1006,Z1006⟩,(R u65 Z1670 65),Z2422⟩,⟨⟨Z538,Z3422,Z538,Z538⟩,⟨Z1163,(R (R Z4101 u32 32) u96 96),Z1163,Z1163⟩,Z1890,Z2577⟩,⟨⟨(R u70 Z676 70),Z3602,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1336,(R u57 Z2067 57),Z2760⟩,⟨⟨Z860,Z3783,Z860,Z860⟩,Z1465,Z2283,Z2859⟩⟩,⟨⟨⟨Z448,Z3295,Z448,Z448⟩,⟨(R Z1051 u69 69),Z4045,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1718 u2 2),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z568,Z3470,Z568,Z568⟩,⟨(R u57 Z1223 57),Z4130,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u71 Z721 71),Z3661,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1373 u123 123),(R (R Z2140 u44 44) u58 58),Z2783⟩,⟨⟨(R Z896 u66 66),Z3818,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1500,Z2332,Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2906,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u51 Z907 51),Z3828,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1514,Z2337⟩,⟨⟨Z457,Z3304,Z457,Z457⟩,⟨(R u6 Z1063 6),(R (R Z4050 u32 32) u96 96),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1741 u66 66) u100 100),Z2467⟩,⟨⟨Z577,Z3483,Z577,Z577⟩,⟨(R u57 Z1232 57),Z4136,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1944 70),Z2686⟩,⟨⟨(R u71 Z730 71),Z3670,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1379,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2788⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z954,Z3864,Z954,Z954⟩,Z1552,Z2386⟩,⟨⟨Z486,Z3331,Z486,Z486⟩,⟨(R u70 Z1099 70),Z4069,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R (R Z1796 u67 67) u100 100) u115 115),(R u57 Z2496 57)⟩,⟨⟨Z616,Z3521,Z616,Z616⟩,⟨Z1277,Z4159,Z1277,Z1277⟩,(R u71 Z1988 71),(R Z2721 u61 61)⟩,⟨⟨Z792,Z3719,Z792,Z792⟩,Z1416,Z2203,Z2808⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z3183 u58 58) u61 61),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z990,Z3886,Z990,Z990⟩,(R Z1585 u96 96),Z2410⟩,⟨⟨Z519,Z3382,Z519,Z519⟩,⟨(R u71 Z1139 71),Z4088,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1869,Z2560⟩,⟨⟨(R u6 Z647 6),Z3577,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1317 u122 122),(R u36 Z2023 36),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3758,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1450 u61 61),Z2268,Z2835⟩⟩,⟨⟨⟨Z425,Z3246,Z425,Z425⟩,⟨(R Z1027 u5 5),Z4032,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1685 65),Z2430⟩,⟨⟨(R Z552 u44 44),Z3433,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1187 u8 8) u32 32),Z4118,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R Z1902 u69 69),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3613,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1347 u59 59),(R u57 Z2078 57),Z2766⟩,⟨⟨Z873,Z3791,Z873,Z873⟩,(R Z1477 u125 125),(R Z2301 u61 61),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2910,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z919 u3 3),Z3835,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1526,Z2342⟩,⟨⟨Z466,(R Z3314 u96 96),Z466,Z466⟩,⟨(R u6 Z1071 6),Z4055,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1745 u66 66) u100 100),Z2471⟩,⟨⟨Z584,Z3491,Z584,Z584⟩,⟨(R u121 Z1249 121),Z4140,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1958,(R Z2695 u115 115)⟩,⟨⟨Z746,Z3696,Z746,Z746⟩,Z1389,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2793⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3097,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z968,Z3874,Z968,Z968⟩,(R Z1559 u32 32),Z2390⟩,⟨⟨(R Z495 u3 3),Z3339,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨Z1105,Z4074,Z1105,Z1105⟩,(R u36 Z1806 36),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z625,Z3545,Z625,Z625⟩,⟨(R Z1293 u58 58),Z4163,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1997 71),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3733,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1423 u96 96),(R (R Z2219 u105 105) u123 123),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R Z3206 u122 122) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z998,Z4018,Z998,Z998⟩,(R u1 Z1649 1),Z2414⟩,⟨⟨(R Z525 u67 67),Z3388,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u71 Z1148 71),(R (R Z4093 u32 32) u96 96),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z653 6),Z3589,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1321 u122 122),Z2040,Z2753⟩,⟨⟨Z840,Z3762,Z840,Z840⟩,(R Z1454 u61 61),(R Z2274 u100 100),Z2846⟩⟩,⟨⟨⟨Z433,(R (R Z3259 u123 123) u125 125),Z433,Z433⟩,⟨Z1035,Z4037,Z1035,Z1035⟩,(R u36 Z1696 36),Z2434⟩,⟨⟨Z557,Z3441,Z557,Z557⟩,⟨Z1196,Z4122,Z1196,Z1196⟩,(R u6 Z1912 6),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3632,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1354,Z2086,Z2771⟩,⟨⟨Z882,Z3805,Z882,Z882⟩,Z1481,(R (R Z2324 u105 105) u110 110),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R u57 Z2928 57),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z935,Z3841,Z935,Z935⟩,(R Z1531 u96 96),Z2348⟩,⟨⟨(R Z472 u66 66),Z3318,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u6 Z1077 6),Z4060,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u51 (R u36 Z1749 36) 51),(R Z2483 u110 110)⟩,⟨⟨Z596,Z3505,Z596,Z596⟩,⟨(R u121 Z1257 121),Z4145,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1968 7),Z2700⟩,⟨⟨Z766,Z3707,Z766,Z766⟩,(R Z1400 u32 32),Z2185,Z2800⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3101 u122 122) u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z977 u52 52),Z3878,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1575,Z2395⟩,⟨⟨Z503,Z3353,Z503,Z503⟩,⟨(R u7 Z1118 7),Z4079,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R (R u36 Z1824 36) u44 44) u52 52),(R u121 Z2522 121)⟩,⟨⟨(R Z631 u69 69),Z3564,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1298,Z4167,Z1298,Z1298⟩,(R u71 Z2003 71),Z2732⟩,⟨⟨(R u1 Z809 1),Z3743,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1428,Z2252,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3211,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1002,Z4023,Z1002,Z1002⟩,(R u1 Z1656 1),Z2419⟩,⟨⟨Z529,Z3413,Z529,Z529⟩,⟨(R u71 Z1155 71),(R (R Z4098 u32 32) u96 96),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1884,Z2571⟩,⟨⟨(R u70 Z667 70),Z3596,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1328,(R (R Z2060 u72 72) u100 100),Z2757⟩,⟨⟨Z854,Z3778,Z854,Z854⟩,Z1459,Z2278,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3291,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1043,Z4041,Z1043,Z1043⟩,(R u36 Z1705 36),Z2444⟩,⟨⟨Z563,Z3454,Z563,Z563⟩,⟨(R (R Z1215 u72 72) u96 96),Z4127,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u6 Z1920 6),(R u51 Z2613 51)⟩,⟨⟨(R u71 Z714 71),Z3654,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1370 u123 123),Z2126,Z2780⟩,⟨⟨(R Z892 u66 66),Z3813,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1490,(R (R Z2328 u105 105) u125 125),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3052,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z950 u67 67) u115 115),Z3860,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1546,Z2382⟩,⟨⟨Z478,Z3323,Z478,Z478⟩,⟨(R u70 Z1091 70),(R (R Z4064 u32 32) u96 96),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u51 Z1760 51),(R Z2487 u110 110)⟩,⟨⟨Z609,Z3512,Z609,Z609⟩,⟨Z1263,Z4150,Z1263,Z1263⟩,(R u7 Z1976 7),Z2707⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3713,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1409,(R (R Z2194 u44 44) u59 59),Z2804⟩⟩,⟨⟨⟨Z368,Z3178,Z368,Z368⟩,⟨Z982,Z3882,Z982,Z982⟩,(R Z1581 u96 96),Z2401⟩,⟨⟨Z510,Z3375,Z510,Z510⟩,⟨(R u7 Z1126 7),Z4083,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1858,(R Z2537 u115 115)⟩,⟨⟨(R u6 Z638 6),Z3570,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1306,(R u36 Z2016 36),Z2739⟩,⟨⟨(R u65 Z824 65),Z3752,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1433,Z2259,(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1013,Z4028,Z1013,Z1013⟩,(R u65 Z1673 65),Z2424⟩,⟨⟨Z544,Z3424,Z544,Z544⟩,⟨Z1164,Z4113,Z1164,Z1164⟩,Z1892,Z2579⟩,⟨⟨(R Z682 u110 110),Z3603,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1339,(R u57 Z2070 57),Z2761⟩,⟨⟨Z863,Z3784,Z863,Z863⟩,Z1466,Z2294,Z2862⟩⟩,⟨⟨⟨Z450,Z3296,Z450,Z450⟩,⟨(R Z1053 u69 69),Z4046,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,(R Z2459 u64 64)⟩,⟨⟨Z569,Z3471,Z569,Z569⟩,⟨(R u57 Z1225 57),Z4131,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1925 6),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3663,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1374 u123 123),(R (R Z2141 u44 44) u58 58),Z2784⟩,⟨⟨(R Z897 u66 66),Z3823,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1502 u32 32),Z2333,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2907,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u51 Z911 51),Z3829,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1516,Z2339⟩,⟨⟨Z459,Z3307,Z459,Z459⟩,⟨(R u6 Z1065 6),Z4052,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1742 u66 66) u100 100),Z2468⟩,⟨⟨Z578,Z3486,Z578,Z578⟩,⟨(R u57 Z1234 57),Z4137,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1947 70),Z2688⟩,⟨⟨(R u71 Z732 71),Z3684,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1383,(R (R Z2165 u105 105) u110 110),Z2790⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z956,Z3866,Z956,Z956⟩,Z1553,Z2387⟩,⟨⟨Z487,Z3333,Z487,Z487⟩,⟨(R u70 Z1100 70),Z4070,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R (R Z1797 u67 67) u100 100) u115 115),(R u57 Z2497 57)⟩,⟨⟨Z618,Z3522,Z618,Z618⟩,⟨Z1281,Z4160,Z1281,Z1281⟩,(R u71 Z1991 71),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3721,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1417,Z2214,Z2809⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3184 u58 58) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z992,Z4015,Z992,Z992⟩,Z1640,Z2411⟩,⟨⟨(R Z521 u67 67),Z3384,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1142 71),Z4089,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1874 u5 5),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z648 6),Z3578,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1318 u122 122),Z2025,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3759,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1451 u61 61),(R Z2270 u100 100),Z2836⟩⟩,⟨⟨⟨Z427,Z3247,Z427,Z427⟩,⟨(R Z1028 u5 5),Z4033,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1687 u105 105),Z2431⟩,⟨⟨(R Z553 u44 44),Z3434,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1189 u8 8) u32 32),Z4119,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩,(R Z1904 u69 69),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z695 7),Z3620,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1348 u59 59),(R u57 Z2080 57),Z2767⟩,⟨⟨Z875,Z3792,Z875,Z875⟩,(R Z1478 u125 125),(R Z2302 u61 61),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2911,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z3837,Z925,Z925⟩,(R Z1528 u96 96),Z2343⟩,⟨⟨(R Z468 u66 66),(R Z3315 u96 96),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u6 Z1073 6),Z4056,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2478⟩,⟨⟨Z586,Z3495,Z586,Z586⟩,⟨(R u121 Z1251 121),Z4142,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1962 7),(R (R Z2696 u100 100) u115 115)⟩,⟨⟨Z752,Z3697,Z752,Z752⟩,Z1390,(R (R Z2169 u110 110) u122 122),Z2794⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3098,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z973 u52 52),Z3875,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1571,Z2392⟩,⟨⟨(R Z496 u3 3),Z3341,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1110,Z4075,Z1110,Z1110⟩,(R (R (R u36 Z1820 36) u44 44) u52 52),(R u57 Z2505 57)⟩,⟨⟨(R Z627 u69 69),Z3546,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1294 u58 58),Z4164,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1999 71),Z2727⟩,⟨⟨(R u1 Z804 1),Z3735,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1424 u96 96),(R (R Z2220 u105 105) u123 123),Z2814⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z999,(R (R Z4019 u32 32) u96 96),Z999,Z999⟩,(R u1 Z1650 1),Z2415⟩,⟨⟨(R Z526 u67 67),Z3390,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1150 71),(R (R Z4094 u32 32) u96 96),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z656,Z3591,Z656,Z656⟩,Z1322,Z2045,Z2754⟩,⟨⟨Z845,Z3763,Z845,Z845⟩,Z1455,(R Z2275 u100 100),Z2847⟩⟩,⟨⟨⟨Z434,(R (R Z3260 u123 123) u125 125),Z434,Z434⟩,⟨Z1037,Z4038,Z1037,Z1037⟩,Z1698,Z2435⟩,⟨⟨Z558,Z3443,Z558,Z558⟩,⟨Z1202,Z4123,Z1202,Z1202⟩,(R u6 Z1914 6),(R u51 Z2606 51)⟩,⟨⟨(R u7 Z703 7),Z3635,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1360,Z2117,Z2776⟩,⟨⟨Z884,Z3806,Z884,Z884⟩,Z1486,(R (R (R Z2325 u105 105) u110 110) u125 125),Z2889⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R (R Z947 u67 67) u115 115),Z3854,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,(R Z1533 u96 96),Z2351⟩,⟨⟨(R Z473 u66 66),Z3319,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1079,Z4061,Z1079,Z1079⟩,(R u36 Z1751 36),(R Z2484 u110 110)⟩,⟨⟨Z599,Z3508,Z599,Z599⟩,⟨(R u121 Z1258 121),Z4146,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1971 7),Z2701⟩,⟨⟨Z769,Z3708,Z769,Z769⟩,Z1403,Z2188,Z2801⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3102 u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z979,Z3879,Z979,Z979⟩,Z1576,Z2396⟩,⟨⟨Z504,Z3355,Z504,Z504⟩,⟨(R u7 Z1120 7),Z4080,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R (R u36 Z1825 36) u44 44) u52 52),(R u121 Z2523 121)⟩,⟨⟨(R Z632 u69 69),Z3566,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1300,(R u71 Z2004 71),Z2733⟩,⟨⟨(R u1 Z811 1),Z3746,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1429,Z2253,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3231,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1003,Z4024,Z1003,Z1003⟩,(R u1 Z1659 1),Z2420⟩,⟨⟨Z530,Z3415,Z530,Z530⟩,⟨(R u71 Z1156 71),(R (R Z4099 u32 32) u96 96),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1886,Z2573⟩,⟨⟨(R u70 Z670 70),Z3598,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1330,(R (R Z2062 u72 72) u100 100),Z2758⟩,⟨⟨Z856,Z3780,Z856,Z856⟩,Z1460,Z2280,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3292,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1045,Z4043,Z1045,Z1045⟩,(R u36 Z1707 36),Z2450⟩,⟨⟨Z565,Z3456,Z565,Z565⟩,⟨Z1216,Z4128,Z1216,Z1216⟩,(R u6 Z1921 6),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z717 71),Z3656,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1371 u123 123),Z2135,Z2781⟩,⟨⟨(R Z894 u66 66),Z3816,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1491,Z2330,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3861,Z951,Z951⟩,Z1547,Z2383⟩,⟨⟨Z480,Z3325,Z480,Z480⟩,⟨(R u70 Z1093 70),Z4066,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u51 Z1763 51),Z2488⟩,⟨⟨Z610,Z3515,Z610,Z610⟩,⟨Z1269,Z4151,Z1269,Z1269⟩,(R u7 Z1977 7),Z2710⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3715,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1410,(R (R Z2195 u44 44) u59 59),Z2805⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z984,Z3883,Z984,Z984⟩,(R Z1582 u96 96),Z2404⟩,⟨⟨Z512,Z3376,Z512,Z512⟩,⟨(R u7 Z1127 7),Z4085,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1860,Z2541⟩,⟨⟨(R u6 Z641 6),Z3572,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1307,(R u36 Z2017 36),Z2742⟩,⟨⟨(R u65 Z826 65),Z3754,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1434,Z2261,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z3236 u59 59) u64 64),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1019,Z4029,Z1019,Z1019⟩,(R u65 Z1676 65),Z2425⟩,⟨⟨Z548,Z3425,Z548,Z548⟩,⟨Z1170,Z4114,Z1170,Z1170⟩,Z1895,Z2580⟩,⟨⟨Z686,Z3608,Z686,Z686⟩,(R Z1344 u59 59),(R u57 Z2072 57),Z2762⟩,⟨⟨(R Z866 u2 2),Z3786,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1468,(R Z2297 u61 61),Z2863⟩⟩,⟨⟨⟨Z451,Z3298,Z451,Z451⟩,⟨(R Z1055 u69 69),Z4047,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1725,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z571,Z3472,Z571,Z571⟩,⟨(R u57 Z1226 57),Z4132,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3665,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1375,(R Z2142 u58 58),Z2785⟩,⟨⟨Z898,Z3825,Z898,Z898⟩,(R Z1505 u32 32),Z2334,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2908,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u51 Z913 51),Z3830,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1517,Z2340⟩,⟨⟨Z460,(R Z3312 u96 96),Z460,Z460⟩,⟨(R u6 Z1067 6),Z4053,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1743 u66 66) u100 100),Z2469⟩,⟨⟨Z579,Z3488,Z579,Z579⟩,⟨(R u57 Z1235 57),Z4138,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1950 70),Z2691⟩,⟨⟨Z735,Z3689,Z735,Z735⟩,Z1384,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2791⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3095,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z959,Z3868,Z959,Z959⟩,(R Z1555 u32 32),Z2388⟩,⟨⟨Z490,Z3335,Z490,Z490⟩,⟨(R u70 Z1102 70),Z4072,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u36 Z1800 36),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z619,Z3524,Z619,Z619⟩,⟨(R Z1291 u58 58),Z4161,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1993 71),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3722,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1421,(R (R Z2217 u105 105) u123 123),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3199,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z993,Z4016,Z993,Z993⟩,(R u1 Z1644 1),Z2412⟩,⟨⟨(R Z522 u67 67),Z3385,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1144 71),(R (R Z4091 u32 32) u96 96),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z650 6),Z3579,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1319 u122 122),(R u36 Z2028 36),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z835 65),Z3760,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1452 u61 61),(R Z2271 u100 100),Z2840⟩⟩,⟨⟨⟨Z428,Z3257,Z428,Z428⟩,⟨Z1032,Z4034,Z1032,Z1032⟩,Z1693,Z2432⟩,⟨⟨Z554,Z3437,Z554,Z554⟩,⟨Z1190,Z4120,Z1190,Z1190⟩,Z1905,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3627,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1350,(R u57 Z2081 57),Z2768⟩,⟨⟨Z878,Z3801,Z878,Z878⟩,(R Z1479 u125 125),Z2317,Z2886⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2926 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z926,Z3839,Z926,Z926⟩,(R Z1529 u96 96),Z2345⟩,⟨⟨(R Z469 u66 66),(R Z3316 u96 96),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1074 6),Z4058,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u36 Z1747 36),Z2480⟩,⟨⟨Z590,Z3500,Z590,Z590⟩,⟨(R u121 Z1252 121),Z4143,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1965 7),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3699,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1391,Z2170,Z2796⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3099 u122 122) u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z975 u52 52),Z3876,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1572,Z2393⟩,⟨⟨(R Z500 u3 3),Z3351,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1113 7),Z4076,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R u36 Z1821 36) u44 44),(R u57 Z2506 57)⟩,⟨⟨(R Z628 u69 69),Z3550,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1295 u58 58),Z4165,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2000 71),Z2729⟩,⟨⟨(R u1 Z806 1),Z3737,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1426 u96 96),(R (R Z2222 u105 105) u123 123),Z2815⟩⟩,⟨⟨⟨Z391,(R (R (R Z3209 u110 110) u122 122) u125 125),Z391,Z391⟩,⟨Z1000,Z4021,Z1000,Z1000⟩,(R u1 Z1653 1),Z2416⟩,⟨⟨Z527,Z3410,Z527,Z527⟩,⟨(R u71 Z1152 71),(R (R Z4095 u32 32) u96 96),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1881,Z2568⟩,⟨⟨(R u70 Z661 70),Z3593,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1325,Z2051,Z2755⟩,⟨⟨Z847,Z3775,Z847,Z847⟩,Z1456,Z2276,(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z437,(R Z3261 u125 125),Z437,Z437⟩,⟨Z1039,Z4039,Z1039,Z1039⟩,Z1701,Z2437⟩,⟨⟨Z559,Z3445,Z559,Z559⟩,⟨(R (R Z1210 u72 72) u96 96),Z4124,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u6 Z1915 6),(R u51 Z2607 51)⟩,⟨⟨(R u7 Z704 7),Z3652,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1362,Z2122,Z2777⟩,⟨⟨Z886,Z3810,Z886,Z886⟩,Z1487,(R (R Z2326 u110 110) u125 125),Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u121 Z2943 121),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R (R Z948 u67 67) u115 115),Z3858,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1534,Z2353⟩,⟨⟨Z474,Z3320,Z474,Z474⟩,⟨(R u70 Z1086 70),Z4062,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u51 (R u36 Z1752 36) 51),(R Z2485 u110 110)⟩,⟨⟨(R Z601 u5 5),Z3509,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),Z4148,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1973 7),Z2704⟩,⟨⟨Z772,Z3710,Z772,Z772⟩,Z1404,(R (R Z2191 u44 44) u59 59),Z2802⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3104 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z980,Z3880,Z980,Z980⟩,Z1578,Z2398⟩,⟨⟨Z506,Z3372,Z506,Z506⟩,⟨(R u7 Z1122 7),Z4081,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,(R u121 Z2531 121)⟩,⟨⟨Z633,Z3568,Z633,Z633⟩,Z1301,Z2005,Z2736⟩,⟨⟨Z814,Z3749,Z814,Z814⟩,Z1430,Z2255,Z2820⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1004,Z4025,Z1004,Z1004⟩,Z1661,Z2421⟩,⟨⟨Z535,Z3417,Z535,Z535⟩,⟨Z1158,(R (R Z4100 u32 32) u96 96),Z1158,Z1158⟩,Z1889,Z2574⟩,⟨⟨(R u70 Z673 70),Z3599,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1333,(R (R Z2063 u72 72) u100 100),Z2759⟩,⟨⟨Z858,Z3782,Z858,Z858⟩,Z1462,Z2281,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3293,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨Z1048,Z4044,Z1048,Z1048⟩,Z1710,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z567,Z3469,Z567,Z567⟩,⟨(R u57 Z1220 57),Z4129,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1923 6),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z720 71),Z3658,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1372 u123 123),(R (R Z2138 u44 44) u58 58),Z2782⟩,⟨⟨(R Z895 u66 66),Z3817,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1499,Z2331,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z3862,Z952,Z952⟩,Z1549,Z2384⟩,⟨⟨Z481,Z3327,Z481,Z481⟩,⟨(R u70 Z1095 70),Z4067,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z612,Z3517,Z612,Z612⟩,⟨Z1274,Z4152,Z1274,Z1274⟩,(R u7 Z1978 7),Z2712⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3716,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1411,(R Z2196 u59 59),Z2806⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z986,Z3884,Z986,Z986⟩,(R Z1583 u96 96),Z2406⟩,⟨⟨Z513,Z3378,Z513,Z513⟩,⟨(R u7 Z1129 7),Z4086,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1863,Z2547⟩,⟨⟨(R u6 Z642 6),Z3574,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1309,Z2019,Z2745⟩,⟨⟨(R u65 Z828 65),Z3756,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1439,Z2262,Z2830⟩⟩,⟨⟨⟨Z421,(R (R Z3237 u59 59) u61 61),Z421,Z421⟩,⟨Z1022,Z4030,Z1022,Z1022⟩,(R u65 Z1679 65),Z2427⟩,⟨⟨(R Z550 u44 44),Z3427,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1176,Z4115,Z1176,Z1176⟩,(R Z1900 u69 69),Z2583⟩,⟨⟨(R u7 Z688 7),Z3610,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1345 u59 59),(R u57 Z2074 57),Z2764⟩,⟨⟨(R Z868 u2 2),Z3787,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1471,(R Z2299 u61 61),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z453,Z3301,Z453,Z453⟩,⟨Z1057,Z4048,Z1057,Z1057⟩,Z1727,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z574,Z3477,Z574,Z574⟩,⟨(R u57 Z1229 57),Z4133,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1938 70),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u71 Z727 71),Z3666,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1377,(R (R Z2143 u44 44) u58 58),Z2786⟩,⟨⟨(R u51 Z902 51),Z3826,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1512,Z2335,Z2904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
