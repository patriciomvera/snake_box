import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2473861 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3195235) (lf 155655) (lf 155655)) (lf 1368103) (lf 9445602264933595480224) (lf 8121000009)) (node (node (lf 1302673) (lf 14227767301) (lf 1302673) (lf 1302673)) (lf 15906349229) (lf 7315529805) (lf 7449960495)) (node (node (lf 87421443301523) (lf 14227767313) (lf 87421443301523) (lf 87421443301523)) (lf 4228325399) (lf 118761551593620) (lf 141304157634800)) (node (node (lf 2214846491) (lf 128655343566906) (lf 2214846491) (lf 2214846491)) (lf 68723839311925) (lf 778327) (lf 3309867))) (node (node (node (lf 873787397950718084) (lf 3309935) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 46734412161093) (lf 13355938164705535475754)) (node (node (lf 1319057) (lf 16912449541) (lf 1319057) (lf 1319057)) (lf 12819226791) (lf 6376005711) (lf 1153054011731837104)) (node (node (lf 119307817394313) (lf 16912449553) (lf 119307817394313) (lf 119307817394313)) (lf 3825541145) (lf 118761685827734) (lf 3547567)) (node (node (lf 14966579351) (lf 14630469704) (lf 14966579351) (lf 14966579351)) (lf 106115557138605) (lf 1585318752055590944) (lf 3391803))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (lf 828755251310133384) (lf 56630687883331) (lf 68726792429645)) (node (node (lf 29138736029715) (lf 589831) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 1712209) (lf 2072811)) (node (node (lf 102814874558611) (lf 98967321215016) (lf 102814874558611) (lf 102814874558611)) (lf 101716973658265) (lf 12765561280206010400794) (lf 3178773)) (node (node (lf 864779649745617040) (lf 125358687682646) (lf 864779649745617040) (lf 864779649745617040)) (lf 4362592303) (lf 59930162520101) (lf 3342661))) (node (node (node (lf 1417361) (lf 1089543) (lf 1417361) (lf 1417361)) (lf 3288703019) (lf 1663051) (lf 139104396091565)) (node (node (lf 99516339658901) (lf 16643981319) (lf 99516339658901) (lf 99516339658901)) (lf 31339638464533) (lf 5839151123) (lf 17249050845)) (node (node (lf 4093878293) (lf 116560312827956) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 8389369885) (lf 3391773)) (node (node (lf 29140078370853) (lf 138553766936676) (lf 29140078370853) (lf 29140078370853)) (lf 11806208975238779568176) (lf 130857387475110) (lf 3539285)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (lf 56628003282983) (lf 5033730115) (lf 8121098281)) (node (node (lf 1433735) (lf 14630469637) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 14027432139) (lf 132507192090855)) (node (node (lf 711652314142883974) (lf 14630469649) (lf 711652314142883974) (lf 711652314142883974)) (lf 1396149973103820822) (lf 52232641470487) (lf 3162371)) (node (node (lf 4228112411) (lf 12885491776) (lf 4228112411) (lf 4228112411)) (lf 68723570810909) (lf 6376087639) (lf 3391797))) (node (node (node (lf 303109) (lf 3457393) (lf 303109) (lf 303109)) (lf 3288670247) (lf 97926681079912863791333380) (lf 15906726059)) (node (node (lf 1543675923) (lf 1105937) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 6375989319) (lf 1153054011597390000)) (node (node (lf 7969822186296669536392) (lf 102264782405656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542169) (lf 119311441764505) (lf 3178765)) (node (node (lf 35736342749209) (lf 16107044936) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 7181475939) (lf 3178813))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (lf 32438613270563) (lf 98531217821735768159698950) (lf 132507057873125)) (node (node (lf 46731190542357) (lf 14362001415) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827497320592) (lf 7583965261) (lf 1925307)) (node (node (lf 120409073901723) (lf 116559507521576) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184553) (lf 1810525) (lf 3211543)) (node (node (lf 2885984291) (lf 136353804124246) (lf 2885984291) (lf 2885984291)) (lf 4228341791) (lf 130307497435301) (lf 3424585))) (node (node (node (lf 1417373) (lf 10200743941) (lf 1417373) (lf 1417373)) (lf 3288703013) (lf 12175256455500821782594) (lf 9298240007368016167084)) (node (node (lf 6641530511650192507012) (lf 10200743953) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363446580124630417428) (lf 1744981) (lf 1153060608667254972)) (node (node (lf 10805813403) (lf 126455917625396) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 139103053766869) (lf 3178789)) (node (node (lf 88255274378863047984037892) (lf 138553901154406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806208974138999439392) (lf 8121016421) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 13356277955) (lf 61030211084387)) (node (node (lf 1695919) (lf 15435874309) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 14832771277) (lf 1080995317913600174)) (node (node (lf 18143619768341) (lf 15435874321) (lf 18143619768341) (lf 18143619768341)) (lf 1515577) (lf 1540278906820018198) (lf 3227907)) (node (node (lf 6375858207) (lf 125357211287616) (lf 6375858207) (lf 6375858207)) (lf 106115557187757) (lf 6376054815) (lf 3359031))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (lf 92919941079177) (lf 125908377247941) (lf 68727060930667)) (node (node (lf 1812127763) (lf 11274616839) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 14027448519) (lf 2039929)) (node (node (lf 50031738724379) (lf 117657945423896) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119897) (lf 119311374647448) (lf 3293453)) (node (node (lf 4362346525) (lf 119860995244116) (lf 4362346525) (lf 4362346525)) (lf 9298010295745849426076) (lf 6913024067) (lf 3408193))) (node (node (node (lf 237585) (lf 3416479) (lf 237585) (lf 237585)) (lf 10994520702001000833058) (lf 963883583311200390) (lf 130307900350669)) (node (node (lf 83418980732527781374738436) (lf 15301640199) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187603) (lf 114912791199888) (lf 68726792364093)) (node (node (lf 1286173) (lf 126455112319016) (lf 1286173) (lf 1286173)) (lf 1116998273120764072) (lf 68725718605909) (lf 3424537)) (node (node (lf 6644129827) (lf 128657491050586) (lf 6644129827) (lf 6644129827)) (lf 106115691405471) (lf 129757741613220) (lf 3178833))) (node (node (node (lf 253969) (lf 12080021509) (lf 253969) (lf 253969)) (lf 7315234853) (lf 981897982156300482) (lf 9298240007367613317292)) (node (node (lf 1237015) (lf 12080021521) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 1531270608053633044) (lf 770110)) (node (node (lf 10805813397) (lf 138550545711156) (lf 10805813397) (lf 10805813397)) (lf 68723839311931) (lf 1135028616763703500) (lf 3227943)) (node (node (lf 125906229436579) (lf 136355548954736) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744817) (lf 7584145481) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (lf 783718705347707014) (lf 1613893) (lf 59930565173291)) (node (node (lf 270353) (lf 16107044869) (lf 270353) (lf 270353)) (lf 16040468655) (lf 15906611405) (lf 13577312605488510795824)) (node (node (lf 10330428900450345598984) (lf 16107044881) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8120639541) (lf 119311441649815) (lf 3416479)) (node (node (lf 10671579287) (lf 136352327729216) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 6376103969) (lf 3506487))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 101716168319113) (lf 1630279) (lf 68726792478765)) (node (node (lf 10403094675) (lf 12482723847) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 16040714443) (lf 17181909176)) (node (node (lf 10404369013426501148690) (lf 128653061865496) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 94300641436780481642561560) (lf 52233044189211) (lf 3244303)) (node (node (lf 106113677910169) (lf 131955623329876) (lf 106113677910169) (lf 106113677910169)) (lf 4362592315) (lf 106993846205060452603936802) (lf 3522881))) (node (node (node (lf 630813) (lf 3539325) (lf 630813) (lf 630813)) (lf 1053937981860438178) (lf 5436416071) (lf 139104396091621)) (node (node (lf 117108257235091) (lf 15704342535) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 5704933443) (lf 1711436585126035516)) (node (node (lf 6241361947) (lf 138549740404776) (lf 6241361947) (lf 6241361947)) (lf 34638710399003) (lf 6241820749) (lf 3162395)) (node (node (lf 93469629776035) (lf 126459138850916) (lf 93469629776035) (lf 93469629776035)) (lf 35738356260921) (lf 13208364209366475784230) (lf 3391829))) (node (node (node (lf 385031) (lf 12885426181) (lf 385031) (lf 385031)) (lf 12685025453) (lf 5436448843) (lf 7584211023)) (node (node (lf 5838675991) (lf 12885426193) (lf 5838675991) (lf 5838675991)) (lf 103366442524820) (lf 119311307415701) (lf 141304224751857)) (node (node (lf 14832345237) (lf 117660227125306) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 1826911) (lf 3162411)) (node (lf 125906229502117) (lf 141300197630113) (lf 6912811049) (lf 3408225))))) (node (node (node (node (node (lf 286727) (lf 3309923) (lf 286727) (lf 286727)) (lf 2751782947) (lf 9445602264933327044768) (lf 8120999977)) (node (node (lf 1433745) (lf 14228168788) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 6241755205) (lf 7449927759)) (node (node (lf 118207768879251) (lf 14228267092) (lf 118207768879251) (lf 118207768879251)) (lf 4228276247) (lf 120960574849172) (lf 141304157634752)) (node (node (lf 4228128799) (lf 131953878499386) (lf 4228128799) (lf 4228128799)) (lf 68723839311917) (lf 6376054815) (lf 3178801))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 55530505183301) (lf 13355929156955920744490)) (node (node (lf 1450129) (lf 16912523388) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 7449747535) (lf 1085498367919390896)) (node (node (lf 6789122479188201341064) (lf 16912621692) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639529) (lf 999917878962077846) (lf 3383707)) (node (node (lf 14966841503) (lf 15301640264) (lf 14966841503) (lf 14966841503)) (lf 106115557138589) (lf 193520355377184) (lf 3440955))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (lf 828759099802173576) (lf 56630687948871) (lf 68726792429613)) (node (node (lf 46730922074131) (lf 1105992) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607917) (lf 5436465225) (lf 2072795)) (node (node (lf 120407060603027) (lf 102265856147496) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280873) (lf 12765570287405265141786) (lf 3195157)) (node (node (lf 864779649611399312) (lf 126458199326806) (lf 864779649611399312) (lf 864779649611399312)) (lf 4362592287) (lf 7315693605) (lf 3162439))) (node (node (node (lf 1679505) (lf 1187845) (lf 1679505) (lf 1679505)) (lf 3020251173) (lf 58829979623499) (lf 139104127590605)) (node (node (lf 117108525703317) (lf 16644104312) (lf 117108525703317) (lf 117108525703317)) (lf 33538661720085) (lf 6107586627) (lf 16980484285)) (node (node (lf 6241361941) (lf 117659824472116) (lf 6241361941) (lf 6241361941)) (lf 11584834533905444192282) (lf 68725718556749) (lf 3178785)) (node (node (lf 55528894308389) (lf 128658296356966) (lf 55528894308389) (lf 55528894308389)) (lf 11806208975238779568160) (lf 15503769766) (lf 3359063)))) (node (node (node (node (lf 548899) (lf 3506533) (lf 548899) (lf 548899)) (lf 6912548903) (lf 6644342851) (lf 7583899689)) (node (node (lf 1695879) (lf 14630821978) (lf 1695879) (lf 1695879)) (lf 3154468903) (lf 13758980293) (lf 132507192058063)) (node (node (lf 963857191877664902) (lf 14630920282) (lf 963857191877664902) (lf 963857191877664902)) (lf 1396146674166186006) (lf 47834326425623) (lf 3187075)) (node (node (lf 6375596059) (lf 116561118134336) (lf 6375596059) (lf 6375596059)) (lf 95507501207548606221221916) (lf 6376087631) (lf 3424565))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (lf 89462576903014139050622984) (lf 117111747289283) (lf 1071986469458493610)) (node (node (lf 1812111379) (lf 1187975) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 7449731143) (lf 811091)) (node (node (lf 7969822190145161576584) (lf 105563317338136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023605) (lf 136903762043033) (lf 3195149)) (node (node (lf 2214846489) (lf 16643981384) (lf 2214846489) (lf 2214846489)) (lf 139100905971885) (lf 6778806339) (lf 3277117))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 58827831877675) (lf 127007486173379) (lf 132507057873101)) (node (node (lf 46732801155093) (lf 14362402902) (lf 46732801155093) (lf 46732801155093)) (lf 434227) (lf 7583965257) (lf 1794235)) (node (node (lf 120409073868947) (lf 117659019165736) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184537) (lf 6241869909) (lf 3227927)) (node (node (lf 6644080675) (lf 138552827412566) (lf 6644080675) (lf 6644080675)) (lf 516143) (lf 15839568068) (lf 3457353))) (node (node (node (lf 1679517) (lf 10201636888) (lf 1679517) (lf 1679517)) (lf 4094042157) (lf 12175328513094859710530) (lf 8855504637150434525356)) (node (node (lf 7822122132367603810436) (lf 10201735192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464594523139899412) (lf 51132995624981) (lf 7449862207)) (node (node (lf 10537361557) (lf 128654940913716) (lf 10537361557) (lf 10537361557)) (lf 35738222026805) (lf 121510733455517) (lf 3227941)) (node (node (lf 99517145063587) (lf 131957099724906) (lf 99517145063587) (lf 99517145063587)) (lf 106115691421881) (lf 6913040457) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 13624713411) (lf 61030211084363)) (node (node (lf 927837191354318982) (lf 15436128358) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 15906513101) (lf 1974385)) (node (node (lf 31338296188951) (lf 15436226662) (lf 31338296188951) (lf 31338296188951)) (lf 4362543157) (lf 1540282755446259734) (lf 3260675)) (node (node (lf 10805829787) (lf 126456722931776) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 122610245099727) (lf 3408183))) (node (node (node (lf 1613957) (lf 3424627) (lf 1613957) (lf 1613957)) (lf 101716705222823) (lf 954875284410613892) (lf 68726792478821)) (node (node (lf 5570224147) (lf 11275395112) (lf 5570224147) (lf 5570224147)) (lf 91880723694654925561987088) (lf 14966989007) (lf 25233924152)) (node (node (lf 50031738707987) (lf 119856968712216) (lf 50031738707987) (lf 50031738707987)) (lf 35737953443865) (lf 136354006220952) (lf 3326221)) (node (node (lf 4362346521) (lf 125358553464916) (lf 4362346521) (lf 4362346521)) (lf 9298023808193998979228) (lf 6913024035) (lf 3440961))) (node (node (node (lf 368657) (lf 3441021) (lf 368657) (lf 368657)) (lf 10994736874783114616866) (lf 1035941177349128326) (lf 130307900350637)) (node (node (lf 83418980840616371454885892) (lf 15301927012) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 483379) (lf 131955422773392) (lf 208915598770268)) (node (node (lf 2214830107) (lf 128654135607336) (lf 2214830107) (lf 2214830107)) (lf 1116998273120764056) (lf 51133398294557) (lf 3473689)) (node (node (lf 11208532131) (lf 131956025983066) (lf 11208532131) (lf 11208532131)) (lf 105565935485086) (lf 129757741613220) (lf 3227987))) (node (node (node (lf 385041) (lf 12080685108) (lf 385041) (lf 385041)) (lf 7315365933) (lf 1053955576194228418) (lf 1957999)) (node (node (lf 1677910035) (lf 12080783412) (lf 1677910035) (lf 1677910035)) (lf 101716973625493) (lf 12544200348022960848916) (lf 7382745150)) (node (node (lf 12684894365) (lf 105565599039546) (lf 12684894365) (lf 12684894365)) (lf 33539064504365) (lf 1135028616763703452) (lf 3408169)) (node (node (lf 99517413531813) (lf 138554572243056) (lf 99517413531813) (lf 99517413531813)) (lf 106115557171377) (lf 7584145449) (lf 3440987)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (lf 1035923583082487942) (lf 46734143692867) (lf 61030076801099)) (node (node (lf 401425) (lf 16107217008) (lf 401425) (lf 401425)) (lf 11745452199) (lf 8707854109071898132676) (lf 141303419363565)) (node (node (lf 10330428900450345582600) (lf 16107315312) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4362543145) (lf 122609976533143) (lf 3449251)) (node (node (lf 12819095707) (lf 138551351017536) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 6376005665) (lf 3522871))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (lf 6789194545579406164104) (lf 47833655337027) (lf 68727060930661)) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 14966972615) (lf 140754200232120)) (node (node (lf 87421711769747) (lf 131951596797976) (lf 87421711769747) (lf 87421711769747)) (lf 106115288703145) (lf 51133398278171) (lf 3260687)) (node (node (lf 106113677893785) (lf 136353669906516) (lf 106113677893785) (lf 106113677893785)) (lf 4362592303) (lf 1876069) (lf 3547567))) (node (node (node (lf 630829) (lf 3383707) (lf 630829) (lf 630829)) (lf 1053944579064430763) (lf 5436416069) (lf 132507057823949)) (node (node (lf 99516339626131) (lf 15704580202) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 5704933395) (lf 1711436585126035516)) (node (node (lf 2214830101) (lf 102266661453876) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051498) (lf 8389369941) (lf 3195163)) (node (node (lf 1351717) (lf 128658162139236) (lf 1351717) (lf 1351717)) (lf 35738356260897) (lf 131407143297191) (lf 3424597))) (node (node (node (lf 647175) (lf 12885991488) (lf 647175) (lf 647175)) (lf 15906250925) (lf 5167996997) (lf 7584210991)) (node (node (lf 5838659603) (lf 12886089792) (lf 5838659603) (lf 5838659603)) (lf 101167217803412) (lf 121510330671253) (lf 141304224751809)) (node (node (lf 14832607389) (lf 119859250413626) (lf 14832607389) (lf 14832607389)) (lf 68723570860061) (lf 6376087639) (lf 3195179)) (node (lf 6641602578041397330052) (lf 7121298999747529801888) (lf 8121098341) (lf 3440993))))) (node (node (node (node (node (lf 548871) (lf 3391845) (lf 548871) (lf 548871)) (lf 56627600613411) (lf 9445602263833815416992) (lf 6778593321)) (node (node (lf 1695889) (lf 14362001413) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 7315497029) (lf 7449927727)) (node (node (lf 118208171548823) (lf 14362001425) (lf 118208171548823) (lf 118208171548823)) (lf 4228177943) (lf 990910679573102740) (lf 141304157569216)) (node (node (lf 6375612447) (lf 136351925076026) (lf 6375612447) (lf 6375612447)) (lf 68723839311901) (lf 778319) (lf 3211569))) (node (node (node (lf 73733) (lf 3408241) (lf 73733) (lf 73733)) (lf 2751782949) (lf 55531042054213) (lf 13355938164155175485482)) (node (node (lf 1712273) (lf 139271) (lf 1712273) (lf 1712273)) (lf 16040583343) (lf 6375989323) (lf 9445818464107209818288)) (node (node (lf 7969714099905612644488) (lf 92369177608216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639513) (lf 122060220711062) (lf 3178761)) (node (node (lf 8191210140627843104918) (lf 15435874376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472885) (lf 193520221159456) (lf 3506491))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (lf 828759099802157192) (lf 98530627489893313900199942) (lf 110016382146554406048989228)) (node (node (lf 46732801122323) (lf 14227767303) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607913) (lf 7583965263) (lf 2072763)) (node (node (lf 102815008776339) (lf 105564391079976) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 14967087323) (lf 3227925)) (node (node (lf 1335331) (lf 128657222615126) (lf 1335331) (lf 1335331)) (lf 516155) (lf 59930162274341) (lf 3227975))) (node (node (node (lf 1286277) (lf 1089553) (lf 1286277) (lf 1286277)) (lf 4094009387) (lf 58829979639883) (lf 139104127590573)) (node (node (lf 117110136316053) (lf 16912449543) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608782372) (lf 6107586579) (lf 141304224653533)) (node (node (lf 6241624093) (lf 119858847760436) (lf 6241624093) (lf 6241624093)) (lf 12819341499) (lf 68725718556701) (lf 3211553)) (node (node (lf 55528894341157) (lf 131956831289446) (lf 55528894341157) (lf 55528894341157)) (lf 11806208975238779502624) (lf 130857387475110) (lf 3408215)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912532515) (lf 6644359235) (lf 8120770601)) (node (node (lf 1433759) (lf 15301640197) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 15906480331) (lf 132507192058031)) (node (node (lf 963857191810515078) (lf 15301640209) (lf 963857191810515078) (lf 963857191810515078)) (lf 1396149973103722518) (lf 1540282755446358086) (lf 3195139)) (node (node (lf 4228112407) (lf 117660629778496) (lf 4228112407) (lf 4228112407)) (lf 95509714816837451367415836) (lf 6376087583) (lf 3506485))) (node (node (node (lf 1122437) (lf 3539313) (lf 1122437) (lf 1122437)) (lf 97318121824421) (lf 125907840311491) (lf 1941613)) (node (node (lf 3422724115) (lf 10200743943) (lf 3422724115) (lf 3422724115)) (lf 62126769446959) (lf 7449862223) (lf 679987)) (node (node (lf 7969822190145161560200) (lf 10201137176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638497305) (lf 136903762026649) (lf 3244301)) (node (node (lf 4362346527) (lf 16912449608) (lf 4362346527) (lf 4362346527)) (lf 139100905971869) (lf 6778806307) (lf 3350935))) (node (node (node (lf 684626317392527492) (lf 3375485) (lf 684626317392527492) (lf 684626317392527492)) (lf 58827831894059) (lf 127008023044291) (lf 132507057873069)) (node (node (lf 46732801187861) (lf 14630469639) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 101553901283135817486237712) (lf 138554170359994)) (node (node (lf 837756402579759250) (lf 119858042454056) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 6241869901) (lf 3375385)) (node (node (lf 2886000675) (lf 125358956118106) (lf 2886000675) (lf 2886000675)) (lf 516127) (lf 15839568036) (lf 3195211))) (node (node (node (lf 1679533) (lf 11274616837) (lf 1679533) (lf 1679533)) (lf 7315267629) (lf 120410282221763) (lf 9298240007368015970476)) (node (node (lf 7822230220957683957892) (lf 11274616849) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608667668) (lf 1531274456545771588) (lf 901214)) (node (node (lf 12684861595) (lf 131953475846196) (lf 12684861595) (lf 12684861595)) (lf 35738222026797) (lf 139103053717709) (lf 3309861)) (node (node (lf 125905424130211) (lf 136355146301546) (lf 125905424130211) (lf 125905424130211)) (lf 141300197744829) (lf 6913040425) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 13624729795) (lf 61030211084331)) (node (node (lf 1187857) (lf 15704342533) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 14832738501) (lf 7584211053)) (node (node (lf 10330428900450345598996) (lf 15704342545) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825639465) (lf 12617996332616565440534) (lf 3326211)) (node (node (lf 12819112095) (lf 128655746220096) (lf 12819112095) (lf 12819112095)) (lf 139101174472891) (lf 122610245099679) (lf 3424567))) (node (node (node (lf 1105927) (lf 3473779) (lf 1105927) (lf 1105927)) (lf 101716168335497) (lf 1026932878448541828) (lf 59930565189677)) (node (node (lf 5570256915) (lf 12080021511) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 16040730831) (lf 141303956054201)) (node (node (lf 10404224882845128286226) (lf 125354526933016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023593) (lf 136354006204568) (lf 3162383)) (node (node (lf 87045020344130017658339344) (lf 126458065109076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1564735) (lf 7181459523) (lf 3473729))) (node (node (node (lf 630801) (lf 3473789) (lf 630801) (lf 630801)) (lf 102815948431523) (lf 44535120453701) (lf 139104127639757)) (node (node (lf 86321931657363) (lf 15435874311) (lf 86321931657363) (lf 86321931657363)) (lf 417827) (lf 5839167571) (lf 208915598770236)) (node (node (lf 1946378261) (lf 131952670539816) (lf 1946378261) (lf 1946378261)) (lf 1116998273120665752) (lf 68725718605901) (lf 3490073)) (node (node (lf 11476967587) (lf 136354072559706) (lf 11476967587) (lf 11476967587)) (lf 105015844126878) (lf 1892455) (lf 3277139))) (node (node (node (lf 647185) (lf 12482723845) (lf 647185) (lf 647185)) (lf 11611234469) (lf 1053962173398221003) (lf 7584211051)) (node (node (lf 2080579607) (lf 12482723857) (lf 2080579607) (lf 2080579607)) (lf 103915996881045) (lf 1531274456545656852) (lf 7382745150)) (node (node (lf 14832378013) (lf 12482838586) (lf 14832378013) (lf 14832378013)) (lf 33539064504349) (lf 1135028616763637916) (lf 3457321)) (node (node (lf 125905692598437) (lf 138555109113976) (lf 125905692598437) (lf 125905692598437)) (lf 141300197728433) (lf 8121016393) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (lf 1035923583015338118) (lf 46734412128323) (lf 61030076801067)) (node (node (lf 663569) (lf 16643981317) (lf 663569) (lf 663569)) (lf 12819226795) (lf 1695823) (lf 141303419347121)) (node (node (lf 101715094462613) (lf 16643981329) (lf 101715094462613) (lf 101715094462613)) (lf 4362543129) (lf 122060287959238) (lf 3482023)) (node (node (lf 14966579355) (lf 14227767368) (lf 14966579355) (lf 14966579355)) (lf 139100906021037) (lf 193520355475536) (lf 3178809))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (lf 828759099802173604) (lf 47834058006599) (lf 68727060930637)) (node (node (lf 84672462880915) (lf 12885426183) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607919) (lf 16040714439) (lf 16711876792)) (node (node (lf 102815008792731) (lf 136349643374616) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703129) (lf 12765570287955625001034) (lf 3293455)) (node (node (lf 725166411895472272) (lf 138552693194836) (lf 725166411895472272) (lf 725166411895472272)) (lf 4362592287) (lf 6778806309) (lf 3178821))) (node (node (node (lf 9887797121271134814212) (lf 57349) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053944578930204834) (lf 5436416009) (lf 132507057823917)) (node (node (lf 117108525670547) (lf 16107044871) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834773) (lf 6107619411) (lf 1711436585126035516)) (node (node (lf 4093911069) (lf 105565196386356) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051482) (lf 6241820701) (lf 3244315)) (node (node (lf 29139809902627) (lf 131956697071716) (lf 29139809902627) (lf 29139809902627)) (lf 35738356228129) (lf 15973802182) (lf 3473749))) (node (node (node (lf 385055) (lf 589829) (lf 385055) (lf 385055)) (lf 12684992677) (lf 7315497035) (lf 7449960551)) (node (node (lf 5838725143) (lf 589841) (lf 5838725143) (lf 5838725143)) (lf 103366241058964) (lf 120960776315076) (lf 141304224686273)) (node (node (lf 8117414157133615939732) (lf 125356808634426) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977645) (lf 778331) (lf 3244331)) (node (lf 8412490009117514285188) (lf 9445602264933595545776) (lf 7584129097) (lf 3490145))))) (node (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (lf 3154452519) (lf 4765294659) (lf 8121098313)) (node (node (lf 1302663) (lf 14362386518) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 7315628109) (lf 110620845065368920025317422)) (node (node (lf 118208171532435) (lf 14362484822) (lf 118208171532435) (lf 118208171532435)) (lf 1396149973103820838) (lf 1761367) (lf 141303889133760)) (node (node (lf 2080595991) (lf 138550948364346) (lf 2080595991) (lf 2080595991)) (lf 68723570810925) (lf 778271) (lf 3375413))) (node (node (node (lf 172037) (lf 3441009) (lf 172037) (lf 172037)) (lf 26940786663433) (lf 55531042086981) (lf 16040960235)) (node (node (lf 1204243) (lf 1187847) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 7449731147) (lf 1153054011731607728)) (node (node (lf 7969822190145161576596) (lf 98966247473176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542185) (lf 136903762043093) (lf 3227913)) (node (node (lf 1318945) (lf 15704342600) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 6913040483) (lf 3522875))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 98531217785703672605851654) (lf 110016824881924623227781164)) (node (node (lf 29139004497941) (lf 14228185172) (lf 29139004497941) (lf 29139004497941)) (lf 7084346957107568115856) (lf 5436448841) (lf 1925339)) (node (node (lf 120407194820755) (lf 11274879016) (lf 120407194820755) (lf 120407194820755)) (lf 106115288604825) (lf 999920078253801626) (lf 3277077)) (node (node (lf 2617548835) (lf 131955757547606) (lf 2617548835) (lf 2617548835)) (lf 4228341807) (lf 13134568224772871192612) (lf 3408201))) (node (node (node (lf 1679493) (lf 1187973) (lf 1679493) (lf 1679493)) (lf 7315234859) (lf 58829979607107) (lf 9298240007368016167116)) (node (node (lf 117110136348821) (lf 16912539772) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782356) (lf 102157552558725185994768402) (lf 141304224653501)) (node (node (lf 85837127663781805736280084) (lf 125356405981236) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855787295844155546) (lf 121510733455565) (lf 3277089)) (node (node (lf 88253503491431971867082756) (lf 136354877866086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11806208975238511067168) (lf 7584145509) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (lf 6912598055) (lf 6644392003) (lf 1925227)) (node (node (lf 1695903) (lf 15301910628) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 14027432133) (lf 131407411994799)) (node (node (lf 1253401) (lf 15302008932) (lf 1253401) (lf 1253401)) (lf 1396149972701069334) (lf 1540282755446358038) (lf 3219847)) (node (node (lf 6375596055) (lf 119859653066816) (lf 6375596055) (lf 6375596055)) (lf 106115557187765) (lf 6376054863) (lf 3522869))) (node (node (node (lf 1220741) (lf 3359091) (lf 1220741) (lf 1220741)) (lf 101716168335525) (lf 125908377182403) (lf 62129722712165)) (node (node (lf 5570207763) (lf 10201653272) (lf 5570207763) (lf 5570207763)) (lf 35737416605737) (lf 14027448523) (lf 203416228479026)) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (lf 66524279119913) (lf 136354006221012) (lf 3260685)) (node (node (lf 2214830105) (lf 117661971955796) (lf 2214830105) (lf 2214830105)) (lf 9298023808194401632412) (lf 7181492323) (lf 3375425))) (node (node (node (lf 756683911430455428) (lf 3391869) (lf 756683911430455428) (lf 756683911430455428)) (lf 58827831861283) (lf 127008023109831) (lf 139104127639781)) (node (node (lf 83417800140907063963435012) (lf 14630838362) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187619) (lf 132505178595533) (lf 2072701)) (node (node (lf 981871590655615122) (lf 125355600674856) (lf 981871590655615122) (lf 981871590655615122)) (lf 864792845361676440) (lf 8389369947) (lf 3408153)) (node (node (lf 3422871587) (lf 126458467762266) (lf 3422871587) (lf 3422871587)) (lf 106115691405487) (lf 15369535652) (lf 3342667))) (node (node (node (lf 918828892453732484) (lf 11275378728) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094009381) (lf 120410416439491) (lf 9298226494919463764140)) (node (node (lf 7822230220957885309060) (lf 11275477032) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103916265447589) (lf 1531274456545771540) (lf 901182)) (node (node (lf 14832345243) (lf 136351522422836) (lf 14832345243) (lf 14832345243)) (lf 35738222026781) (lf 139103053717661) (lf 3162407)) (node (node (lf 125905692565667) (lf 138554169589866) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744825) (lf 8121098343) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3539307) (lf 1335431) (lf 1335431)) (lf 127005338427555) (lf 111063963566275) (lf 59930565173323)) (node (node (lf 139273) (lf 15704563818) (lf 139273) (lf 139273)) (lf 11879702695) (lf 15906480325) (lf 62129856716849)) (node (node (lf 10330428896601853558792) (lf 15704662122) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825639449) (lf 122610110881991) (lf 3350935)) (node (node (lf 14966595743) (lf 131954281152576) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 122610177917086) (lf 3473719))) (node (node (node (lf 73735) (lf 3506547) (lf 73735) (lf 73735)) (lf 101716705222821) (lf 1026937276964839556) (lf 68726792478797)) (node (node (lf 10134659219) (lf 12080701492) (lf 10134659219) (lf 10134659219)) (lf 91882494649641645491191824) (lf 13893198023) (lf 17181909208)) (node (node (lf 10404368998033204142098) (lf 126454038577176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023577) (lf 1794139) (lf 3211535)) (node (node (lf 106113677910173) (lf 128657088397396) (lf 106113677910173) (lf 106113677910173)) (lf 4362592315) (lf 7181459491) (lf 3506497))) (node (node (node (lf 368669) (lf 3506557) (lf 368669) (lf 368669)) (lf 837765199746654370) (lf 4899528773) (lf 139104127639725)) (node (node (lf 99516071190675) (lf 15436144742) (lf 99516071190675) (lf 99516071190675)) (lf 417811) (lf 6107603027) (lf 208915598639164)) (node (node (lf 4093878299) (lf 136350717116456) (lf 4093878299) (lf 4093878299)) (lf 1531963) (lf 68725718605853) (lf 3522841)) (node (node (lf 11476983971) (lf 138553095848026) (lf 11476983971) (lf 11476983971)) (lf 1581121) (lf 61029808365607) (lf 3375445))) (node (node (node (lf 253959) (lf 12483338298) (lf 253959) (lf 253959)) (lf 11879686309) (lf 1679437) (lf 7584211047)) (node (node (lf 47830836387863) (lf 12483436602) (lf 47830836387863) (lf 47830836387863)) (lf 103366442524836) (lf 121510599237829) (lf 7382745150)) (node (node (lf 12684861589) (lf 116560715481146) (lf 12684861589) (lf 12684861589)) (lf 68723570860085) (lf 1135028616360984732) (lf 3506473)) (node (lf 125906229469349) (lf 141300197728417) (lf 8121016361) (lf 3375457)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 55531042021443) (lf 13355938164705535475786)) (node (node (lf 1187977) (lf 16644087928) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 5436465223) (lf 1153054011731837136)) (node (node (lf 88520954912905) (lf 16644186232) (lf 88520954912905) (lf 88520954912905)) (lf 8120705081) (lf 122060287959190) (lf 3514795)) (node (node (lf 12819095703) (lf 14362001480) (lf 12819095703) (lf 12819095703)) (lf 139100906021021) (lf 193520355475488) (lf 3359035))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (lf 792726454291169416) (lf 56630687899719) (lf 68727060930605)) (node (node (lf 1220629) (lf 12886007872) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 16040845519) (lf 140754200232120)) (node (node (lf 120407194837147) (lf 138548666662936) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184565) (lf 12765570287955625000986) (lf 3326223)) (node (node (lf 864779649745649808) (lf 119861129461846) (lf 864779649745649808) (lf 864779649745649808)) (lf 532543) (lf 59930162520133) (lf 3195205))) (node (node (node (lf 1286289) (lf 1105925) (lf 1286289) (lf 1286289)) (lf 1053944579064422562) (lf 12101424440460528091144) (lf 139104396091597)) (node (node (lf 117110136283283) (lf 16107233392) (lf 117110136283283) (lf 117110136283283)) (lf 29140480991253) (lf 5839151171) (lf 17249050861)) (node (node (lf 6241394717) (lf 12080185396) (lf 6241394717) (lf 6241394717)) (lf 11584834534455803985946) (lf 8389369933) (lf 3277083)) (node (node (lf 55528894275619) (lf 136354743648356) (lf 55528894275619) (lf 55528894275619)) (lf 35738221944865) (lf 15973802150) (lf 3490133))) (node (node (node (lf 9961593105864873607174) (lf 1089608) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218149) (lf 5436448837) (lf 7449960527)) (node (node (lf 84023517438318590189256710) (lf 1187912) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846777897163456660) (lf 120960776315028) (lf 141303956250817)) (node (node (lf 1302559) (lf 126456320278586) (lf 1302559) (lf 1302559)) (lf 35738221977629) (lf 6376054863) (lf 3260715)) (node (lf 8412526040113556504708) (lf 9445602264933595545760) (lf 7584129065) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2473861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2274532811310d2294c4388ad7110a00a401382cb05d21e3438f87df0d6e14b45604ad7822621a4568c52b0d6d299644e8ad114ca044c4348a5b15ae21e256dc8530da529965298871022621a41a5834d10f221b41df8a650dde080410586730bbe2242568c89d022621a4442852b0d7a044c434852b01e20d2c43c8ad10a3d1f9e42087e694a7294c089886915b30d1435c4a8d941614323f1c85b0fc5294e546887914a6044c434834515af1bec37f88a11132160435e8ad38a5a220443e8a850ab62aae26587db15661672546ca5314b70efc5494a53910a044c4348a2f868a1dd629586bc822703e4089430583ee1732089c3050226227419887558052009c39fc2cb14a51c760fb84a38c921732250c4a109450c1643887550609166e19d8a5a860b00940138113113a0c9444280f10e7e21e4555811b034e1acc421871d0eea1f2c182859b0de10c160148025076a0c141e28875071e10041ff82a906762a323aac113113a22140788ad3145e228419286b3004e009442188450e3a1c7c3e587550236166c37883c50d8a21d253dc02b004e29ea56ac38f05ed28be4388879004a009c089889d064a1acc422871f0eaa046c0d388430e3a1f2c36780f10e02166c37883b5078a21d41c78abd145e21b255ec33b058a0fea2cdc02b004a15e42cd852508722af2569c113113a1cfe1928027004a1acc422871f0eaa06cc08d471780fe1c5c39f411381f2044a38cc37706b9148e2c08ab88227221429181130e322b3618886b88e331c64293888110fa2b3418e8878959b00ac01386fb0dfe228444c855b099628de55a84f48fb31f6442887f88e330c4435e4523910a03c42918ad90a4e220438c8a37077e21e251bcacd0fbe1c7c3c68a36959b00ac0138ad4946f1ae451b833f0f8f0b2c43847198a4e220443e802b004e009456b8ad309ea1f6438c87c70de215e42cd8acd08bd2b5e0158027004a2b5a56cc5230d6d2b5e08d874f0e321f6456ac4f515a7156c2a588a10d862222568c579159f0efc37847538822114a291c88501e200ac01380250a461d4c293888110fa0efc43c86fb0dfe228456788988ea7148c44280f10056009c3a988790df6228456888810ab613d43ef871f0f1a1af40148027067e21c418182e895a31bfc44c86fb114200ac0128a250a4215e421c887d0996117c3e4871b0ff616742a78889078a1b2c43a4753877e148e44280f10056009c012875310f21bec37f88a11132148c293888110fa2b3e2ad84cb09ea1f6438c87c70ff2117c567859c94bb15e429245238056009c012887d09962974440855b09ea1f6438c87c70ff2117c2ce84390af2148a565c2cb05d11d4e44280f10056009c0128acb0a4e220443e81b302361d3c3a887530e321c6c38e87d90ff61f2c27a855b11421be444c84cb0b46117c567c579159b10e42924acb910a03c4565888110fa00ac01380250366046c3a787510e321c6c3ec87fb09ea156c45086f91132147c26585790b452b2e44280f114b92b2632d806e8d071a0c3764ac7958a1b5a553c65f154d2b164fe878a958727f43ed4ac1950a220255fc6850ddd2af622f887c957715f455cc6770dd92ade1508092956b1f6c2d28ab38e361fea558caa90f612abe2c285a30947128c3764aad867e1aea555c7550e3e21143594aa990a21e2251bc029004e28da402c85110092a9e330806e954b2114551c7ff0ea92a8633e85d8953f1e4442d87ae953b1c6c41f475990921d6254dc83f10821eca54cc6f1095a1bba54bc07f026e1cdc3adc84b0eb51c3e03f87370e1e1d6c2be8136952b0ed4549c5810de12a461da86f0951f0b142014a8d845621b2545c5890de12a2633d86ee950b00ac0138a84950f10c40374a8589aa13c2541c3710dad2a0638e877494ff10ac27e46658cca01ba53ec3490d7129ee2ad84f494f31a0c53bc5850dd929d63ad884b0e9129ce2bc86ec94e320f4537c851109d29b638c884f0dad29ae29386ba945b00ac0138a2c94d3149c35e4a5d94ba2892533c33f0d712996014802705960ba41838a638cae1e1a530c57d0de1297e2bc851e94bb15e437847238e461e4252dc2c50809296633985de8f1f1c843c74a57869229561628242949f293c3ec4a5385d229463c48a4f8e32293641e86b2874f0e9c0374a4b8e3e1f7a524c2e9148f1f7c3ff878c948b21443ec4a4386861af2520c6770ddd28fe2a786d68e471c8c41d86b28ee320e43b84a37946e1ae251ec35b0f3f1c8c3cf44ab8a1a12ac3764a3b859a28e6014802705d128de19f82e910e128d633986ee94670cfc518c6ff0d7128be306887c8f8b20e43e24a2d89ae13c250cca190f1128ae3af877f903e1dfa514c2cd06ee0b92513c3a100dd2896293851e9447173c2e684970cba01ba510c5cf0b9a125c2194a1b897a286a50fc2130bc52876345809294370a940494a1990a220f2407c82b101d0836106820f1407280c00648098e3a202250bc0f90611282e50587e2942b1c643c482e694171c8c3eb41e5801a07945054a138e6e284602e8a0f8e1e1caa384c709001928360068a0b80ba1c2442487288caf216c3c846558cae19540374a09878a1bba503c63b140b0e0436a446f88de105a501c07f0e1a212c39b4a018e6e01fa4ffc6d313fb1c6c42949fb83d60bea4fcc31f0d6527de18c831f12b9) (ReplayFast.packedGroup 6 0x2ada602c02f00661402601c4d716f12ff629384fe97a7169c2d489e28e6b212439a4ba5882611ca5c1c6af170614325c7c02f0066140a593cb4d123e2c9c4874b6b859a0b925a6c54516d6244c5a68581171d2d363528b4d0ad2240c5e9890f0a8a2dac48985490b022e0447f4b4d97fa246c2a4854516d62e9448980a501462d343248917180319f45a44ba5974a248a5d7c6330da52e964878a5b11f61bfc2c08baf17492ff65b589130be223fa5fcc0f90a212dae5b586c70d492dbe31d8b6e972f2b0c27647db90821f6a5b7c42513fe13b25b5c54516de2dac5cb4b6f96de2e5a403c841100d2e5e0318061172e19b404180850d2217742a285071156021422884110b962db44874b6f8a8a16045b74b9797f215142c08b9697f315145f2cb51122d151635286c30a892ea63398a088ea321043a845458a8a2ea448f890700be018c2938576970f0efc5f045458a921a945d4891f12461514483851f01e22e1c47986c70d96245c47b8a09078a19d45f0891b11f62e9e37f86b6970f1a945c38ba9123e15144838ba711d62fe428f80f112462f945fe8bff8dfe2ab25fec8fb03660c7436588f706e20b4c1f18a9f06112f96377891b0cea2f925f0c2cb16120c4c5f947c990821f225d4c90717c22ea25d9cb0b0da52ea64918ba917661acc3528549107a214442786d317ee18b448d80a501462fee5ba8a0897f30f145fbc6cb11ed2fd60ae859e9753017c0318ba90aed2fce429879506112fc606f82f88f371eec3cd4bef8fbe23ea5f6c3c506112fae00e844d021214925f4c63b0da52f9e21284f497cb1b1c48b4be3868e0fea5eac85117a92dfe188832516fd2f8636186a497b306cc2d246a58d4a243c5b08bd917c6242c2be8be111f61bc459ec0a301422cf25f1cbd90df623ec5f0c3bf14c2242a5efc12511d52f7605280a30c5a18cc3518689122d2f6e10985de8d4b1a945ecc05f00c615d25eac84f0da51c1e2c48ace8d4b242c352870712361bf447d8bc78afa2b3a383c8ff17b21a4c352891f178e1c1a352cbd9123e2f543528bb312351a9605280a30d4920a6415882897b31b0448b8bd31236242c5ebc57d16b52f563398bcf12152f4e32c80a501461be43544bd18bea23fa5e7c57d0dd92f360fb85ce979703e418e8b77077e2f265c283088e731ce403f445988b216725e3c6fd178b181c48d4bc38cfa1bb2352c6590d492f061e286f0977f16943fec7ff0ff92ef631886d2977703c41844ba78142027c1a2852d174d2ed65da859e97730ddc36b4bb781e202f25dac7e30fed2ece30388fe975f2b3c5d788fb067e23ca5d8c0811156047405b8108975f0b2c18880a301421bc456783b511f610041a4836911de2eb636b81e310b21e3c1724545810a02042a2859697570da41fd4ba98142027c1888319064a23cc4758529174f03940964ba581460284548840297471acc48f4ba18b3e1b5c5cfca6f0ff12e7616582e4973714ac4754b9795c62e5a5ccc1f704892e5e05280a30d4e1b943514b958366167a5c9c0cb05d12e46265859c971f2ae448d479590821e52406c84110192e361e286f69717032c527ca4f09dd2e261dc86f0970f018c02f8576970b1fac3ff879897071f9442888309703135421f8a0b884a143450584ec96ff04ac4754b7d866e06cc359859f15672acc41f4a8d951a2d8a5bdc60d11fd2de621284ec96ef03e42874b758ce61a8a5b7c0a501462dba5b9c4d509d92dc6531830896df2b8c3534b6d91fe17f4302891b11de2db41a48b6896db1ae45b5c6ff16d3296c47d4b6786861ae25b2c5810b392d8e26a84ee96c32c9c48f4b5f8cea2d761dc86ee96b719d43764b59959e23ea5abc3250d652d5636286c311ee242c5a9c3b914c11ee61f187218e421ee25a8c91b169f19d45a44b4d8d462d2e3398b498b021bb25a3c1b300920ccc08d4b4583b60bea5a1c2cb16830efc1834b3f81f223aa4fec9fd100d2cf61da83c508020e5447b4b3b89be1c2259cc0f9166f0edc1844b358ab61b4a570c1b315c12cce26c84db14192cc637c86b8965f0464596c79110b61d32595c60511fd2ca631986d4964f180447f470d90961c32592c1b307d1284e509807e96470b2c18446258c4a188423e8468964319f43ef4b1f8686091258ec0c705cd2c6e1b583e296330cac166836b05c91ca6394805c962f0ed43774b1587020cac589cb0b0dad2c4626a8b0f819613ba385c3310d651c263858708961b10fc28649ff93fe1f6a585c8530e371c6c41f86b296130e0436b4b0781960b9a099c07f0d0e1cf43fa88208263092c127853f0a7a04c4099846708c62832582c3b90de50e9e1d483a69607124c24785ca96031a3410b85de95bb113c56e4aff827e151a57ec49508652bee00f844d0bba178c346821895f32bc457c89470bfe268a57cc60b0bfa253a57bc68d0d4d2bc657889dc95eb0cb4579c04902352bc64d4860512a92bbe57689a50c0a2542576c5eb0bda251a575c6c315d315f44ea4ae7874a0be2572c57915c528763468a1c95c719cc3764ae1876e0f8a56fc32b0d651f2e41587ca95bb1a2c2ee4ad78c5a172a569c41109f92b3610085e495830f145494a65912a18cc4464a538ce61f7e1df86ee8e3f227438f8acd113a1c7c188811310d21af4295888514b621e437d86ff114222642c08ad28e3f)) (q (ReplayFast.packedGroup 6 0xc401782fa809f027c02748b386360c7449248af8c6218ec4ed48ab915215d427e48a98a0205e427e48a3958a1b5244dc04500861792285c50b0615217e0ea885e912f078c5144893886a13f2445c2cd064e078c1724867876e0c6c1f0485f84ea07ea42dca9f07c1008644d802090a3221c428484b9106212a424c87b1091210645188409073227c41c4837912e20da41ac87f106920ce4398832906321ac418482f912620ba40fc88f103d200e4378802900321dc40047ff91161ffa3fac8670fe91fc643287f0807f00b401f403590c200d23d6c0230f59024e0188c34809f00b4027404d805a0132025c097006e012a00cc0190125005e00b8092802b0054049402191be0082428c8cb0041212e4638020909322fc010484191ce008241cc8e3004120de46d8020906b230c0104833916e0082418c8af004120be46b8020903f234c010480391660082400c8bb00411ffe46780208feb22ac01047f191520082044c0890041021e0438020808b011401040438086008201fc03f004100d601a80208f5b217c010408b81160082020c041004101763d6805c801b1eb4006407f8fea01fa397c81f0e5d1c5640f87148e27207c389473390721cca388c8390e211dae41c876a8e9720e43a5474590721d12393c8390e4d16e642585b88f9b212c3e6477b90961dea3a1c84b0e851de642487788edf21243b747d390821f4a3f7c8511061059e42881668fd721443f847a190a21e823b0c85b0ec11eee42d87ee8f4f1eec3d347578f761d5a3eac7ff0fd51abe41b86ae8fa720cc3574761905e1aba39ec8350d5d16e640085b88e77200c2dc44e78faa139a399c7d309cd059e3b0816680ff1cf403f472f8e7601fa02ec73300b91cb6396805c8e2b1cbc02e400d8e2a0032389c71300191c46388800c8bdf17bc2fa89a895f7006457d420d807608325f5c04518312a8600c8bea8eab16bc550444986321d5207fc03901fd0ade04d82b6856b026c15a41b5813206d2068c02701a1034e01380d283cf00a40f341e9805207a2108c03b0421111601e8444888f00f42244429807a111a015c02b0851012e012804a899b027426640cf804e033a61ac2751869319619f8ad4984b0cec6124c0d814a30323a9c0450ea52bf60198afc89a702942694451808a1142229c04508a5013e01f804e89a3029426840e9805e03a2075c02f01d503b601780ec858f028c16341c1814207020e1c0a10385013601f804c837b02840de4a1b808a286a084c0410211042e020810a8437010c10d421980860862086c041021910ce019843281df00bc07742c981460b220dfc0a1037d0876021821c886b00cc21a4437806610da0ffc03103fd07f601881fc83f700c40fd41938142064a5d2c48b17492f5e0d9832907c528764db8a0f8cea1bba39bc737118e240c1e783d101262f5c6158a0f058a28743c286a6941f26e439b83b5141e1bba628c1bb080912d635084b50d512f5e39b8bd71856240c46383d1079e024c1da8add18c52f5e5eb8c5098c72a4c4d74c2b985626d262dc4110bc5309e29a851e90570d24518481590562052564cc630d65213e1e586ee8f1721043c548138b1226c23c8c1f50b991e2642888128e6f30f439b8789058a1e4241fc58118891e2639b86731206220c3c48393072201bc2498791937226743038a7d13751e2639b867312060ff41a489bb133a17d430389b51372124c35384d10f0b12c42ee47378ce6240c4418a0f13720b1437f89bb0e6e0da41c7839307ee0e444b08ac900de0b2c4ce860113661acc334883d0d4621442478789184d1cde50789b90dfa26f437f89bb12022204462883f06220cec3598961107a20ec165885110b6213c3c88c5718b21e14395cc5f0cfe01fc39b884b0e56319462d483f941e26e437f89bb133a18044d985f50dfa26f41628901110223141fd8c25034e258416583190d6620f441f883b10a2210442d884f0ff61e4462f8c57155e316403f87370e7a212c3fa872b1042316c3438c658c7218dc02e4c63985a20f2326c64b0c9a01ba39ac73500fd30f65e78c3c98c309c41724c5f8ac231761c486d698b71b543698389070e157c02e4c59852a0a4c1834c57879a31562c386f098a7031c1c482e698a31b143804c27984e174a627c16305cd1cc602e87f50e6131362c484dd0a19312e31886d49893153c4d844938d42124c3534c4785520912622c2cb01f20c5c1858b850a25310e53787e4988314ac35d4bd78dfe26e436586c913622f5c4db4c3f8abe1b4a61ec6cb1361283e33a87858d9226da386c70d00190ace159805d141e1e12143c287050a0c1a61dc0bf05cd1efe42587be9873177c4da4c378ce61bac28984390bc130d60ea81fe986719cc618c4390bb930be2a786d2985b214442786d498571b2c36489b1136e30a62be8bc2984f076c1724c2583ee2b520c9c19302d206f2611c3690da9308626e89b095930c4418c8961071e0fea334c65d1591199e333806d0cd11f0e42487c2983f0b4c1e2835c8cd701ac034866a983b067c0d18a2497eb214c3fd856117ea1b5a60dc3cd0b2316443784c1988a212c425e86a2982f15bc2b6806e982b152c609c57d16f930464c08371132928865108c0f8066173a606c49309a1302e18d82d3076e0c1a418c8310d5d302621289a0980f07b42e64ab78086) (ReplayFast.packedGroup 6 0x1c9e49088e50d6620f4554872713360ee4421c2e316311c9e450892107ae23940878725078a012a392c6b3107a2aa46388ced108a1ff40ee82e31a260f241e386eb05251c4e36182ec856f0dac67b42939a1206d4557404b859a1acc41e8aa905d2032c0628c7119da28e442287fd10862a043d086ef0de2161c2c282930e261cd450087250ec61e0c394875b199606d409b85a506c6131c26481cd00960adc115429385120a3c149822b06c604dc306875d0e4e012a688c28f14251cee3f784f108161cea389c6b3107a291468842e38d661bc42c285870dde20f45548ced0f4229140ee8029059a1c4c3d08a4503c207740f18029059a15646658b330e6228043f786810d0a0a3c39d840b06b60b8c27847139a1e1c4c26c84ed08161fba389c7130e221d7c39c8137051e0d8a68ac4f519b6109c3944d138d6620f45548ced148a1bb437785870b0a0f1c688c7350e7228043948ccb083a1c44687c4db018a293a20ec4d9083a13b2685c2cd11c2247468587870cae1e7c1848d0d98ee02c41ae4d0b859a33b417380c511c2247463b8d0b0f2531de1848c5918ee03fa685c7a106ba2a5c1ad4d098ec61d9439a8ccb1a0f12842ce4d058cee264a681c1371456094a680c9dd0cea276a67fc9950cea265a67ec0cb17cd33ee1a58c4099f313642da87d299ef032c5eb8cf595620b9a679c4d50a1d33c60d683e299db0b341ba80cd05cd338e1768ce30d8633b2677c019002a010a676c9f5196b32d44ac4ceb85ce05541ae4cab8b9e172c0e98caa99d31d6c3bd825306c2339e055813699cb20f44238aa90f421c84650c2cd07720dac6504ce385da1b0c4de8bc10b02327c4e54ccd82aa2a5e1478a9699430b9c1ae83e117ae0f8c0558153055603443a28738991b02ac64642ed85da3352636c60d12bd1efe34485dc85db0b346508c6d198e0bb41978bc10afa161c2c289b11112233448489d70d6620f44228a4515521ff46668a010e721cd43b187bf0fde32946658b0f09da13bc20580cd018a2844388847f0396169458c81b4999715742ac8a10994b0cbc638c2cd19491efe4d88909119a222419782cd09b2136c38881dd16320ba45b580cd019613ac1b981b514221694223c4c713411036306899c85db33141668507178215f42c3858513622224466890913aa31c46668a010e721cd43df87c515a224cc19680cb19960bb466e8b0f03c21f5c3ee87e10ec21f2c3c782e706ea1ca44d080490842131c22f85f9081a111a176c0cb065a0b342cc855d0ab21ca41b981e105da1e1c3c6876114962a8c2788af5081600aa665c5870afa0b3426c84db19962334444870d03ba1d6c48482cd065a032c17487870f1a1e7c5258aa3134213d457a8421035e284409b8373183d33361e386ef0d023332665c909119a22242cc84eb0aba15645998ce519d12cce0ee81e1166531c62be8909119a22242c28587059a078c6658c7119ba24cc29586bb06220d2c504898f078a222c1b587870cae1e7c3b0830918b20d742d585ad140202c43864c719996078c2be8909119a22242cc8ce3126614ac35d8311069631c44c783c50f622c6a671c1e312122334444832d019631c43a78ce2999715f42bc82cd19ce33ac499852b0d76147c188834b199533ae0f1832d01960ba43c68a4b181213d2673c59909d6339c674cad11265339e0f18ce5865a0ba43c68aa319c72bd44d04ce18c3614f266fc54b09ae0b3419680cb161e1f5c3f087bb0f1e14fc1ac82e699bb0cb4524c0cb14922c3a66dc4d909b61c2266cc55919612de626b854b16f1335e2bc80f114493356661896499a72e244ae4cd189ca1c42667ccc31399333636089d0999703c44c783b916e2222a664cb891289331e661894c998b275c661c57d1781330648888d5142532fe30689a2997b11542ce4cbb8cea2822650cbc1194215f44a68cb993aa18344d04cb78cfa2822104c1b50b4908161048205140532d630689ac996717dc2fa89469963131c2ce4caf83b61732656c5cf0b9632ae13f81fa99532c0c2684ca785620f82652c373194707841724ca198da327e29386b6993b19dc5044c9b93d6132c4d34c998b3a325e3ec84ec992b0f144734c93803e074c5104c918196152c2774c8f85620c9c1f04c8d826e03443a2875c991712f42284c898872321e57185dc990b10bc20b4c8398321aca640c4b109a131fe1e483c7142531f619786b298f72e244c74c798a5a1f0a633c09d0132168a485c9c10af627322d9c90b0032005400b87fe893f103424f84ef09da031422a847f0b651f0e1a586ba8f7b319c09a45b380561ef43e187090b6610a263bc74b0e7131d60da87150ecd31ce2768425133d31c61668a4515521fbc1748b6b0b5616b406680c506e61c243948c6f8ab2109c2764c6d981e2f02635c763036931a626b854b0b3a167c250872f0ece06d40a9815b0a7e13bc3ed87f298cf1d6c5004c3594021d0c0674aaf8b3e2abc2ac8a1298330c8c18c894091170dac4454c0f8afa16044df48e785a60c1a471c5010822148246fc54f13a9236e44e88e1123a27c449e859f0b3a06bc0d584c58992131450948d781ce0e8c17c48d381f2144a467c32506462492465c0850102165a2f2c2170bc9231e02280410a41230e5e08980917f2f045678972915f22bc4f5863313b922ee0188c0e916f))) (q (q (ReplayFast.packedGroup 6 0x331c4298a6f0fb61e5454986ef0de22a644b185871abe249c169830911ce3164079820314021ce468e871112be106c2764d6186e206cc1f14d5f8a560b4c5574cc7878a331c3784d5791e6005400c80171065331e2ad86d706f60de436983c50dde16142c388f1116a21c46af8cc69a73156c47888b510e21acc41e884514de1ff436b86d3083a0de41bd8d390dde1bc42c38d571abf1a045684d57940201fc50888210c7a18dc2fb86869a7323c445a887107920f1c663ca01142218dc568c6c712d51cce3998cc7062a2b42624c55b18912b463998cc70e6606bc1e28a611112242427386b313aa298448488cd111233ac5688d5712652b465308a9315a226fa635cc67083a167c39a815b18d511e66aa80c10afa10742ce8a0114221c3423c84e30a7929464ea8b0b121223344448a510e3634e2574c55b177222964298a9d0d662ba4378400d88d61f3c02e88a50019356e5858bb8881f129c2078a02830f061c05881369a23130c21e845e9a0f1e2c3d147339a0e14dc0d783c50e6625246888d5b0de1357600b88029ab70c442c0894b183229ac4ab4d118de233ac45888ed059a0ddc2c385851a22214c426878b0f3e0b9c1ae835b0dde02ac54b4d118b02252c2c2858719d622c443688ed06ee2ee436a855f18c61acc64f895698c70b3441e8aa90f422dac1ad86ef04e23442399c3150e652dc605580d0947b005c41c473398c614dc166837719d6356450a8853109a1e2c3cf8a3916d631c4173835d06b62a4c37786f103ba02ac1478587026e1d743af87450efe0344129861d0fa61ccc0028d53193e241250ac6f110372ee42a486b1059a0ddc2c08a3d103624142938bfd155e02fc50a4a3d8e3e2dc451c481b8b0e0ddc36a8a3d1772157c67582cd10361c5400080390ebe0c2409b87930f420d72675c2cd06ee33aa6acc537059a0ddc6ac8853109a1e2c54e879f14722dac63882e706ba0d6c54986ef0de20774055828f0b0e04dc3ae875f0e8a1dfc06882530c3a1f4c39980051aa61c2c48e4d598a6e34fc3788d59089222726acc4e710361acc4704c639a9e2c64193832d131624bc67d8c6296330b341bb8b1919d7317c429884d0f161e7c6754b198de2231448088810a6e0b342c0881b1aa626bc5378b19125d355e6a986f09aab317c5628c529aa716142c382cd06ee206c429884d0f161e7c173835d06b61bbc6a8c0c1152d206e2c2858706ee2ee436a855f147a28443988a0110361bbc16683770d020a3c33d835b0c8a1e8c3c58896947b0b3451e4d4f9202220429b89bb065e1acc273c2cd06ee20f45378aa90f422ee462f835d0de2157c2c384e69a9b215c3fe859e9963157c6584c75942231d45004d4b8cfa279a6a4c4c30b45351e05f8bfc9a8b149c296893098eb161420e84a10abe31d42d14d438c32094a089c027004a044c08b4d418912134269fc91d1a7b183447e4d3b8f1a2a8c08b4d398f462ee42af8c5f078e0f24166837716d631c427381dd14221cc41b08a010f021614129872b0dd934d61dc83c707921acc41e8aa918e2284450085851a6934de21784fc89cf0b3463882e70e2a02ac3af81368017001c00584e69a6b1fec3b28d35140132965288ca49a6b12840da85a29a67060c2cf4d07835e0f146834d31859a214c426878b0fa61e7c1ae835b03a21874129805703c204dc06282ea947b31c41338a3d0f0d341e16683770ab62ee4426879f06ba0d6c37786f1051e341c6414d278c3a094a683c55b1772213437885850b0e1bbc1bb82cd0f3e0d6c147835d10ae1ff4429878b0fb629bc29b8a7b1a5a341c47688b10e5e28043af8137019a0bac27781c91a39341e18a8d069a3303341754d078fb634b437885870dde0a3c549878b059a2dac6768c7105ce07740658d191632349a641c5850b0e156c5dc8853153a341c64189569a0f14dc6834d2f859a33b417380c5026d341e2ad8bb910a61e2c3ed82cd06ee29ec683832f11c22474500875b1a5a04dc06682eb09de077468e4d2d89b603142774d078ab62ee442987db14f6215c3fe8a9d0f160b341bb86b316d633b463882e711c224740ee80c51a0d34ae2c7850e8957163c2554d298b1e1a0a693c8c9120a341a68cc8e9115a341e176841d8b0a341a176c735083a28020d7c2ed035e3462692c5a912d5348e4b5867512d9348625a84d09a331b0c4b84ce38e6a28046658ce31a3a293a671c0c901861076394841d0e191c9e2d685ab0e191c4e2c08cf2835f0bb4671871312b21c9c49f80cb065a228449088e5059a346417387870f1a1e7c52581af03ba07845e085870b0a347c50083c706b60a3c3774d1f99962c3c68ec4d909b61c320d7c0cb059a0cb429b8d1905ce1e3455187870f3e248447283c506ba0d6c37886ef03160a3c2c28a010eb606bc57a89ac835f062c0d78599026e136c66e4d199a320f1468981e313c2076c27486ef0ce6346c4f486770cfa27cc25189ee9a3717742268a209a330cb406582cd05d21e3452587870cae0dcc1ba88a1124223941e286f10dde161c2c28309060e316407982031a2f1cd450087390e221ca4665841c9503075c12b472792b20c544ac85370e4e27d4540899b07722b44689ca93139534265548a9313962c662958aae950314dc4ac8727150227d2557c79306121bc452fc0f114bd2a0667d8ac11395) (ReplayFast.packedGroup 6 0x161c54c86ef1242239429b82cd065a139c4f986ff13360dac2a6832f0f661ec43c587a1163a0b9c6a8835a904327cc273c60b135911e62938bfd09fa0dd407484110a8e01ac36384b708e5012e0d7804b0d9e1c0c2738957062a11e23b3c6490b951cce3a280d088f30ddc1668479078a26ec574855b177221343cf835d06b61bbc3b386f088f32474470889d12ae0f5c1bb82cd0e66275446f857d14c22ee41e483c710a6213442b878b0f761ff451482e718e2077423c8c6a8ecf0a3c64144e79832012c27388b110da23b41e286f11532161c3598ceb06ee20f45378bb90daa157c63144e780961cec27383c514c2353c4d8473b8ab6356a273c04b178215f43998a510d66222448484e68e670f1467584e9078a3562392c6590b9916e64f685a913bd15361dc84c986d62f5a025c04b178113160ce80bc881706d4397876686eb05ac05c80e880f301e4359404b80962bac4fa432f859a0dac5eb835d0f421ec2025ccb50afa012c149c6c31299012e14983310d6616142c3857d009613a40d786c3119a2424672898f0dfa18244e942938b0216142c3804b059a06bc14988e512422564380832f18fa1a4c41e883b0f42195c1e28a0918b231dc184830700fe02cc058820b10421fbc1b1861d0d0d0a4e14985490b0216142c3857d09d20b340d786c3181e2334484894d126614a41978c7d09fe20f441d8ce5078a282405f8aa90cae263c63b8309060e0ba462c86fd000e0024059820b03c628044e987ef0cea16e2171c2cd06e90a4e2c085850b0e15f427482cd035e0a4c17188cd129a275c1978c7d107a20ec67283c514122aa432b898f18ee0c244738c590dfa001c00480a90166082c5008ab313a50b8e2c08579059a1b0c4ac893f13960cbc63e85291076195c1e28cd48527027404c872511d9078616682e706ba0d6c062818b152d012e16681af05c6012c37886ed07920f1c1dc81e112b223b4458894d12ae25244a284d70a961bf44aa8b5b0cf21ccc3e6840b06622e2a0f0c6f107720f1c1e486ed05260cb40f089bd1102240446289bb1362262c38586fd194a20f442289b915521ff433c8b1d0e662844262854d0b3907863788cdf03c227542ae855909910a4e37883b9052626f44dd898b0dfa18244dc42938de20a4c2a5855d0ab22224466890913aa0cbc63e8a9d1a690a4e37883b9078e0f2437682cd052627d44ea88e1123a266437e89f116b619e4399840d8f9a102e26b8c690ff61fe43ed87d30fd613b429e840b08f611aa149cc7d052601e642287fd18cd012e2be85870b0a22244668909129a275c4d889d500f2329463e8a19009621141e383b90e661ff4397898f19961d9c37e81b513a613142d242e3835e0b8c2068bc08993032c19686f1078e0f2437682cd0e16329441e8845148a2aa43fe8a3b05d2319c0f181dd09921cc403d86830cfe2ccc39d437586ea313a206c40d0d862562421c36306ba09941478ccb1401103620688db10852a962438a1091b70cb42cc80cb11b6025c48e811b154a31f246dc53700f21b0c4fa440d881a210e36189bc881b166429b840d01362474490832f18fa0f14423872107ce23e437e8609123110362c085850b0e210c4fa889d11c20f1418a8a091a160dac1b9899919961bf4500867b13e10b8e0d78bc1059a161c2c2858105c623b443688b112ae252460c86b3078a2824687883d10762914554865718ee239c62c80cb161e280417481c71a390b8e2c285870a6e0b34206832d05c626f448088c513761c2c65283c5141220f441d8ce515521e8432b898b163a0c244738c590dfa03cc1018a0113721d6c3bd8675026e094c1b142e3865a14dc065876500f227d41e282e3141101e62c2858709920f1c03c440d91b610344dd4ab385d21fbc33a81e30b71236e55985810b0a161c29b82cd108627d444e88e1078a0c545048d0b06d60dd41b989990dfa27c433d8735098a1d8c0da85a50ff61f6c3ca8d2d18ed210e1668c7d1076195c1e2804b049300e401d830e80970cbc63e883d155228ec421804a83c30cb437883b9078e0f2437682cd01961d9467189f5113a23844cc86fd13e219e4399875b11b60dcc0f08c7119ba1e1c26d8d1d0f3e09241b08057026d236e470889d065a032c3b2810f11b61fec3ed878b1a3e07741744ce3865a032c3b2870b099221143fe841c963b0b341ba8b1c85c70adc4cc86fd05c627c215bc2cd056d0b8e29b832d01961d9403c86750d8e27b203cc0cb065a16142c382cd0e16132441e807915520b8c1744765813a026404b85a502361d443fd44c981960cb4166870b194a20f44228a4515522a8c51d82e903ba338c01c8037022d0a4e37883b9078e0f241978ca5143231f441e884515521ff451d82930b3e167447288bd036a1bf43b288dd09922842559c09d01322474392c5a5156631f2025c32f0e4a012a50cc32f0d6628646764ca5865e3292104c4c50411331e1bc86d504ce0d6a399c3c9078e28020d7c733035e331c4b08d631782160464f896297db0b4c5f64d65877235826b1c73318db31b44b74d398de20f1c1e486d70da6167420e83790902284a16cc35b06be0b6409b4c6d98da250266ac30901e2147a663ccd51282331c1908cc7128234e418d895d078a249c4b78a9319f6258a69ccc19198f156c47888b510e2250469c896f078a)) (q (ReplayFast.packedGroup 6 0x22dc4394d7d867e0bea62ac3c918a935ee0b2816116c529de33c8a76854f085415c82a69af30ddc5644d77877e21ea6baca11140235ce1e58c590ddd35c60098011001e15242ad8b8f109515a62b485029adf15e445f45bf94de1b4c52287ef0b7e13b26b6c02d006235ae162824483cf336c3b481e69ad317742f1868d043116b62d585ad0e11359e1208245052e0b2235dc34d0d75228e45182e690cf0ac44334d638fb2167a6afca5b110d356e3b0884c9ab3004c008800f01f20c243cc87d516ee13746aac6c30ffd354e0cb81be9aa3160445f46538ca619440374d4f81ca0be26a1c06b00d219ba1d6c3ab075a01ba69dc4d7192115fe2bf88d29a6b1fbc3c94bf3877e0b2c5f98a049a6307dc329865105ee0bec0bb806e83cb077c0f24d2f870e190c36a4d1f8b5a0b3c3f744a9807a12a268cc5270a3912a650884a8948f0ddc2a882e7148e13ba685c33d15a934260cc8108895312a40c88a009a070c24148830a99d7137c21d851099d3030416882e6950f13fc280817b150d289e46b8a2699cb162c3414ce38d12177a66fc52109761d4a66ec4310b9533562c586ec99a7135c29f4cc98392098c1294cc5839607a23d1c7a319891c7e01380250e3e28e469d8868998b0d6c30a86ee98ff15542ab8c7e994b2134650c7bb0a79323e3d38858991b18344d44a4b94961aba583c329160d320e26a894898fb0ee45204b1994021c9c3b04ad18cfa1bba544c0cb15e919961e38a888cc7198c33247af807a00e428844799712265a0d7c88b139904760d7804b12821ebc58c8ad10dfe25741dc8c7d0af215f42c0896512c60474541885914de1c846388c83124d04762a4855b12c2149c5fe8a250a3a11e408e86bc99070c6c6af4c7d8dfe334a638c3331ac92b46025896d178215f44b283c50dde19d45684c6b973e318c3948c698abe18f43694c638ac2313e1bd86d69043132c5c88cb10b4615844104bbb8ff62fd46588728973f0de431fc63f0da92e2e2ce8b1d973e1b4a58cc04b18d92ba631c86d4958b0ccc0d983e68f5f012c3d7897090870b4c1848c7709b602a40588843149d1ebe02587af17812946209848b08691ebe361857d12c91d965cf85a089cf135c276432f8876236a104c56909fd07460e88d4283bb1e2c173404b80960b340d7820906ee077447688b109ce25242ad8bb910a621343c5879f078a29841ae835b0de22a64377818b051e28043ad8d2f065e255437f831312890cbe197894c89cf0774104837700960b340d783c509ce255437f89450de22a4c2bc894b144a03c4189830917c2195c2cc87af07c5139e530894d0dde0cbe33a86c712a50926537879283bb0824025832f078a29841bb82cd0eca1bc42c385850b0229442ad8bb910a629bc3ca86ef0492077447489050a560c5455741dd859a21343cf835b051e0d74429878b09ce01fc3978a010f021d7c69884db1a3a04dc0ee8d1894a329844d8831516311d961bb82cd0de21d942ad8a5114eb2b145dc4765865a1d941668d5514c222044628d5294a30cb45834a15958a0b9a3b2c9010ab6032c3b2432f84120ddc02582cd09d20cbc5e0857d0b0e0f14528831519d62854429884d0f161e7c1738c8d06b929462be832d142a0b341968d550afa0ddc42988590f161c842738d6111f222f46a948db89be143240dc99317862652197c04b041206bc5e085810b0e15f41bb82cd065e0f1418a881b19d6214c426878b0f2a1e7c173830906ba02ac07f8a75030d1dfe5378aae89cf009c01482ea865f161c2be86ff06ee0b341968d55065e0f1440d8853109a1e2c3cf82e7145231c41ae835b0182077409b875f0efe1bbc33d867504a511e65128bfd016e11e2197c2cd065a35542be88dd113224641e28d52856f2ee45cf859c85270ca415b420984122564197857d05250cbe10481af0096256437d8cc88413012c16681af065e08244728921137a139c4cd83b906d60c9c15b893f171215f42c28581139634242958ced14122abc3d081e0881b13542864209859a1bec37c820911b610341dc836b064e0ac41f087b30f621e2c3d082e716d631c41ae86f10dde2a640aa81dd031615f433d8675119a24246748a00881b262c4c7854b0afa22f447c82cd0de21bb45ad83c9078e337c33c840d140108265288208956734743f742098a6e0b345598bc10af2161c2c2858104120ee41b5832705621bbc1f0867b0cea1ecc3d8878b0f4231c41738b6b06ba0d6c055815503ba340a104c2cd131621e447c88bd1256263429583c51412147c33d831501e21cd45008aaf06121d8c554879918e233b43fe8ccb04112ace29b82cd1372237448c899712760ee41b583270de22a4c3778a99138e14ac5578aa90f4233b40f04a51865a29441968ae915261bbc3398677163a1e2c559836b056e222c5b589af136a26cc599c1db1a352c763d9854d15652ba61dc8ab38c162622528c9b9132e0ee415b432f865e29446624a9787720dac6474a51835e012c37c86fb059a236c52883b906d60c9c15886f107c215e460787b3144a1e545dd4a51835e012c37d8357131e28662be88be91b7274c5a98996904306ac509432f809606bc1e286c31242239427482cd0de22a4c54c85790b0e272c2938a2501e20cbc49f831506122abc68486570f421ebc650899b09cf1bfc410432f8de2) (q (ReplayFast.packedGroup 6 0xd0c0fe41cd839a08420f2c3810db90616213841f03c903de07b850f030a0452401c1df059e0ba2393ca7514511c3e2ca851e8a2313742c48b0c881f1524584439b981e1bb21bec55b00ce1ab458742918786284a142c4dd0af6143a103c55b16e5060e37d86b881e7135428840338306061437840318daa008e53787b080230a440084013839e071c1724011850a0f82007c7270026004400788350026004400780230c0220e2017c41b1419008e009800f0022008c439802f00620bec1a2883105fa22dc1be8841073600cc6ac88868067008c439802f00620bf4007801100260df4420839b10ee0b4c019887b077e0bec1a288310686200c1b488b710ca2184207888310fe06cc0248ae10f661ec43a887950f42046408d88e70ad20d7454c86f101e60324103870e86fb00cc43d83bf0026003c008802310e600bc01882fb068a20c417e8369116e06cc1be83e2916f008c4398311116d21ae2a886d690971be435b437d8f6229bc6b886d68453135c2a884ee804700cc43d80231abd072e1be8ca280cb0df4172826907c100b62ad8bb8804700cc43d8313039621ac425888300260044007802d0a5620e401186b2805b00cc0e5886b04520414032802d005e04946a9851e90df14a42804023806621ec1df850703960c4c62b86ef153221bc019887b062620ec32b82cb18b220f455483bf03962194430802318ee28040628ccb06fa0b9a114c00f0022004c1148841006621ec1df86f10afa3552437c50710d60b2c432886100260044007852b10721acc687883b0cae315c3778a9918ed08a6019887b077e01940df83811ae21b5c5f088590e4208a2425c52918091d3e3b581e8845300cc43d831307c2072c43582cb005e00b40098011001e03c4092852b10721acc41d865704520c1a385c7710421163e3c587950e420b941838221077b0e041f040fd85960c4c1de80fd061108a61548201005a00c4114823f10dd12a63598a9b07c50d4e2c7843d0a1908ee18983b71635089e1df8a408397004c008800f095220e416d8033021e0d4c165887b062600b401881b30e1620ec42288470cae2a8c39088bb10821d3c18383e704020aa411d8803044e046c065884b03962e3c3ff854918252ace2bd8b769177004c008800f095220e4019887b0e16211c3908381077e2f5a254c03310f60efc25440678702032c2ad8066895300cc43d800f0022004c2548841070206cc165831319ee0f8c42587b3081e1e5450b88868953003c0098011095221443a7840f110600cc43d82930d8a20023a7c0331aed12a6019887b0596004c008800f0952212c0e587ff09ba15ec5e544a981f200cc43d81b305960c4c43280230196135408a874f0e9a291455486570fc62c4417383091a0633cc28885590aba0df425441298a922e1a033c2e70f16214c58440338252003c0088013051600440078013025200cc4258b8f0d9e019403386cb0ae9227e08b8b2d0615223e1058843887e3112019c0330e4d20ce1a586bc8067004400780130066227c419886b069621fc302886f1ada17f401048338022003c0098031025200cc44f8c651066210c40186051069210e06583170596219443080130022008c00783491ada008431d88a307120e1c42182e903be156c36988530fb6345427748438f16214c59a4033825200bc018803310e60e3c17e47279176223a391c67f0e6915a61e68309031e1bc2019c5691ae200ca31fc3870c7d03d61e680f5061100ce2b483190596219443080230d6620f441d884514de195c3fe86d70da6317c62b841d070e18b4019888f0c8235d2019c0330062174a2b4c12900260044007828b8d8a21020e5c033005e15a2094c8770516072c393886b00260044007883910823604419831902520f14432886100461acc41e883b0f42195c5498c550dde2a6442141298022003c0098d8110660c641e282d3005e00b4425804b068e1c8c18480f1025214a454988868e4f004c008800f10821c9c6be884a8e4f003c0088013108236040098011001e20e4419803300621c9c2e7888e8e4f032c19283c505a6219443080230e1620f441d8aa90cae0ba45e086ef15320c2418381c7031e31640798a010e4e2aca6bec033005e004c008800f178215f46c141cb801e0044009828b108221dc6c088331afa361c18b8d5910a2072c425840f8a4e30120e5c3170afa0f14169886510c2008c2a584d7161e29243eb86570f761d8437b83090a7a072c62c80f501e6103a6c3c00f0022004c14588410df621ac6bfc34b0d7135f6007801100260a2c6be88409ab321dc1e282d30b0235626bec011001e004c6aa473b8ac61b4a145c877078a0b4c432886100260044007828b106629841bb804b1ae22ee45048853109a1e2c3ca879f18ae2a4c54c835d06b621441478a010eb61cec44f83491afa0c5c3ba886a9afb0b9c1848155030d1cee6bf873a851721dc1e282d310ca218401780130022008c00780311afa0bec17e883906220da4359883d107629bc3d086570dae318c663835b18ae2a64183855f0e520a2c39a43eb85f60fac17e4d85881211a26c1c5690ffd291e26b8a468e772c2c39d4d338b0634ca3d5c0fd0a1d1cee0098011001e1cec5dc884b0a922e3a1c5c7150f560e2a523c0cb148d35f601780311af936060178031074a0bf26bfc3110632) (ReplayFast.packedGroup 6 0x28404f8377059a1b6c42987db0f160b9c05f80cb11d635c426a89070a5604b41a6804a9ae328a40ed855b1126243c27684190b9d2f4610489031767156c5d94bb186ee228a5acc0cb062e0b9a433c37110cd287e18b8b928413287c48f8b5901060824051809f1696090c6c1821c96970d2447d8d9d159d23ce449890f0146027c4794b1f81ca0d0417d4a1f84122f44489473f81ca14ca104c20911ee1cfc48f8d9d178123ce0fb8b1e91970ddc36a473f96b2224c48780a3013e020c04080850e7e0c446b8473f96b2224c4878ac91af20da41b888f311f607dc2a2c33b05ed08265ac8893121e028c050809f010602040428b4b0a8a241c465891f041214cc0868a1f048a048c0ed81f7017e355c18c873e943f020c040808506220d1c1a08d991591232e449890f010a2d344658503085e1fd42288a1e9197224c487805f119614b427c8bcd01d1232e02f86bd14860d34074454591fe020c04080850a0e151436585b31196153c6ba8bb1123d2d2e47f8083010202145a585070a8a1b2c2d988cb0a9e2dec48f8d758da6214c54e8d7496f72ff405b8a2496970074042890708a22d2a5acc8ef16b22dec48f4b5991de23fc305891b1b3a029405186ed0ce61a9c37f8b589b3b2d342bc8581120e2ec65fe85270d7a2ec45124d9b877e231a6ccc8fb0702355a5fbca0917ed142e2858b7694b3080452c4cd197ee16ca3e1c6ff0f852d86165830a9127224c5b040958b021f8c453809510c61ab416882cf15261bb4255850f0e220a546684d878d9616ca5b6c853153a35d447f4b2b8d8a1b0447b8cbb122d2ab619e8d4e912723fc5958903169a361c47d85bb00be018c5b6889309fe2ab437f85fd12352d2e5a585dc96db2cac481852716da241a556cc79155a03a2449c01d11252f7600e80e89657361c47d8d9912262cac4918bdd0ab61b4c42988070fb623fc051809f084a13b435585c703b61814477834904892cae6c388fb0df629f459588ee9b3336646c388fb0bce246c37f8d9b069217b44774d9b8146028458b84029b33361c47d80a5014619cc33b891b0dfe1a9a6cbc52d0d792f562c084d50ab62f542864d9584da09cc1f44d93890e12042d24d498b0a35226c8c5871b1f0f0c378437d86520df26c6cbcf0b65362e5a4890697bb18ec5ee891a9b13074c0fe4d8796aa36241df8d87122e283c48d86ef014a028c5ba4d898b760184031866f1b0f02040418085178e1b1c2d94d838146027c12281d304853606122824303a607fa50bc581142e2e144694d7d82be0f8a6bbc2cb05cd2bce57982b48aab155c2aa8a10984718b46114d758146027c0418081010a1acc300860d0622243c4778d71848a07dc18c8d5697ab2f543f24d6d870a357e2b286d69ab3158c21084ec9aab028404f805f025a04ac05b80ec9aa70c7c1864d318cf6213a255c7e3095534560f882fc9a1f2b0c1144cf7973223ba677c3710da930de1c183e097cb0efc50b4bbd8356167a5d5c6410da52dfe29e86130dd92cfe2a886d2964f008c1f14ad395c61a8a352c55b1779082647f8bd112262eac0788b7f0d6620f45228507010a08244878b270b021a9448186ed0ce6177456984508d4b03c4050809f09aa109459f420997a2244c5d580f116fe1acc41d87e30412160437686730d4a34dc283808517bf11442ee46a592061354618850c8413082449188ff175603c45bf86b3107a29bc05280a30a921b4c31685810dda19cc3518bc484130824327865917c908265d580f116fe1acc41e8aa9148a020c04080850b96173420c81db0d4a355c5ef8903041202fc17482cd0d8a23da5efc0a1013e135427880bf01962f7a352c5cd0b96106407880a1013e07c4352890309aa2cfe27880bf024a2cfa352c42f0fea037c104c4ff04121a925bfc0a1013e2dfa56bc41915ae1b4a5d5cbd11226141c2c08bab0a1e144c67b883b0dda195c3788cef186e08042854cf78a0e33bc3594bab91fe029405180a10fca1f5453788450c02181c487891b0dda1bc433983b50d4618b432c892313f21acc36a88fb06222eaa677c0a1013e0204188832511d604ac09680b7021933460c68738982f039427f4c13858a1a82285c6ad0a15301600e80ea96370bec17b817716352f8617b8b8f872e0e640374b2d85f60bdc2e685cf02ee125c58dc28100dd2a9e4f2860713492a6e36986d70c7a0dec39442a5854a0f540478690950f149c27e4817893205ec03747bd89c633422a1c5430a7a06240ac87bc8f4f1ba428185c905f9130e10a85de82bb32c42ce859f0986057450946358dfa0b14354435f8b5218d4125862306be1e9c40b4a7596161b5c254c5990951289e3778a9900660a245004a2380ba207432248db878a28241838673159922ee06688bb0fb22d8a418c8eb002e006400a8830918f0b2c1898306917706c42ae859e880f101c46d400f801e289a1d6c00f0759198e00786628ca7003c32948b7801e34c244dc00f150d221e0078cee8113003c0444087801e021a020c00f0081022e007808a8087003c0214883801e231a022c00f008921fe007889a90f7003c60b4669801e19a2326c00f0c9921de0078aa6874f003c1d34873801e288a037c00f00dd1956007865490cb125c21a48618afa1bca37ac3bf0de920e60b6814c8dbb0c7c38d44278b121bb220fc2f905fa))))) (q (q (q (ReplayFast.packedGroup 6 0x22a40744d5d889a01126adc38107c53556353869f04f60b1a6a0c76b0e593426226844f002a0112428c019002a005c4284cc186e2358466087b099ef05e407542c98486090413b82c8954b1d5c42c476f89621142391c1f105f5150634087228743038417c42218aa21502108c3a3074201ba008c38100220f841728065044208443b781e882bf0e043d98853077a0f8c5028b0904da289c0af8aa499bb0f8455882e499ab0c9418f892a992f152c2128c97123533465e189c4998329bc51f4c7f85622b12332c1eb05ed155641e8a6f0cca155463f867919a931fe1e48b9f18fe1cd454d45558cca20f45378b9f0de22a642c687351402155454d4c99978225e2645cc0f17110e7e0f8811c87230e4c1c8806e873b0e7c1ce806e98cb118c5094bf7931a303c5674bf38bbe322c2f141338dde2a64099481786360b541018b408097012c40b4be180962f82596c04b16590eb602583ac8cc7012c33146538096194a45bc04b116d226e025889a802f012c00b40158096005200cc04b003121ee025887a8cd3012c334464d8096193243bc04b10ed0e9e02583a690e7012c439404d8096013250dc04b143501be025806e8cab012c32a4bef84e60e2a5f2c04b0ad6159c037400f81ca003a51ec04b003228f258dc04b03ee0c142e7849716352f461df8996971f012c5c7400f8096353c17d800f179309f45e2c17b075d2e8e6b2802319dd2e762ad8bae9737012c00c8d5c9717147c5b7c0b702112db61df83c5133631944c34749854608623a1c7430e912da61a486bf8dfe1afa5aac4b7082a11c247fc19911fd2d462c38a008edf1dbc3b44b4d820e021a5a5c6a70d4213043168b8a895f12bc6a04b3d878a0b4c5e44b37878a0b4c1874b2b89aa2dba080c101010d2b6e08e895a956f084c1204a81820e051c05e4a478cfa25aa491c7bb0de21bb429e8295094e04ca48fc2d312b5246e2bd859c922f0c4c59b491389aa243e6ad86d2920f25f40f189429207260c31d897c91ff02ec0a648fb92ba249c4ad88f7863a3592479c96913260df449b48db820a147a453c1b31ac62c3a420c04b002e006400a884091270a8c042c04b0109221e16988da90c7087c08e4849863a2f922b9c04b02d601ba2b8c57100d615ca0c2c029030920be16d811c840b00ec10247f5859a291a205c09908151b6e4488cc080cf0ca403341cb864e072a2d9c65b19b9127e34684c283a3099c0e8425785362a02104c0bb1a1102960258017002a006441740a38096005c00a80191091028602580150032005c43f409f80962ada042c017110d020e3ab87e08103156c5244063817e0be2025c04b11fd017e1898b9c8097012c05080a3014a1a8c339805f17dd018605f84f48097017c47d804b16aa248a025cbc5123e0184489891b0cee017c47d80830102021402589170d8e1b242d988f70afa2c12030c893121e218c030842f093e017c0418081010a2d342e680630e0a1b0436186910b2e17742ef845103a62dec3fa4063893e224c48780610b9a218c2178083010a1ae464f84510412178c5a5821880c3246c2658863120610640418081010a018456d892280c3020c04080850d8616cc2be84d70a96326202fc86300c2018c45386db0866017c050809f0cda245c37d8c9f16a2241a02fc8a7014a028c02f86ff0d51017e45380830102021448d805f122e19d402589230df62cf436188610b65012e318804a80bf0214041805f1226246c33b80810d8e363202fc86300c61b6c2198893121e229c0418061010a173402f801b0d9223cc12b86c70ce611c4315405f9126243c5a6805f0fea07c4104852717fa1af41a580e891e7218c03186db0866229c5a68081010a1b1c2cb8b7b1b151b6e36d8893121e218c2178903114e10640418081010a23cc37f86fb1236248c2658adb8096156c31889170d8e16cc26b8c9711dd23ce00f8893121e229c03086b90b9a0cfc53e81fa91df15f42a7859c914f247c45388ef15b623cc48d4adb9246029405186fd0d5123ce595892291df02845e248eb948a2dca453c91f178a012c31680a50146020c04080850d4619cc5e78bf70b65218e449890f0b961b6e050849f813e246c48b8675010602040428b5b141215f46684407868a1af2104c085003e074c22885e2813f224c487862d0c9e027a050c893121e18b432c809f8096248a04ac01d0299012e04f804b012a247c47988ef11fe28cc305891a812b2db404a409f813e02544298a9d174623ec04f809510b21c845378083010202145b48907178e0efc2d986cb11ee0b4c1b88ae117362aba04fc04b062223ec449890f0146027c050891f066a33da050c8fb11e60c6c477404b80960824481855b0da6215c3fe88530fb602841888085010602046ab82091206156c18b88eb1aaa14ac47f890716e6160465e8bd48143021404180811aae0c6448f409584122cd4481404b80960824481855b13fd012e10489030ab62b6c02588f7010a020c0408d570fce028410489030ab6241c5b984d51126229c43186cb181e1b4c5ea8407109a215c04a87610ffa127c5b240a1809623dc04280830102355c10489030142032c1148d8681431e2c5e8891f010a020c0408d570412028404f88eb0a560b2c6aa834b11f60e0417380bf024a03c45f9404b97a2247c04280830102355c10489030ab6) (ReplayFast.packedGroup 6 0x268a78cce9713dd3ab64ec89b31d5a270278bce231cc2370474b863319de2e744c54f1580920ad2789c34708053c4651488fa9d9301a47644eed935a3b347764e8b93963a2c4c68a8312f13c3e77689ac9e1b272c4bc8d6113193c2e0818040830b03140c241e195320782784c17102e60be2783c92912562a0c49f4f0589b6033a781c6fd0dd210140dd88769e030b343b04eff8f360c3277ec36b06560f8277dc581133d3be604e80990b493b7e1e28ede9def10fc4694ef585962aba1cbc3971c713bce36988cb1cc13bc669787289ddf25fc54189929ddb25d45418988850707cc141429187820a42775c09901360f9a774c11d12f92e6e00a8b9a989f1f4426645658aca313a08ac0f1022936162c28587140228442b083850dad35f64238721107a29bc1c28d7d0dad30de1578c369abf0e246af4bab8abe2eaa148cd6d052112962528d849dcf16044a54ee5872a1ba2771c37f07c53b8607881189dbf25fc33e89809dbb037c2814e7b9cf6256a76dc58113193b662b285630e510bfe07082fe9daf0c644af4ed586322582764c0e71d913b4e1bb82cd06b53b4619189429d9f15043944ecd935a3b2e2ad899c9d932f9428143a1867a0e8251ec01514792ba61c38ae89d8f0e1c36b473f89fa1cfc2814ec5922a236444a815f13dd3b0e13e83b29d83296c4e44ebf93320e044b74e698b0226ba590c98112fe2c844b94de1899626726e7c99b13d22c844f748399cd237846da414d829a373c41c8069083d3ae675c89f29d7b12fc3484ebb935a256430289e09d7326b42fe89e09c4f27bc4ca893912d630447138bd69d6f0efc4ae4eb581f22d82759c6f11d322d6c5e84eb1877e2662757cacf13213ab626a8b0c9d570c7c19189449d532b3c4cd4ea78de21bb4750867d1d313a961df89949d472b3c051425584aa0762750c3bf13253a2674489b89d3f0e046254e9d871e2ab274dc9910c66265274ccacf13293a5e2ad89b69d2b26d44c58b21136d398e73189809d2725cc748ca5b12f139d63638e749d1f260c11389729d1b388450448ff91fe147a445c9d912a2264c44589689d0f3a1c4da4e8b9c96272a744c55b13e53a1e2ad89e89d0b2a0c741c8530f2a302e1058c0a9d031b5c705895b161225ca73fce0b1c9a256a73ec6d70da6304431889831506265a73dcb5d12b939e607c8bec9cef26044f7899512a631c449c4e759c5e385c33e8e309ce725d41dc89889ce327bc4e28207136d39be37686f11c4e19f472f4e6d8976114a735ca091c6e1bba72ccbc11cb22602734ce210dd9399e4c1882f12d902ee05d80409ccb36cc71f4e63980225e2730c9870ab625da72fc97f1cbb0ee44c94e5b834206642a34e5996b6260a70bce3316ba385a72bcba91001395608e895b12e622fc1c083bf14e9394e2c089789a0b34144cb4e458af23912728ca091309393e1ad8189026d094e1b0835d051a094a726c38112e5392e2ad89ae90ff0edc4cb45e58142179443f4bcb85a62f2a724c0b70081391e1db898a9c8b1bb4721ce3f0cee39065e089829c7f2f044bf4e3d828e021a71dc63b119538e60f982f69c6f0efc4b94e3586ee0d82719cb491319247e165891e9c6325fc6d98b89132538be4e28e27152538b61e289869c57261c4f48cb713dd3896712897c9c53261c1dc899a9c4f26041dc89949c4b0edc4c84e239c121b5c5d78c109c43388433b867513c538864f2867d13d5387e4ca8631132d387618c89669c3716044e24e1995a236ca421c20b0b02210a27bc4f715f9385e5a489789c2b26145dc896e9c2726f426a89ca9c2305e40bd82fc9b9b023c6e64e0f92f203e44944e0d92ee20bc4b04e0b86ee0dc44ae4e0992fa2a0c4c84e0784220be2702c4950869380e5c782fc80270c9449a401180260042700c981141e260a30ac61506b537fe36b855b136e312c4dc44138916104c21948ff91fe151a6fec98512de0b341ae4dfb852624fa6fcc0db017921a608988689bef260431889829beb370c4bc8b77125137ce166836b06b937c64ba897f0be2260a51dca3b10e937b66f68546948f291c4b44def93062ec44b64ded9b9e13fa6f5c41108a137a64f7867d13d1379e1a082f89bcb123c2684de393ee0c4c4cc4dcf8172373a6c1c2cb1b0537866d885e71b65377e035806d075d37764c8838112cd376e28b84509baf22bc6eb89e09bb325f44ee8cbb13b5375e4f7862f13e5375637886ef1b6219dc6d94dd392ae218c4c24dd18346066c2a34dcf82d605326e6c09107a9372e4bc897f0a46260a6e4c11d130d1c6616687189b8f260c4cb896d052624ea6e2c9b909aa271a6e1c97909aa25da520ca4113e537062ad89b29a97352c4f64dbf93b619f44ec4dbd868619926ddc34305ed36e64f089e90bda25626dbc581139536d62c089c09b6716044e14db18b02271a5e9cbd313b616bc4ec4daf93e6272c5a789ee9b5b16044e44dab8da6156c4c54da9891e10ca6d3c199017604326d2c6cb1b4728244c34da18ad62ff21d8c06b00da0ec26cfc1f706760bfa285c7e50f26142a6cecb7309da135c4df43a180de08441d04ab783d62ada6ccc1ed1441363620c8bcc9b1714a460b4d878a5221bc07284ff092a21ec1d68ca783e60bfa437c0e510dd0cd619a8ca6972f10945cb4d8386ee232c647835c9aeb1a6c2e64d718a02)) (q (ReplayFast.packedGroup 6 0x332c5a8405f86d6017a48bc34b0a6117ce69086a883cf17cc0f38349067e17b67ae811d08c325d42fc894286fb2a0c0118d6483cf079c1be85f3193a1b1c5908345153e28aa1bec5f30d8e0df435a85ec86fb1b1c64e85370d6e14ac7a7846106fa3cfa2f6c5ed130e26f44cd89711b9238a448b45ed8be6327428f80f10a6e17b41a68adb023a39845c389728bdb0df44bb8881120223144c589611e7617b22f9c6b9188e1bfc3638e211ece079c64e8c470be637c2715c3f5048917ce35c86ff0d7a14ac0268e270be617e42f889548be726a42f989469c4f39d40fb824504820ae410e4c478d8e38ac3638b2103ce327435e852b009a37c43638e270ab6390c4c98e5f126e3de4777837103660ccc42c89510e42311a721c1e7193a1af42958df10d8e2a7e7938cb71e5e2a7c73b4e2792ee26d479e898a988f0f940fb8c469be31ae471386ff0d8e3a346f84e27993a1af429585371c861b1c1be8f4d130d0df6230855b1d02214c42a884d10ae21643ed88150ffa1c8453d841d1cde389c2c385af0cfa39ec780897306fa24a2780c6ef16ba3c041e388f9117a136450087cd1a3a398e12786249c8725dc4da898b0d8e3cf264ece631c8632727a1ca0912f1390e7318e429677138459d4e7583e22cb2731ce751466398a732cc01127132764e18c9d12f1398e7318dcb1cc6399464e89c29ccb398c721c5811c862d22731c6c71cca398c73a8f2b90560472793c1f706862cb2743c8f3063a249a64ecc9d138d38c60f88a209c4b0d3435c4e0b9506216439088f69673391c4c5892f063a26bc4c5892f1ac22a7c59c45ed85a60c4c2f64b3985a60c7459c4dfb8f2a057a479c313062e24aa2f3c98b1c8e3dca230c97f136a264c4b48f6b126d079e23081e713b227942fe89a488c3179c0f3c8f303ce11847058a2b862227a47438e5f1dde3de4537852b068a247c557491785260d3449f45ed82be1e5448b41dd83ba057a0f3c8f303ce11842f6897f13d226d474389931cbe3bbc4b482cd00ce29bc49b852b0c470c4c55745ed88c2079c47985ed130e26f44cd8e2912e20a4c3ba893e8bdb11840f388f31eee1af42ad852b1bf511864798a2b1c61079e47985ed05b6382c4bf889111aa27a44da89d91d0e264c72f8eef10a6215440387db102a2a4c4e186bd0d8e14ac5c08bd313c626947bc89370a8e18cc212833308c2188c2e384ed0496093c0f34e0b91e61b1c7128f7b1c163df45ae4b818d0a0be417d8ddf1e5528ae4798f43170123ce5198f6914611a1605c816b01d517b651586ff0bda15244f48eef10a61f6c71889b50d0a3d744798e838a56241e1a686bc8d0b152434286bd06220d147bc4685932615242958f79063a24da2f6ca2b0dfe15247a286bd0d0a25f42f6890712b517b61a185ed12851a167a286bd062228ac37f85490a6e3dd408e8e83120e0d3479386849eeb3d1435e8a2b0dfe0d0c3638aef1c493d167a28f109bf73d7c6fd85eb12bd3d1651586ff1e8a14ac2a483c51efe27847048991126a3dd442c4f8183660f143d987fb15c20f9c20e85a518aa28241b6836f0512131c5094f7f94561bfc7bd8b5d0d8e3df62f58f389ef717ac4c44f778d8e3cfa7a2ca2b0dfe3a4c51586ff1e893dae1668066920f0c4429b8e831ed6261c4b98e810702214c3ed878b06fa24a41a6891f120e0b927b5ce83062204741a68f5f0b4e1a12741c9771c1a0d347414dfb9bf625dc4c3897312522b0e7408ac306f937ee7418f6b133638a46fd4f6b859a3a0442987db19fa019c2f5892c99fb262467e892a945715247b586b906223ddc35b852b14563de64bf89e91326397c49b8eef00463582515c5490d723ddc35b852b0a6e28ac788c97d1c1717ac4ba4aed8d8e2602515c31115da0d0c7af85a71d061a161e28685127e266c14989708d0b0f1448f8e811c16214c42688590f161f4c3cf872109b62b4462a86ef06b60d7447d8f110d0a33246768a2a9d0726f4497898b12c23a04011854c95db3a0c57689e09d072bb4741894e9eef3d147494f758e423dce18e8d609ee3169c7b7c4251eb53d167188f439e8617ac7a24f6d94b625ca5c0cb8112f93dae35c833f1ed30d247ae811d15da25f27b3ca0912fd3d962fc894e9b8f26e45e88dc69ec725f47b0cac113813d7e4c8897d12ce26cc49a83b9052539ce4ba895f1ce624b414989889ebb04744bf4f5b949613b27acca931381216e42d88c69eaf28244ad4f5593e6148c4e54f53884a26a22f3c5e713ba17c44d14f51854208727a7c987137a3d3649f899b12e23d2e71482928bcf179c2f589a89e37005478d4f4993ba276c5a789c09e8f36c45e04eff97f203e41908eff0fd93d164c88db517113d0e4c48efb17112e064bc897712ea39845c04c839906252a7a0cac112953a0e4c88e831c1138964ed8e2515a12e062c08b809e7f262c4bb8f3d9e6e2d7279dc3c512ed3ce633e89a69e6f19f44db4f35862a25ba0c2c0cd0309244e2ad89129e67262c4ae8b9312553cc625c84729e5f278c4ca8c0b12a53cb60d989389e5709f4794c16d00dd28ae51581369e4f259c2d389689e4b12f425c841701150e2e47a838a825706540cf812a9e47382436986d7120618ec1b889969c0f0cec7034f21930633bc4cb4f1f89c2160c1064f1d935e2e744e54f1b802e006440f4ead9d5a) (q (ReplayFast.packedGroup 6 0x2a1c5fe856d082210d403580e916f615e43608eb28adb148428e81a10ad91b9664f8527206e10c421786e517fa40ec0fa81ed00de0374441503b8dbe1732372c87b0dca1e425b7d03116dd40e63ca9034a06f327c543887b0dca3dca67ac36b19ea08ea81ac91f1ef138e671c806ea06725d45c8898299bf149c66f8a24a063023c0d087538ea634622b6cb6f021213fc00e856d086940be37c8c9ea05b14046b880b7003a39b65128e6d0a4140ae00f8af583a62fca157caf5055e031c50850299366152c4e650279892275c2a589bca04b259c4e684d70a96229a2dac5ad0b6a1912811cd1f059e191457fc5b70fdd07761c081dc943b3cec50e42178a8e2bfc0a180a1042e010a41fc97912b620fc4945021882a11ce25b8472a03f090c12082bf03fd407626b84d5137d406e10a82b90485406611685e2a02f1f8c3894ca78422329c0375015833e0f52809cf4d01220a64654869e9e9b12d47a64be185f22f84073827f00dd163e1c083bf1612057c2c78858a0230f5c16d8e80a01f0ca41df8dfb10912ace26e8ab2a01b26145d8896ea017164c28b8fa09fe73fcc4dd500991e60c1a803c31d12793fc609b8252906f006400a8017106d1cee31e873a9e2706e47894fef931626544b989910b523fc27d2c3171ecd197632e86a29c8f391c8014ed99fde260a5cfc0151f492a6e5cf8ed9153540160eb8218a007262c4b084c9125d08760e9821ca0030c644b64ffb8e5a1ca43888ffb01f6340a7ffc13706c109d613a82589ffb07dc1a082f681e700f401c80f311913fee39a870901f634aa304c6070c12251a7fcc21309793fde7e989f11feb277430089a89fa73f547e989aa9fe726ac21289de9fe3266c169891313193f562fd8fd49fdf25d42fe897c8f5721cc0fa806e8b07160c3d54fed86da28427f5c55b1d013fa67ed89a51fcf18044ec4fb392ee2ce659c89bc97972f2c4924cbd935232f47d94de19bc226e2553c5ef154d2c964948b2512e53ad64e5893f12e20cc475a49f796a227dc4b74b3b86320c94493448393e625b41bb898288ff120c23f859c8aff27bc2d489e08887110c2bf45b196761fba220c5b108813f9665486a29fc73f6c2fa85f70c920c144a34fe1858207cc1224b7589822dd27efc04f02453f760f785cc9fb717a42fa89a29fb30d0458d4fd799aa1aca7eac60713453f4e2fe89de97c706e45f14fd193da277c31989f49f9f180430189469f9b06c41f14fcb9bd6178a50ac4150bb917b61c085ec83cb0e040f282cb062628527bac52d120d06fe0e28a0c82e306fc0b8817509fd3da67ba88931ed1101e29684069f93214c53787e70a16234a616c371185a1e4a7e3c91f10a621643c587211f8e23ea445c88b12fd3f1e1c082e48d1f1a3c2614fc588a23e5a7e1ca21195a07ec03684329f83271459589a69f7f25d44c1860b12853ef625b84151f2d3eee31685cb1bad3ee647389829f6f3c240df4917922e1ae27dacb01002d12fe1df899a897712ec25f85dc9f67271c6e2850c9f630a6414b85de853f0a6c14f85de85bf201c2e382df0fa53ebe4d48675134d3eb6048808f07a5286e7cb809f1436177a639c55b17aa31ca79fcf3f13953eae2c08ae30bc1010e02180450bc53e6e4f58f9b13b511be225846e9f531bec53e4fa7933e26a45a789a69f4b006400b8f8a9f470b2c4b34fa18bc6177415186909f3f08542f14f9d937219d44db4f9b8bfa269a7ccc9b3138236d42064f978bc6224c2ee44b7897212dc2ee44bd8bbe12f42f14f399e7226927cac5af0c413d96236849a95df2bbc4d18f6513b13e4e13f81fe9f2303e44954e45803e32b26b7c04d04892d661658b589a0b341437745ed85960c4c7b341e79ade079c41586cb146617b20f3c6cb1c8a079a7c7c89511b224545094f8d911a23444868a129f17011402085249f13181440f4f878ab62e547834d6f8d9635ba536c36914d93e16354869f05320b1a7c1c63312d53dfe36b86d51e3218cc6e04f7d8576090a6edc2cb07020efc1898aaf14de2aa43f78ddb0dad27f64fe85c69ef7032c08d40678596019a7bcc30917da38da7bbc98b063a24ba71fc3431cf52c8e4c58b2312c11bd637a8bc112e51bd671f8e410cee1bd27bac08505912c8e1898b229ee707d42e94f6b8196227a7b4c299048510de24b84369ecf285436b4f5d94962c3a7a6cca90d513d163398c128f730efc62b8acf14023614508885903620e143dc4f3f94b6266a50eca1d13712a3626a8a8c9e033c044cd4f3d80d601a43364f2f80d207e443943bb971e2f8417c81f901c201ba156c3bb055a0f9a780cdb70de93bbe567898c9d1b258c52d895c9d0f26bc52d898a95af156c5228a6f15ae081a73dc1f71cea390e1228241052e087271ac9cb1c5a2a4a6b7cd6f03cd37c647b89309a9b06cc6a64de38d4e303660686a09bb713ac1734835802a006400b88349b931be4712444189be11045c14d99819a1574277472b8d021caa54dcb9f1535361e1a08d868443135c1104d3998ce34e20aecc6702b9325e26a8c96944f026c513485b8626216a1c5c875071522ee2ae88ba9a430b6c4314c9d803e366248dc54b12352ec61668bb0988f0b3471a44a587ae3a1a23dc47b09492d4616d8de2964312ec6ed404b8502012a1f4c09901360fa254fc0ab04a5079e36181e69457) (ReplayFast.packedGroup 6 0x35a40fe844b00da09fc2688cf50ce63c04293854f1c2e198660786609c2f149c3658e169b132fcc6c481d304ee09fc5f58d689d93007c5f94ebb8cc23aa636588be9c6f007c371c4111ad119860e086f085e3042c5198b310df219841d582f10dc60eb47c2848f0a05198637c86e90cc221dc32f80e70a06107c00f84349a2f042c51988170d8640a4708854b1a2d3846709898a9b43205c08586c3146638446d04817902e042c5198e371b41392e5e389329c6f042c7084e13978e26c2708cbc71bf3273468bc94d0c0a2682471c99b10972f1c4eb48179466042c4258a2f0d96238c363881710a63c1c7118921114223944ac899b130e0c6c7c08eec902f205c75d4c8393c231be30289ac902f1e543ed8b211842320c78b897d10ea22e447a8973128624a44598817036621643908c5715322b141f18c3705560e143dc8d1709b631ba641c7950a0e320c6d0c9911a1b2514302898899072c84459837115060df4504884d05a62fb445688e90f3e2e240c78a991a1930864c5892f1eee0df44bb48e394661b2c085884b145e3984471855b0bce262c3d8837114de2fde3638f7e91c7042c4ac89e10c0a3b322f3c55b0bce24ba425c84b0d96042c3628a33181e2b3c4714be193662ebc4db48e385b6266c4c8898b131a263c4c48425040e1f6c4714b398fce238a425ca3310962c846418b6d1b861b0c7098be1021e0c8459c84d50ab60df44c64be19d0e370c35684d509b62414464898d1d162d745c4831b10a616142c3879518ed212e0858a3310960d145988d51172f272c4e08e4b135e267c5cb8e8a909728cc298884b0d7a0c446a889cb1c9624c44c6837d12f12e062d48a4a96db2e0480e89ae96430f1471b489391ce383c18646d9939a275c31989d085e708a427882ef935a10944f041c3933e10946ce41c1877e263a085c1c10bba042c73a801f03e2173434d82f30d6e1924339865b08e621cc1a28e110b9e28cc17781c30d0a1bb4238c5790a8e303a1cdcb6d1a250bce64f8a2085df13e40e1ce031cd507060e0810b03e23c9c580801f1466288464f876f08a21a2c6aa41c1821607c473a8873003e1ad47088a2101ce13fa085c10b17c211340858be108222f341cd85cb0d36177c10c808d040219a431685cf0df210e45908a3308e21af4188834505de0bcc0e088930d96070c36c89ca83873ecc59a81c310a5224e2b8817d025e224c5fb4be18bba3aa46b444718736042c5908531003a28cc5e685cb0cd21a6c07085df043202340868470978b303c45f4b81a03a3082590c39b02163cbc51985b3085e01bc2e588a901ce3b2429386b50a06303c0258be1117d0e6e0858a3316ce2bec6b484110896172c3348b211d9232a428b8d550ce60e6a590c10b16ce1adc57d8ad90a612bde3ef898e9127224c4d8894d131e24cc80e83bf1dfd224e2c484dd0a1a1f943f5853f159e266c2a8898a8db324fc4ac89bd1c52135477f41c38f2a1f9c64a892912f2370c5fc410b9e4e070c0858d690ede114428b82190979145e7d88af6898b10cc2e54471868a3edc7ef42178a621af2085c10b011a023c0e18f2708a208642f1410b8386010c7938f2f146605b410b810b0cd2172c6f58beb0493024416342178bbe12f4346801482db17743458f968217010c06d806b0df2070c79385db02da0d1410c810b01220a7c05e8141028611c436686490c5505b606d806b0df23c9c7978a330d7a0be45c7816d178a11445908091096e151c16386cd0c922faa0e1c04315ba070c2628f97002a286c4498fb1053e3f9431686590cd2192432d80db08e6378c10b86b50a320be40b680bc842f036c4498201145e28cc35e83110a2e03c4104851b07321b346d082170a921b644cd897313162fb41248b348db30efc18687930f321e545378aa30f663bac36c8977166a261a36cc6d911ca26b449f88691f011b661b886d887330e641b34517817a147c0a18596898b3c9c04682188387010c2ef85e30ce61a346848107098a19a458b81c2898b04ec6fc41c38b962b745178f271e5e28cc6548f850df2070c26286bc8387041c29386b50a2e10cc03581c3034a05145c04f798106046a754cb670d360c12726ce050a0113162e68add03e20bcc02184c5002a1a347d88fe4898b041c262851e99eb177c3518fb10431298e1658cf491472ec472688a291c7214c3f98bc110f223e42a784dd0a7e14f4370c6d30dae11f4174c15717dd09be48f88bf0af22894078826f1d0215245fe80bf0dca40d453186e084df40e442940e9927e25c44cd89870dca153205bc527016e13fc2808495086a007420888e30212068428e40b78a4e09bc2bc8d19144a02dc6b880e9082201ac21a426f8a4e1af41a4856d1d5209bc3c588530f1a1ff43c386571552149c35e8349117e149c35e834906223de45678ef507963abc69788bd10f226241658569206e057436b426f8ada149c35e8311069202fc45f8f79159e23e445e8879133624ac4c882cb10060ba41738c5304de40dc81e87fb0ff229bc36986410b821cb43e986cb0f7a263a81ec5270d7a0d244c4856d133621e445e859f035640ee37883cb02b940de2a7902f8d96263a7bccacf12b91b8648f88fb05ce0e041bb89728adb327c370856c96f715f45c846e58f661e5445f8cd71ef115b63728e83193e149c52186fb205e)))) (q (q (ReplayFast.packedGroup 6 0x17743a485e280570cec1cb400994de291426b886b0da613b41398161090a1ca438a805d0e8e1f0440e82210012033c16e84d90b6a1fba004c009015a16fc0154221948a135c27684850fd6109420d864509b2033c05680ab0fde185c11044d9948a13b42428d2d20461c22234cbfd0a0210c42ba43e58bba113468d81d3045e3f0a1cdc4d100da0b1a1afc0690ae909a6519810b05e2056c1a186cf102e09a4365834506221b241af8e4b12550d7e1af86cf073626844c7894d0db206cc02486d3159e214c2bc8c0f0ea23b84512439b978e34321afc991178e2732136cab3126909a60ad83430d9e205c1a2831105e228cc590826906be215c42c826d0ffa1c84494897511ea22e44b98875128606cc5628c370b4a35243778289098e1ee21afc2f1021628cc3638e2284db2c8442c8a6f0e422a4c169826d12623514557426d96421b3c7868527155d09a60ad8a33068a0c441788269125624cc5a9892884d322fc2be898f06fa25ea0adca331662056c3798269181e0e2c517857d1266263c47f897a84d31b843638a3305e22cc42ae810b0de6056c51788eb0d261b8c4f082ef0afe27bc6d1899b127e06cc4c38e29135a239445089210b0a161c340854114021e0c1af8a3709ea131c3ee87e110121d5c390839b043e09a41f2836f1fd909a615a826d04d2171a1afc75b133624fc0d989871c52239445089210a6e030c064813706be0b4c7ad435f8f9a1ab426c8d1d049e0d8c3d287fd0b4a131c508846906da0d7a371cb310de61b843638a3305e215740858a2f11d6388c42988070fb6282c4c88989132a10945f385a90c661b8a505c10b1662157451982f10de61b843638e2310a61f6c0ad8a2f11d6282c494897512fa06cc5f380bf1cd61bac528836905f1294636b88590e420c741f14a0b96621bcc519810b05e215740ad85850b0e1b8451788eb0a6e2a0c1dc837110a6213442b87db0f3e1ff477c88ff115a24d4496842509da13d45ae86ad09b60d74666835a91ff0bc470548eb984226f2370c55d02b639a43798b3102b636dc519810b05e2157416d86e1021e36d42c385850b023bec48288c9131a3a2c4bc8b97084a214c42683b906e21ab426d87db0f3e2d741ae835b09ea05541478c348de7056c2ae8b3105e2042c36586c903860e2c3698853100e1f6c2be89b1134227344e88be7084a16a4371c0bf168a171a1c5c57d13ad070e2be86d882b7042c598855d05e228cc0ad81c3131626f44d78a2f125e06cc2cf87f914de2a0c5f086c912ed070e519810b05e22cc42ae815b0dc60b6c0e18a450fb61fe44298bf50b3e167436986d7090209cc3798e8b145e3e1c45e88791a720e2a379ca3302160bc4598855d02b61b8c3ed88530dae09cc52287f918ce1f5c3dd86cb11d628bc36486d911fe135c29e8465175e184c468888d13220a4437948ff9e5a2652475c7db10a6270478e86c91389070e519810b05e2056c47589c111fe1b2c0e148ff931a2e244bc48eb9466042c1788b310aba056c3718a2f11d623fc3658a51084a264449a8a0b139929464c4892d1342282e0d982290b3e02fc3fc8a6d05f123fe47f8425131224b46a68eec91ff264449a8d4d1c1123ae27684d71d751b8e4cd89cb145e24fc17781b30b3e1fec3ed84ed1712135c2f3c9870d96275a0adc10b16621574178815b137a26b41778b730fae29143f187f908b210320adca3305e21574371810f0a0e179c42988570fb61f9c3fe841d16922a4c14a8e8701e734cc2cf850716c603cc0ad83bf0815179e519810b05e2157459885e71c461efc21c88ff1e1e38245c4898b081a109447587e491ff141c4be897512ee370c50545e785e2042c598855d0dae0da451986d30a0e0b6c36582f916da02fc36486d917c22d8c5468a5b148a1f6c01e88f910f21fe45fa85e68dc7141c370c2170abb1af42938b3105e228cc2ae8c0f1b6e16044c68d45063a0df436589788abb28cc59886bd1b2e149c77782db117e2a4c2ae86cb0381179e3f988530a7a14fc69c86e08abb296c26e899b12562ce45bb4435942a12dc5ef439b927e25644cd8b4713590bc60858a3305e20d0c5218b3107363a0c2938435204e1b2c73086c71e2e216439085e6886b0bc41a18b3114860e6c29390270d9639841698a3316423a0c49088a111ca24fc4cd89bd063a15642ae86ef18ae19cc2ef8201060e1e5421a86c713dd10d63d98ae10dde0db4767439b85e20d0c5988a331e7e0bc4521839b0a5a28cc2ad8e86873728cc178834316620e6c21a8a5b206e266a21ac9cb0a9e1b2c4df439b85e20d0c598810b14660e6c21a8a5b126110d6748831d14b627044e5854f174626fc31986c713890e6e4c68ac112e50bc62a48d1705e2042c519839b086a266c3718afb17fa2a1c06f80e711062c045288add108223fc42546e3877e344a21ac5491a2e0e6c2a78af71466198427f84fd086a037c3718042886b042c519801f160213f4432843500da123c16386a31b1319cc6b4c6cb1cd533d652d898e95ef152468b839b0a9e28cc0858afb17fa2a1c06f80e711062c044328a51086a2b74036848f1f6a0b1c351867315ee23fe365859511fd0e6e51985491a2e0bc4085852719ea0e6c2a785271ad226344c785811d5135a62938a5b1382252c302899e99eb345c2938a330a920bc40858d89003e) (ReplayFast.packedGroup 6 0xba2110c57d044228aa5a3c6cb16c62b3c2be8b4712c92d8e4ae8b478d8a2d161a187050d712ce64e98b318bfa2732580ca450ff22e4420d4afb9352300c4ee4af7978e2572573c4d7114d011605280450835029649a902513210116022896d014a2592022c425008a2b9c4c780a5132d011649d804512652b9e06581b31ac613d2547cbc7131129b64e88bc71329297e2be89b094a325b4493895d12be29262658bd8947b05bc03740dd81ba021a50fc2cb143d06f66878b3e81873c240de402f89ae08a42768d590192030c0174a378a9e32946174a0b8d8e2d5431542c9859202347b448b78a42136428e46518b9a172c0fc843100dd0b7633a8938854b12ec7cb427f8d92282c36382a5009609fc328806d1b7a18b420f80bf05ba19c64d88cc312ed0b7681382dd09ae13bc3ed88530da6330c4c342dd85ba273213fca0b054a0cec17b88b704fe19c2505c2a5009618b41d186530d8e0e3c1b48a0b145615f416e4a2b8afa2732505d02714161b5442b87fd178240ca505c9f3135a27844eb80a5137923ae2fe89a08cd7189c2ee4655842607622cdc3d100290a9632a859b0d820a922cdc3a506760b1437e88770b3605d478142a58dbe0a922a2cd5d0bba3c947d042a5854a0e942a242a5874a0cec1524655874a0cec36f866b15ce0bdc06d865510ee0a9636282a511d60ff415c822d11ff177c25e869091d706546e68a1a854b10141ff822d054a177a335c6df00960e9419d86c105f22c6c075866b1e12166a009c0130d65012e19d808b092e123424c8edd00960e9417b81eb010e105c6ae873f111f1bec533450d8cea27c2025c08b092e126476e8bcd0676012c10981eb03b20224314866681130b1411e404b81120e3c0458497179a123419d8087082e012c6ae80e505ea01344418d6b0cce1b1c2864883867638ac533450d91ae220a044c33b05f20bdc06f81eb0a1a021e04380888a1b0cec17b81eb05f2037c6a7808b092e2f3424c848d0c5a105c27e84391aba223c33386c90d8e303c64c88eb09ba14343f388530de230bc71648eb958225ea46bcfd31fe9223e19d815b0a65022e19d88d7042238e2044c08b01120052441c9d5130a2724425c5891781012e19d82f91c0e012c24b850289131a24036864b0d4612244254851985a3252425c6c9108218aa200c39107a21002420c25719c50876296804d043a090a41bc9bb0aa2275241ac68d0d160052284c95b123e14243b0410395ba147428f8103020a3ed46ae4831907a1fac5bf481f8afa315c81d45098cae2f042848bec8a870b5416b871108ce150a40bca5f17d9200600e8d708fff196418247f183a608623e0c4d7121d1eb64c886011311003e60b886f092a003a3a4c7bb1099179601c803b16c10a5637682950de111fe1a38a8e835f263c0d7894c8517125c27e415f884a24b2052c54b008b2e4401fc7d9180500d631d8c2e8033158c00bc6370da5005600a803f0dd9005633980150032005c01a80a5008a1792050c47f09d900d60108a3d006a17dc5cd40858656057a01ac0351d4600fe2bc8581173e214201ac021147a005400c8017006a0cec01f8835010a200450486730c023c6c0508e26810b00d441a80150032005c0108a3d184a180440f4035804228f46ab83191aae008451e8019002e0054359883d107629bc32b80850ffe0b2c14580f50032005c00a87f10f5a00d436186cb0d8e210440088370e562822145cd57004228f4359883b0596005400b8019010a1ffc32b86cb0ad20a2c1e288008517008451e86b31076195c1838309107a006400b80150fe200d43778a93153219cc63b80a1016602942eb87ee810b008451e86b31076195c1eb8019002e005401a85370afa29842cb86ed052a0b2c2b48bc110020214145857d108a1ff441e8a6f0a9e317c379c41d0147102c2cf4085804228f4359883b0fc6005c00c801515663e2c42840438a96135c52440218042005400b80190085008641a80170032005404280210be20292042c015002e006404286f310a21d2452d80a28f730b2c8074085802e006400a8749014601140428bc70ffe079c3658e570bc11d260428019002e005401f8a570e9228cc6ab4749906a005c00c80150e922e6c16d8f89002e00647e147a5970a2d823a4c8350dfe31e44188015002e00643798851173601140428581111e3eac05246f38a4e220a2dfc3bf06260b2c0ee457f8686056a156cd49077e0f8c1f3826b055a132c2d18a2b0b4903a607488e30d963d3c52180e911c61b2c7a781e7102e157638286b681d33cfc07485bf0dc61af42bf855d09fd1b8e3828c9e81d31af41a686b701d21c12370ccdf0a0116fe6e786c9117e1b1c1c5457f9e7e149c35e80e90afe0d3c57d850102163812074c31110560d0c4cd80e90b6b20ac79f457f8aba0d0c415899b062203a607486cb109503a64b882cb01d115764ac8311127e02fc49088e5114215741788a33133606cc4d6804902361d447c08bc70bcd15764ac8311127e25c41a782cb0dfe327c4e580f9135a36dc0248117113e1d3410087e30bc6146e21c88d2843b087412242ef85de139c4eb439b9bc60e6c6aa4041820a040c7da80408a2f145c7d8868d1819136628d81a11f2d106e4af8989125a39cc36589a1072f135c2a5857d114d0b761a1815b044326842fe89d2819f)) (q (ReplayFast.packedGroup 6 0x1b2c44186bd201609e47d080150a32051c0d2427983ce1b2c22785dd0ce61bbc1e28ed8820f079c083814d003e35745808f9f017905363658882820f021c0f38ff90426177c348829901d61b2c0268243047e0c441a481db020e371c5e28f5e81d7079c2bf8a4301d6402c29840eb84f203ac36181e70afe2d9c38286cb029a151c67b841f003e381c24a8545110503ae0f3857f09720ebc03580eb083d053613c8685029a107e4fd8086829b09e40f3857f0d96007c0a6808f110635747d043af88da12e213cc1e70afe1b2c76c81e704f2006c1d7841f017e15fc3618dd71d72285442986d314123a2433a8e96942b1b0c75c86cb0fb60f146ec8a091f3a156c27a8425142a26a21d7c6c303ce15fc5b38705075e375c1a186cb06d20bd41fa804d1d72090c36a820110a621343ca879f1db2307c59b812f176d220e72c8db10b02271465d8978875f09e436183430d9636ec17d8177075e01344414279868607cc6dd82791add2f162fe8e72972f267c4e085fd138d2dee5908a0e968f0b4c76c4a15941e3e6a4fdc34313f512e625c8a1508e52c0622685dc897312e43488f31011a3ef2558ca5b13892a86293885b9b622b3a3eccabb12f508961df82b1062a0e043ec822510b52946165858f864e163a3ecc2cb077e3372022c54b0afa011236fccc3128515363a4853e82bf2c3c276815f1269106e20d899c85931b042b6805f05922d1c4db42c99d0615b47d480a500be079c0268e3f055a0b243ec854d0dbe24ca3ecc96d0be2257a2a6cd3b0a990b26741856d1f52029402f81e7009a38fc15682c90a9b274c2f889a0859329143fc8e83014a152c164893b16f624b2164cfa9014a017c741804d1c7e29143fc854b05922942156c993126e273c4f289b50a9a2694156854b0fb22922252c4a511e62572453c9d31276010c4b648699d06013471f46df8ada02940f384d71a760ab455d893a8593029426b854b0afa229c5808996855b24dc4e78c9112d1017e362805e817b3af4348808f1541017e7d48e830ada029402f85e30bba3e7c100804d0d822e7c6108ebd123e02f451081db0d8630b45228aa9186e3ddc08340bd9542023c7d0405f814a15b4741844d1442076c0fb80bd089e177c02682c90622041c48f86c10ce60ab4799805f17263d5a02fc92700be24a2156c0a50ce60ab44cb8bc513290ab63c68aa310d22aa43d887fd014a041c5d4898311ea22e44ba892903660ab2083c98b12c225dc1b58e4715622daa05ec56d089a28840fb81db193a021c7418201042a08bc68486b90306041c36086c30d8a1b7c590891f172e172c6168433148a2aa43d0806b01de30d405e8c37025e37cc4b04c37986a2d4c4998a1f12c930d64bd8977125234ec4ad4c2d8f2612945a04b97814a2e5c4b94c218ce626540528997178b2d6c735857d205d2e5e67f8a089703266c7f5898a88cb11946324a2b94be2e22473c75102311be654989be8cc30cfc1d282f68a9b273c26b89b48527273426b89b2846f33444e140a58df21b0c36286b7014a149c11b8a7d178908de36186f90d6e02942938c0f0a5a1ae43628237067e198477784dd172e0a4c26e8b3d178e24aa11bc2370a990abe1578a008a9b1b14774811d1599029637c86b90d8a1b0c05283450696372408e8c1712e5029637c8237014a2d9c6d08aee85272f1c4b940a58df21ae436086c50d8608dc05282931bf2135c4d989490c0a2672149c311123e37e41498f3b136626dc4bb857d0b521bdc47386731e6e080461c42939bf20a4c49a89250c0a24b2149cc0d078a0a4c4b389db205228ac69d8f5d0fae1eec67086f6852715345ef87ff0526257a2a6c953128e16a4149c54b1edd029653e891f014a0a4c49789331272057c26b85a90a963d6a149cb210a9a2e0470884d7131e0a4c4bd4b8192ca135c4b0454d814a15344b28cc312b5153648f854d132a262c4c78b811a75153648f8c170a9a16a4536454d8fa61ecc2a64c17978e25ea606cacd12f92f864c08953167a24e25efc1e300852e164c783b912f52b364a1860512e9224e05e80868fff34944b346a188722b32052ca2b014a26ca27bc34305f10fce3ca8892846f1be435b86a10cb2173413b85cb0df21ffc35c823703f62e1400f83f309ee1ba2350c6590df23d32151c2a3052e1a825c2cf4d170a17325e5c9530c66253a0afc15f125d2d7e4aa894316be254a17fc34105fd2dde2c08962967b03e41908b3d16ed2ebe1a58182973f0d0c0fb8305048a09ec0fb8d669737007c71846e783ee0c1433186e705fd2e5e4a18945129a15ec5e54b85a02609dc16347ff8ffe196451986f91e5e2dfe7a69013058d036e06d808696c732b40678fc3089637aa5a3c9b503ce30a44d844fd89fa2e942a340d38232046c05480d2967312f42f18bf31bd6391248bc9170d6d239e1698d3511cd28b6071817b09fd0bbe22784bb1a3108863658c0e81931b2c1ab8b4707ae0d243628221184a1dd443888f112ca25b44b8895f124e135c2be8b910ff61fe43ed8a6f09de3564369886b01922fba110c6c506920f5c3658357044226a44d089ad12be268c26b838f006a0be442980bf0fb60bca110c22116720ba45c88cd918ce22644f98afb0fb6214c5fa86d317de21aa174c4d70ff61fe43ed8a6f0fd60bbc6018a2d1ab21b4c435853f121a) (q (ReplayFast.packedGroup 6 0x15ec1a1895b069a0d244bf8e8f125225cc43a88f5117202943dc89868af71ae453489790af61bfc6a8457b94d2372a288c57b176a14422c8c5811776164439a426f8a4e3a0c521882b094a09ba5b1c6c312f52d0e4ad891f1eb92b1e788897e956f0d2c518897f13060d4c3ecc1e70fb12a0620381e694c71b0c4c3863115d9287625682890e69285643983a305fd283605f8892852335b400c8729052215043774591878616424fdc67b07821bba4e1c9030da526a62c380330b3d24ee2c38bbc8013291400482288cab07b432a4191831606446fe48d79196323c769466d892e19b209dc13b1125231e22a84ec91673de427748a3899627ca1dec0270779078667681e089a70c4c26946858d9e1a12441c6b111ad17be1898a6284ff15fc13f414b9fc617ba06fc57f1b41021e06f808682830504043413b8276021a0a2c145010d035606a808681b3036404340d781ae021a076c14b010d02e605c8086814f029c043401d803a03b20a7c01d029d006e00d814e8213006c084410d803604321d7c33b075d20e63ef8839131d21fe4e989cf0a4626fa432c965105e25ea42dc18d127520e6213898c900b038c296812490030edc66047ff916624ac19089448e1f27cc4c1893b132e21fc66089d283b307c40ec46918cee39aa342ce6119de36aa333c6071dad050e0a180868a8b1354255450b991a2552284c04b060913f62a78b0888df0c6c23744d39bf6231a1dec53f0a7a05542048a0c831b13f40c685090e0a0d4e1a58d96831b0ef44e384d30fae1f8c4dc87131b8a36c452287f90fb613f408788dd13520d4c28489f30e0a3a245fa8a93052a0f5c2cf818d081514261de8db10d8a3902269c4d30696365c27e84d30df627cc1de89c71372081c2848f5313b9142627e86fb1d1226e41de8db113e6271c56b87e50ff232f2269c3bd09a513f61de8d7f09a7216c4cb40a38b021f5c52287db09561fe45fa8c1b052a028a25ec6b71c4a14b456c84b996c6324c59c446f87020b2c5d643bd945e0ef4225c52b1065107e36489ea88372b1c17243bd8a561af41a683bd13a61b2c73343f9889a22da1facb090b7e15246a343f3803e113406743f18ce62f3a1decbc7132d0ebe1d183fa872f068c50d40459d0601120d5c6c7055101161cb82db137224ec0658045030627cc74489a90356274c365898309060b347d241ab91ba22642be8d3b148a1f6c3fc88530b3e21ac0d58387207501164dc893b05b6265c6e380670d9627cc4e982c900890e5e16d834d069224ec4cb885b06ea26e46e386cb072e274a1bac56d05310bde0a68dbf0d8637a4319867d0ce60aa4077821d1326296c4e1852705721af45238311140a3a845378ef4843b0d245b486ff058a08740488de28573149c52142a98d8603bc14c814d10710a662938c9f04671af41a48704829b03bc3618f75029a149c02682330afe2d9c1a18ab70cce1c1480d8299048a0aa41c78f631f4e39642fe8db085532fc40f9808705f22f9407384f900de11bc2698f6485330fd447f822d05ed08ce077814d0a4e3dd402682330692090c100882b053209140ed85270d86375c1ba82a91e9217f47d342a993d624ec4ee8db1138e26a418b85a9188a142c22b88050b8d0a66077814d0a4e3dd402682330692090c10086c310560aa46d7852706ea0a6418b82b886eb348c5a489628533149c3618dd70d620a6215cc9391a8a2d3c49d429985961c7c14c830716c20f143658e0e85331e4c3cb8a6f10523e9c62b829909961a642fe8d008533237448c89eb1b621cac37642439d92407a119c233048509e641a85e0848736242ef41ff9f2607fc03685f2846705340778f750402149c74686c30a4e3cfc25282330d620b2c38f8243117a23e44ca892b131a16047e48c1b0e55090e29386c316861e4c3ca8a6f07021b5456783bf1d8a18cc6da42338a4e1f7c719414d829a19cc07786b70d7a0d241888a431eea1b0c07487050d1608cc13c85e304862fca13cca7304020a642a486cb04f23a0214cc4ff06ea13f213ccb2107e6214a0a6c0ef0466130c0a64233948602de7ba80b6829b03bc35b86bd06921b0c5218f7501d21c1418885df0bba08cc0a6808f08a2090e6f58800829b005425d84b708962fac365862d10ca247c6f685010a9202fc74088a3109a1ffc284896281df079c12184c303ce03ac1a6814d0d960a6400a80ef0afe1b0c56e827909790a660f380eb0482090c0a6834d0d961b0c077857f0bbe09e61008b211c5e3d6445f8db71e2e18cc4298fef0f2a231c5bb4243829a3622120c52b020a1c3a077c6cb0d861c1462080ee829b03ac74186c310561b2c077ceb91e92375c07785a913d63c647e089b681df2d1c50e8913172d03ae077882b0d9603ac59086c3009a0904154814d06223d7c7a78f1710a621643ed872111f60ef44c5855b19f9090602682410d9603ac48f86c3048608fc18881db1e9e3c5c4298fc70f163cca120c6cb01d62c8448f86c304f1053636580eb1642247c361814d048209e61008f4f1e2e214c42c87950e42402447d414d8d96079c590822d146a177a0a3c5df04661a9a083c98b12ee3e745ae40ef81de03ac3658dc71ebe17f420d40ef820e0d240a3814d04f235bc1a4801b01d6079c0ff806901de013480d8a810029051e1a482b914fa0fe41f8810703ce) (ReplayFast.packedGroup 6 0xf760cc88af07ba041441a8b010bc2084c78543dd94ba321a1ecc9db0c6e18e4486888d11a2160400985610dda1ca460d854080271b3c41f82af0b0222bc31686f10dda19cc009859d0b3e13041ee860113220b1435140138b021bb43ea86f1052a1b3c41f82af0ff61fe43ed8a9d14de180436b89db07b226443858c6318be35ec4be82230e6e3a74009470b8c6e1c2a41fc5810d66211454e87fd17ea32c441f841d0e2520fe2c084870dda158438987d58cfe18044ed4713852a1bc4385c3cd0d5f106c4ed86431f1d106e31c86331f190abe20d8bcb055e0c8c7e8458d938a18cc4e042af8b1a0c441578dd68b7b2db47ad86af084a1f5421d458d88362f2c18a8222898f26dc31989b288c3269c31989a28877242c756441b92b2106c18a8970883725641888dd706463f44157c15b15dd088e7c18966833324e43198934829f053c0cc801a829f02ec0cc814e838f0e1c63086d4837f0c641658568830b0b1425786a281ef16346c740bd855e02f420d8a66817b06fc4bb8185125202f44bc8e0f1b8610ec23085d511ea22e44ad891f01960c5c58887d70fc2195c3f187570f1e2d846818d2b022e03dc50f81c70e72088c385441b830a02f47078979055e03cc0df897708761bec4c387130fca29bc56b89c285bf0d2435e40bd817a25f44ba80f30bfa260a05ec2af017a2bb44c340bd85be3c9c230841b0bba19cc15782df06920614079804d2036260c4ba84cb125206fc4bb843b12b6247c06583170dde3d9c1da8369098e173451086270179131e0ed9019143e0fec3c681a7177d106e23082df030a03cc3678929130606fc4bb844d1442076c0fb895b123e0c5c50f80430f1625ec4298a631de50b7e0798fbe855f25cc07989831642283c5e38acd130106160c2895b145e0d144bc89751eda03cc4c184cb037e25dc21d8183130e2cac5b2897d03cb2b5c3fc4185830a261c5d781e485572dcc52282ae83cb25cc0c289870d86305a0c2c2cb05b603cc4c181bf12ee10ec47a88b9055625f448184c712e639fc1898a0703ca106c4298a6f030a20fc6e185bd05bd20fe4b98313059614ac5908aae898f0aac4be80f313060d2c0df897708761dd44ba8b2b12f10aae0798983037e25dc21d82ab069625d43ba84cb12f212ae56b82af8ff22d92155c2cb05b606fc4bb843b12e639fc18986d70836214c0ed87db0b9e1064155852b16e625e2155c43b12e621d447a88b9098d03ce21d846110ea23d445c80a5130e03cc2558973055e042c4ad82ab1252131e4838a5112850abe052898708c20abc134895a855f12ac157892912fa25cc07980a5130e10ec2378907128512ae5d380f3837e25dc21d84c7021e14ac4bc8dc3156e25cc41f8853109a215c3ed87e70ffa2a4c2558581078203ca55bc6ff122d20fe0528987087611841348e80898f24a4157c2af12e90f961f285de855f0aac4b982af10a606fc4bb84611466256c06586ff014a261c779862d098e1f843c7883f12fa2e744c08689182618144a1483f9466256c0df89770fb21732263c1bf12ee10ec27a8be70832172c4be42af837e25dc519895b019610ec3ed878b09ea2f9c20c897d0fb2173a155c0a5130e06fc4bb843b08c20f5c1348ac312b506fe0df89731686250c55b8929107e256c1948ac7014a261c73f843b202221643908b2505562f5c42b87fd10a61d440d9887511ea22e41e1897517b2352426382ae958f260c5638b43968606fc4b98b6305923a425b1c83f12b6261c0df8973156e24a421d887511ea22e45b14b43837e25cc55b8929107e256c21d887511ea22e45a1898716c71ee445f8b8719ae25e25a1cc0d037e25cc2b68e90837f06fc576c0a50df629f47df41bf956e20fc5a181bf1f7d2b36363897a837f11845668987156e24a441f895b0dfe20ac35b86b9193e247c4ba8b3912860c444bc8e0f0092080444f8b61018e1e643fe81bf0b0232c2566c97d15da260c4158acc95db2adc41f8aed16870d2435e8527172d2bb64be85ff12852ade7ba8ab718f21bfc7df4ab79eea250c41f895b087621d447a88b912e62adc5288986956f02944b983bf0d82380241fc407107e0d0c2308ac7130602941348986907f11844ba815b1306132c494843b107e250c521852712f22d942c087fb0fce234c6198b48907f11844ba815b0c16260a21dcab712ee11845768983014a0bc44c385610abe10ec29381be88772bb44c180a5130e2adc4bb846105e2256c2a4887511ea22e435b84ff0dfe02fc2df8972837f25e44ad80a5130e118443a88f5117214b449487b912e620ac0df89810f7e2d8c67141bf925225d44a1804912b60c5c70789790b02247c230887511ea22e46068b39040220fc7e4889f087210ec57480c1037e033a576cac7168625cc55b89770692060c4c3854f12f61a4c1ba8979169219d45764b9792f22d2423086730bba177c5b1c439040220fa5a1cab712ee1a4c56383751d212b1e3498fbe956f13a42a58b631cc115ee5108c5b0b9d020e2788083022d11862bd897308c2079c60b457b92fe2b1c2bd898308c2079c4bd8977014a261c2a886ff09ae2adc4948a330d72256c48f8b430622010c2d781db094626023ecc1db143d15ee4bf87d908c325fc2bd84608d2314b43e1457b972e25e42b689870af609bc4c1457b8af60d24348897e972f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc62938c4903ce0bc42c682b798921b2c05e81e70a9218cc363814d193a2b746548ba90d8e053424f8add002a0adc2ef8b011a3638f411685470d46196c23946338d9e312436580bd078a3a242f68a0f1d2d17b63638c488b8b0bec0fc889b05f115be0688007153d13ee65685cf0b96074c34d85de875721ec1d5887b03f20bf443d81f90ade198c27d85d08b7b153c76345b798da2bdc4b2858d823a03f22c5ceb70ddd13ce0fa823e8047008c43344c785960efc3bf8a0488df155c396446192be17e44a042e98aa22a0a157c3150642249a149c2010bbd00be2a8802e844724cc06589b0839f214c62b872a81d7153c26e8a370c36243a004c5510011004e23086cf002603ac2db8fd083870f0c6784199964e1b5a075c6cf01d61b640cc8bc71d3503ae00981e70386163405b82e901d502de15c80b683870abc0ccc0eb08c21b3c0e78fd10526131c293858d087e14b4026819908de088c0e188af108631145e5820114ad131e36781cf1fa222bc0098b6915dd11be23080eb115e1b3c0e78fd105260ef42c681c30b7a11bc3f38c1b1a520a545fa86ae88df22bc36781cf1fa20a4c2378691033111be07588af0d9e073c7e88293077a163421f81c311a50ef62938bfe852722bc36781cf1fa228cc14942e98bf22f2a149c22301d61b3c0e78fd10026079c36c84c7038622bc37f8a650d2618b437686730cfa1a7c46c89150982154447787fb0ff21f6c69d800883871b3c0e78fd100260a4c0f381c285271b3c0e78fd1115e1bfc2c08292839f3f6c07540f38aae3172075c1cf002703cc36780eb0ce6004c7e88133941203f636580bc81e71b3c45780eb106a05fc33980131fa216f436c80fd1d3628cc37f82230266066407988530dda1bbc213858b079616343578c9f1abe131a079c6cf00263f4445786ff0fce03cc64f8ab30b1903ce3c587db0d9e004c7e888af1466088c18b82cb098e03cc065855109ae2e4c2e284f282671b3c0098fd1115e1b6407e8e9b0dfe03ac3398cfb084e163207eca5301d71b3c0098fd1115e03ac37f8e9b077a22bc36780131fa203f407586ff1d3604cc52d858d0a4e1af40a68269069d04ce36780131fa203f445780eb0dfe3a6c7ba8d97068a047405e8bc705d103f636780131fa222bc07586ff1d36269c1de40eb8d9e22bc0098fd10c5a1a7c26080eb017a04cc1ec89a7204e1b3c0098fd107b2131c56c82230d721adc712834b17963a6c23780fc87b314b435b41338d9e22bc0098fd102660f640cc43dd869e1ae21ecc6cf05d21b3c0098fd111de1fec3ed87e71a762acc14984c681d71b3c45780131fa203ac099c2690445004e1ec80131d360c7c09943d98d9e004c74d89f90bda0ba636586d8855f296c74d4013802619cc17482af08c10ba636785ed0db228243c742af8d9e22bc00982e90c021acc70e83d906220abc192858d07ba1c2c2ed890280270ba4457862d0d9e1fd436c80130a921b2c3198ac10b1a165458084610e26061440f854680271b3c3fa86d900261b2c099401385d2023c36788af0c5a0abc19282c503321a8c0dc84af09a2118424880131cb637442c685951602069440fcbdb1c791fd6174808f0d9e22bc349862d0a9e17b435982af064a0c64162819904461a8c26084d108c223bc24780130c021fe42c688d1111a24344378009098d17b62be854f108a2a743fe8bf5083a17b2174c6cf103e1b642a782e90b1a004c23042e985d2005456e88ae85d322bc41a862d0d9e1fd4319881f0db215f42a783d7057a1a8c26088ef0ff62a743598325063206641118e9d08c20ba4263481f8d9618cc3facac10b1a118438988af106a1774227849f002904ce31982d3078a175409986b28e2718345e54133907a20ec53786571ae604ca2f6c5bd0e2504ce54c86f10b7a22bc34985870d5e014463185ed02651e3e3658633930217b6319897c8267236409945bd8c8218dc4ed45b79fb63f9a15bc5950b260052149cc9f0b19073e4ec863313c503ae41788af0d9e0d5c149858d01d63a6c0e786d904de03ba075c6cf05261634457862d058a1bfc67d86a9193e130426380eb0ab61b642be82b6839f3a0c0e7832903310a4e2c088af0c5a1bb45c486731d361bfc60941cf915e0d5c74181990fea09bc26340f381e606641a581ce81e7131c3678461115e28cc7d182931b82088c4ed8639111a23440658317161e1f84522878f0ff20b9c1bb80f30d96207c36c4293915e269c149443b819622ca07ec9db0c6e18e4486888d11a21b3c16585ed162a032c7e881990a5616342c080fc839f22bc0e7810f13b618dc31c890d111a23446cb815b098e088c7d186bd0a5637042c684610b0203f426384d51b8222bc486888d11a21a4c36789a70db200243f287f9081a167405188c681fb13541898b091176214c3ca87e719f21f4c07e85b71ff5073e45786cf039e2bbc5b4834d1322365c0f383bd978e1b620e7c9d917a6276c31b8639121a2344367852b0a5a37042c684c703ce11842c084d5087e1b6421d85bd151a1f943f480ad148a1fac40782070a7a0ef430981cf0bb1269e0f380df0d9603bc494c11d0179242e16a8afe920707ac044483f8a9e2c4a152c5210a3a041415247d589221342385c8af0332010422686cf1d063f4470e80d7112638f40a28ccf12f90106226844f0081) (ReplayFast.packedGroup 6 0x29bc465862d0b9a076c5b582cd05d6009c36b8561090e13a42e087a1189618fc63587150ef21d1c23cc3170add0a5e537802d08f20a5c53783770d9e14e42dd8bf68a7329bc1bb88cb0c5a2aa44d985cd03b62dac18886b90dfe1b1c6ff44b78bda24d223cc1af14de1b3c16d835717010a5e537829685d317b449942978d9e409c5dc41af8f4229bc1668a0507722c243168ed30e32091c17484790b76004c2ae8297035e26d40f385a70b8a26c20d7ca6f140a11e42dd80130d8e06ba163c6bd09fe0c4461d41af94de2c24502862d0f420ee4769824705d211e42dd8013052e1c641eb82c70b762aa416682db06ae06bc331888a858f0ba41ab826f19150a5e1eb86cf06ae1a2467187bf0c561b1c20a8a0b096e01b42448297058e409c137845088f329bc50282cd0f420ee46638b09090e170438c815915520c4c51c873114523b4c3b681c91a4207a2174ca6f16121e841dc871902b228142438ed3059a331c2e08aa906ee11e401380ab0e621cb4394876d0f021d143ac85b10b86281c29c8b6b0652034417484eb026e01f40e887ee8a73072429c81e88b8726e4583885a8a732c240ac82db06ae087c7338e9f199201f433d81370a722c122d8ca6f140a2c2424387a107721c640ac82cd198e17041bb8aa91da611e4013872d0e8a1cc43b68729015602fc2a484e917fa03441948a29039234840f4851b0c7623742d889c688f30b9c1758327065200a40e4885b0e62281c23c45c18b8223e42ae89010b86247404c8a6f07722c242a48675017e17ba33acbfd152624122e0c55d1202170c48e80970132170437f8675193e1a4448288e901f22cbc73c469596d20d24162852d1add170648c855d1202170c48e8aa914de232c316863b121a170418a831711da3dd44744675905e2da4296831711d1198e2d385c58a761fba2e1c05500a201cc03a805300e217147c68aa914de232c18c85c3145117165548a6f119618b418c85c1995e28a22aeca6f0059146e2e08cc48a1f2cbc5b044838dd21e9c073866288f31db40f443c384fa05dc0374375902626ba09dcb4d02750b7607285c4854302f41bb8f66844b1af40858ba7069d063641780bc819313b420c85ca818718c46174045844a216c06189f30d861abc02289c701f2162426e850f0fda1e6c52d8cff03060c445f68712808b089406189f30d861abc2be80c9031a0114691888f0d8a11e405e418d844a030c4f98e210d861abc0648f9d0afa19cc389885b12aa0c840c682d308f2223c4538b3315e1032611280c313e61b0c357857d193e1bec75940c385ba3e74112885b0186348c06589eb0596032436586af09ae06f411486111495032642d83170596032c36780bd090637bc2f683c50f161e8a061c22513d6388433985df0402030c67f80c90d962f1c35740c990b60c745e880bd1f720b4c42883710f2a1e8a061c6731c4203242ef8201044a0b7442d818d067e39d458d895504320c840468fb10542030c1fd8369071e37fc05e885305a60f143ca83068193089442d80c9138e03e416e8f9d0d9e375c1ba86cb0d5e0a146218b3e86eb3d1c05e40c9844a27ac68085a905b60b747ce8faf084a2be417b83430d7a1abc09984d71eb603245a342dd86ea0b743f3822510b6271c6d88e210ce630c446942dd85ba33fc1e1833f0d7a08941ba8db10d9e214c72c838f05f21b2c27c86af1f7630ba1e1c22510b638841ba89c71b6227ac48c889911ba348c33981cf062e03e43ca87e716c21a84289437585ba33fc367822513d619fc340885b1232226446e8a690a4e0a64188833f12aa348c0e782cb1f5e1e2c3ca8c5301ea1cac39a885714de1ff455786eb19621ca41c38ca285bb1b3c1eb855d154208963c782dd044a3e746cb852d0d6e0d2c38242258cea0dd433a83c312a60b743c789ef145e14ac6918225106633fa1e1c2dd069a1dd433a8375938a13a433a878f13de3ebc78c84cb0bfa2d940f28d0083530f0c0d48d5a85bb19d43c789ef0cf219ec3fa8d2305ba1fe45378c5f0c7e1a54369855f18ae3e3a16ec6750f1e27bc3fa8d2305ba19e433d83751f3a3c64065893b05960c5c7b3851b07120e1c31e8f8e8a3706f45d880fd13a10dd61ba8675103e254a1bac7f51a460b7433a878f13de245444a88d90cf219ec710867306ea27147d78581104218fc42985dd0fce146a3fac2dd0fea33fc33a878f13de38843398c9b103e254c43388ef13a20aa45e685dd03ee10442848a2090cf19d416e87f519fe207c4a987fb0fce219c1ba89c50b022acc72c89d1184a0aa2433c675122a19ec46c86790f1e27bc16e87f519fe0cfc40f895318ae1cd43fc8a6f0d7a0b6c44a8f9d1e3214c463580c90179207e3058fae8feb19d43c789ef07ae1c143fa89530d6e3a9452d8c7f138a1edc09987fd19362f623fac78f07ae1c1433a89ef16ce348c0338f9d193e2ac23c7c6c30f1e19d4536478f8d861abc33a8e210ce61bec0c1888f14fa0c441a58d2312a60b7416587f51f3a1e3c4e28bdf00862ccc680478f89ae16243c747f58df6060c1a58a7d0d861abc64f8c0f138a13743c7c6c517c11c4e36289828e17162459e46d98afa3aca357c9d30cea2742319c54b15f505c6296817101b204922f6c37716b10bc626588ee8267149c36782f11d1217b474b8675026631222f6c5270bd9)) (q (ReplayFast.packedGroup 6 0x149c29587fb120223a43a88a8883a7042c47880a51242025c04e86b7174e1a6c47c85cb070210641f487b30f92117a061c0a512421dcc3bb8a6f03c61ff447a81330d962e9c48484fd11f100c669f803112420294133403183a60e5c478805300ea0154039805100e23e3c04b8099083600c447c83150886030c37f8cfb193e23a448080cb0ab6046c55286d28187074c029807500aa01cc02880711f1e026c04e8919008a1a644128a6f0b82030c19844438886014c02a807100e601d4028825384a63e32221c90511e2074c029807500aa01cc02880711f1e106c01888f9088624041a988e9062a087c04b80991672080407c850e8887156c58e8ef880630e04193803107d1106e03a807300e20154028862d0b9a106a1cbc1d31a7a24741cb82fb05fa0c4419f834506d223e447483e908de1ed4490882904d2110c48c446f9a7a24740e980a50d8a198448c88f511f2110c199882d0e420edc77543979a7a24740e983970886246405282691241110e029807500aa01cc02880711f1e1a4c0228442872f0e5c47480bf012e026441387510642046a221c09b013a1a64316862f0b9a24321cbcd3d123a0d140ad826686c3182c48c413398ce3be42c081331209074e0e98d3e866323d4171c6cb1211074e360892103a609a4133c267123109c65378c2e84cf182c47e42538c0a23f20ffc6c911e9074632481d10ecd074e478821f0d9220bc47a41d18d121b1c315848b16aa1efa0c8c33b15a9056606f8b44815f0d2437f82c514ae2d9c12281d303fd01f621f80f9062e195c3f18b6117f233ac77b84431e3d01de0c88aa914de0ddc36b807706320b8a03bca6f11960ddc36b8487015e09c401485c10f420b3438a872d0e621d7c3b58781105e087c1cb87ef00ee056403e800703920d6c1b083c9026d01f60578a6f119609c41bb86d7090e170401487310f021cb43b587150ebe1e8416681e91652094c05a813700fa062433a4077800201dc00181e9147e2ca47f8419194de078c46583770dae121c05780290b820b3446f853718be34841cb87ef015e00a453788cb06ee1b5c24382710b821c543af81e30f420b6c1ab8c1f016a04dc0c88bc082b302bc53788cb04e20ddc36b84870052170429c846e815f17040ac8a6f06ee1b5c465848715520b34175802703a216ec0b18267144602bc3d087ef078a1864769426794de0b343d085c2815f2aa4166837705d629bc36b816311962dac2e087a109d602bc1988267198e0d840c4853b026e1d743a28478866302bc2758163090e009c38a874708f1074655482cd06ee0bac53786d702c6009c5b581d109d602bc1988479862e0342198ca6f06ee1b5c46584870b821e8416687410e8e1d6438a8267198e0d841e4853b026d074655482cd06ee0bac53786d702c6232c243802716d6078c2e087ef03a20cc406088e113be16b477841d1859a29bc46580130c1e2aa41bb82eb16d6078c16d81d11c3a277a0e8ca6f06ee1b5c0b188cb090e009c2e087a1059a34bc68f87150e621d7c3a387810ade094c2a885b082b3078c2e087a1155229bc1bb82cd11961b5c625863f090e074427481590a6e155c23c8b6b05d6009c38a87310e8e1e042b7833111bd11e60ac87a114de0ddc625863f0dae232c24385c10aae00a439887810cc614ec3b682cd0fde348428d415985b6218c23c869514de232c31d83770dae18fc62587a102b111e653781e3119618b431d83770dae074427484870c7e312c2e087a115520b3444e89df0b9a076c5b582eb02c61c5439887470f0211e20e8ca6f0b82078c389889d13762a6c3bc87591abe17bc1bb86d711961e8455482cd1a421abc0e882ea8e2717bc53788cb0c7618fc1bb8c4b0dae1e8434a8d2102b31abc0ac8c470cc607243a7877c8d5f00a453788cb0c760ddc36b84870c7e312c2e087a1059a1c5439883970ebe1db43c087ef03d2198c05a81c91c9d16c65378d5f06ee1b5c46587a1059a13ac06287ef026e06242d8469594de0ddc36b88cb090e18fc62585c10f422aa41668b6b05d60cc401381630e2a1cc43af87470f0215bc0e8c4eb018a1fbc2d883c7079207447ff45b19da61c642d881d08bdf29bc1bb81e30dae232c243863f189617043d08aa9059a14dc4358557106e220446287150e621cb43a387811a4214e45b582eb066215ba29cca6f06ee1b5c2ab88cb090e17043d082cd0a7217ba33accc91da5198e1bb82cd06ba311c1468cc88bdf0e5c3f745c591c2227450145398a761ef40e48c46872f09c46a0851a852f12ec1cb41e394de232c31681e3195e14e40f18a6f06ee1b5c2a488cb0c5a0a5c55482cd16d60bac05f82db0a0613fc218852d094a1bfc2f982c5105d078e53783770dae232c2438c5f0a721a4c2e087a1059a004c30781e3111a288c2e1c3c5198d078e53788cb0026183c1bb86d7090e317c51f8539052e06bc2e08d2f0b8622244c787310e2a1e043a385c503b6078c34a894c8b8b13a43d08aa906ee0b345b5847905d5170e53788cb0d8e004a29cc5c10f422aa4537837711961b5c24385391c7634bc594885b113228fc2b087310e2a1e043af8c1f078a0c5c7698a2919d233242d8c07d026d169e363855d808a282229cc6cf052e14e441782991ec114e61bb8a6f119618b455485cd03b62dac29c831710b514e614b83771552) (ReplayFast.packedGroup 6 0x1b0c466407580ea04ce02f88d10266149c29588ad11822394462800111aa17f446e86ff04d222f403388b48267017c00088d50266237437f88bd178e23340d788b10d8e05320d7c05f11a2181446041338d2604cc11988b08267017c2ff88d081870f5c382405f8002235406188e5014a017c46e81d3116101d637d8074818706bc46680c3062207fc45a82cb0bca1e6455187fd02661adc11488dd05e22302114c6ff00e907fe06183431162000446a810b11ba074e30588c0835f030c00088d503a60cfc0d78d6883a71b0c47280c3062222d42f2879303c603f20d7c10b0d8e0112099c0c3062200ec01b80390a4e14ac35a88c5115a227c08c80cb036622d453388bc818700ec01c88c10186233436588b9026622d459b87970f9603ea099ca690186233436588b90eea22b446280cb059a00ec01b8039062e227a061c775115a29a446288c1006e00e406187dd0fc21f2c3ab80fb116a032c18b811681f7000446a8037007a042c46e860b099622c46c6845e8187152c26b800111aa34ec27688b50832042c5e6809791ba001630588b0800300044648097000a327c462803b006e00e435c86b711820c4429585f9115a22c45b388b5013b0b2c7b5409b8c02230204cc1f706760b1473a8245047a02646cf8f51009a047c55e409983ee0e8c4394005800a025a03dc3bf1aa5003646e86071181001604d800d000a01ec37f811d11ba02f433b86ed0afa1b2c466407b807600f408e80bd00f61d5436488d880f722c445a88bd064e20443cd85e4801b003447280a50df61b1446e88bd18fa22e2006c5d5001a23340f38407115a0004464803b007200f45348311067e22f41df830d0f2e1e5440787b30eaa359446c86c9017900362be800c80eb2f1c45e400d95722f0c46e88d90dfe1b2445e8b891171001600088c90baa001443488b4800b000446482c911ca175400288c503ce23342a8800d117a1bfc55d88dc801b0b244728039170d001616488e50072149c53482df0622179445e82cb170e1e4c1c0854915520b1a001c5e51169000604b803d007601d446684dd0072162428a87e9101e1d543f287eb14de01ec00280030002217455c88dd014a23942a7853d0a7e026461786d70c8619040ab800c813301d446684dd007200f42c485150fd2203c55c88dd014a239401d87550fca1fac537885d0131026e46885eb11810266018854f185e1b5c29e853f04e611f40ab8a2280eb01d404bc8e10bea230203ac0750fda1e6c01d8039166e03f203cc52d0f86296c45e40758b0200e401e851280e714fc1ac86f080e300c43f18cf301f61514378829506062c6202ac9d3014a2752029cde309621a9a028c5cf08222882012c031004a00dc509403180f2247404b80991212079c04e890500e201cc029807500a2015436d803111da2d2433986771232087406140998136248404e890500e201cc029807500a2015404b86db0132153c28888fc8187296c47c409d812e01e448e803111da04cc1888343069a23c4474809d124215b40f381d31211027601888ed00f22474099834311e20b2c1a688e90622027447c838101861ecc3d8878b14de0b9c58380bf1202103c5fe413380f22474534809d11f2025c03c891d006223b448081e71212152c47e81331df224343fd87f905921f6c5378921045221ac58480bf06d213dc478413380e201cc029807500a2015404b85eb0db5027601888ed00f2247404e882b12310276038807300a601d40288055012e1b6c2f888fc812f00c44768079123a094c482809711e215fc48c858115262d6c48a83c503fd025e12989050136248401888ed00f2247404b8099035e23e41a4809d1eea1af4474813301f20c5c47387fa813b094c4828901013a24243658ac111e902761298905013a162448d86ed0ff619cc3f38c31189906be12989050136248403c891d01320efc1898d5b0f6206bc47a8a8b05c5094e04d8921006223b403c891d04a623e41a48a691202099c099852b0ff61fe447488fd0f1629bc59a862d105624642fe890d060a17343ec88f084cf01e448e803111da094c16f88f884a7026c490803111da01e448e809904a6290c47882cb077e0c4c06183810f6606643c585490ab60b1c480425387ae248403c891d006223b4295852711d224040ac806711e1026e01888ed00f2247403a807300e201540288053014a246404d818311f21b1447a83b9152624141648f8d0bfa23f204dc03111da01e448e809b012e02641888343069a0d2447888e911f20efc16583e70f661d443ca8849120a15b47bd890080f3099c10082530d6601e441d857d0cae242464a86cb11e90bfe1d5850308620eb417e426791fa01e42fa89110bbe19cc504857d066101e603c825384a60c7c47c425384ce00c44768253123217ec48681f706222cb2129c25304cf0c64478425384a60c944744253806223b447e826704221804129890d03ee0bfa133c8fd00d6094e01888ed0c022434334830484571b0402241d3812e026448084d70a9610ea061c38107d100c6038807300a601d4028805500621b6c2fc88fc8063014c02a807100e601d4028825311fa0d8469e891d045600c40ed810b11e2030c0e9422b821623c418883270d721bfc47c41d3821623c4052892111fa087c04d8097013208ac10085df1672178c21c81d30266))) (q (q (ReplayFast.packedGroup 6 0x13f627e8e830b8113f625e822b13ae2224111843a897b3dd411589d707ea146c4b243f592660c741eb81c111120b2c20d89bf0a4e1dfc1fa422b8d8a02f45ae8227814a08aa040c0810b22273c1138591139e12f4040898f13ae1ae42e18965068613f22f2c0bd0ba72b442e2c6c913a1170e4998889083610ec4df8c9f04451646040898f0b22170652d89be8b2302044c783bf0d62170402a86c10b2117060408c9f1362268435c84bd1266263c4eb806712ca09a41a185bf93a616c6305894c897b16c425e89ce8b6338944a68081131e0efc444820b044e275c2378ad912c9089e4c786b1044e015225ec6b70a5612f2040c6b10b6202044e745b193aa29f427ec4fd134102064ea8a7d14ce047405e86c514fa299c35c834b126625940408c9f137e303c59c85ad84023224622408193ae29f453386b906220d2c4b282cb126622244d890270446245c7b383f307120e1c3648fc3144227440e281db01022e4c1ac878b03fe214c00c4591941e27422c7caf50b99000e32c800288cb093412584648adf2dbc66f4557878a02f229dd03119bd04565fe8a87017e045466f43458a5a0d1416e446b8a7611aa2aac5970ea50d7e036835e8a8b021c27f4543812202347e2426d84da27322a0c0f90f4a2aca29dc7cd04c913ce2268c8485f703941a081f705f509267c285f3049213420f5c43103d509ee13d84f28a7301a432e827710e5146e0fb8a4306862f3427c82fa8a2b1b144bd451192be232c4ba450d8d8e0d56022835483d7196c2e9419183d606421f5cb0b06a10d964f6831912d50d4600986d2846b049c092823506a10d5628689ec85ff18e431b81fe853b2bac5ad425b98323cd44ab41d9889e11340ec8087053a07c42e741d9889e11340ec8a1b169a066c44941d9889e07c439181d905fa0bfc1f5808d033e068c60e83651bbe147c288852904b619541aa425b80d2096c31485cc853b021c27c81d9033e068c28f41d9802a027c14e81d88a2301bc0fc82fd05021942287c1f11a15017e3fd805e843b273c4d08b490ce6087427ec5f912990a16142825289ef0dfc7e6426784ce07fa275c23303fd01f6022883880e3272c4d6893f108625c2000c00100e100c6018807c89a700c42e244ab8062288a004c001006200220e7c0010062073a232c03100021192245c0310002287223cc03100021642237c0010062134a22fc00100622942051c00101450a46000803105210fd6000803107e9110e01880010a8500be0008031005d02160188001010910ee00080310b7d0776000803103b9106e01880010f710ace01882b2881f00c40008d8488170004018854087d300c40008554875b00c45f743a3800200c4491439780021ef20aec00102b90d8e0008a2686c3000468e43598002336a1a6c03119950786018800103c10cc6000803118e90c9e000840a85db000401882ec8607000469c42f1800200c463b42e380021c32142c0010e21099e000870884cb00040188a0084a700040188738846700c40008734845300040188716842f0004018872e80bb00c402e420d80621cb2102c031142107fe018872883a700c410241af806200043954131800200c40984187806208320c1cbc1017905363348650826700c4000888512c6252c4c68a51139503ee018800112be26b443e894714a22622059c0310002259c7d1888d1322253c2c789e081631a14369409d9f9e32fc4a7409b89ba1c2a04bc2d31309020e0dc8105024d01fe01880010f420b4c5048bc1078a2fb46b98569095a31dc03f80b301621e043f78c1f06c60994693407b8346236a03cc0d705f1017e000829517ea1bca01cc031150a00e201dc35b06c6055c0c340399af62fba01bc4d70a96293a006c28506022a2a002c1bb07f5000e37e85b3074e17cc37482c310f5000600088e1000622f400288ad066e1acc41d8657007600e403d4003801a00dc001883a806f0004470800516ae22b2006c00111c2026c4684005801a0004470803b007220ec32b800500f622f2002c83b1182001446880038cae000a002c0010c022382001c03900762cdc45c8005116200dc6128002801b0004470800d000a22c400088e111821acc30088d100be0c7c45e405f8002238418c88b5007b07dc50a4037800a22c400088e1007600e459b83191172309445a40058002238430688c0800323040008037007a22b47ba8004807b017c464858100be23240008039007a144c3f487cb00f222d42fe80fb11a101e601e805f119200ec622400180be232401b800111aa237405288e5007600f42c08079115a09a462288b4806f231401b88d1084a017c46480390bfa237405288e5040e405c3eb4037806e22b404b88bd069628c446e84cb0105025e02f8a5b1191020e462805f1192060c472855b095501d61a28ad902161b9c382403780be043c01b8311042d00de03a88bd021e231402f88c9006e22d419f821680eb043c026805f1192231400088d507ae01d44688037116a042c5cf8096806f135401b80390196045c3a687e30f5d01d602f88c9118a135400088d5006e00e42128083019622d430288b10afe17f446e405f80be23444608133035e05344568075007600dc01c8b67116a327c252809d118906be03a8a7d1182017c09988d0829b01d4460805f11a214ac35d81338c0a22c203ac13300ea) (ReplayFast.packedGroup 6 0x15426b804313c227a44d682cb204e3dc2111c043043e36e2110cbc71335082e383899a81d303a44d6804313c2082c2fe89f28417010c4f08b6903cb18144ac4071808627840388c6f12b105c620581fe80e305c4415807083c712841198c4e80e301c407485271e7d05c61108223139501c67ba807082171bb4364835480e32564641804380e2010c79f40718086042c4f48f5510561bfc51989590d720d2c038410b82e2256408580550086272c0f18a33156e1a444b88b39055e24fc100854083c726b410581718216015402189cb135a20ac4f98171050e0d4c28d893f12e22acc18b80f90fda109c3cd867305262d820b8c7fb0fce3134619842682171b2c71a804383ca09fc4ac82bf02162b744b88171127e0cb40f18ba70dfe0fcc2938517059628844de81db0fe2010c2ef89d70ce636920f1c1e5057e042c0b8893f12e20b7c120899b03c626f216fc1e5133605c449f82bf021625c402a838b05be26f48138ae685bf05c4120c52701d105c60f282bf04fe14ac5d3899b02e22f1c02a417187e614ac5d38add0216013c12088b71f6a01040b88fc2857f09fc159c959135a17e44f4427f83ca3a0c415827f01d2149c0f388e284ff07944158e83021603a42938f4f0d96238a0f2c1e50d9638b4358850d0ddd07964d689f304420794741893f137a015414388e30ff629f413f87db1a7625c20f2c9f303ca26b214dc6cb0b4e02f2143d02707162e42110c9ad0a4e1b8c16f820a843b1b24365804507161bb2105c9f303cb182c4ac41e38d963d2c05e41478536401207ecced03fd01d60408147146601d407e4147981e01d470d80810b1a20ac6d886cb197602f207ecc0f0aba03f2061c77b04c9020660780811db61b3c38286cb017a030c1348b7703c61e4c6cd8a591411030e06186cb017a3b6c0f38f75028e2ddc0f187b10b0237c20a3c0c303ce3dd436580bd1db6013471f86c71c360bdc5ae40c38d9602f476d83b901021b3c3828ee7023a09a40f38db3080e302c37787950f661b1c33e8e768103020460780c31db60efc0a38b7704d238620a3c14705b616320a3c1470d6e38942984147981e3b6c11080bd0772030c30786b90dde2b4433982f71b6616cc2ee8c81028d030e040860f008a088405e8b5d1db502062c089c500eb1b1c6074053858a014c2ee405580aa01d46fc405593421ac4040820b00a9020606190270101030e0618f751265030e061810f010215240f2821d137e090e543856f17f908760f2850719ea087443f41e583ca25941a18a69137e15fc111cb49061a01120f2c075021e0b6c11189cf03ca26fc52d898f0692303c02685ad0485088e0f289bf044607944df8889014a1bfc4eb841b131d079604085490ada149c5fe89d7017e222435e83490876263a040c1e513620204061cc9f0d7226fc1a48cf481030a1c4b281e51362020405286ff13ae263c1c08b0910b21c847ba893303822f5a040c1e5136202044eb856d056502060f289b10102215c3fe89d30186263c1a489a114d2303c5c840c38d9e030a143c1e513620d0c5348b67137e0a1c37f8cf4850f26fc5b3828713ae0ace36286fb017a303c63d428793a626842658075139a18ec58e8b648447148c4e941e580ea27340f2893304462684212828713ae13a435d852b137e2db46ce8a5b0145088e4d0828713ae088c4e986ff131e0acc4e7857f12ca2c2442987db03ca24cc03a89cd084a3674276852b0d56376a159c075139a17ac4d0428783ca24cc03a89cd0d6201544d084251d0636746078aaa844701d447589cc83cb26840f2896500ea273410589d30afe17ac4e7420b80ea2cc20f2c0cb00ea273435889a117ce29143fc820b131e07944eb8a4900a9082e03a89cd019626845f38fa913ae07963ed8853010220ac584898e810301d44e68be913a501d615f86c9041601d44c782bf07ea30944b281e51d06088c49980810dfe274c4d084cb043e1bec81389b113ae22244e880450c621a9442988550fb61e2c3ca882909ea2d6434c82cb062e10841c48387050e0aca15fc08100ea263c17481e507ea09fe19f86ff0df607dc741804d048a39ec15f8bcd060a09fc33643f5810201d44c789a10dfe16fa0f2c08100ea263c60789bf0df6082c81389b10dfe274c4eb89a103ca2e42174c0bd05d22b044df42e992ca02f4432808100ea263c37d89d70416409c5dc88530f1626c474182e8861b1b24115cac10179082e0408075131e1bfc1058527137e274c56080bd169e1712105c08100ea263c37f89a113a60b7c2d8407587ae222411589d707ea274c0e08075021625942378a590ddd01d61868075129a08ac4eb89cf0b8228bc10543f587ae020411586930e090c3611589d707ae02043828479061a042c1fa8964861b11e41868932841725941eb88890382082c237430d939e0f5c0e08cf5137e149c03a894d04160ccc25e8795101a302c18680bd01e21b2429089d108721d5225ec075129a0ccc11589d70f6635942f2447992660f5c040822b0e0a26c481389d700ce259406f89cf0456275c03a894d06660df405e83d70382174a03ac3d7097a327427e8965068607dc03a804d173e037c721407589fa25940fb84bd1362268411589d707ae02044448e8300ea26fc5b689cf0e0a303c21f8b0d152634a42518bd50fce0f044e8863908f1)) (q (ReplayFast.packedGroup 6 0x29bc01e896502aa317c44489d1002e2ba41028c57024616141324155807a259401d89d700aa27540f086b3107a01dc1634123907a29bc0d786ec807700ec5e08514807700ec01e8154807701544ea803d12ca048c359883b0cae20f43d085850b0e0b2c362897b105e0f1464a8bed1ae6087c13282530eb61dc40e6803a8247048c4eb86c512f6048c4eb86c1196e2742091c03d12ca071c4bd8077107a048a0e3c1c70b0e048c53c803d12ca20f45378c5f111207f413286c913a2005c5748204838f048c41d89a114f200f44b2883d14de317c42287fd0cae2aa40f08889052a32c415782cb04ca071c10241fd87962afa0c3c38f05fa0be419d81fc807b061c01e89d285bf18e41bc8ac8807b00f402a89d5134201343068601129a273419d82c5173100f602a89d513421834300894d007a2732091c1e102450b1e364897a80230e0423782cb00210afe1658d72855f01540df89d4854701dc526429f879e166a149c63d09d50a1e0a0824084ff29fc2a2427380aa32e20f0c05513aa0784191894c83c301540aa89d503c2273418f8325131e24cc4d081f700aa27543038a1513a5078602a89d50c0226820aac05513aa0c644b2403386d60b341ab805513aa0cac1eb8b8516ba2e2454c80ef07c60f84019848b0e82055441e8aa90f420b9c0f08df3036206cc5b8415580aa2b7c4ea40ef86d60b343d987b10f161e84173835b1be60a3c0c580ab02aa03ba091c0550d66275200cc05513aa048c2b18a8312f600642e241238dba214a06ac34701aa048a136c66b0b99090610e8366844720d42ef421d853e0962107c33b1635079634486a283af2a740ab805e831b1fec4298bf50b3a1b4c36b830309020eb20c3c05513aa181c4d04181863e0efc2548ace82bf0b2c6814159868e31420abc8450ffa26a209bc3fb0d3a0ffa094c025005a04dc0ab857900ea147c12180f10251055e5678024826f079c70940178abe005a012c989132600b44c580250a4e263421f80750a5a24ac77b892b132621e416d87ed0f361a0c37684a5059615a462284410bae061c2708b82804b00944c98031931217e44a24025931200b44c5899310f20b6c7ba892b094a0b2c09b85490abe158412184ff00ea263405f843f006203e46228a170f0e1d3410783cd058e045c1c38683004904de0ab8055005a262c1658989026e3dd4495899305b6129443c815900ea263445f843f006231143648a17109a1fdc1078995079a1b5c574815c82b31b2c13741578afa22fc3648ea6826f265c367802d1316264c3828523193e263207bc3bf08dd02a6054830881930114735407385960efc3114071924a20044a2406184da2702016c4e9005a015436580bd03ce156c03080df023a20ac45f8e811cfe0f140408853109a21643778e830f161e7c39084a503c223ea030c02d0536015201ac41900c100b6016803509ae156c038862d019101c62be82950dda1bc426b855b185e28dc42684a70f7614fc0c482650eb62f0427780ab02aa04d201ac57d09ae156c3eb87db0f76214c36986d704e614fc0ab853d08fa1bc4376829500e6062430984a7017a1b247c7402d805a015401a857d0ab62f0405e80710fb6214c364835080e315f45e080bd0dda156c3648f39180636fa01ac02d00aa15f426b80710ab6175407b80350d2604dc429884d0f7614f462b8bc1179e1bc414a83a3094e186c12987d30f8e110a09bc6ff0da60d44316882b0d12338c34f82a3095e08640eb862a806b03dc2ea857d09ae156c07486ed052a183c09b80350c661f5c62b83a2806b156c36b86d304e619e401a873b12ce315c62f8f8c826f15f427482950dda1bc42ad80f70baa135c429884d10ae1f6c3dd87fd0c6614fc5c886790312268c4af82530bfe18ec165815f0f8a251c4878e830b5610a463940f78afa13a406f80e90de21b242ab40e9808a1bb2016c4e903ce1b2c05e802d01be169a057c075178100b603886cb017a02bc07480f7005a214c3c58bc10bda01d442d844b0bfa24b207bc6cb1e5602f2074c95f0bfa0474415896c815f13a436580bd178201d40578967023a00b4429878b1d0612da057c6cb03ce037c3638dd880e31b3c274855b015e01540f386cb00e202f4590885914de2a4c39080f701d226444e082d311ee24d42958aaf06360c4c4a7815912cd03de3658b21017a079c3678989133e0b4c47b892d0a562abc18d8313128e05644af40e98ab602bc02a807110ae1ff4426879f10a61f6c3658b21017a17f4212841d1cd6315427684f50d5a136c074837106ba0d6c0aa828f01df04dc3ad826481d313a405780550d962c8437880811cd6156c038884d0f3e214c3c580bd03ce265c06f8e7f023a25740f08e8311e502be2ad84d70afa3abc5478c030fae29143ed87bb0ff2214c29f859f0da61b5c0c082730de20a541ed887902b901c627486d703ce1b2c73f80df1e45010e07b829504c900fe02189e1135a07944d6807100862784074804d01de015447180af007e27ca077c07100861b1c07740e981d214ac03889cb008626f44d689e10b6a228c64b89d70d9608aa074c0e9031a241c4ac418d831a1b2c02a822101d20d2c35f821d031900fe01f89bc831b088c10f818c8447088c038804312e2037c75c403fa04e00fc1434223844625641208a4312e1090603889bd03ce) (q (ReplayFast.packedGroup 6 0x140445486c917ba0534022804f14e62e2a027c01b085e149c454850117ba1b2c3628d37003e1b240468c1d00b228940ce804e80b3023436588a90d8a14043648209009f15d41af816b04b2174417a83668037008402c801b080e013c084808f0342114c68c404f8a4e39b200dc0590a4e008400d902d19be14ec084401b80b2006c0f782550d96149c0108f750436024404684530b2e147200dc01b0a4e01bc218816b0b95006e02c86cb00321b1401f80210036149c4548cdf0a7604247ba8a2d01c6013c27f81750aaa04b4188834b1f5a0d9c0ea80ad016f18b42e640ad8042149c36480ad098e0092056ca47179d016600d852700421b2402c8e49169a140427f80ad00d215ac0bd8555012209641b383d3193e0fbc53440ad80b2392436585270d8a11a2030ca470b15016629380211cd9006e2938021003602e405d86e0803702b4365814f00360674512402181be008407480590c5a018405b85cb0b9a10c4217885f01f6149c0998367021a3f742b98a3d09fd0436030802101d2016431680b701be173442f85cb085e03ec09983670d8a1b2c0a0810c82670bbc60e8a1a821b149c05c846881f7163c59c8543043102de02c86c9016d0186364805900c202de009803f014a0114059c6c301532f3c00c406180b218b4074802101be172c2e68431085e0f0c13e81fb07220e742c7815517f9016636486cb003202a4052802101be018402780e9016e02cc29382ef044a22dc0208103052e165c0cb819d100a016443940b381be018401080e9016e02cc27d842f0032029401f804f1672150c100814704321fc42c788730d361774228808f1f5a043415f880502d205cc1b340b78032029401f806101be16cc074802106a61bfc5188391193e303c1888b390402051c655842f0a8608640e280b7124e258c7e48c2e816f1ac4165871f0a9e30bc1388bcf109a1bc43c987f918b21eec1da83cd083a0d9c129812f072e14fa030c061030102ce1ec83dc80c303ec16c80a5007e0ba4369885301660f5c03040b381d2008406f86c9069e16dc0598a6905960abc099406181f61b2416c80a5007e0ba436988570ffa214c3f385370d26008406f857d179e315c14a867305ee1bfc64f8061016e23bc5a584c105861a7c33784770c0a078a17bc0e905b2029401f8bcf0afa03ec174802101be1b241a785b7132a29a416580eb026503ee07482d9014a0ba401080df06a602cc5e389450c0a03ea174c2d9014a153c01f42d983020a2e36480a881d3037c36480e9067e28c402286cb0dda29a460740e981d20606365801881d31b1401f8269051502de4928ab31295008636480df00421b1401f8a430a4e01d42bf80e880fb1b2401f807501d1008606f8021069229a43648fa9007e01d441580e8804301f40c080df193e149c38280b70b662b74365849f1156008421787ab058e084c0f68d750bbd0b1e06e813a8303037c7ba807d007e02042528eef1d1a020406f8f750d921ac4165871f03023a640e786ec83031e543f381810402178c21c86cb189a006215fcc2f01020afa157c7e7055d0afe4298795094a1bc40c082cb1d6d0abe26e8ab30fa616a449c407d81be15b436486c3014a01f206fc0df052300b4362803e85171b2436c40df84ce1b2c00c873712920a2c4ce829101be18144d98a3107e20f92148c6c9008a30f2145c6cb0d9226dc14580df13720dd45ad428b933a1cdc4a484b90c0a26ca139ca8b135d09ae4c5896106262c8c27b807f17ae03443a180fe84cf262c130c6cb03832f1c00c418196820c2c7c8898c82d712641454165814a37520b0cf390ddd05560bd83b2815b05ac0b78bfc815315f4074405990be3b0c1b3405581a20baa01dc0bd130900ce233846304cd006602a89d50076263c00c89650066275c58a805513aa00ec4c7801912ca00cc4eb8381030100ce0198514803300ec0e0803b131e364400c893300661bc43778a99015201644eb40a98076263c0d9805513aa0cdc44486b314ea2294422884707061ff439083e70512103c6c98c3e80b300ec4c781b300aa275419b82db0d9e1acc422884715461ff439083e707c60a24245826b0f061ea43e8838d00b205840b285a50d2e2bcc2664019806625ec362801880ff02b4054401980aa275401d898f063e070416d888913ae09844d8902713f22ecc452801902ae35f403f86d707062b3c54c815484c300ec0e086f9006625ec6c5886f092a2e3c01e827312990556148840f13f612aa03fc9d7204e055436b403380aa275401d898f063e00cc01d898f00aa27541dc86b3107a20ec422884702ae195c3fe872116ba2e24549807f000d07361dc836307be1d6c102826105b101fe01d898f077222240d98ae107ce16941b6836f0916111c0ff400795320b4c03f800705e100ce0e689d70076263c1dc86f10076263c02a89d503c20dbc1b68549006625941dc8889181e161c2c285990d6621144238aa30e422d741f38289091609943a08783069a26c46c5893301a61b044e889a1141e3c520f0c3b909522e220e6c03b131e0ee402a89d503c2071e1b88a750de10556087805513aa26c401d898f1112078462486b307060e1441e8a4514de1b4c320820d0e8a30242768f0509e900f60728de6807700f44b2805513aa0784359883b0cae0afc02a803b13ae27540f086b3107a) (ReplayFast.packedGroup 6 0x14dc2cb427d8a6e15c213ac53708e9006671e801881db03b400c414382860062137c567003109ae2b58018827f04fc00c414982920062134c46d0031099e2ca801884b7164c00c42598d86006212ac6ad08850946048851684870c7440041a9865206a211fccb501bd003e294800e84773ad406f42378676329a11aced7019508ae70e80a4844f3b5405d42259da200ea10dc449021908662088da88413151c00c42038d461a7c15e80f48037006c6a541fb803608d20f7c01b06c9079e00d89f68383006c12d41ab803636b20cbc01b0539025e00d80968307006c613417b8036134a0bac01b0b7105ce00d8e5082d7006c7fb4169803640320b2c01b1fe5057e00d8fd082b7006c758415580363afa0a7c01b0e7d04ce00d8b50825b006c70a41298036374a08bc01b15d5045600d852e8223006c4ab410d80362272084c01b133103f600d89ec81f7006c4f840f980361c0207ac01b0e05037e00d89f48197006c4d540c9803614ca061c01b139102f600d85348177006c4dd40af803625ba056c01b127902a600d89e6814b006c4ef4081847e0d1c0264075959e01ce2be80618d8e006202cc01b1d8100fe0438e4d0a8900960128d8a807b006c66a9007133100c60098c2e805b08a4411402590de125401e8b1f1b0e2e3c5e440218bea257a00dc01b0306008400d80bd0afa169c00c4023874a0eac24140218042009401183bd014a01ca012c023004200c40108023067e006c05e802502b6079c52f8bc0804b006c14d86708047008400d80bd00b2006c05e803f015e006c05e803f004a00b44b080770ff21e4c16680231bc2018474182b7125e169418b8bed02220a82030c025007e00b40304023804a029401f802d12c2008451880210036008c05e402580ea00840128fa900e501d600d80bd01021b3c00d80bd023a00842938ba7053101ce01f80750159018600d8e0c80b33ea408e4031805a223c01f4023869220ba010c023004201844c640218062006c05e836b00421ecc429823b16a62e242cc86d700321b0c01f402180620c4c00d80bd06d60edc0118061015a15f42c28021126202ec5eb4021815a161c2c28061003602f41db879500620c4c010891f06d61e2c173807f021e0bc45ae403180423a34011c0730046175402c80c2804701cc02c80210046079c0188e830559008e01180730042006c05e8b21015200fc1648e83094a3d7c06480df10f225744c4892b084a032c07a87d70f0e33f42788b59100615641ac837301f903d600d80bd0cae03a65048a591929037e054803f00b20b245e381ab003103264b0898b133a400c49787b703662b3c5a987fd1a9202ee0778b5c8153006c05e8b2100e6141c010891f005a39fc4b0898b11020c4c03b81dd0f261ec42b4826a80e701640394081807e15b408e4073804615b43714071887e13745c14059803602f4010811d014a00fc016801b017a008402c8961131601dc1dc87b120062e24040852b00e5016600d80a5007e09bc0544023804a008602c8021068602ec0118a690185008e05d802100b2006c05e80a5057200fc0f3802d1456262a010c071007e0164064802100ea008c00d8e6e8193008c00d80c8817703a4038c0bb0047006c05e80590046079c00c807101be029401f9027005a262c4978371036615f45d040df80b2008c061c1e701be0062011c6c101d2030c00d807100b229ac1a180211642341436380230031030e01f8705018629a4074c03f015301d405440c3803601641a18021018501c600d8059150201c206fc57d00361bd2061c075117d0306361807080b30164113801b1cd502ee05286c30db2006205cc62108ca187a056c01b0305016602c829b003601c650c8018804700fc2a787ff003602f4387807100462a0a054c01b117d018600d822a80b309a401f403192a2264c18d801b017a397401089e5056200c454b8ac512d228bc49b4031803602f416986e503ce0702010c0a5007e00b400d80bd0042262c4a481e7136a31247424021814a00fc01284070042264c4a8893703660ccc00d80bd18e20df43d985490ea20452012c01b1251008600d80bd004200943ff4021803602f40108025880e0472010c01b017a0b4c29383c5155e29bc12185490062029401f801b150602f200fc0770f25006e364802100361b1401f8075046e016416c86ff00361b1401f807500c200b400f80210d9200944a88953129221b463c8947124a3bdc3f3807c804b016416c86ff00361b1401f8075005a018401086c9062a00944f18891136a31e44d28937009203e403e87510fce045c469832f018210f43ca831505962d8407a815f04060a1203ec1cf16910096362803f005a00942fc899c804b016416c86ff0d9231e4732806100421b244218f391691007e030801f0042006c362803f004a20ac03e406185b2008402c882b146611844b4405980360b64052803f00ea007c01086c91035013e0ea8274808b030c128401f8042006c1df801f02ca00fa00fc3d70042006c36480751d4d006e00d801f00422bba00fc01b0d92007c154828b0031007e0228021003e1b24293882b14860182022c01f0ada00fc2938021008a20ac7ba8128808b006c3648045055202a200fc2910e6e099a00dc6c5007e006c010802d1855006e00d801f085e013c1a28f751959013e293801b085e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c086862d0a92156c06f80790552072c08441d58ec2184437641c99eb61f5c30b8ca0835303dc4174199814a18b423b84c481ef03dc04780df02c703ec0cb80fc81ab06ec06a40f782be029402480f70c5a00cc05d802f01fa058c0cc80c309aa029431685cb0832072406f855b03523d6a0e4c29b0c6a1a2c65441a98c222d220ccc3c500762b741628181195215f45694081858a02040444163845e0b14052862d15ba1bbc3398fe481ef01240af80a50c5a0c14057810d0212058c0bc85df040208b407b872501bd058e316815f014a00cc024816302f319cc15c41638d46172c10c85dc82731a3410a82bb0bc21a8c10c85ca80930af409c86c502be02940178033009205e407e80bb015204e461280af0036037c2d7810d15a229e462b83cb045208cc13287cf05fe357c1c480cd10a621543c58cf90fa6205417583610392189209cc01b02e504ae1e3822902f61f3c731404f89ae0602024c0a902560442019c15f014a18b4019804901be023c027803b00ce04ce00d8a08825717e406540678076019c162808d15ba046e6548bfa80cf173401d839f0076019c046cac10185019e56e8ca900ce033c08e80dd058e1942027c04901be023c019815f014a00bc31680c70b6617341c8806701a22b7414f8ca901a6013c2e68fdd03aa3ed4037813d06cd013e06780dd011a0514027836681bb20d41018d0881a71e443d58c07050d034603385b3072203f408680c301a230943c882c50f56301c0578beb0282037403e824111261e541da83d101e209e4100830e81a3172c2e680d11bd640ac06740d181221a2c3f885de818f03f40638180808b0a3402240c7985202a2033c42f0b950126362815f01fa00cc052800301f632ec01d40338266057c052802f01fa043431686cf011e18e431b80f500661b442b0820d03fe1d1403380c7009202ba063c1090652032c0638caf05c9031e0d9878d15521ff43d88d4903522f5c1e0823280cf029403380af0d9e03d408484e9021a16cc2e685cb0be610bc13b824903da029c068843a806703f431b8639011e04240af80a509d200bc086862d0066019c05781551612214c3c580c7022216cc2e687ab0b96076c0f68151085e0bac05387330419031e084810d08bd00ce07e86370c72023c0af80a5005e18b401980678d9e03d4024c30503f100ce08481b3021a02bc0aa8329174206647b385870b0a0f0406384ea805f03f4017812b015a0ac4088803302120efc08483330366043414c803b0d8a04e406f863903320e1415681fe806700cc16d806709d204ac056802f02120ac4088833302be03f40868487055600ec1dc811b0092034a08dc3330366365463f8d6107c60dbc03c40d383661ecc3a8811b055a058c3a080d28557057c052803300ce00bc158862d0d8a037c07a808f03f317342d982aa827318dc05bc6c501bd019e09580ad005e0ac405d80b7015e047408480670272037a05bc02f016e023c099c13301bd02de0af80a5025602ec158802f021202b40d986ad0c5a02dc0fc85cb08320adc06f80f50ab63e1427684c115690ade36280968093012406540b782be02dc05242b1856200ca076c0ed11250ac60af80a50c5a0c12095c12b017600bc084815f014a18b404b82cb015e0bec07286c501be023c07a82b110de0162158c4311c060aae0fc8248825704ac06f802f026504ae155802f02121ab40af80fd021a18b4367808f0c7218dc2ad82b106ae0adc16782d11612214c42b87db0ffa36646c8812b083a0f0417642b78d9e03d405280af056e0af600d82b982b61bba15bc3051e5e2b746548f84856303d405281730ce6006c34f8add19510aae061802f14b6042214ec481090e1214155407980ba2074323402f812e0b2c057815f014a00bc19e838f0c5a143c03c83bb085a172a019c2cb015d00be04b818101fa057c05283d7012e00bc36280df0a9e18dc31c82cb015e0b5c16a82d30d5a0434316857d0ca2054401983ad0a7a1d2436b402f85960b5404b80ad07ae03f408680bb0d8a037c31c855b030215f40c687db005e032a0bcc01b179d059e2be818c82bf16ec0af829d02731b1401d412b85b6042408686ef1b222a6437882ad05621a040bc857d03fe1d6c1a6812b019a0dfc09c81670f610ac637786811b222a6413242af95a203f2095c109015e04343778a99055a1a040bc81ff02563b8a156cd9108161bba154c6fd1dc90a8637e8395053618d4374868b0fa90a762dd815f022e2f0212dc26704b6005214dc6fd182506560ca80fc85330d5c04b426d8bd6032a099c13304b108e656880a8845f2a4c06141fb835606c60ad86f0835b02bc0f38d76832b2f0c0544179836206b4275413382b62982095c133015d0496304850a811f03f431880fa80f70c7c18d8110803b3f6403d81950336068c0cf808f024a00741e883470256049c11786590c9219a40fd829102f210d4104422f8b9a172c1188fca83f70b14334869b068e10140bb8126824b01ec046808f024a08bc2f185df1bd6172c31388fe824b01441368fa0803b067c0ca812500f6066c04783b5003a07ec117c22f046204aa0fdc5cf094601444398ba503f6177200ec3b517e6178c2ef8415003a07ee339817908e21bda092c127024a07ec11c857a8447027c111425585a6095214bc4d705e50a4629b86cc8517) (ReplayFast.packedGroup 6 0xc6400e804f021e079c1eb8311058a015406c89710ab61b5c42b87fd083a045c4ad814507f62f8c0d385a509821a8c41a8196828b070418c81e7058a00741da829f0dde19cc11a86a30bea12c42ee8968822f1b5c4268c5710ae1ff43cf83c505a6282460f835b0ce60a3c351823309821d8c2d281530369036636280d880ab0c640f3805512e20e5406cc95b078a1bc4039c57d04b1015611383190382079c162801d0ab61b5c42b87fd01aa2ddc11a81c106321b3c00e804f03ce18042fa822b12d201541fb83ed15ba01ca06ac6ed16ea1672039c5790afa045a02ac2c500aa304c1da8f13106901567a286ee803b015400e805d8456180411a405580ba079c0e0804f00aa035406f801d015e08ac316807302fe089a039c1e70382013c02a8311058a0364325864d0376051403986f081b3079c0e0804f00aa03540c5805d01be0c4400e82c5019602bc086822b0c5a043c1eb81ef02ea011c06c880b1012201c3fe8855039e34bc5d58c5f0dde0f2c1e6833081b3171c2f581db015208f41528213042a113468480d90105011e06582cb021a0c4406181ab008d062e02e81e70382013c02a80d501be0c4400e82c5019602bc165810d045618b40bf80bb0a52030c0d5818b03de05d4023c07d0fa6201c3e484df09c2171c0ed81df048a1bc4171804707960f34688826483170c44325864d03760514117417f8ab62cd442988070fb613b427a86ab05c2171a0bbc03b02c7330c03040e380da360202ec1e70382013c00e805502ca032c11580d501be058c02e85290bd6116c05488ef093e096c081405d803a0704027805503ce05940b18529015e032c11584230832035406f810d0c5a1fe453787891a5e1b4c62f8c2f18ae01742a487cf0a0a038c32681ef02ea06bc376847b0c3d058e0f381c1009e007402a80af019608ac21180d501be043406181ab02c61fec3fc87e714de306c6978c5f15260a54102830104ca10f428941638356032c0b181a708b6168a0b1c1e700aa0c440d58163152204da0b1c1ab0186079c0e0804f00aa032c06a80df0c5a0da436a86f110a60c043f3815988ae144a06ac2c510ee1bf40ac404f9676013c057409f8d9200ea02ac16b003b015400e8649039500760c581c100aa0c6459d81c903ce0c446918a47058a19a40dd809f01aa00741fd816302ee256c09383c50de22ddc02082a4803b007411140d58622079c0e081c900aa2cec18c818b1a46291c32c8971013e19a40dd81510cb607bc340867f064a0f5c0f4801502fe0c9c06a82270382079c1628b3b06220fec1b481150ab607542bc8ba081ab32743348673033e04542ee8b010bbe014411880d483d301540e083190316291c33984c2813f19a40dd865b058a027c29481a8813f19a407181bb024e28b445481370b92067c04f808883171bbc11a805506320c440f38b3b076a0f144ad80b502c719a40dd8393026d02d6303900080ab07242dd81c103ce0c4405782cb062e02b40b182c50cb219a432d864901be06ec0a281ef02a202b4086862d043e080c14f803b06ee232c6c188d70de2214c0c5824b049e09343778a990f1608cc132861d0e821da43e981e906c202d402a420383760b1431683fb08060e4c34d86f1007615e40d588d703aa091c3778015054e006a0b1c0af062e02b40f380fb02c606ec32981ef06aa2f3c65d81d682c7058c07c80df01f602bc16581c903ce0c4462b820d07fe080c1e2803b0726194c1aa8bcf03d9083631683b5053e283c37886ef153200ec07e857d0cf6085c13283771196360c46b86530ebe1dec4298cc902a21e2c67382ea8407283c378807301f9058e327816283ab06e45f1810505023ca40d241c983aa032c0ea80af062e072407d862d03ce080c329864f01be01cc2658151093a0f5c376867b041a1b4c42b87fd18ae0c9c2d0420d8a9e0182101c1c903aa0d545e781d503f31bbc0f6c3c503af060401d41d58392072e333900082b30ea40ac41c98cd2196c324815f83de07040f382c502be2cec18c81c915ba065e0cb82348393079c0dd83110353258c5498ac1076a256c1c883fa832f17d44b4415f862202bc18b80ad037605141178add047105161da83c507f60e4401d4139802a20d409c82030b66134208bc49f002a04140d2851f0a4a052409f8529089a0ec403784331ee503de2be854f03ad02de0dc8834811f1bf416286350cbe21dc1d3815880f300640a2829080e30f2c119404f862e02b2024c1ab019601c4061402f82be02943168079015e00bc0f885cc806738dc2e5402f81fa00bc04780fb032e037a017c15f005e03f401980bb0092013c05b862d014a03dc2e58419022e07240d581a88393172c56e8ba505220fcc067821915fa037413380190411045e052862d0b96106405b811704b2135c0e484ec8353030c26a8b7303aa1f5a05bc55b0a96096406f404f806602ec02781a90ab602da0d4c15f014a18b42e58419006602ec27687d7006602ec01781810afa135c0ea80fc80f306a401d8079011e02da03cc04902be03f4017803301ee06a401d80bb009e01e40ccc57d030101e608881cb03aa1e1c3fb87d7022202ec37686730c222c0406581991b3201e47ad845b0b39072e34980bb018606ac26a829d03aa1f5c3fb87871b3201e45b9822f0b3a34cc376829503c611543088b8280f3)) (q (ReplayFast.packedGroup 6 0x27844c88ddd162a078406a405b831600c4049818100a6008e59086b3023620f454e80770045015e001899b1142261c71482cd06d62d745c48a9901de3bf40e183e30512122c3c182b500ae016c0328d07039900461df8010832f000c08e85e68317000c0188053013a062c4f089dd058a02dc6bc80d483170274018809302d60b1405b86b3107a29bc30081810a2105fe0018db71782179a079c003139624fc11d86a111a503560c0897c8063000c029803113c203544c8854f16290356001809d006227744f082c50afa035435940318d66024c41e8a6f01e600c43648a1881e7024c029883d14de34bc07988450ffa20ec32b809d02fe22642a7857d17560a5410281bf083a09920bfc2c502bd02de31680b70025057e5e78a610dd6035642287fd107a29bc617854f0c5a03520a2c0030415024e00180928273000c1104129907613742c488310745024e30089ac80a7014c4b3408580c2004a024c4d5009101ce06580a500bf181408840538c02257a011c08512e5000e360800300be024c02980230dfa01ca029c2590272014c362857d02522f044a141298afa2f04301897c80bf1b0412c86c5028a04a43628097007615f402f815f0126000c1d280530dfa196401986e882bf04a409c403380662bf42e541298d8a1b0412c80530dbe0c8c2be8a611782230c79d88750155000e00180530d8a04a202fc05f01f904e605280530167023c0884003812604e4059800302bd05ce4a085f712d1057e362805315b61b1412c86c1001a014c2be882f1186046c055897681670964362815f00a62b6c3628053105e180c4a140ab8afa1acc376867f052a20f43f5854b09ae00dc669853d02ae242c05584670509017e054801b0b5e017a029c2590d8a1b040298bcf1dbe2982029c09302721bf402986730165057e661897c82b325f4300897482a725f44bb8b7912e905267298df4800f141c5e08a09078a15e400341458afa396209cc6c100e71b140398e588047008c04941318afa135c41e883b108a055c52287eb07461ff405084ed0a7a0a54672840908d502862ac80a0800f20f441d865717da001c078810f030504863008efa8003135460d80008237086c4384117950a2212068c97f0bea25d2060c6571cd6296418340b9936618044ce40a38622003458d807a805b00b434340938d8a0302047c605019501f659086f103560c7c76d407b80f63aac0844067821a094c0e987c50bb217e4222405f8176135c307802f021a1cf43e986f7102a1fcc1e486210172154c098405d81ce0c145e68431085e01bc043821304f501562a889ff052d013e3328086808f15443e0401d88560b143518b010922053a006c05500be015402780930356017400e81c103ce00340f78195005e030c16280af05960a6c06f89130176011c05280d100cd011e061810d00fa06ac06587e7008e05641808a92801b0034030404f809e015402fc09303562b8a027c04f001a07040f3805d058a007435180610b9a32a458181f502be01ba027c00d00aa01840ba40498146081a006c0550126079c0e0804f003a0174006805f015e0b2c04780490151023e02a80930356079c0e0801d00ba003406f829b054219cc5c6803a80bf037c37e86c1058a05d42e5808f096a3792006c09303ce0154027810f07ae030c00680c30b12153c62b805e81f3212c061409380aa03e4049410b87a22f8a07cc6c902ed036616280b78f7e122464081e48127017400e804f0382079c1888093016e03640858673106a1a345e7810507a2096c07c410b8622079c0e0804f003a017404980b701b20a8402a80df005e0b1435184c101c60a7c1fd83690daa215c3fe88ef0301038e22785dc81b30a8416281b9106a1a8c06c84b30516060206cc8350d461774081844f1902048409c80e2816f079c0e0804f003a01740498055005e00ec0858c13016e0362085c3c5058a02bc37e80df1412360c66186f10ce604bc2bc86a3030a177410484911901036602a803b078a079c0e0804f003a017404982c518261aa42f9847f0ce620d425784910346066c43082088127015400d817300aa031a02ec05d04b2015402e86c5198600ea006c7e7001901760f38055015e013c02e80930afa03640fc40f98292069206cc57d00c20d52049c0fb0196132c06f810d0126153c05ac1ed0de1024e04985a10dda1fe433d867914de18fc3698c570525024e62f85610ec9017606f805d0712317c0a9884d0f3e307c01d81990215017607d810f07ae024c2c3858500b9024e07d810f07ae34c462b86ed0cf20c9a02ecd31064d015611a80b50632046c4ad80d9022e01541b481c1003a013c0f38311058a017414f8be3106a005409c8215054e024c044405d8382045c0f382c500aa0da400e804f06221a2c35184cf01f20fec0dd806f0f22017207cc31901f22a544b140f98632046c4ad811703ce03e41e8829f089e05b40e540f98382036408b805506d2007402781e7062205141fe8be301f2017456e8138828b08d40e081e7058a02d208dc235016a08d408d86010455046e08b81e703820b1400e811b0d161e1435140d98632036208bc319032d015608b867300aa070418c801d009e079c188805d004225a43c882350b96181c218896d00de0b1435181bb19522b740d4411786322824376819912b501560e582270382) (q (ReplayFast.packedGroup 6 0x8c03b80050042260a011c02700522b2a010c071083d005e2a8854d0da500160068004802305140da400b884e3d0a004c0f90075001e10a8f7c800b0014004857d0362002400280070176135c2be80df0a9e02bc00580310022008c07e802f002e2cd45e78a37059e0b44426867f0d02119c0bd87bb0de206246694011800a001c05d8009015e004416586c9002f135c2be80df01fa00bc5e780470c3628da008c0df0a9e02bc01d80770f260082003c0050012037c2a780af021a00c400585d50b7600442d9857d01be02bc003811d004600ec07e802f07222f3c33986f1002e030c16580ea802f0ed42d98add1602177c268853900de051c1b38141027a3ed2003c57d015e037c66182cb0076001c06186c901fa00bc0758bce80130014057810d01be002c2ea80310b76002405d855b002e00460848b0910a621643c587210021005e0028009002e037c05d855b00c200bc59a88530f2a0604010c0af01be00ec39381db00c90026002800b0012005e08e81d6801301840178009035602d2004c0310b661eac13580df15ba127c12d8015027e08245d281810a0602fc0b44005800a002c3498017004215f400481d303aa072c35980370a9620f44228157019a03143f587fd19a62d4c20e81350eb6010a004c57d0baa153c359802d162a20f45be887100122582010c017000a04e4018800b002e001407a85d50d26011456e825100420fc41cd40218afa008445f40458a9e1acc0ab883d003629bc1388b090252258a010c5b30f562b74364849f04ea005427982c707e22f6a00bc017032e005c00281811ca9005e0028017008a074c349821f00410116359883d030229bc740807f0ab6011200bc21f000a1a4c00b81d30043060402b40178016001400b81810d6620f4537807f00ee3a4a00bc0310b661eac1358add093e096c00a813f041201845d290210b9e406401040078b660e443d582c515ba1b2424f8275053e00542798067036e034c34d8400800b1a4c00b81e5000e00140e5854b0d6602ac0984005802e001c2be80310016016c359883b0cae1f8c53086ed0ce60014034c60d031500161da85b3058a1eac0fa839100ce03cc1a3800480cf16cc3d5806916021b245ed8286800f005c03386b3011e31540038ac10369019e00b800b0d6620ec32b8197006216cc3d5806104d6019c0bf408f830203ba033cadd093e096c00a813f04120604810888701dd005e1eb800b0baa1a4c00b802d80361aca00bc181002d006e2a788450ffa2a8c54e857d01ee1bb414a8157083a044c01681230319005e018800b002e008c08e86b315b621d400d402383a2217c25140178d660b140af806103021acc41e8a6f0046256c6318016804720f45548a3b00350086359815102be01840c080178d6620f4537811b0036256c4b58c5514120b7c00b8170803720f403b80711301002e0058021023a008c05780bb01be156c08880a9013e03f4017801b0b5e2cd4377885310aa1f6c40688151a5a3e5453c8c0117860a342c38067059633e2010c00b004202ec04786c9018d023e06f855b015202bc018803b025a0b341bb872710a621547b381db102a031462a8a79094603f400d85af18522b4467c812a808b072c03b89768017008c05780a90266002c0ef80c2801704cc1ab80a9021a037c27485070d9203f4017801b179e16bc1658a7918ae2b440d783cb042e023c42988550f161f4c40a800b0c420114131838705c9023e62f8017011d01c641e8a6f18be01c2099c03b02c604ca011c02102e6008408e8023038217dc0c540238d6600c401186c90b761a4c41e884514de1ff410d815514f2315c0fe82331032060461785bd11de30a4240864482ab317c4f1807195d2005c038402392fe17dc4a140218046008203fc95d03a6256c73f81e11d01008e068807f00461b240cc8ea680ff01fc010c02112d101fe03f80d1838217d402d407f8d6601fc162815f0301023e57481fe80ff0a8c06840318062023c08480590212364406f8155015e141c0ee803b02ba281442988590f161e543908acf0b0a056c0d682b9059601fc5eb82f083bb364406f810d059a01dc5ae83b917121e4c3d884ad0992077403f82f083bf1b2460080fc82bb1b24017408f82d600c4052826d0152023c118803b0d9205d407e80af01be043416580cb0302153c2be8c2f179e243c13888530d0219fc27284e30f261fe43c5856902f6077c172838702b906be205884f046501c60ff8c57035e1bb4377858500e108c601880af014a037c03b87931196214c3c58a29112e076c088806580ca3252047c0a501be023c02a8110845f30bc0c04055858a02da001c00300a9037600180dc80f3000c03c422b800608fa114c0030521089e001827c8447000c5204221800612fa007c003001d08660018f3c841b000c6db420b80063a22103c0031bd1080e0018e6083f3000c15941f5800638b20f7c0031ce107b60018e2883d3000c6ef41e78006350a0f2c003114103d600180f481bf000c06f41d58006266a0e9c00312e1073e001893e8397000c4de41c9800627ca0e0c00313d106d600189ca8353000c2bb41a5800619ba0cfc00313c1062e001895881df000c4c340d5979e07e2018c0311fd10196100808080b7000c4d640319faa00c2029c657078a205c3784031800600c4029818b00b6) (ReplayFast.packedGroup 6 0x215c3ed87e70ffa008c01480011b6a268c22c8f988003180477d8001133d00a60028b010082035c076401b8302002e00d800b1d56001400d8311163600a2005c00b024a034c014c00b02d5007e18f87ac8017006c0058b21003e03d403e800500363aac01e8311163628d400cc00516022f6c06b801903d2379a00cc0190d4e1a7c160809f0349006607184d08017002c00d822500520c8c7a0400b803e034c00d831100ce00a400c800b0192005402b855b007e0d44369862d01b100fe00d88530fce05241928070802b0014069803f002a19cc5e7801d04de09fa00ec08b00090056002804b003a022a005c0d3001619cc50481588017020400f80d30016006c1888029022a019400a848d086e02240028081003e034c005801b062200a408a801509321234162849300ce035c0358da708e22f040ac406b800a049c1fb8de6802b0204162801f0d46123c2488043030a006c18880670052002c08a806500da097403580d3002a06e404380898032105c21c80c510a61f9c0ac8f9902422f02043c00501ae04040934015802a08541538279076a1dbc04a84710de10206002801f01a600a400c801b0622002c08a80650026019c108808703ce069411b81a903e63f8405f8081023e085409b83d5086a0ed40d1819b0412000c1394087800a084416286a309a202446e6825f157a06ec141806e80cb001416280d90c9a03840dd83af024e1a3c80a400b800a00a400f801b0622019c162804b00ca1a8c339800b106900660fa820d0de1002e0438005003210ac0a7800b04dd006600280e50202224c0058018810f00141088b1717c5019600280e5006608dc26881bb1b9a0eba019c0050922123c0a74029800a006c01488cf003e019403f8031015e0e8432d82290065019604e8029803600a4032801f01a60c4403382c5009a02dc52a8007010602f402b8add002a021c1fc8b4c810f02f40c1852104b611346848003033a2832041c083000a02ac02582c50116010c03480150bb62d34215822904d2105a041c0050156012c162808b00d2176c292822904b501a6002804316021a8c04384911bca140a021c68b099e1a8a014c01f0052010c020c105008205b2021c01b0622019c06980430071019e00282131205010e00280d3058a02dc56e801b0622010c41a80151602378c347821501ae022417c81f307da09741534043808611345808ae50a49010e00280d7112604bc0cd801917c630bc1b48853109a1f6c3cf8c1f02a500a60418028803f010c00f801b1d560c44033401f80360c7c00f4025804a0012032c325039d015e192892e8037006c032805701de07d416980690d66030441d406980b6034c034407989ae15f42a586b3106204c202bc01b0073024c0cf401b800a026401c80d50d6620f4537801b011e154403c86d2803700e40588005013200e406a86b3108e1c8441e87a114de006c316830500c239f402b8df70da2041c2b28e1f07722d7c1f081c307c60cd444c81cc81ab00e406a80b180362c2c05840d5800a026403f801b0c5a0c14066c0f516fd00e601c801b143100e658580cd00c200e400d8f210daa2dec60840cd800a00e404c80798c5a01e201cc00500ca026403f80af0b6601bc073826b0a0610bc359883d14de00e40f88d151846173201cc143112611cc10484bb09b206847e2401b803600e4359883d14de033431686d31d96181c10540cd800a006c04c8079860a049202bc63d0c6e27aa01cc0050036026403285090249006e032869307ae1754359801b019a1acc41e8a6f007201e43694039819a019404c86b31076195c41e87a1148a02bc1eb862d0b9600cc20c81ef00ae18e431b80d5162600e41e28bed14122f041bd8a990d02063c2754039801a25dc01c897881ab02bc06a8202819b0194066809880f3019441d865701d2080a019c0050b96104c5cd80d315ba033c1f980331952037403c82670411035674b86d1078a2824169861481a7083c00240cd818e02bc11440c7800a16cc108807f00de039c68a850904d6140c17c84ff085e0cf40a180c91126146406740af80fe21040e8409982d602bc04c801302b21eb41b88ac8815f02bc04c86b3107a29bc062c351016b37043008eca805b17540164083800a0cec29480e50206020c25d828a815f027458580050132004c36a8369155a0014026833b14aa0804359883b0cae32540ac408f9102023a04cc0991432018204cc16b00c2026431680768157001416284890115027e002864d0d12127c56e8bdb1602005406d813a8133019406c809c811f25dc1f489b880ff3cbc00240778d6629c46174071958224c2033cb1b0009003e002833d001d01960228065038207b4111800500ca01140ea8fe903f21c7410387de80cb01145908005008a01942fa814b02c101964bf89931cbe071a02bc1171101011e0a68004808b2a9c021c0051fd2026401bccb3134a18344a84031800a0cf429482dc805300140728d8b04d609bc11b4021801a153c0b3401f932617a44c8400d85b600160068021015e001401480d501be19cc1aa85df0d92080401d801f192900a6010800501f602a42f880ca8043001401080278392181c02d402394f62202010c00d000a00844b6860712bd0086359883d107629bc55486570046008469881bf0c7e317c53b826518d20812010c83d1552)))) (q (q (ReplayFast.packedGroup 5 0x1c52a808301920052007c001001e04245e381810002003c084803b16a6000c000801f001e01ec084803b0772021467786f1109a06ac2948052803f0004007802503f5003e000807d0076023403e800e803701840174011802215f400d86c9003d008655987e70041008e06580010006002c0528b790fb6008200fc0010265006e000819480230604000803b078a02a403082ae80170004086400381be000600080270002008c01a80030036002c11080110dde19cc01f400b8002002c015801e80470004005800300da007e0c5860d00b5000e01c8001800604940008003119e007c01186b3107a29bc03f800b00ca0332011c00b07ae06040008003119e1a4c0168034803f0274001c0030002002c01b801f010e01ac24b807900822884602802304310106005801f006a021c035849700f20004026805c806f05ac001c0030016021c000862d00da335403b81808007006c01b80030f5a02e460a8040806f000c00587370036154401183eb064a0102001c003006e1eb40118041066e0faa020c001126a180449640378a9e006a001c0350156000a01ac0d1154e00dc00080471fd2026400f80451fae20f45228a6f1d2a013c36b8369008200d42e7404f808a011c2ad8e94808f2a9c7f4800b005600da021c063008d00fe5808a21003e08aa019c03f00fe16cc03780630116034c06783f3043a023c0a080808057007c04381eb0cd2018c03c4005807e004c048801d009e09bc04a800509f209a4019849a8007002c01f80010122007401582c50096010c14f800304810196316822e809f00ac049400383260192000c01b0006000409c4003809e006c0008003185e214c051871a8007000c027862d010e0492027c00302d50016027800480bb017400240998e3a001204ac27f0009024e0c38004801b00340c6409183220012047c1d90009022e68a800481132e6c002404b80960012043c305000900ae015800481030e64002407d9d3a001203cce03000901c6108800480db3094002406b979a0012032cabd0009018e073800480af003419c404185fa001201fc38f0009007e0fb800480270cec002400380260014001800b003e01fc00080cd0c5a196c0c083bb062201da00fcfd90009000e04e80030027000409c801a8007006c00086930006007c05c80791765000e00283410002353c1b4801f107d0006002800300160e3c0008ffd0249000e0028001067a002c1dd838f05f2143c06b842d0cb6172a000c883013a00e4002800b071e0cf474e87370002008c00980630005008e364800a80030014005838f058a042c74e833d1fd220d403380b50e6e02143698853109a) (ReplayFast.packedGroup 4 0x2b40d98b950b4a15e40c180f10196117401e8118801f000402c40098002001c07a80a50022032c15c86050ce604445ed80290031001e00080cb014a017c0018001000e01340028165014a02ec0088013058a01540308245166a05d40ed89fc800f00040018005017605942ad83d7021e001c02480c2800f000408780cb014a017c00180010a0e001405d855b07ae004410f805500c22cd407e81750302214c42b803b012e1e543fe83c51412243c62b841d0816136c3ce805705e10016000800702122f1c0008003000e056c0848011000a028c004802f030200ec04b80c1109a33ba004c011000a1b2405740078002004400280430b6601c4045807f00de034c08880c7000e02b400480c30192026c27f8a8b007605bc1da86c9048100260088005008616cc038808b018e034c03f806f15ba0fcc0678ca9058e037432480330451001e000807d00620022002c001000e00141308108800b0004001800b001e02b41eb8015018600840008015000e029400880b30096001200ac001014a02cc00180010016004400381810d9203f40178bcf0cfe1a042be8c5704a605d461788530de221343dd82550fa60e5c0e28673003a0b140258068800f001c0008072800f000c000803b001e02b40038109007a090c00d8ba2800f00440098067009a)) (q (ReplayFast.packedGroup 3 0x2c00180050176156c1eb80070d26002406181ab09aa2b5c00687e50ff21f6c14a8583081a2d9405088c703c500260008003000a02ec2ad80070012135c113857d002606f459a801704e202fc429812f0ff21f6c2cf84e7034e10642e587670cd208a41c9817c80270004008800700fe00bc0e88ce30d92095a004c0010006004400380d30a0e001405d811107e60604030803b01fa00bc1e28b350dde214c339867f0d021e542ef8c570112080412980a7192a2cdc3a5832101fd001e000800902122f1c003400987ae000400280bb0046001e0018001000e042400280bb00ea156c1a8885310ae1d443fe800f0012) (q (ReplayFast.packedGroup 1 0x3f2003c6c9000205da002c003000203ea001c001000605e40008011000e000c07a80050212003c1288add1952177c2ee86a7073608b402840038002) (ReplayFast.packedGroup 0 0x1800700020d545e7800103ae001465d80070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473861 : (runProg 6 (evenMask 217) (s2473861,get4 s2473861 0) p2473861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h48 h52 h58 h59 h61 h63 h64 h91 h100 h112 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473861 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R u1 Z9 1),(R u1 Z9 1)⟩,Z898,Z1637,(R u52 Z2661 52)⟩,⟨⟨(R u71 Z301 71),Z3917,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1103 70),(R u6 Z1921 6),(R u63 Z2821 63)⟩,⟨⟨Z501,Z3993,Z501,Z501⟩,(R u27 Z1328 27),(R (R Z2167 u105 105) u122 122),(R (R Z3311 u112 112) u127 127)⟩,⟨⟨(R u7 Z688 7),Z4085,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1494,(R u63 (R u48 Z2388 48) 63),Z3524⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3824,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z952,Z1704,(R Z2722 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3935,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1153 71),(R u7 Z1967 7),(R Z2907 u116 116)⟩,⟨⟨Z571,Z4011,Z571,Z571⟩,(R u27 Z1383 27),(R (R Z2220 u105 105) u123 123),Z3339⟩,⟨⟨(R u71 Z730 71),(R Z4104 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1518,(R (R u48 Z2459 48) u64 64),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1001 u116 116),Z1760,Z2770⟩,⟨⟨Z424,(R Z3955 u100 100),Z424,Z424⟩,Z1202,Z2011,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z612,Z4032,Z612,Z612⟩,Z1415,(R Z2301 u61 61),Z3412⟩,⟨⟨(R Z790 u112 112),Z4125,(R Z790 u112 112),(R Z790 u112 112)⟩,(R u63 Z1543 63),Z2548,Z3641⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3897,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1060 6),Z1852,Z2794⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,Z1283,(R u57 Z2080 57),(R u125 Z3187 125)⟩,⟨⟨(R u6 Z650 6),Z4052,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),(R u48 Z2345 48),Z3452⟩,⟨⟨Z856,Z4151,Z856,Z856⟩,(R Z1609 u64 64),(R (R Z2643 u113 113) u116 116),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,Z905,(R u1 Z1647 1),(R u52 Z2665 52)⟩,⟨⟨(R u71 Z309 71),Z3921,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1120 7),(R u70 Z1935 70),Z2833⟩,⟨⟨(R Z521 u91 91),Z3997,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R u27 Z1345 27) u59 59),Z2183,Z3317⟩,⟨⟨(R u7 Z700 7),(R Z4090 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1500,(R u63 Z2394 63),Z3564⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3829,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u52 Z958 52),Z1716,(R u125 Z2735 125)⟩,⟨⟨(R u1 Z370 1),Z3941,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,(R u7 Z1976 7),(R Z2911 u116 116)⟩,⟨⟨Z577,Z4018,Z577,Z577⟩,Z1387,Z2253,Z3372⟩,⟨⟨Z745,(R Z4109 u100 100),Z745,Z745⟩,Z1523,(R u57 Z2493 57),Z3598⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,Z1009,Z1772,Z2780⟩,⟨⟨Z434,Z3959,Z434,Z434⟩,Z1213,(R u48 Z2025 48),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z622,Z4037,Z622,Z622⟩,Z1419,Z2329,Z3424⟩,⟨⟨(R u1 Z798 1),Z4129,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 Z1550 63),Z2586,Z3654⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3903,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1069 6),(R Z1874 u5 5),Z2801⟩,⟨⟨Z468,Z3979,Z468,Z468⟩,(R Z1293 u58 58),Z2117,(R Z3210 u122 122)⟩,⟨⟨(R u70 Z661 70),Z4057,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,Z2361,Z3488⟩,⟨⟨Z868,Z4156,Z868,Z868⟩,(R Z1613 u64 64),(R u52 Z2649 52),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,(R u65 Z1670 65),Z2701⟩,⟨⟨(R u71 Z313 71),Z3927,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),(R u70 Z1946 70),(R Z2856 u127 127)⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,Z1375,(R (R Z2194 u44 44) u59 59),Z3321⟩,⟨⟨(R u7 Z706 7),Z4095,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1509,(R u63 Z2401 63),Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3835,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z980,Z1736,Z2755⟩,⟨⟨(R u1 Z379 1),Z3945,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1181,(R u71 Z1991 71),Z3052⟩,⟨⟨Z590,Z4022,Z590,Z590⟩,Z1391,(R (R Z2271 u100 100) u112 112),Z3378⟩,⟨⟨(R u48 Z755 48),Z4114,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1532,(R u57 Z2502 57),Z3615⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3875,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1025 u5 5),(R Z1794 u100 100),Z2785⟩,⟨⟨Z443,Z3965,Z443,Z443⟩,(R u57 Z1226 57),(R (R Z2059 u100 100) u112 112),Z3178⟩,⟨⟨Z633,Z4042,Z633,Z633⟩,(R Z1423 u91 91),Z2335,Z3434⟩,⟨⟨(R u1 Z811 1),Z4135,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1563,(R (R Z2592 u113 113) u122 122),Z3689⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3907,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1076 6),(R Z1900 u69 69),Z2805⟩,⟨⟨Z474,Z3983,Z474,Z474⟩,Z1307,(R (R Z2141 u44 44) u58 58),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u70 Z670 70),Z4061,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1485,(R Z2376 u112 112),Z3501⟩,⟨⟨Z880,Z4162,Z880,Z880⟩,Z1622,(R u52 Z2653 52),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z945 u91 91),Z1693,Z2707⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3931,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),(R u70 Z1951 70),(R Z2883 u64 64)⟩,⟨⟨(R Z552 u44 44),Z4007,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u27 Z1379 27),Z2205,Z3331⟩,⟨⟨(R u71 Z723 71),Z4099,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,(R u48 Z2439 48),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z991,Z1746,Z2762⟩,⟨⟨(R u65 Z399 65),Z3951,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1194,(R u71 Z2000 71),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z606 u5 5),Z4027,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1401,Z2280,Z3385⟩,⟨⟨Z771,Z4119,Z771,Z771⟩,(R u63 Z1538 63),Z2511,Z3619⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3879,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1053 u69 69),(R u52 Z1805 52),Z2790⟩,⟨⟨Z451,Z3969,Z451,Z451⟩,(R u57 Z1235 57),(R u57 Z2072 57),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u6 Z642 6),Z4046,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1431,(R u48 Z2340 48),Z3441⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4147,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1588,(R Z2620 u59 59),Z3708⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3913,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1097 70),(R u6 Z1909 6),(R u63 Z2814 63)⟩,⟨⟨(R u27 Z484 27),Z3989,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1318 u89 89) u122 122),Z2158,Z3301⟩,⟨⟨(R u70 Z677 70),Z4080,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1490,Z2382,Z3517⟩,⟨Z889,Z1633,(R u52 Z2657 52),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3773,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u27 Z900 27),Z1638,(R u52 Z2662 52)⟩,⟨⟨(R u71 Z302 71),Z3918,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1105,(R u6 Z1923 6),(R u63 Z2823 63)⟩,⟨⟨Z504,Z3994,Z504,Z504⟩,(R u27 Z1334 27),(R (R Z2168 u105 105) u122 122),(R (R Z3313 u112 112) u127 127)⟩,⟨⟨(R u7 Z694 7),Z4086,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1496,(R u48 Z2389 48),Z3545⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,Z954,Z1705,(R Z2725 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3936,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),(R u7 Z1968 7),(R Z2908 u116 116)⟩,⟨⟨Z574,Z4012,Z574,Z574⟩,(R u27 Z1384 27),(R Z2221 u123 123),Z3341⟩,⟨⟨(R u71 Z732 71),(R Z4106 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1519,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1002 u116 116),Z1763,Z2771⟩,⟨⟨Z425,(R Z3956 u100 100),Z425,Z425⟩,Z1204,(R u48 Z2016 48),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z613,Z4034,Z613,Z613⟩,Z1416,(R Z2302 u61 61),Z3413⟩,⟨⟨(R Z791 u112 112),Z4126,(R Z791 u112 112),(R Z791 u112 112)⟩,(R u63 Z1544 63),(R u52 Z2554 52),Z3642⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3900,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1063 6),Z1860,Z2796⟩,⟨⟨Z460,Z3974,Z460,Z460⟩,Z1286,(R u57 Z2081 57),(R u125 Z3193 125)⟩,⟨⟨(R u6 Z651 6),Z4053,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1454 u61 61),Z2346,Z3469⟩,⟨⟨Z860,Z4153,Z860,Z860⟩,(R Z1610 u64 64),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u27 Z907 27),(R u1 Z1650 1),(R u52 Z2666 52)⟩,⟨⟨(R u71 Z310 71),Z3922,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1122 7),(R u70 Z1938 70),Z2838⟩,⟨⟨(R Z525 u91 91),Z3998,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R u27 Z1346 27) u59 59),Z2185,Z3318⟩,⟨⟨(R u7 Z701 7),Z4091,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1502,(R u63 Z2396 63),Z3566⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3830,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z972,Z1724,(R Z2749 u113 113)⟩,⟨⟨(R u1 Z373 1),Z3942,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1168,(R u7 Z1977 7),(R u57 Z2926 57)⟩,⟨⟨Z578,Z4019,Z578,Z578⟩,Z1388,Z2259,Z3373⟩,⟨⟨(R u48 Z746 48),(R Z4110 u100 100),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1525,(R u57 Z2496 57),Z3602⟩⟩,⟨⟨⟨Z163,Z3868,Z163,Z163⟩,Z1013,Z1784,Z2782⟩,⟨⟨Z437,Z3960,Z437,Z437⟩,(R u57 (R u27 Z1220 27) 57),(R u48 Z2028 48),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z625,Z4038,Z625,Z625⟩,Z1420,(R u48 Z2330 48),Z3425⟩,⟨⟨(R u1 Z802 1),Z4130,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 (R u27 Z1552 27) 63),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3656⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3904,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1071 6),(R Z1875 u5 5),Z2802⟩,⟨⟨Z469,Z3980,Z469,Z469⟩,(R Z1294 u58 58),Z2124,(R u63 Z3231 63)⟩,⟨⟨(R u70 Z664 70),Z4058,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1482,Z2362,Z3491⟩,⟨⟨Z873,Z4158,Z873,Z873⟩,Z1614,(R u52 Z2650 52),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,Z928,(R u65 Z1673 65),Z2703⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3928,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1129 7),(R u70 Z1947 70),Z2859⟩,⟨⟨Z533,Z4004,Z533,Z533⟩,(R u27 Z1376 27),(R (R Z2195 u44 44) u59 59),Z3323⟩,⟨⟨(R u71 Z714 71),Z4096,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,Z2419,Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3837,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z982,(R Z1741 u100 100),Z2758⟩,⟨⟨(R u1 Z383 1),Z3946,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1184,(R u71 Z1993 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z599,Z4023,Z599,Z599⟩,Z1392,(R (R Z2274 u100 100) u112 112),Z3380⟩,⟨⟨(R u48 Z758 48),Z4116,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1533,(R u57 Z2503 57),Z3616⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3876,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1027 u5 5),(R Z1795 u100 100),Z2786⟩,⟨⟨Z446,Z3966,Z446,Z446⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2062 u100 100) u112 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4043,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1424 u91 91),Z2336,Z3436⟩,⟨⟨(R u65 Z821 65),Z4136,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1585 u91 91) u127 127),(R (R Z2593 u116 116) u122 122),Z3701⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3908,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1077 6),(R Z1901 u69 69),Z2806⟩,⟨⟨(R u27 Z477 27),Z3984,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1309,(R Z2142 u58 58),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u70 Z673 70),Z4077,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1486,(R Z2378 u112 112),Z3509⟩,⟨⟨Z882,Z4163,Z882,Z882⟩,Z1624,(R u52 Z2654 52),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z949 u91 91),Z1695,Z2712⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3932,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),Z1952,Z2887⟩,⟨⟨(R Z553 u44 44),Z4008,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u27 Z1380 27),Z2214,Z3333⟩,⟨⟨(R u71 Z726 71),Z4100,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1514,(R u48 Z2444 48),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z998,Z1748,Z2764⟩,⟨⟨(R u65 Z405 65),Z3952,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1196,(R u71 Z2002 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z607,Z4028,Z607,Z607⟩,Z1412,Z2283,Z3386⟩,⟨⟨Z777,Z4120,Z777,Z777⟩,(R u27 Z1539 27),Z2541,Z3620⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3881,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1054 u69 69),(R u52 Z1811 52),Z2791⟩,⟨⟨Z453,Z3970,Z453,Z453⟩,Z1269,(R u57 Z2074 57),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u6 Z644 6),Z4049,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1450 u61 61),(R u48 Z2341 48),Z3443⟩,⟨⟨Z845,Z4148,Z845,Z845⟩,Z1590,Z2639,Z3710⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3914,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1099 70),(R u6 Z1912 6),(R u63 Z2815 63)⟩,⟨⟨(R u27 Z490 27),Z3990,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1319 u89 89) u122 122),Z2161,Z3303⟩,⟨⟨(R u70 Z679 70),Z4081,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1491,(R u48 Z2383 48),Z3519⟩,⟨Z892,Z1634,(R u52 Z2658 52),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R u1 Z11 1),(R u1 Z11 1)⟩,Z902,Z1639,(R u52 Z2663 52)⟩,⟨⟨(R u71 Z303 71),Z3919,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1116 7),(R u6 Z1924 6),(R u63 Z2824 63)⟩,⟨⟨Z507,Z3995,Z507,Z507⟩,(R u27 Z1339 27),(R Z2169 u122 122),(R (R Z3314 u112 112) u127 127)⟩,⟨⟨(R u7 Z695 7),Z4087,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1497,(R u63 (R u48 Z2390 48) 63),Z3546⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3827,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u52 Z955 52),Z1707,(R Z2726 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3939,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1156 71),(R u7 Z1973 7),Z2909⟩,⟨⟨Z575,Z4015,Z575,Z575⟩,(R u27 Z1385 27),(R (R Z2222 u105 105) u123 123),Z3351⟩,⟨⟨Z735,(R Z4107 u100 100),Z735,Z735⟩,Z1520,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1003 u116 116),Z1768,Z2776⟩,⟨⟨Z431,Z3957,Z431,Z431⟩,Z1207,(R u48 Z2019 48),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z618,Z4035,Z618,Z618⟩,Z1417,(R u125 Z2305 125),Z3415⟩,⟨⟨Z792,Z4127,Z792,Z792⟩,(R u63 (R u27 Z1547 27) 63),Z2560,Z3645⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3901,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1065 6),Z1866,Z2797⟩,⟨⟨Z463,Z3975,Z463,Z463⟩,(R Z1291 u58 58),(R u57 Z2083 57),Z3198⟩,⟨⟨(R u6 Z653 6),Z4054,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u125 Z1458 125),Z2348,Z3470⟩,⟨⟨Z863,Z4154,Z863,Z863⟩,(R Z1611 u64 64),(R (R Z2646 u113 113) u123 123),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z913 27),(R u1 Z1656 1),(R u52 Z2667 52)⟩,⟨⟨(R u71 Z311 71),Z3925,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),(R u70 Z1941 70),Z2839⟩,⟨⟨(R Z526 u91 91),Z4001,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R u27 Z1347 27) u59 59),(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨⟨(R u7 Z703 7),Z4092,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1506,(R u63 Z2398 63),Z3569⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3832,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z978,Z1725,Z2753⟩,⟨⟨(R u1 Z376 1),Z3943,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1172,(R u7 Z1978 7),(R u57 Z2928 57)⟩,⟨⟨Z579,(R Z4020 u100 100),Z579,Z579⟩,Z1389,Z2265,Z3375⟩,⟨⟨(R u48 Z749 48),(R Z4111 u100 100),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1526,(R u57 Z2497 57),Z3613⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3873,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1019,Z1786,Z2783⟩,⟨⟨Z440,Z3961,Z440,Z440⟩,(R u57 Z1223 57),Z2034,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R Z627 u69 69),Z4039,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R u48 Z2331 48),Z3432⟩,⟨⟨(R u1 Z804 1),Z4133,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 (R u27 Z1553 27) 63),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3663⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3905,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1073 6),Z1883,Z2803⟩,⟨⟨Z472,Z3981,Z472,Z472⟩,(R Z1295 u58 58),(R (R Z2138 u44 44) u58 58),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u70 Z667 70),Z4059,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1483,Z2372,Z3495⟩,⟨⟨Z875,Z4159,Z875,Z875⟩,Z1617,(R u52 Z2651 52),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,Z931,(R u65 Z1679 65),Z2704⟩,⟨⟨Z315,Z3929,Z315,Z315⟩,(R u7 Z1130 7),(R u70 Z1949 70),(R u52 Z2860 52)⟩,⟨⟨(R Z550 u44 44),Z4005,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1377 27),(R Z2196 u59 59),Z3327⟩,⟨⟨(R u71 Z720 71),Z4097,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1511,Z2421,Z3575⟩⟩,⟨⟨⟨Z88,Z3839,Z88,Z88⟩,Z985,(R Z1742 u100 100),Z2760⟩,⟨⟨(R u1 Z386 1),Z3947,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1186,(R u71 Z1994 71),Z3097⟩,⟨⟨(R Z601 u5 5),Z4025,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1393,(R (R Z2275 u100 100) u112 112),Z3382⟩,⟨⟨Z760,Z4117,Z760,Z760⟩,Z1534,(R u57 Z2505 57),Z3617⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3877,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1035,Z1800,Z2787⟩,⟨⟨Z448,Z3967,Z448,Z448⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4044,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1426 u91 91),Z2337,Z3437⟩,⟨⟨(R u65 Z824 65),Z4137,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1586 u91 91) u127 127),Z2594,Z3703⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3911,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1089 70),(R Z1902 u69 69),(R u63 Z2808 63)⟩,⟨⟨(R u27 Z480 27),Z3987,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1312,(R (R Z2143 u44 44) u58 58),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨(R u70 Z674 70),(R Z4078 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1487,(R Z2379 u112 112),Z3512⟩,⟨⟨Z884,Z4165,Z884,Z884⟩,Z1628,(R u52 Z2655 52),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z950 u91 91),Z1698,Z2713⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3933,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1150 71),Z1958,Z2900⟩,⟨⟨Z556,Z4009,Z556,Z556⟩,(R u27 Z1381 27),(R (R Z2217 u105 105) u123 123),Z3335⟩,⟨⟨(R u71 Z727 71),(R Z4102 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1516,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z999 u116 116),Z1751,Z2767⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3953,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1198,(R u71 Z2003 71),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z609,Z4029,Z609,Z609⟩,Z1413,(R Z2297 u61 61),Z3388⟩,⟨⟨(R Z787 u112 112),Z4121,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u27 Z1540 27),(R u52 Z2545 52),Z3632⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3895,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1055 u69 69),(R u52 Z1818 52),Z2792⟩,⟨⟨Z454,Z3971,Z454,Z454⟩,Z1275,(R u57 Z2076 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4050,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1451 u61 61),(R u48 Z2342 48),Z3445⟩,⟨⟨Z847,Z4149,Z847,Z847⟩,Z1593,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3712⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3915 u100 100),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),(R u6 Z1915 6),(R u63 Z2817 63)⟩,⟨⟨(R u27 Z493 27),(R Z3991 u100 100),(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2164 u105 105) u122 122),Z3305⟩,⟨⟨Z682,Z4083,Z682,Z682⟩,Z1492,(R u63 (R u48 Z2385 48) 63),Z3521⟩,⟨Z894,Z1635,(R u52 Z2659 52),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z903 27),(R u1 Z1644 1),(R u52 Z2664 52)⟩,⟨⟨(R u71 Z308 71),Z3920,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1118 7),(R u6 Z1925 6),Z2829⟩,⟨⟨Z513,Z3996,Z513,Z513⟩,(R (R u27 Z1344 27) u59 59),Z2170,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R u7 Z697 7),Z4088,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1499,(R u63 (R u48 Z2392 48) 63),Z3563⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3828,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z957,Z1710,(R u125 Z2728 125)⟩,⟨⟨Z368,Z3940,Z368,Z368⟩,Z1158,(R u7 Z1974 7),(R Z2910 u116 116)⟩,⟨⟨Z576,Z4016,Z576,Z576⟩,Z1386,Z2252,Z3353⟩,⟨⟨Z739,(R Z4108 u100 100),Z739,Z739⟩,Z1522,(R u57 Z2490 57),Z3596⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,Z1004,Z1769,Z2779⟩,⟨⟨Z433,Z3958,Z433,Z433⟩,Z1210,(R u48 Z2022 48),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z619,(R Z4036 u100 100),Z619,Z619⟩,Z1418,(R Z2324 u105 105),Z3417⟩,⟨⟨(R u1 Z795 1),Z4128,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1549 63),(R Z2566 u58 58),Z3653⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3902,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1067 6),Z1869,Z2800⟩,⟨⟨Z466,Z3976,Z466,Z466⟩,(R Z1292 u58 58),Z2086,Z3199⟩,⟨⟨Z656,Z4056,Z656,Z656⟩,(R Z1475 u89 89),Z2360,Z3472⟩,⟨⟨Z866,Z4155,Z866,Z866⟩,(R Z1612 u64 64),(R u52 Z2648 52),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z916 27),(R u1 Z1659 1),Z2700⟩,⟨⟨(R u71 Z312 71),Z3926,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1126 7),(R u70 Z1944 70),Z2845⟩,⟨⟨Z527,Z4002,Z527,Z527⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2193 u44 44) u59 59),Z3320⟩,⟨⟨(R u7 Z704 7),Z4093,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1508,(R u63 Z2399 63),Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3833,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z979,Z1727,Z2754⟩,⟨⟨(R u1 Z377 1),Z3944,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1174,(R u71 Z1988 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z580,Z4021,Z580,Z580⟩,Z1390,(R (R Z2270 u100 100) u112 112),Z3376⟩,⟨⟨(R u48 Z752 48),Z4113,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1531,(R u57 Z2499 57),Z3614⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3874,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1022,Z1789,Z2784⟩,⟨⟨Z442,Z3962,Z442,Z442⟩,(R u57 Z1225 57),Z2040,Z3158⟩,⟨⟨(R Z628 u69 69),Z4041,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1422 u91 91),(R u48 Z2332 48),Z3433⟩,⟨⟨(R u1 Z806 1),Z4134,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1562,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3670⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3906,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1074 6),Z1889,Z2804⟩,⟨⟨Z473,Z3982,Z473,Z473⟩,Z1306,(R (R Z2140 u44 44) u58 58),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u70 Z668 70),Z4060,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1484,Z2374,Z3498⟩,⟨⟨Z878,Z4160,Z878,Z878⟩,Z1620,(R u52 Z2652 52),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3809,(R u65 Z26 65),(R u65 Z26 65)⟩,Z937,(R (R Z1687 u105 105) u113 113),Z2706⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3930,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1142 71),(R u70 Z1950 70),Z2869⟩,⟨⟨(R Z551 u44 44),Z4006,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1378 27),Z2201,Z3328⟩,⟨⟨(R u71 Z721 71),Z4098,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,(R (R Z2432 u112 112) u127 127),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z988,(R Z1745 u100 100),Z2761⟩,⟨⟨(R u65 Z396 65),Z3948,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1187,(R u71 Z1997 71),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4026,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1394,Z2276,Z3384⟩,⟨⟨Z768,Z4118,Z768,Z768⟩,(R u27 Z1535 27),(R u57 Z2506 57),Z3618⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3878,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1051 u69 69),(R u52 Z1802 52),Z2788⟩,⟨⟨Z450,Z3968,Z450,Z450⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2070 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4045,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1428,Z2339,Z3439⟩,⟨⟨(R u65 Z830 65),Z4138,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1587,Z2607,Z3707⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3912,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1095 70),Z1905,(R u63 Z2811 63)⟩,⟨⟨Z481,Z3988,Z481,Z481⟩,(R (R Z1317 u89 89) u122 122),Z2154,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨(R u70 Z676 70),Z4079,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1488,(R Z2381 u112 112),Z3514⟩,⟨Z886,Z1629,(R u52 Z2656 52),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,Z951,Z1701,(R Z2721 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3934,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),(R u7 Z1965 7),(R Z2906 u116 116)⟩,⟨⟨Z564,Z4010,Z564,Z564⟩,(R u27 Z1382 27),(R (R Z2219 u105 105) u123 123),Z3337⟩,⟨⟨(R u71 Z729 71),(R Z4103 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1517,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1000 u116 116),Z1754,Z2768⟩,⟨⟨Z421,Z3954,Z421,Z421⟩,Z1200,(R u71 Z2004 71),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z610,Z4030,Z610,Z610⟩,Z1414,(R Z2299 u61 61),Z3390⟩,⟨⟨(R Z789 u112 112),Z4123,(R Z789 u112 112),(R Z789 u112 112)⟩,(R u63 (R u27 Z1541 27) 63),Z2547,Z3633⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3896,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1056 u69 69),(R Z1821 u44 44),Z2793⟩,⟨⟨Z457,Z3972,Z457,Z457⟩,Z1277,(R u57 Z2078 57),(R u125 Z3186 125)⟩,⟨⟨(R u6 Z648 6),(R Z4051 u100 100),(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1452 u61 61),(R u48 Z2343 48),Z3446⟩,⟨⟨Z854,Z4150,Z854,Z854⟩,Z1601,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3713⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3916 u100 100),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1102 70),(R u6 Z1918 6),(R u63 Z2820 63)⟩,⟨⟨Z496,(R Z3992 u100 100),Z496,Z496⟩,(R Z1321 u122 122),(R (R Z2166 u105 105) u122 122),Z3308⟩,⟨⟨Z686,Z4084,Z686,Z686⟩,Z1493,(R u48 Z2387 48),Z3522⟩,⟨Z896,Z1636,(R u52 Z2660 52),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473861 ok2473861)
