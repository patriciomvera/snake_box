import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17248936145) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 3449251) (lf 1351717) (lf 1351717)) (lf 8523341855) (lf 52233044189259)) (node (node (lf 9961593105864873607174) (lf 141304358969569) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 828759099802173604) (lf 14227767303) (lf 828759099802173604) (lf 828759099802173604)) (lf 8412670172896167501956) (lf 53332690034767)) (node (node (lf 2080579607) (lf 3162407) (lf 2080579607) (lf 2080579607)) (node (lf 11745452199) (lf 123156577386536) (lf 11745452199) (lf 11745452199)) (lf 1679437) (lf 15772442819)) (node (node (lf 10805813397) (lf 3342667) (lf 10805813397) (lf 10805813397)) (node (lf 136351858458792) (lf 16644882534) (lf 136351858458792) (lf 136351858458792)) (lf 12470404363979179180050) (lf 131407411765419))) (node (node (node (lf 1089541) (lf 1859763) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 3539327) (lf 125906229436579) (lf 125906229436579)) (lf 4094042145) (lf 122610245001371)) (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 17046683655) (lf 129204227498147) (lf 129204227498147)) (lf 15503843527) (lf 140202833862815)) (node (node (lf 119307280507017) (lf 3211569) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (lf 14027432133) (lf 125909316706469)) (node (node (lf 6375596055) (lf 3490133) (lf 6375596055) (lf 6375596055)) (lf 105015911276715) (lf 1531270608053633044) (lf 13429788191944845393964))) (node (node (node (lf 1368199) (lf 1711436585126035516) (lf 1368199) (lf 1368199)) (node (lf 6912598055) (lf 13422862408) (lf 6912598055) (lf 6912598055)) (lf 13624713411) (lf 53332555767885)) (node (node (lf 14161191059) (lf 3260687) (lf 14161191059) (lf 14161191059)) (node (lf 7315267629) (lf 15033171985) (lf 7315267629) (lf 7315267629)) (lf 110514274869385) (lf 12986944728738600452128)) (node (node (lf 10404224882845128286226) (lf 3359035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482805) (lf 126457259802696) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 131407143526567)) (node (node (lf 53328528793625) (lf 3375461) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504349) (lf 14967054535) (lf 139104127590605))) (node (node (node (lf 1286289) (lf 1720444884026638398) (lf 1286289) (lf 1286289)) (node (lf 57727649128485) (lf 16912523388) (lf 57727649128485) (lf 57727649128485)) (lf 55531042054213) (lf 139103053766861)) (node (node (lf 86321931657363) (lf 3522841) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 102264782405656) (lf 1433647) (lf 1433647)) (lf 58829979607107) (lf 6913040483)) (node (node (lf 1286173) (lf 3178821) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 128657491050586) (lf 846777897163571364) (lf 846777897163571364)) (lf 53331750412361) (lf 59930565173323)) (node (node (lf 3422855203) (lf 3457387) (lf 3422855203) (lf 3422855203)) (lf 139100905971885) (lf 16711885001) (lf 17114718439)))) (node (node (node (node (lf 548899) (lf 17248919729) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 3391869) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705583) (lf 51133398212635)) (node (node (lf 1302663) (lf 17249050849) (lf 1302663) (lf 1302663)) (node (lf 828759099802157192) (lf 15033171975) (lf 828759099802157192) (lf 828759099802157192)) (lf 56630151028807) (lf 69825498701855)) (node (node (lf 10671562903) (lf 3408169) (lf 10671562903) (lf 10671562903)) (node (lf 16040452263) (lf 16644374568) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 59930162520133)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (node (lf 33539064487963) (lf 138554169589866) (lf 33539064487963) (lf 33539064487963)) (lf 14295916691) (lf 1071986469458493610))) (node (node (node (lf 565253) (lf 17181909208) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 1187845) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969645944864) (lf 990912328639266970)) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 11274616849) (lf 129205167055019) (lf 129205167055019)) (lf 40136939708425) (lf 140202699612367)) (node (node (lf 119309428007061) (lf 3375413) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187603) (lf 119859250413626) (lf 3557187603) (lf 3557187603)) (lf 15906480325) (lf 125909249589412)) (node (node (lf 10805829783) (lf 3440987) (lf 10805829783) (lf 10805829783)) (lf 7010609527555859234970) (lf 121510330785941) (lf 15906726093))) (node (node (node (lf 79791760533807327459983364) (lf 141304224522429) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 14630821978) (lf 127005338443943) (lf 127005338443943)) (lf 15235342531) (lf 68725987057693)) (node (node (lf 7748434236364146507923) (lf 3195157) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 90673421238059478307651620) (lf 15435874321) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 114912455598217) (lf 141302345490653)) (node (node (lf 102815008792731) (lf 3506491) (lf 102815008792731) (lf 102815008792731)) (node (lf 1387141674136125476) (lf 139651399532616) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 14027448519) (lf 127008761233574)) (node (node (lf 6509830173) (lf 3506533) (lf 6509830173) (lf 6509830173)) (lf 4094074925) (lf 122060287918278) (lf 69826438324327))) (node (node (node (lf 1417349) (lf 141304358887615) (lf 1417349) (lf 1417349)) (node (lf 10920940888539839889416) (lf 1105937) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 117111478853827) (lf 123709890928797)) (node (node (lf 117108525670547) (lf 3277083) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 123155503644696) (lf 7449485359) (lf 7449485359)) (lf 129206509478091) (lf 7181492323)) (node (node (lf 6241361947) (lf 3227975) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 125359358771296) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448525) (lf 13355938164705535475786)) (node (node (lf 6644097059) (lf 3309933) (lf 6644097059) (lf 6644097059)) (lf 1135011022429913244) (lf 136904298930389) (lf 17114718383)))) (node (node (node (node (lf 1597573) (lf 1153052362329948336) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3506557) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 12765570287955625001034)) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 58827026554915) (lf 15435874311) (lf 58827026554915) (lf 58827026554915)) (lf 13490512067) (lf 15101321435)) (node (node (lf 18143619768341) (lf 3162411) (lf 18143619768341) (lf 18143619768341)) (node (lf 26941189365801) (lf 109963242962996) (lf 26941189365801) (lf 26941189365801)) (lf 6241755205) (lf 59930430971941)) (node (node (lf 2214846491) (lf 3293521) (lf 2214846491) (lf 2214846491)) (node (lf 11584834534455804051498) (lf 139654889193596) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14698569923) (lf 68726792478821))) (node (node (node (lf 1613957) (lf 140754200232120) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 10201636888) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 53332555817037)) (node (node (lf 5570207763) (lf 3195149) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 12482723857) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 57729796874249) (lf 9371954918371161129118)) (node (node (lf 7969822186296669536392) (lf 3506485) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 128655343566906) (lf 3959840803) (lf 3959840803)) (lf 5436465227) (lf 61029942616103)) (node (node (lf 12819095707) (lf 3318163) (lf 12819095707) (lf 12819095707)) (lf 846779546229620890) (lf 121510330671253) (lf 130307900350637))) (node (node (node (lf 7379382255801213173892) (lf 140754468700348) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035923583082487942) (lf 15301910628) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1613893) (lf 105181121517887267174711324)) (node (node (lf 46732801122323) (lf 3227927) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 2031633) (lf 15906218155) (lf 15906218155)) (lf 972888033719779464) (lf 123709890961569)) (node (node (lf 120409073885339) (lf 3408193) (lf 120409073885339) (lf 120409073885339)) (node (lf 1387141674136010772) (lf 126458065109076) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14966972619) (lf 57731273498665)) (node (node (lf 123705863938201) (lf 3424615) (lf 123705863938201) (lf 123705863938201)) (lf 8389107741) (lf 122059885166742) (lf 69826438324271))) (node (node (node (lf 1679533) (lf 140754603065534) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 11274616839) (lf 101716168335525) (lf 101716168335525)) (lf 125908377182403) (lf 139103053717661)) (node (node (lf 117110136316053) (lf 3490079) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 16644243480) (lf 4228243495) (lf 4228243495)) (lf 120410416439491) (lf 7181459491)) (node (node (lf 4093878293) (lf 3424585) (lf 4093878293) (lf 4093878293)) (node (lf 170427658059798) (lf 138553498501216) (lf 170427658059798) (lf 170427658059798)) (lf 15101206729) (lf 131407546245347)) (node (node (lf 11476967587) (lf 3482023) (lf 11476967587) (lf 11476967587)) (lf 516155) (lf 136903762026649) (lf 140203773485263)))) (node (node (node (node (lf 1335443) (lf 811059) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3408255) (lf 99517145063587) (lf 99517145063587)) (lf 139650796044446) (lf 12765570287405265141786)) (node (node (lf 139273) (lf 3260675) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 2031623) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15503794375) (lf 15101321423)) (node (node (lf 1261025489527668744) (lf 3309867) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11879702701) (lf 125356405981236) (lf 11879702701) (lf 11879702701)) (lf 14027432139) (lf 13134550210374361710628)) (node (node (lf 2080595991) (lf 3375445) (lf 2080595991) (lf 2080595991)) (lf 11584834533905444192282) (lf 51132995624981) (lf 68726792478765))) (node (node (node (lf 319495) (lf 208915598770268) (lf 319495) (lf 319495)) (node (lf 6912548903) (lf 12080685108) (lf 6912548903) (lf 6912548903)) (lf 6644359235) (lf 68725718605909)) (node (node (lf 5570256915) (lf 3326221) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 14227767313) (lf 3020251173) (lf 3020251173)) (lf 12101532530700077023240) (lf 53332689952801)) (node (node (lf 32437673631771) (lf 3424567) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170899) (lf 116561655005256) (lf 12148170899) (lf 12148170899)) (lf 5302214727) (lf 13208337187768711561254)) (node (node (lf 14966841503) (lf 3440993) (lf 14966841503) (lf 14966841503)) (lf 4094124077) (lf 990909030104334484) (lf 15906676941))) (node (node (node (lf 630801) (lf 69826438225983) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 15704563818) (lf 22542605918217) (lf 22542605918217)) (lf 55530505150531) (lf 123709890977949)) (node (node (lf 46732801187861) (lf 3408153) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 17046683665) (lf 12684992677) (lf 12684992677)) (lf 50033081294923) (lf 9445746397716005126304)) (node (node (lf 120409073868947) (lf 3522881) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447589) (lf 139652204838996) (lf 103916265447589) (lf 103916265447589)) (lf 16040845519) (lf 1925227)) (node (node (lf 1008894837687255184) (lf 3228009) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 103916399665309) (lf 14564368537) (lf 16040943847))) (node (node (node (lf 647185) (lf 141304359002361) (lf 647185) (lf 647185)) (node (lf 97318121808009) (lf 12482723847) (lf 97318121808009) (lf 97318121808009)) (lf 125908377247941) (lf 9298167940976811278492)) (node (node (lf 7822230218758660702340) (lf 3178789) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (lf 981897982156300482) (lf 15369789603)) (node (node (lf 10805813403) (lf 3162443) (lf 10805813403) (lf 10805813403)) (node (lf 136901614280873) (lf 16644866148) (lf 136901614280873) (lf 136901614280873)) (lf 5704933443) (lf 130307900334251)) (node (node (lf 12013854883) (lf 3473779) (lf 12013854883) (lf 12013854883)) (lf 516143) (lf 136903761928345) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 548871) (lf 17248936113) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 3187075) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 52233044189211)) (node (node (lf 1302673) (lf 17249067233) (lf 1302673) (lf 1302673)) (node (lf 792726454291169416) (lf 14228185172) (lf 792726454291169416) (lf 792726454291169416)) (lf 1630279) (lf 69825498701915)) (node (node (lf 2080563219) (lf 3211559) (lf 2080563219) (lf 2080563219)) (node (lf 12819226795) (lf 125355600674856) (lf 12819226795) (lf 12819226795)) (lf 5436448843) (lf 15772442787)) (node (node (lf 12684894365) (lf 3457357) (lf 12684894365) (lf 12684894365)) (node (lf 136351858458776) (lf 138553901154406) (lf 136351858458776) (lf 136351858458776)) (lf 1745107) (lf 129207851638955))) (node (node (node (lf 73733) (lf 1728691) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 1105925) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969645944864) (lf 999920078253867210)) (node (node (lf 1319057) (lf 3449251) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 17046757502) (lf 129205167038635) (lf 129205167038635)) (lf 8486430125394151096454) (lf 14967070927)) (node (node (lf 119309428007063) (lf 3244337) (lf 119309428007063) (lf 119309428007063)) (node (lf 434227) (lf 139650057355316) (lf 434227) (lf 434227)) (lf 14832771277) (lf 130307497435301)) (node (node (lf 6375858207) (lf 3539285) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 12544200348022960848916) (lf 13429788191944442740780))) (node (node (node (lf 1630343) (lf 1711436585126035516) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 14227767301) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14161584323) (lf 68725987057749)) (node (node (lf 10403111059) (lf 3293455) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 15033573472) (lf 4094009381) (lf 4094009381)) (lf 119311039013063) (lf 1585320401457250336)) (node (node (lf 10404368998033204142098) (lf 3391803) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834789) (lf 128656283091016) (lf 33538661834789) (lf 33538661834789)) (lf 7449862223) (lf 131407143297191)) (node (node (lf 6509830175) (lf 3391845) (lf 6509830175) (lf 6509830175)) (lf 68723570860085) (lf 14967054487) (lf 139104127590573))) (node (node (node (lf 1417361) (lf 1720444884026638398) (lf 1417361) (lf 1417361)) (node (lf 57727649128457) (lf 17046683653) (lf 57727649128457) (lf 57727649128457)) (lf 55531042086981) (lf 139103053766813)) (node (node (lf 99516071190675) (lf 3162395) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 109961363914776) (lf 3288719403) (lf 3288719403)) (lf 12175256455500821782594) (lf 7181475939)) (node (node (lf 2214830107) (lf 3195205) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571348) (lf 16644784218) (lf 846777897163571348) (lf 846777897163571348)) (lf 53331750395977) (lf 59930565173291)) (node (node (lf 6644080675) (lf 3539307) (lf 6644080675) (lf 6644080675)) (lf 139100905971869) (lf 14564270233) (lf 16040911055)))) (node (node (node (node (lf 9518817198302440767492) (lf 140753462198480) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3416479) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 52232909905995)) (node (node (lf 1433735) (lf 17249018081) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 15033491552) (lf 1400875) (lf 1400875)) (lf 56630151012419) (lf 69825364451407)) (node (node (lf 10671546515) (lf 3424553) (lf 10671546515) (lf 10671546515)) (node (lf 16040583343) (lf 138549740404776) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 59930162520101)) (node (node (lf 14832607389) (lf 3211601) (lf 14832607389) (lf 14832607389)) (node (lf 33539064422427) (lf 139653681234026) (lf 33539064422427) (lf 33539064422427)) (lf 1794259) (lf 1062978719843958954))) (node (node (node (lf 1122437) (lf 17181909176) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 1089553) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 175926021586976) (lf 999919527894007962)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 11275477032) (lf 129205167022243) (lf 129205167022243)) (lf 44535120453641) (lf 140202699612319)) (node (node (lf 6789122479188201341064) (lf 3391797) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 483379) (lf 123157785346106) (lf 483379) (lf 483379)) (lf 15906611405) (lf 1062975421309026468)) (node (node (lf 12819112095) (lf 3490139) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 121510599237829) (lf 15906726061))) (node (node (node (lf 79791760605864921497911300) (lf 139104127525053) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 15033171973) (lf 127005338427555) (lf 127005338427555)) (lf 14161633475) (lf 68725718556749)) (node (node (lf 1220629) (lf 3227925) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 15436226662) (lf 11879686315) (lf 11879686315)) (lf 972891882211819716) (lf 141302345490649)) (node (node (lf 120407194837147) (lf 3522875) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387141674136125460) (lf 119860995244116) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14966989007) (lf 130857387475110)) (node (node (lf 6509830169) (lf 3539301) (lf 6509830169) (lf 6509830169)) (lf 4094074909) (lf 122060287918230) (lf 61030076833871))) (node (node (node (lf 1679493) (lf 141304358756543) (lf 1679493) (lf 1679493)) (node (lf 10920940892388331929608) (lf 1187975) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 125907571876035) (lf 139103322218701)) (node (node (lf 117110136283283) (lf 3391773) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 125354526933016) (lf 3154468903) (lf 3154468903)) (lf 120410282221763) (lf 6913024067)) (node (node (lf 2214830101) (lf 3342663) (lf 2214830101) (lf 2214830101)) (node (lf 1396149972701069334) (lf 126458870415456) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14027448521) (lf 13355938164705535475754)) (node (node (lf 6644129827) (lf 3342701) (lf 6644129827) (lf 6644129827)) (lf 1135011022429847708) (lf 123709622493337) (lf 140203773485287)))) (node (node (node (node (lf 1204359) (lf 140753461969072) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 3539325) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866527) (lf 12765570287955625000986)) (node (node (lf 1695919) (lf 3195139) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 15436144742) (lf 58827831894059) (lf 58827831894059)) (lf 127007083520195) (lf 123710025195727)) (node (node (lf 1261025489527685140) (lf 3195179) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3288719401) (lf 116560312827956) (lf 3288719401) (lf 3288719401)) (lf 7315497029) (lf 59930162274341)) (node (node (lf 2214846487) (lf 3342673) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 14698569875) (lf 59930565189709))) (node (node (node (lf 1105927) (lf 140754200232120) (lf 1105927) (lf 1105927)) (node (lf 2751782947) (lf 11274616837) (lf 2751782947) (lf 2751782947)) (lf 5033730115) (lf 68725987057755)) (node (node (lf 1812127763) (lf 3244301) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 12483436602) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12101532530700077023300) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 3522869) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840787) (lf 16644522042) (lf 3959840787) (lf 3959840787)) (lf 5436465223) (lf 61029808365607)) (node (node (lf 14966579355) (lf 3342687) (lf 14966579355) (lf 14966579355)) (lf 855786745484361882) (lf 990910679573217476) (lf 139104127639757))) (node (node (node (lf 7379454313395251101828) (lf 139104060407996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035923583015338118) (lf 15435874309) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 46734143692867) (lf 123709890978005)) (node (node (lf 29139004497941) (lf 3277079) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 2031761) (lf 11879686309) (lf 11879686309)) (lf 972891882211819656) (lf 9445746397716005191888)) (node (node (lf 102815008776339) (lf 3440961) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447603) (lf 128657088397396) (lf 103916265447603) (lf 103916265447603)) (lf 16040714443) (lf 57731273269289)) (node (node (lf 725166411895472272) (lf 3457383) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570810925) (lf 15101272277) (lf 69826438291535))) (node (node (node (lf 918828892453732484) (lf 140754602934462) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 11275395112) (lf 101716705222823) (lf 101716705222823)) (lf 117111747322053) (lf 9298167940976811344076)) (node (node (lf 117110136348821) (lf 3277089) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 138548666662936) (lf 7449468967) (lf 7449468967)) (lf 129206509461699) (lf 15504023779)) (node (node (lf 6241361941) (lf 3457353) (lf 6241361941) (lf 6241361941)) (node (lf 170428463366166) (lf 139653010145376) (lf 170428463366166) (lf 170428463366166)) (lf 8265082710607389065360) (lf 131407546245323)) (node (node (lf 12013838499) (lf 3359091) (lf 12013838499) (lf 12013838499)) (lf 4228341807) (lf 136904298930377) (lf 140203773485231)))) (node (node (node (node (lf 1597587) (lf 679987) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3441023) (lf 125905424130211) (lf 125905424130211)) (lf 139650795946142) (lf 122610379350219)) (node (node (lf 270353) (lf 3293443) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 2031751) (lf 102816082665643) (lf 102816082665643)) (lf 13893165251) (lf 17114603743)) (node (node (lf 101715094462613) (lf 3522861) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879702697) (lf 126455917625396) (lf 11879702697) (lf 11879702697)) (lf 13758980293) (lf 13134568224772871192612)) (node (node (lf 4228112411) (lf 3391829) (lf 4228112411) (lf 4228112411)) (lf 105016045559979) (lf 46734814781461) (lf 68726792429645))) (node (node (node (lf 581639) (lf 208915598770236) (lf 581639) (lf 581639)) (node (lf 3154436131) (lf 12482723845) (lf 3154436131) (lf 3154436131)) (lf 6644392003) (lf 51133398294557)) (node (node (lf 10134659219) (lf 3162383) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 14228267092) (lf 7315234859) (lf 7315234859)) (lf 12101532530700077006856) (lf 53332555735073)) (node (node (lf 50031738724379) (lf 3473719) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (lf 6375989323) (lf 13208364209916567142438)) (node (node (lf 8191210140627843104918) (lf 3490145) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124061) (lf 990910679573102740) (lf 15906676909))) (node (node (node (lf 368669) (lf 210015244632158) (lf 368669) (lf 368669)) (node (lf 57727112241189) (lf 2031621) (lf 57727112241189) (lf 57727112241189)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 83417800140907063963435012) (lf 3424537) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 17046839422) (lf 15906218149) (lf 15906218149)) (lf 58829979623499) (lf 9445746397715736690848)) (node (node (lf 837756402579759250) (lf 3547567) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 123159932829786) (lf 103916265447573) (lf 103916265447573)) (lf 8781650092566125297862) (lf 61030211084387)) (node (node (lf 1335331) (lf 3359083) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 15101272265) (lf 17114718443))) (node (node (node (lf 385055) (lf 17249067261) (lf 385055) (lf 385055)) (node (lf 101716168319113) (lf 12483354682) (lf 101716168319113) (lf 101716168319113)) (lf 7822338331541218279556) (lf 9298154428528259072156)) (node (node (lf 7822230220957683957892) (lf 3195173) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 109962437656616) (lf 11879702695) (lf 11879702695)) (lf 1053955576194228418) (lf 15772475619)) (node (node (lf 10537361557) (lf 3195211) (lf 10537361557) (lf 10537361557)) (node (lf 136901614280857) (lf 138553766936676) (lf 136901614280857) (lf 136901614280857)) (lf 5704933395) (lf 130307900137643)) (node (node (lf 12013887651) (lf 3506547) (lf 12013887651) (lf 12013887651)) (lf 516127) (lf 9150593986187708924056) (lf 17248936173))))) (node (node (node (node (node (lf 286739) (lf 16040730801) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 3219847) (lf 55528088969251) (lf 55528088969251)) (lf 4228341791) (lf 51133398278219)) (node (node (lf 1433745) (lf 17249050873) (lf 1433745) (lf 1433745)) (node (lf 828755251310133384) (lf 14630469639) (lf 828755251310133384) (lf 828755251310133384)) (lf 43435608825923) (lf 53332690034719)) (node (node (lf 10256524826167014998022) (lf 3309863) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452267) (lf 126455112319016) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 8634112179769926238370)) (node (node (lf 14832378013) (lf 3490125) (lf 14832378013) (lf 14832378013)) (node (lf 136351858360472) (lf 139653412798566) (lf 136351858360472) (lf 136351858360472)) (lf 14698586323) (lf 1071986469458690250))) (node (node (node (lf 172037) (lf 15168323762) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 1089543) (lf 125905692598437) (lf 125905692598437)) (lf 175926021685296) (lf 999920078253867162)) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 10200743953) (lf 102816082649251) (lf 102816082649251)) (lf 1646665) (lf 17114587355)) (node (node (lf 101715631349909) (lf 3260721) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959857203) (lf 109963645616186) (lf 3959857203) (lf 3959857203)) (lf 15906513101) (lf 129757741859012)) (node (node (lf 86441664369572614550798358) (lf 3359067) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911211163) (lf 1531274456545656852) (lf 15906726117))) (node (node (node (lf 1122313) (lf 141304224653533) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 14228168788) (lf 96218610196643) (lf 96218610196643)) (lf 15235326147) (lf 53332555767837)) (node (node (lf 12013723795) (lf 3326223) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 15301640209) (lf 7315234853) (lf 7315234853)) (lf 114912455614601) (lf 1585320401323032608)) (node (node (lf 10404369013426501148690) (lf 3440955) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 33538661834773) (lf 16644636744) (lf 33538661834773) (lf 33538661834773)) (lf 100949364644900102929465414) (lf 130857387704518)) (node (node (lf 2214830105) (lf 3424613) (lf 2214830105) (lf 2214830105)) (lf 68723570860077) (lf 14967005335) (lf 9298226494919463764140))) (node (node (node (lf 1679505) (lf 1720444884026638398) (lf 1679505) (lf 1679505)) (node (lf 10920688686960707141640) (lf 17046741118) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 97926090784102505085681668) (lf 123709890928845)) (node (node (lf 117108257235091) (lf 3195163) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 116558433779736) (lf 3288719399) (lf 3288719399)) (lf 12175328513094859710530) (lf 6778806339)) (node (node (lf 1946378261) (lf 3342661) (lf 1946378261) (lf 1946378261)) (node (lf 828761849185206420) (lf 138553095848026) (lf 828761849185206420) (lf 828761849185206420)) (lf 12396576851988690042896) (lf 59930564976683)) (node (node (lf 2886000675) (lf 3178861) (lf 2886000675) (lf 2886000675)) (lf 851282596235411612) (lf 16711884953) (lf 16040911023)))) (node (node (node (node (lf 1204357) (lf 140753462198448) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 3441021) (lf 55528357437477) (lf 55528357437477)) (lf 8523341871) (lf 52232909905947)) (node (node (lf 1695879) (lf 1157564759124410592) (lf 1695879) (lf 1695879)) (node (lf 58827026571307) (lf 15301640199) (lf 58827026571307) (lf 58827026571307)) (lf 12027628456416746422278) (lf 69825364451359)) (node (node (lf 711652314142883974) (lf 3457321) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8781505959783715651750) (lf 139649252048936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 55531981545509)) (node (node (lf 8117414157133615939732) (lf 3244369) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 32439015923739) (lf 16913465468) (lf 32439015923739) (lf 32439015923739)) (lf 1728707) (lf 1071985919098699946))) (node (node (node (lf 1220741) (lf 140754200232120) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 1187973) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 175925887369248) (lf 1810525)) (node (node (lf 1812111379) (lf 3211529) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 12080021521) (lf 837765199746654370) (lf 837765199746654370)) (lf 57729796874309) (lf 17114587343)) (node (node (lf 7969714099905612644488) (lf 3424565) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 417827) (lf 125356808634426) (lf 417827) (lf 417827)) (lf 8707854109071898132676) (lf 129757741613220)) (node (node (lf 14966595743) (lf 3277149) (lf 14966595743) (lf 14966595743)) (lf 855787295844221082) (lf 121510599237781) (lf 139104127639781))) (node (node (node (lf 110512261243017) (lf 140754468831452) (lf 110512261243017) (lf 110512261243017)) (node (lf 783718705347707014) (lf 15033475168) (lf 783718705347707014) (lf 783718705347707014)) (lf 15235375299) (lf 68725718556701)) (node (node (lf 29138736029715) (lf 3277077) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 15704342545) (lf 11611234469) (lf 11611234469)) (lf 7969930299079227113608) (lf 123709890961617)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 1387137825643986964) (lf 123159530176596) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16040730831) (lf 1071983720075411622)) (node (node (lf 87046200935750735069642768) (lf 3359079) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8389107765) (lf 118761350283414) (lf 61030076833839))) (node (node (node (lf 1417373) (lf 140203773386943) (lf 1417373) (lf 1417373)) (node (lf 10920940892388331913224) (lf 10200743943) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 117111747289283) (lf 139103322218653)) (node (node (lf 99516339658901) (lf 3522845) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 126454038577176) (lf 4228243499) (lf 4228243499)) (lf 129206375243971) (lf 6913024035)) (node (node (lf 4093911069) (lf 3375433) (lf 4093911069) (lf 4093911069)) (node (lf 170428463464486) (lf 128657893703776) (lf 170428463464486) (lf 170428463464486)) (lf 14027432137) (lf 13355929156955920744490)) (node (node (lf 87650737709102135901454371) (lf 3285391) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022027194524) (lf 136903762026697) (lf 131407411994831)))) (node (node (node (node (lf 1335431) (lf 140753327751344) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 3359103) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015844126878) (lf 12765570287955624935450)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 15704342535) (lf 58827831861283) (lf 58827831861283)) (lf 13893181639) (lf 140202833862875)) (node (node (lf 1261021641035644936) (lf 3244331) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3288703017) (lf 119858847760436) (lf 3288703017) (lf 3288703017)) (lf 7315628109) (lf 13134568226422340206660)) (node (node (lf 4228128799) (lf 3227987) (lf 4228128799) (lf 4228128799)) (lf 11584834534455803985946) (lf 1744981) (lf 59930565189677))) (node (node (node (lf 73735) (lf 2072701) (lf 73735) (lf 73735)) (node (lf 3154452519) (lf 11275378728) (lf 3154452519) (lf 3154452519)) (lf 5570601027) (lf 53332555816989)) (node (node (lf 5570224147) (lf 3260685) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 13422362641) (lf 1417261) (lf 1417261)) (lf 12101424440460528091144) (lf 53332690051153)) (node (node (lf 7969822190145161560200) (lf 3359031) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550840499) (lf 138550948364346) (lf 12550840499) (lf 12550840499)) (lf 6376005711) (lf 13208364209916567371846)) (node (node (lf 12819095703) (lf 3375457) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 990910679573217428) (lf 139104127639725))) (node (node (node (lf 237585) (lf 1153060608667254972) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 15436128358) (lf 1384489) (lf 1384489)) (lf 55530236715075) (lf 123709890977997)) (node (node (lf 46731190542357) (lf 3293463) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 16912449553) (lf 12685025453) (lf 12685025453)) (lf 972891882211803272) (lf 8302034753247350751392)) (node (node (lf 120407194820755) (lf 3473729) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973740197) (lf 16644735060) (lf 101716973740197) (lf 101716973740197)) (lf 14966972615) (lf 57731139051561)) (node (node (lf 1008894837821505680) (lf 3539303) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723570810909) (lf 14564368585) (lf 69826438291503))) (node (node (node (lf 253969) (lf 1153061708313116862) (lf 253969) (lf 253969)) (node (lf 101716168335497) (lf 12080021511) (lf 101716168335497) (lf 101716168335497)) (lf 125907840344261) (lf 8265136760400524181660)) (node (node (lf 6641530511650192507012) (lf 3424547) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 139648178307096) (lf 7449600047) (lf 7449600047)) (lf 129207314800843) (lf 15772459235)) (node (node (lf 6241624093) (lf 3490121) (lf 6241624093) (lf 6241624093)) (node (lf 1396149972701069334) (lf 126459138850916) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 1728595) (lf 131407546245291)) (node (node (lf 15235063971) (lf 3391859) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 123709622395033) (lf 140203773452495)))) (node (node (node (node (lf 1597603) (lf 203416228479026) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3473791) (lf 99517413499043) (lf 99517413499043)) (lf 4228358193) (lf 122610379350171)) (node (node (lf 401425) (lf 3326211) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 16912449543) (lf 129204361732267) (lf 129204361732267)) (lf 127007486173379) (lf 15101321375)) (node (node (lf 101715631349911) (lf 3359023) (lf 101715631349911) (lf 101715631349911)) (node (lf 11879686313) (lf 128654940913716) (lf 11879686313) (lf 11879686313)) (lf 14832738507) (lf 13134568226422339960868)) (node (node (lf 6375596059) (lf 3424597) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 1531274456545771588) (lf 68726792429613))) (node (node (node (lf 1122439) (lf 208915598639164) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 12483338298) (lf 56628003266595) (lf 56628003266595)) (lf 97322144410151951708749891) (lf 68725718605901)) (node (node (lf 10403094675) (lf 3211535) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 14630469649) (lf 3288703013) (lf 3288703013)) (lf 114912455614661) (lf 1585320401457348688)) (node (node (lf 50031738740763) (lf 3506487) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824083) (lf 123158724870216) (lf 12550824083) (lf 12550824083)) (lf 7449731147) (lf 13208364209366475784230)) (node (node (lf 1318945) (lf 3514795) (lf 1318945) (lf 1318945)) (lf 8389107771) (lf 14967054547) (lf 16980484301))) (node (node (node (lf 630813) (lf 210015244632126) (lf 630813) (lf 630813)) (node (lf 26940786663433) (lf 2031749) (lf 26940786663433) (lf 26940786663433)) (lf 46734412161093) (lf 139103053766869)) (node (node (lf 83418980732527781374738436) (lf 3473689) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 92369177608216) (lf 15906349229) (lf 15906349229)) (lf 58829174300739) (lf 9445746396616225063072)) (node (node (lf 981871590655615122) (lf 3424579) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973625493) (lf 125358956118106) (lf 101716973625493) (lf 101716973625493)) (lf 1712209) (lf 61030211084363)) (node (node (lf 2617548835) (lf 3391851) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 16711950553) (lf 16040943823))) (node (node (node (lf 647199) (lf 141304359002337) (lf 647199) (lf 647199)) (node (lf 101716705222793) (lf 13422362631) (lf 101716705222793) (lf 101716705222793)) (lf 8412634141899923931268) (lf 9298167940976408625308)) (node (node (lf 1237015) (lf 3227941) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 116559507521576) (lf 12819243183) (lf 12819243183)) (lf 1053962173398221003) (lf 15504007363)) (node (node (lf 12684861595) (lf 3244363) (lf 12684861595) (lf 12684861595)) (node (lf 136901614182553) (lf 139653278580836) (lf 136901614182553) (lf 136901614182553)) (lf 6107586627) (lf 131407411962059)) (node (node (lf 15235113123) (lf 3539315) (lf 15235113123) (lf 15235113123)) (lf 1040447) (lf 1794139) (lf 16040960209))))) (node (node (node (node (node (lf 548883) (lf 17248919761) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 3375485) (lf 29140078338083) (lf 29140078338083)) (lf 8523341883) (lf 51133398278171)) (node (node (lf 1695889) (lf 141304224751841) (lf 1695889) (lf 1695889)) (node (lf 828759099802173576) (lf 14630838362) (lf 828759099802173576) (lf 828759099802173576)) (lf 56629748359235) (lf 69825498701903)) (node (node (lf 10268893331) (lf 3375401) (lf 10268893331) (lf 10268893331)) (node (lf 12819226791) (lf 128654135607336) (lf 12819226791) (lf 12819226791)) (lf 6241755211) (lf 1876069)) (node (node (lf 12684861589) (lf 3490127) (lf 12684861589) (lf 12684861589)) (node (lf 1531963) (lf 16644915306) (lf 1531963) (lf 1531963)) (lf 14295916739) (lf 1071986469458690218))) (node (node (node (lf 303109) (lf 141303956054201) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 1106053) (lf 125906229469349) (lf 125906229469349)) (lf 175926021685280) (lf 999920078253801626)) (node (node (lf 1712273) (lf 3514795) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 10201735192) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453701) (lf 14967070879)) (node (node (lf 119307817394325) (lf 3309873) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187619) (lf 116560715481146) (lf 3557187619) (lf 3557187619)) (lf 14832738501) (lf 129757741858980)) (node (node (lf 10805829787) (lf 3391835) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 121510330785989) (lf 16980484331))) (node (node (node (lf 40134926082057) (lf 141304224653501) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 14630469637) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 68725987057741)) (node (node (lf 12013756563) (lf 3178773) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 15302008932) (lf 7315365933) (lf 7315365933)) (lf 119311039013061) (lf 123710025212113)) (node (node (lf 87421711769747) (lf 3473723) (lf 87421711769747) (lf 87421711769747)) (node (lf 29140480991253) (lf 138551887888456) (lf 29140480991253) (lf 29140480991253)) (lf 14027448523) (lf 130857387704486)) (node (node (lf 53328528777241) (lf 3457381) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860061) (lf 14966907031) (lf 1957999))) (node (node (node (lf 1286277) (lf 141304358887647) (lf 1286277) (lf 1286277)) (node (lf 10920940892388331929636) (lf 1187847) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 97926681079912863791333380) (lf 139103322218709)) (node (node (lf 99516339626131) (lf 3244315) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 119856968712216) (lf 4228259887) (lf 4228259887)) (lf 120410416455883) (lf 6778806307)) (node (node (lf 4093878299) (lf 3211591) (lf 4093878299) (lf 4093878299)) (node (lf 846776247694688404) (lf 139652607492186) (lf 846776247694688404) (lf 846776247694688404)) (lf 12396644407632502292496) (lf 61030076801067)) (node (node (lf 3422871587) (lf 3244397) (lf 3422871587) (lf 3422871587)) (lf 1135011022429913260) (lf 123709622493385) (lf 17114718415)))) (node (node (node (node (lf 1335429) (lf 130857723101360) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 3473789) (lf 55528894308389) (lf 55528894308389)) (lf 8523341855) (lf 50033349713947)) (node (node (lf 1433759) (lf 3162371) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 15301927012) (lf 58827831877675) (lf 58827831877675)) (lf 12027736546106338197510) (lf 12913153249393756454942)) (node (node (lf 1253401) (lf 3522857) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (lf 7315529805) (lf 59930430971973)) (node (node (lf 1302559) (lf 3260753) (lf 1302559) (lf 1302559)) (node (lf 94902964506261946789871642) (lf 17047683198) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1728659) (lf 1941613))) (node (node (node (lf 1351813) (lf 16711876792) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 10200743941) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1597507) (lf 53332555817045)) (node (node (lf 3422724115) (lf 3178765) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 12080783412) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120437257) (lf 17114587295)) (node (node (lf 7969822190145161576596) (lf 3473717) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 417811) (lf 126456320278586) (lf 417811) (lf 417811)) (lf 1695823) (lf 1892455)) (node (node (lf 10671579287) (lf 3342685) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 119311307415701) (lf 130307900350669))) (node (node (node (lf 6198790635083801870468) (lf 140754468831420) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035920284480454790) (lf 15301640197) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8338874188302428700867) (lf 105180088500219139439820828)) (node (node (lf 46730922074131) (lf 3211543) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 15704662122) (lf 12684992683) (lf 12684992683)) (lf 936859236700815496) (lf 141302345474265)) (node (node (lf 120407060603027) (lf 3375425) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464594523139899412) (lf 125358553464916) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13893198023) (lf 57731273498697)) (node (node (lf 123705863954585) (lf 3408231) (lf 123705863954585) (lf 123705863954585)) (lf 8389107757) (lf 122060287819926) (lf 69826438324303))) (node (node (node (lf 1679517) (lf 140754603065566) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 10201653272) (lf 97318121824421) (lf 97318121824421)) (lf 125907840311491) (lf 139103053717709)) (node (node (lf 117108525703317) (lf 3359007) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 128653061865496) (lf 7449468971) (lf 7449468971)) (lf 129207314784459) (lf 7181459523)) (node (node (lf 6241394717) (lf 3408201) (lf 6241394717) (lf 6241394717)) (node (lf 170428463464470) (lf 16644833376) (lf 170428463464470) (lf 170428463464470)) (lf 15101206733) (lf 13355938164155175485482)) (node (node (lf 11208532131) (lf 3309935) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 119311307448473) (lf 131407411994799)))) (node (node (node (node (lf 1597575) (lf 811091) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (lf 139650796044462) (lf 12765561280206010400794)) (node (node (lf 1187857) (lf 3227907) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 15704580202) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486189767) (lf 123710025195679)) (node (node (lf 1261025489527685128) (lf 3260715) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11215841098488869093392) (lf 123157382692916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 100344827939109294114947140) (lf 13134568226422340206628)) (node (node (lf 6375612447) (lf 3342675) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 51132995625029) (lf 68726792478797))) (node (node (node (lf 188423) (lf 68726792364093) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 12080021509) (lf 56628003282983) (lf 56628003282983)) (lf 6644342851) (lf 51133398294605)) (node (node (lf 3422773267) (lf 3293453) (lf 3422773267) (lf 3422773267)) (node (lf 3288703019) (lf 13422960712) (lf 3288703019) (lf 3288703019)) (lf 12101532526851584983048) (lf 53332690051105)) (node (node (lf 1269787) (lf 3408183) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 139650460008506) (lf 12148170915) (lf 12148170915)) (lf 7449747535) (lf 13208364209916567371814)) (node (node (lf 14966579351) (lf 3408225) (lf 14966579351) (lf 14966579351)) (lf 4094124085) (lf 972894631594852500) (lf 16980484325))) (node (node (node (lf 368657) (lf 2089087) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 15704342533) (lf 26940786663461) (lf 26940786663461)) (lf 46734412128323) (lf 139103322218715)) (node (node (lf 46732801155093) (lf 3375385) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 16912621692) (lf 15906250925) (lf 15906250925)) (lf 1663051) (lf 9445746397716005191840)) (node (node (lf 120409073901723) (lf 3506497) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740181) (lf 138552693194836) (lf 101716973740181) (lf 101716973740181)) (lf 16040714439) (lf 1621353597059530792)) (node (node (lf 1008894837821472912) (lf 3211625) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 103916399665325) (lf 16711885013) (lf 13503516619794991923246))) (node (node (node (lf 385041) (lf 140203706269886) (lf 385041) (lf 385041)) (node (lf 101716705222821) (lf 12080701492) (lf 101716705222821) (lf 101716705222821)) (lf 125908377215173) (lf 9298167940976811344028)) (node (node (lf 7822122132367603810436) (lf 3522851) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91277957943850287122169894) (lf 98967321215016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129207314768067) (lf 15369789635)) (node (node (lf 85837127663781805736280084) (lf 3539273) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973658265) (lf 128658162139236) (lf 101716973658265) (lf 101716973658265)) (lf 6107603027) (lf 130307900334283)) (node (node (lf 11476983971) (lf 3424627) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 136904298930329) (lf 140203773452463)))) (node (node (node (node (lf 873787397950718084) (lf 1859795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3506559) (lf 125905692565667) (lf 125905692565667)) (lf 4228259873) (lf 121510733373595)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 16912539772) (lf 102815948431523) (lf 102815948431523)) (lf 15503777987) (lf 140202833862863)) (node (node (lf 101715094462601) (lf 3178801) (lf 101715094462601) (lf 101715094462601)) (node (lf 797232803100295312) (lf 16644472884) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906480331) (lf 130307497681093)) (node (node (lf 4228112407) (lf 3473749) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 1531274456545771540) (lf 13429720636300764741676))) (node (node (node (lf 1237127) (lf 1711436585126035516) (lf 1237127) (lf 1237127)) (node (lf 6912532515) (lf 13422362629) (lf 6912532515) (lf 6912532515)) (lf 13356277955) (lf 68725718605853)) (node (node (lf 12013707411) (lf 3244303) (lf 12013707411) (lf 12013707411)) (node (lf 4094042157) (lf 14630920282) (lf 4094042157) (lf 4094042157)) (lf 119310502125765) (lf 1585320401457348640)) (node (node (lf 50031738707987) (lf 3522871) (lf 50031738707987) (lf 50031738707987)) (node (lf 837768498751226002) (lf 125357748158536) (lf 837768498751226002) (lf 837768498751226002)) (lf 6375989319) (lf 131407143526599)) (node (node (lf 2214846489) (lf 3539297) (lf 2214846489) (lf 2214846489)) (lf 33539064504365) (lf 14564352199) (lf 16980484269))) (node (node (node (lf 9887797121271134814212) (lf 210015244501054) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786647049) (lf 16912449541) (lf 26940786647049) (lf 26940786647049)) (lf 55530505183301) (lf 121510733455517)) (node (node (lf 83418980840616371454885892) (lf 3490073) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8707709976289488486564) (lf 98966247473176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979639883) (lf 1859683)) (node (node (lf 981886983818403986) (lf 3490115) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 126458467762266) (lf 103915996881045) (lf 103915996881045)) (lf 53331750412365) (lf 61030211084331)) (node (node (lf 2885984291) (lf 3441003) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 15101272217) (lf 16040943791))) (node (node (node (lf 647215) (lf 17249067257) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 13422878792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670172895966150788) (lf 1826911)) (node (node (lf 1677910035) (lf 3309861) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 119858042454056) (lf 16040468655) (lf 16040468655)) (lf 1053962173398212802) (lf 15504007331)) (node (node (lf 14832345243) (lf 3293515) (lf 14832345243) (lf 14832345243)) (node (lf 101716906541208) (lf 128658296356966) (lf 101716906541208) (lf 101716906541208)) (lf 6107586579) (lf 131407411962027)) (node (node (lf 8338730055520019054755) (lf 3252619) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341871) (lf 52233044189267) (lf 16040960177))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1e3318bc693b7210450388ab13b627cc3b4860b1039351e40f85b6990717646414d4587e2109a6a1c46b0e51350640a82ff101534fe122828492e727c44b94d3d8fc61d1269dc78f0e4934e623b85ba9a6f295c3c88a4e9a6b0b640394d3387fa2172698c37b105934be1bd882a9a5b20e4694cc4f140d228e52d88a31a5134ae3ed8bfe9a5331ac5178d218bca20a2653ca0d1071229e50589089147296c6358a2f0bca348451b80fd004e0094191834d125224b449888ab1146229c50a8a0d1342329c01480251a5230542e58a430aea162c2d1862f148d34a633f8d2514c621e43528a5f148e349e1e68c489a4b0ff442f4d23804e008c11c875304d134866358a2f1a3f0dec68ec5e5105d346e11387269a331efc68bc3e1109d32661f183e11931345637a88249a27089c688c6f50f4a1c9a29bc5350a6d31ae6358a5a99331ef403948c58052009464c489f8102227c4624d0f87860e4a685c8210f0d34264838268999b162c6664cd599aa1692673c99b141626da635c029004a008c6738d0b0bba175c5258a431a120fbc0e583fd023231ac5314d0d90361682684c5d7148617746848a4a98d72364450899b0b4a18bc6358a469a17339c4144d098052009401181cb0232236446d88a11146266c4a985a5084e18b432183b510a2297a682c43f0945339e07e8029004a008c6738a63110221e45258a5f0396046446c88db1142228c4cd89b91a0a305464c8a429a0b19fc35286bf0c66291a673c3fd19cd33de3e9885a99cf33dc6828a43194e00a401280230396046446c88a1133616943218ce69a0f19fc42f4d0581fa00940118c150cfe217c50a88ab11ae04640e58ca69a070f6c4294d0182b20eca67fc7b900e5243e454890e99fb1e94407490b9402242a67dcc4f138133e6677883c99ef21fc5314cf5999e0d42679cc5f183531160148027188933c623b8724998f1ef46634cef974224b2676cba1133933ae370873499d31b8439c4ce7910a297a672ccc91211338e3568ce18fea21ba66fc4990e89337635f8cdb90b6336662789b498d321c4634887299af0c1c04a4cd5933a1b1445189b899a72f2450a4cd18d161f3c4324ccf9256254229bc53710b524ae505892a999b1a442e54ccb92de332650589c2998f1efc0394cc59766241a46fc9bd11bd30de61b885c99871f2439e4cc188e616ca65fc935142e253a471ca0311c532f61da8426997706e420d4cb990be150c42e4cb7884e32d631683b510a132ce2c586a50c4932c634d8872995f0cd41d64cad8d0622f60408143117a239650288e499570f6c1d64ca986be1caa653c88b1495329623c8072921b0ef441e48a5914a2432651c81d194324a450b89f2993f1a8c27a862a993b11b42d94c9b8f8601ca64cc6430b49325e33f885a992b1f844384c9394162822648c633191f2284504883c991b313c4944c8b8bae20a2644c5dd110220a2643c5d7105d32162eb8c838b061732640c87f18ff17844144c7d976624a263dc68310bd31e633f85ca98ef160c2e9869b0b9531d635385d098e316146384c7389ee18aa638c6530c4931be45e87d5010131b6454893298d71a944394c698d5e1fa404a4c679156285442e4c658f6e2052631c8a71341318624185cc98bf168462ec9c713e2267a62dc34d18b3268462bc9bd12613156505899a98a70de44174c5197ae24ba627ca1714293136410836098971a942e84c498c6620f2623c4890e693116370871898870e444a0c8ab128131060138025069930fe24c8c30987b11dc26a4975914e25d261dc7ad109d30e62f68828986f280450d4c3589321d224b4c9ff12d130ce374881c9863160c2ea85cc985f1f844094c2d8bba30ae4458828985312642f08749103e1732613c8e9122f27b448b4c25864a0f0c1a44c23864608e41a68c218e7224a460fca171399307629380729837118438c4c198dc21c5a60bc57710392fe628e8bf8982b160c2eb85ca82230c8c50a8a1b1156228c494894f12720d2c213811106dd25864bc8a0312c1304e39487270a521eec0394c118e521c9c294847a9803155c6004c0f8fee155c04a4c0d85561e32605c7d90f19302637187910ed1301e3718791175a1da4602ca071807285c4ed4c01861602525ffc87f10dd2ff637f801e97f71b8c3b74bf98a3e21325fbc413082202525fac6f910492fce3f38bf190f621ba5f7cae901ae2c5a5f6c36d0e6e2fae49d8be993e2274a5f3c23f04822e965d2800a97cb032c2cf4be3869208043954be188261abc43b4bdf81960d325eec18b07592f6e1d681b90c492f660ac862497af22944e34bd588c216725e9c23906d92f462958784979f1aac3548094979b2284495834a979722844cd859e979322ac4cc4bb5801608445da4bc78cc201ca5e2c3df0f652f0e19d833d003d2f063c3878d05ba147c0394bbf8bc61732458c8bd112b017c44a88b0911f223c0054bbd8e0213dc3c54bbb8e021c0c00f4bb981b22ede0058bb580be223c50188ae9767285c49a49899176280c4c447b38f6a1ecc0394bb189ea1aa43114baf880e21725d6c3cd10752eae24c85c89753118459e4ba789e2113a5d2c0811126281445e4ba3917a02025d0c8a314192e7e22284410f092e762418738973716342c7801e9733091c3a44b9781d616da5cac0f10b6d2e4e0ad800d00e5) (q (ReplayFast.packedGroup 6 0x1e3c3c8880f0fb22b3a734c2470e8d399e5558239008e09a2732c88b0db5398e3e3885c9cc30cd468a4e5f91162b4a61ec0a7014230f26e9cad31b2b1edc05380a51ba5356e2c185c88d9f19ec6ca86b30d9e356c5694e5d8de6089c3944e5b9342315e62b834a9cb311442ce4e579766266272ac3b5109d394e3718716917f22fc0404d9580c201946ca86749ca31edc6ec4e4f8f8e2042726cd6f1049336666c86be9c97382c1b74e498d8a391e4de89ba9c8b160c5d54e4397fe2b4a720c01b02b2376a602cc050ed538fe43f8ad29c73028c050837b0be238e271ec5751049229e4538a089c771e3c39348ab878620f233dc8ab0cf6322c5694db38dc236ca714c08314d6046c05d810c9c3f20f41078a15942631b41a448ab9c3e38a433f862d010e020c36486b10c3a2b5c56d80850106106c6928a151156281c41e83b5079a0ef45578caf156538e607881349c6f34a441e4e358f8e38ce41c8e319a52216a717c1cb079a38b635f883d1c57324c4db4e298cf6021c041865d0cce1ac2630c0fd18c1389e19183489c3b032c70e49cd926a27341b6873707de1f1c4384e25921626e2711c0eb06cd387e70f8ad29c430e0407883849c3f0184032869b0d4a19e443d8c8b0cf5387622885b69bbb083c60c467b80ca018433d869b0d4a19d233dc67b0cfe377470e477f8efe0eca6eec7a7014e02946ee88149c3b2b3c56d88a110b6386e3e3899b15a5319605380a510262114407499b814e029444288129143029c0528a15143222ac45089c115a622144cd8c65158d266e37187591baa20a44cd8daf0e35386605380a11c2f12642f084d29c2b17844174e1383961afa708c0d70699383e3708dc89c1b20a45694e0b9436382650089389c0f286c702ca0113a1380e107834918a2306a700ca1f18c616726ffc6fb0f0919ee03280610cfa1a4433d4dfd9b5a0db44fa8a0b126d37ee1918df9915627cc40e4df78032006c3824bfd94d628b437e8bfc9beb0ed441e4df386460d2a6f8c3db082937be05380a50fb61e9c4084ded8f8e203a6f5c1f5104937a663e836e9bcf19743114cfb99f61c5a6f2c3b510a5378e1bc882a9bc307043614d83814e02843aa8d829bbf195c4284ddd910a2b4a6edc4fb0c5531ee1fb8c7a9bb321ec4274dd790f621326eac0a7014a1e3c3c88ad71ba7221440a4dcd9442256621388a9915225626ccc7f910252f263e4873484b308044cd88a111b224dc4a88ad304b23664555820f155e2f2419a8dcd06c92f261008d991556083c5578ab3179237360658dcc9ba326646e7c8ab13e636b26e6c5dd0bc217945618ab7154e372e0e58d4e9793080405180a106ca0da419083b507e20dbc1b680fd04ae04ac2118aa70396096e2ee8ac284b32b4c4cd88a112de254449b88d904022b3c5e48aaf06f20dec5558aa71b962acc1f8832b06da08c412d825704b208e456585dd0bc236bc5618ab7096e072c241842302321d241da80cb10420d9a6e5cacf1336228449b8ad317922abc19a837b154e0de4555882711b2080438380a50bba17845618ab70396011c08c80cb06ce0f6c6ab4bc9904e080437180a50142083c555837d05062a9c118832306da0fbc1fe8adb0bae36bc55d887301ae1a9455f8577182e16845e489f29b9308e439b4ba1974227126e3c7c90e6d371612b84249b87117c38a4dc187e20dba6dfc8891099266e4cd8ad29b7b190c41c4dbb8f2220ea6d9c2390e7136c62bc857b176d362619b8339003d266e6c48aab040a08344e1899b159e1b8c6d785e10bca175c55b8aa715761d5438a878f0f221e4c56b8db10c5a16942ce85791b6536e6442882a9b6f045c6dac935142e235a6d9ca671452025c06780d5176d36c6442884c9b5b0cac40e4d89840202940508d8915962b4c14182890462209c1bc8aaf064636b26d7c5e10bae2adc2308aba9b5b1c1c05380a5185e204c56d87c707fa36ae1b68c371271224e50288929b530724458c8b1010130be05380a500ca018c3f08c2f1b4f1f144074da585860af42164da386460dba6c4c2011b1236644138ad29b431dbc3b5850909c5367e3e48d329b3b070c1fd842a9b33029405082889b1f0de41444d89814e02946cc8d891b1d366e069834a9b331d3c5698d978bc22ada6c7c9c3159e1b8c38a8d8f156e118455d8d958bae2b4a6c9c3b7084d36460668be69b1f17845694d8d90f621c2617c0a7014a21ec61748af915e017a448c67f0d0622426c5c0d70b3d22463118abe911f22444474d898f1e20526c3c3cd1079361606b834a9b07133c55b4d8188c235fe38a8c5d0b39327e2c58c9e9afb0a3c14a86130c2204ec09f84e109b62eda6bdcc510e2d25e6501897887d3110428d847e87cf0fa403683e69af316143124d7790a2213c3388cc69aeb1b843718b810fb22e1a6b9c83d1ae3281c4558a15175d35be062810c9adb149429087249ad71f9412587469ad32fe427c4d3d894234f26b3c52b00e619b43e24d658a4e11ea6b1c01d093e1d143a487e5049935862f085dd1679357e293847e9abb1f944094d5b8146029c56185dd0db5356601f80430ba1355e0318065014e1f1440a4d5596921d545be4d53805e00c452087530eaa29545288d518de61ca26a7c047023135362eb8b589a9735245a08755160935263a7875115f5130e2e584c30ba1) (ReplayFast.packedGroup 6 0x1d143a586ff00820c1c1264ea18646352c74a8ea09d5300b401885b69d433a74750820f0e2e271c4f8899f076e2c9c5928b29190b15dc5ea49339d4e1fa43f387db1b5e21fc4998c850d4a162c33088731ab202540d881b50c561744659c44709f53216499884b031632cc43f8daf1d4e1f9c3f483230fb61f841da8ea900e201a416c8eab002e2a4c54b86e9190a2a3c39688290b563592642cd4919093aae04a86af10e606d46448c150ce9321601f804314fe32145394ea99266062c1a083e49b5b083c5c9c46119f924ce43f8daf1d4e0c8c6eb82dd0f6e1ef441485e50bba24cc352858b10e618940d8817d172532ce43f8daf1d4e1f9c1918341105620a41be85e10bba1ff475482dd10961edc1f2817d196624ca5e7c58b0c4924ce41a8dad0fb61f841da8933179e2dd45ae8aeb16ee035c3748c17194332841a54bcf8fc20ed42308bcf16be2dac57685770c5e035c72d859c9d53213440a818b1bdf0b541f247fd8ffa37ba753cdaf10fe21bc438869b0d5a1abc41485e1082a0bf4752c80d10261ef42b94ea386820dfa642ce03190a2a0a750ce951d3a3a7c5a88e0316813a7674a8afb15fe393457e4e678b06175c2da4e4d88c2305c38a8bd713f137be2b98523109936be43f80a5014e1b3c6ca8def1bae214456383b51c9a2acc409878f159e1b8c43f87e1159620ac41485e50bc236bc12c8aa7156e1d3c38d89c3138e282c4f88909125e362455783791ccd393643f86cf10a20ed46eb878f1b2a2b1c6f78acf0dc60f6c55788290bae17946d7825915762a9c38d80d70646272c636834a9c1b02545fb86af10e52f3e43d8dd710521ffc3c787e10fb63a541da89330e9e118470187151382271c50b89f1125e0d2c1a480d7040229bc5188add00a20a0c11889cc9267375c3de83b50fd21f9c3ed8a411ac229fc5718cc701ae05f41a58bcf12662cec4ad85770c5e268c2cf4dad9c1a1fa43f387e11c9a36b46eb8e5719163a7274fc20f1cfa377274eca9b012a160c2da85b9011217543578d0510e639be0da85d09b5b1f843ed8e95076a0d043f487e70f8e2d545418a4515722a045218b51012a375c0c786af0f1e331c439882907be06d42f285e1164e2b9459c832513a636b42ba8d919cde17424f9c01b003a397a4e9c74f13f227cc4f88a17138e274c49487150e6a1cdc1a58455091236425e7cbcf08971894313844b09f53a5637086e316fd3a160be862899cb339413448bb940622ea741cb25064a207273ecc51069139ee22084fa9caf00b40c38cc69c9b38345bc8c8b169d383643d887f171932666eb88511932160c7068cc71c8700b401885b89c1b160c0c383e30b6a175c58f4c999626291464c4d89864a0d2267ec59d18ba1c62632cbeb06d930f643f882897871e4441c4bbb945a29ac6c449c5814e02943ec8cfc937717b461e499d9402267249cc3a7104924d60e586bf114326ec4de8a1f1a491dde50089c48d9f1b3c33d808314d6162c5698e0d0bca22842e88e4d0cf62b4c36788a11c1a319433d86cf0b1624e456988a10ba22f0c56588210dbe03f470685e1156e1794553865d157628b4535862d17761bd406180bb158e18ac6d7874f1cfa1ddc49a8c1b0402390c557832301ae0dbc72b85a49c8724e405380a506ce212440a49359382271c50b89f1126a267c2ce881b06dd31962c585d10bca020c535808700ca3a0a5e1c08700ca2ff437d8e8091432b4c70685e1127229ac04388a108923192450c9390d9e162c33d8a2d14d62094721862b1cf20e8c1d38bc31cf6127c56588a10f4e2ef2450cadb12722b3c3e488a11a65390e49c8ad31c1a17845358087088e319663284a291b7280446d4e0d95a624e44428e0c9c7f3a1450e493992722b4c03080650bae177433e493995ae1b3c2c5867b0c5a172c07e8e43155e38fc74a8ab31156283450089391d370fc46d14e99880e0dba74ac62d0d9e19ec2c585cb01fa17245168a6b1786111c31583a31cf62b6c732c3fd1d1938fe3678ad30cf6162c2e58e651c86172405380a5010a018c5168a6b010e019474a8107104a2ff45dd8449094630f43e28e3f1d2f1fe44074e3f95a638fc4144e958b16172c05280a1010a020c0318a2d14d6021c032810d0b16172c00c88251d021bd437d822f04a60a0c748c37f105d390e3678e650ca62b0c569867b0b16172c0418a6b010e019471c8aa7021a35bc0618e9115b62094740862b0efa390a748c58b0b96030c04380651d2a0fbc2038e9115653a562c585cb018603f456b8857010a020c04380650836072c7488ab3077a0cac749c427197e0dba748ce4107662094747c7830c55399633d8ad3014e028c03080651cca19f2746c3231d0e361a4b8ca0112e139162ea8e449d1705b435f4e898dd21f246e44e87941a38241b7493f92b624fa632c6cf0b1619ec0428063145a29ac0438065093e31944128bc31cf218ac27d87a70fb21e1c0fd82ac98cb1cfc6324e8597d21cd2741c10d1d03006c0618dda9cff1e0c1d94e7d9cfa0ff456d4e7d87de39ee33d8e3f10e539e604180611cef031c0ad4e758036127c08685d09ce7072c36246cf8d9e2b4a738c87b0fc221ba737c4a3003600742248e5f867e2092367ce5f0d9e20a272fc8851cbd39b6703885a9cbf19ec05386cf0146018403286791cbe1b6a735c0a7014a))) (q (q (ReplayFast.packedGroup 6 0x119276ec6ff1731012601180488acf027c2b34565813e1592025c0230095036e01280da8a4b029c2924d05808634126b2c0311ac9357e0188d5e9adf00fc6b744a38086128a029c03d00a515ce053857281eb00b407a40f9805a03e207bc02d01ed03ee01680fa863f029418f41d38146074a0ebc0a303ad013e01e804e83b3028c0ec4051807a0142600c0431801043601f810c84a30104128424d8082093223dc03108f5075605181d4849f010412742538082094a23fc03108fd11f6018847c890300c4240422f805e08ba116c02f045908ae017822a9cf7146c73d43e980620fa276dc1cb084d3b660c5867d1daf01c41f64c3389ea188a4faca0b13ea30ca76accc7109d1536406854d10293b4e21f874893c327c44f04ed1881a2172767c04d02693b361a4892d940224b24eeca0b13b93b2e3d487ab00e53b2615183aa917722ec0404ec785a20aba762c6491d870f5441e4ec185ea0bcc1b64ebf881e3af6344885e9d7705cc1a548b780be26c445b4eb98c662d2a75bc0fd06e1325e64b85c89127224c0054d0b9a160eaa75ac2e705ca0db2759c2a907553ac6065834a9d5f262c4b1ca0512c53ab60fc81f707553aae31988389413282c504883a9d4f17e44174ea5847e1bb439b48318bc220c2750c7c910b526264c480809d3b0aac1d54e8b89221732741c3350755383610083489be311ac3924dd1861e08c41434dcf892217226d7c6a510ed36462c588249b0313cc2274d7f88ea1c925e0c3b3075605f45e04cff8f7633fa4e8ca0113a21cda6acc32b080e0e4a684c5850cba21446bc8ccb8c460b740be8bf900e510660da81b91829105e20c808f082d32ce50689b90c923a2c41e4c37986e274264cc6710cde01ca634c66b0cda01ca13dc27b09a9305e037807107c930461b28361030e03da4e9c3bd16612686608893380621ca2292c5250ae50d4e3708d80856321fc6d78c7f1d0624cc4d082b10112022c5138a771bc60d4c6f888511bb235dc3c787a70f7e331c0c487b7144e0054547822d06ce0c8475649c386561ff61f8836c86a721fc43887c71d060ac4549893314ee31fc53f8de314e61d4c3ed8a970dd208e439b89cf141627d44e18daf13a621cc34d87fd0116005c00a89a11052175c2de8c9915061e3c3db8a8f0e0a0d4c19088248563274c6d7887f18d2274c43f8c7f1b5e0ac43f482fd10de1a6c7524bf78aee35fa5f6c9f51039212e25386bc86a7305c38a846116750ac66d789d317ee3a0c43f8c7f012a1abc0da886f19121ff41a9858d0946173c2f2884b05612e6e11c89cd8dd22fb2158ce8310fe24cc65982511046207c4e98daf012a1abc6958c7f10560dfc64c87b70f7e29445ba8b3f16ee2cb45758b0305622e6c1958239008e1ba43a981ff139a080450b8d089967207c415837914722c645cd87b718cb086c393484b93a636bc04a81b50d5e21fc63f8e8306a615d460a8c891a562fdc4d089331d2a212c415837916222c3c58a8b171626118431789c79ba21672425c9d31b5e02543578d2b1d063a540da887f18fe0d4c2c684a30b9e179443787c7182a32245fb83ef1a96212c5938b5115fa0cac11c8bec909736bc43f8c7f1d0624cc4d089d3012a1abc4378d2b18ca271c41185750ffa352c43f882b06fe212c64ccdd9102a0f8418f484b9d2a1e3c42587bd0cea06241b3820119fa1c5c23089c11b9e2c92632cd4b1d2a21fc6eb885119321e3c415837f07c6331c5208a3d14920cac72649c790fe18b46eb8851193220ac1bf83e3198e29343178a4886a721fc357886f036a30546958daf13a62fdc1f789a11d0631fc6c885cb0ba2179424184a30892209419089c71bb20d4c41549c78f8e1e3c3db882b06f2319474a8d4b1966271c5a88b4115da11840238715199612da659cd4b1d3931965ba8b3f16ee2c0c3748753138f08e463287349343274c6d7887f0d4a162c439886f1a5635643f48095036206d4312862b0ba2198465949339d06274c43f8c7f1b5e0d0449986a50b1621cc4378d5917ee1fa404a81b51b2124ce1a08e8310fe31fc70689c71342005400b8a27151e1edc4158829109a37642eb85dd0316359449983dd0cea1cb4291822b04ee20524d0c9d31b5e21fc6348e831c1a271c4e9887f18fe36bc5fb8c3d1266175c2f288511bb218b43db8b7516ba2ddc5968b4f15d615dc374832501ae26842cf4e8393a636bc43f87e11ce220a443886af0b821d2c66bc04119ad38364e98daf10fe1e9c3ed8dd910e23a9c1cd8bf70f12005c6b449c790fe322c74a89d310fe31fc6d789c70f1e21346ec862d126632841918e0d14fe2a1c541846118af15dc2ce89a19342305c4de89fa938f274c43f8c7f1b5e271c62b8ca18fd210444384c5786463ab470649c793a621fc63f8daf187a24cc75085e50bba21446ec862d0a5615cc75589c693a71ab45f949c786463ab474a8341012a063c357887310de06d43e38d910aea274c4e38ca108c21d3c2ce8b2f15da268406b83b718ad274e1918b2716722ae45408a4316a22b941db89d31039271e74a8323138e1184650cb2516762b8c2bb83b701ae328474149c78e2a271c4f8899f0b3a16942bb80d715cd3ab674a8a9314fe2a1c541874f1c993aae18d87e910253a8661e85d710fe31fc4998dd90f4e1e3c428862d1d421f8473888710b82) (ReplayFast.packedGroup 6 0x3b6c09f813d03d610ec44988cf1efb04141b74f419e82322c5b74f7b8cfe3de607e8c149e833d046458b1e9eef15fc44b47a18f42017c4f54f7597da3dce50d8a21125a382445483f7076e10946c482571e1937a607e83f71bd229827b8c299122e23327a0cf411ecf322c5844f419ece3d047b8868319162d8a7b8cc8b1e262de27b7cac9152222c27b6c20f1c3b332449587191c3a0d327a0cc8b16de3d046458f671ed71a0c5b14f698f922eba7b3cc8b171d3d963778f638afa25727a0cc8b1e822e3a7b0c55d0d793d7e2ae88109eb717642d94f4199162e3458f8f5b1e822c227aec5630d793d6e1fb885f143624b45c086f3076e1edc6c482010e4d3d66100872c9eaf1ca439282db04553d566b685729ea70efc7a8c20b06913d3e2bf857d027a2e927a4c6f50f5a1e14426884f17f23d227a6c945135235f41c84f4b880e3c327a4c18b0ce93d1e06b862f0b3d3d164548a209e832fb420382391e813d0e2b088b09e83382c7864f3f94362864510892d128622a479ec34b07263b6c2138163015a064479dc14301ba3ce646588e69e6f1ba43e4895d1432216a79ac6f30e893cce37987249e6315242b94f2f881610244584f2d81ba22644664f2b827e2eda4f7c8cb11651f5e4f787d69e53027c04d86c2930723a44c18564957f2afc00b8013002a2642793c32512b93c765b88b01041e3c72792c89711cd3c8e46888be9e432fb478fc95d14313c765608a4b15120c9462a892b12ba1b943738325069a362406c80d1076a0efc44b8851116618b478b4f1b94322fb278cc6411e2f118c2ce4f1589ca225c4be4f1387ee2984788cc8d10bd3c3e4728ba294c30edc5304f0d86560db2785c29d0f113c262db843f0b993c1e5b7863316c53c1635686af002d3c0e1f883bd08493c061558bc09dff131c4074efd8366057277dcb730c662d9a77cccff00e63bde23c872a9deb092c3a64ef385563b2c3c34ef19d961e12777c0930aa23bb63c68a2305593bae021803f0b993ba60e586c09b8f1ba46e34ee39dc63b9e5c5879116f93b960d9815a9dc72e2c6b18b7c9dc33a5476fc7910e293a7e5c58b7d1ceb0ef46dd4db393b226946b1c6e30e2924ce017893297db101c42f4aa396fa2c346d98b84953f1c0c54dc33710492a5e2c3870110492a4e37e8744951f0d8c1b483370459014e050805294ff2da43198b5c9407280c53f883895172a1c33c85b2950f16dc0c485b295070ce42c4882494ff20ec1e18b170c662c5253dc2cb0f0d29de4c8863313ed29ce017802d06d129be02180410e99282e0f88a0a94d7083c6124a6986ca0d8c16c822c9407280c41c4a61864a2966107834894930fc42124a2d89ee113a513c5ed105d288e3c282d10f19285e0e5842c94170b341154a0586560fc411c836d197e1092501cb2b0c662ca2500c20d183127fe3a88e9e93fb1bf46b149fb8b1a39d200fca45003d27e653089f893ef29344fb49f194ba27c24f6ca6513d9276652c89d8937b29044de49b1947226c24d5ca311355269e52a89a6934b29444d24997946a265a4caca3d132926465248990812b28b404a498f945a263a4c3ca2b130d00f6015803c80672894019494d80422532029c02b00a5013e015804e80a300ac028404981320122025c0990095012601a8048809700d40254095944e025200bc0170129005600a80948027004c04a401f9506007a4fcca9f003d27de545801e93e32a6c00f49ed9546007a4ecca97003d26f653f801e936329dc00f49ab94de007a4d3ca93003d2696547801e932f29cc00f499594f6007a4c8ca87003d263e535801e930f29a400f408b8116007a044c089003d010e021801e8083010400f403d807a007a019c033003d2536511801e811b023400f403f807e007a02fc94d00bd002e4a6800a810326c4040489b9362226a4c2c9b1132125fe4d8897e91ab26c446a48b593da22d244ec9ed113922664f68898930727b44c7492593da2492477c9ff11dd225e4ff889692f727fc4ec48fd93fe23f2468c9ff11a1232e4ff88ca92bf28144bd4913940a244a47dca0511f5232650288c89223280c48849019406240247aca0111e910f6500843c83db28040f6495d94162fb20bbca0b02ed256e50589a69287282c4a142f7942e0bda460ca171181252e50b89a48593256c16448c392b6230a45cc95b117124764ad894a91c3256c4704545937a1512476c9bd11d923ae4de88ea834b26f40d2491b937a26aa28bc9f10a2d20764fe881c91ef27ec40e48f593ee2072478c9f9103916064cb858091df26542c04545930e151228bc9830a2d23b64c28516887b257421e48eb92be10f217bc91d05ed0b2648d82c883db23d40f648c391ee07b20d2c8f10349230647781a482ef23ac0bb48b991da05da040c8c3010122d6460808080bf22e402f48b39166017a44ec8b500bd002e44e800a9137226c00548999132002a44bc897001530363818c0c9c071d5470143538e9e0d4a6b1c0171ac52f9e01c8be69d03164c7404e75802e39d2720c5931c81355e0528d5699871ba46614cab866a32aa6eec7511bb935ae37f8d6a981f010c6074105806e0412605c6fb18150c5e04e8316839b026c0e640dd804a037206fc02501bd084e0138212842b009c10a42438072090a246c03b0919123e01d848e88cf00a423344658052)) (q (ReplayFast.packedGroup 6 0x254c7da8851076a0e4c09b8bce9f6b198c1db8edb1f6a331a7d8c9251ee63df450d8bec9ee73dcc107838717da19fc7de8fb11f753ef603080630d9e0f944284fb19f62162c6658663198d3eee3e38387109e213433183e505aa20327dcc7c710193ece0a18c27053123464688fb3175d3ede23085a49f67286c7bec92d076e3622468cbaf124a3ecc343868907ee286c4968f9f041e17f44688a2111520edc213809b1a121edc54648d1943624b47cf8a191286382419285fd109e0ed41a5839301a2035c0a188e711a23df27dacd2114613ece4928f7310b53ec63db8a509f5f178426a4fa18af21bbc47a4925955628d4492867f0b16332c5e386630cc20c941c38fa10f8e21641db8fa915ba3eb606b8edb1f57333c1a54fa98b1617942e585c90212041c0ad862b0a9e111c27d8eeb0f663e8e38182a10f0d3e865d78a3515562494344867f0b16332c5e382b51f4124961fb885f144222a450c8943143624b41db83f714e22aa42fe8d891f4e3e8c4924fa7876e3e960e184269f470efc19282b907ee0e427d0ca71155217f4492ca1b125a3e7c51088a91432250c19283f7076e34242128393069601fc056814311d2249418b4f9f864a0f04787c0d90695342651088a91432250c50d892d064a0fdc1db839307220d2c21280ad02860b8c7874503886e140c6848b8c9f3b005c00980409f370d2c0b283929f331dac284876e9f23011c25d4f8d8de61c9a684cb8f1a122d5279fc32507ee0edc7c64d098cba21342c28e431e7e2fb433f8ad31a113dfe107871c9e7f17f47984503886e140c79ecc8b16ad3cc651088a91432250c50d892d064a0fdc1db8f3c8a070e1c2818adb17f22d62281c3250bfa140c55d8a4515fa2ae45408f3f0cfe1a24343858b199619845e38f7f169e1f0c1fb83b71f223cc442e895312a224b44a1834b07260e440568f9782ca3e5617788bc9f230edc1928a1b14322884496894311523e361a58393084a3b6c21380ad02c60c4c06e88cb117d3dfe55d8a451e7e19fc2c58ccb178e198c3308f7f12a6286c6638f31909e0ed416a83f71db6217457287c70bca31fc4088f310b91332e428884d199618927bfc92d14c13cfe19285fd07ee0edc79f885e9e7702b479d4f418f66213a281c3870cba2144281884c97f31974428884d05ba16147218d0917f21eb43e0807302fa061c31485b91d0b154473d4bf98cba214442682dd0b0a390c6848e85030e01cc5fc8629017a3b92742c2dd0b0a197472185b50b7217b4294847d00e61104742450385ba399c0c383e4886f3d0421b8b2316422c4c58b8b150c5e15dc2818b191f160cac7bf4f8b962e31ec58a4f7f9436267447a859d0dbe3dfa281c32b0a053c562308b108a071a0c53a8a3717da18bc2bb8a1b1432287c4ce88f512b6391c2ce86e50dce1b8c30986110d7a118c09f85311e2910de21b850316dd1bb637586ed17493d2631b8f169e371f643a245039e8210dc5a68b5b0aee2c045b88b73064a140c78d8b691a422ba406b8f49125224c46fc8c630dbe16847bfc4510f6e1c927a4c577064a0d341008f490b3e26646fc86df1ea71edc3934f49864a0d2c1e0868d0d1618dc3018ac114962a24192834d0696082c1da889518762e8c5b6840905261f441cc885d1e3b24745104f1b96020c945308929126237e463186e316da25a43168d8b1bd3348457449698f4e2132281cb71064a140c5b48d2115d2035c5f68a1b133a24b42cf862d06960ed43db88548a073c7478d44379e8210dc5b38b8f16b218bc2bb8b0d15b22a84531832512d22df46908af501ae0c446c58503040226644d1867f1bf2238436f88290bc22d24023811501fa1ca44d0858d087e1742281c62f0aee0c941888d8b0406082c4cc8c55129637e44db86130c221af409d813f0876140c5db4969864a083c18889639a422bd221bcf41086e3dfa2cdc6450c822252247c3251ea510e61a688170b361c6221bc43716ae2d945c6868317da18bc2bb8a1b133a362c6908af2886f0c947b98bed0d061a243438b4b148e2a1455e8b631bd22d747a48ba3117e22ec4b189691a422b9c06b8f8b086e0c446c5820b1332267c4d18df912e631b41a583c1115e20a42f08b3b008e11742b184bb096a1d4c21c848e886f035c19286b70c8a190445783bf04160d4449489311bf2318c46f85a11a9e10dc2334f8b8d121a0c19285790af63e2c5428a471126080c4728abd064a035c1a68829125224c42f0894118c6237c59d85a51a9e11740e3889502860efc6ac4f49881221743e387d11e922d827c5cabd150a291c35b85990c8a19047c48f8b1f213e26101820b1b6137a63418abd150a291c3438689064a37a45d7840714c20edc4948bb3128237e41b78ec107261b943738ba30166224a6f4c6830cfe0c942ba8f8d1f122b9c2f28de90b953e4e63e8a609f13083c06b834d1262318c2d284611f113e3635b85991f1a3e466908ae69f1f31441a64f8d841e3e2e1a6893111be353c7c4cc7f16753e1e2308c5b933a1672188c0d718b6362a164c43b1432256c5108d7d0de2136c26f87611126223c4578ba3077e082c18882c89f0b15e42bd888e9f0719047ae4f818eaa306a5eac5770c5e2f527bfcaff15fa18bc2bb868314e228cc19283f7076e217c50d8a191442382447a894312b622a41c983910c22) (ReplayFast.packedGroup 6 0x310c7b3816902e60e4c7fcc34b125a25127b3c64f113a26b2001c537038e101c0018f6715f93fde00a89969f3700544f840039fee1d9c6458002979b22ac31683250786175c7338fc101962f32477c93712860e4a3b3c32507863e6a001c5fd064a0f0c7fc8a0d140e24b44a08c4f18823624247834b07260e4442e885f040602b417786890286239c47488cb122e037414c876711ea23bc0018ad11fe93fe62fe8325078622ac41d864718862b447fd8a5b1ff13fee42f8a1b1432287c46d892d1286391c620834b0726225444e80ad1fb2262c466807d0332064406e86c3022e011c2b24ff995323fc27fbcb551f8f0c941e18fc71f373b145068a07125a25047cd4fc79572290c2fe832507863f1c42f8a1b143224b47048c9312860dbc45583930332191c7ec4fc795022ae452185fd064a3fc47fa8c931f8e2b927fac6870d120c941e18ff1141a281c4968941189e0d2c1c9839110ba3fce0668f949fe31a1c3448325078622ac41d86471886225445b8ba313d23fc442e8a1b143224b44a18fd907253fc619283c30fa20bbc1c8879f128a24b45354c43864a310a4f7c9ef01b93fbe5088e470d7d3d763238f5c9fdb1f245c04feb8ac21b0a7f4c56117453f9e0658e669fcb1d8c14c4c6b804a008c63581149fc711dc3964fe18b0a16d27efc4770b653f761018bb69fb711c42d94fd9864a123c1a5889d015a3f5e47481428a6f071c29b896396e6190c4558a0d125a0c941e1834b171e035c4b14537838e101c29b8b6f1fae0c941e18fd910be234450d4fd9864a0f0c0ce8393128a234649688d09faf2c042fe8fd91582292c19283c31c763f5c42e4e3b864a0f0c3e887d505de2db45b583910df6251448e892d14263624535883b040238ec5b44fd9960217f45448a4b15823f6202dc325141a281c49688f512820e4c1c881eb0ece0a6402d820b028603441a74fd9864a0f0c7e58cb91faf286c50c892d1926250c7cf848f11560e4c3258f5f11c622ba7e5c325078622d445d88e918ce22ac41d864b0c9a22bc621c48f0576310c4944c67864a2834503892d12823d7c1c94537864a0f0c32188ab140e2504627839110ba217c17785370c8622ac5038c4f10be1a1c344885d07860c944a0839105de0e4c5088e47141a24b44ce8c930bfa231476a8c67155229c445a8ba311d2050c06c834f0b3e077c35b4fa981b20d3a633c99d1daa217c344885d05de24b41928d891f3e123c1a5820301ae3f1c63345378d1214dc5844f5f864a3e7c1a580d102853b562bd80d10b3d14de32188ab141a26744628a111c8e281c627892d064a0f0c6c48f9f091e0d2c54c8ad10406034429b4cb78dc2380a633caa514da14de21b84578d0e14da21bc8bb08ae2e8a0e3c437038e2c8c5908b17163e0fdc633885f143e288472388a91a422b7c0e58cb70d7d392e3718b1c98cf2abc51c867f0b16332c3168663178e392c56f81cb1daa253c7af8c669dab2abc51c8427076a3b527afc7c70f7e213c1da82d5084e255c7238f5f0d89392e5578a390b16332c5e386630cc20e1c2f28fa90b961f1c1958baf01fa392a6f4c0d502312fe6428884f0f862f1a22bc8af08ae224a4d9c6e70dca224a0e3c437070e071c5b88ac313662d345fc8b6e93672dcc5608a89064a17f41db8b6f081223461a580d71bd11a3e37986f516d6140e3e48b6c88130edc1fb83251252250462783930722217442f819d05de150c1dfc89f13661a3a0e3c4370a0623445858b911f962bcc5c680d714be2b5454e83250bfa0efc1a58929126225046278c63038e080c1058bed0d121a1c7e98ba308120e44177885c9fa7166c6c586b78af215ec44941c781ae0c942fe8b8d077e0d2c49888df1252313c4a08ad5153a101c1c9839110be21740ce82ef0cfe1a1c2c58ba311ca071c6a78113168e03f42f085ca838f06740e386b7028615ec1884f899262237c631892f12e62f5c06b804708c23eec6a786bb09750efe06b83c1077e101c1078b7b0402297c56a8a9d0b2a0c9441485e1168e3e247e9885d1436267447a85a11fab1b7c22887289fa71f1c7da8b830f9234445c44fd18dea1c9a7dac6f31e6a127c4d04f89864a15e42bd8f891f6a190422e89990b490efe06b8325069a24c46318929189e2ecc1df83c114be2b5454e840710be2174344868706de0db476080ff04663f3e45d8ba3117e225c457859b08ad3f360fb82ac9f9734845c64fc992563f1e2c58fc58bca3f0649b8a1906de217c63cc0fd18f13ed65d98941189e0db442f885d1d7e08cc3438fb491a3140c21b88d1064a0fc47e08af51f870edc7d64fc19a422e3a7dfc8e711d2225c44e864108ad3ef62f184990b993eee23087550b3a205c60d4fb59132225c47488bf02860bbc1cc4f7391762e8c457859b08c6169222bc57908ae1672468c5fd11a22c247b986890d0e0fdc5e7885d064a0edc7d68f7d864a2a645688f7d12522ecc4a0836f1f633c8c05983929efb0c947cf834b01a22a645688f231efa24da791c36f1d823c8c0824f7d92860e4c7ca83909ee717f45e78bec8a6f14dc35e4bcf943624b42478f9f064a310451088a91432250c1fb83b71f4e10941c983911b120d2c18981df01a2050c54c88e711d2225c48b8fa1053124966ca8ac691a324944688f73064a0e1c7de8fb10cfe21647dd8f7d128a)))) (q (q (ReplayFast.packedGroup 6 0x2dc41e183f70c062d3445e885f1972217471d8d09081228345038a13125a25044548f9f0726109c0ce8f3ba04a0732204c3f714962b0445e885d07862a24455883b0c721e3c2048a61184a2da41008ff4917b0f0c1928a1b143228844968c93128622a47cf88ab0726109c31c864b03223f62301c3f707860c942ca8f3b0cfe160c45e85d71ab6180c24188ab141a284c4968971115229841a58c25084a2da4065826104be16dc2288477096e2cf279dc3f707860c947e4885e9a130f0c1928d85125231b44a08a13072622ac0ce86391f9507ae0f58fe48c070c9431686031cce0e4c0658ff88ecf24b41a5405b864a34241e1805b155229c43b38afd0c8622ac5068a07125a250462783f720060e4c1c8885f197221740ce82ef174623947af4f31992624da02dcd09078601fc1928767080e400c7988643115628345038a131c12250462788a90726217c65c885d033a3f0c02d809d14913cc68018fc71695016e1928a0712820e441778393141a24b48168081116a2e8c48c88e900b615ec35b814304063ea2677ccef11552f36677834a8ecf34241e1807f064a165479886830d12101c2c1903d0ece2f345068a07125a25041a58f3b072540f65e6903b942622a48064f318b2a101c8018f3110bd38fe3e984891c7e33da81cc4770b6d40de6498fc0a05b0094013834ea04322ac71586bc9fff0f0c4558ec51076191c7fec79d115d3f2650d8a19125a324c7ff4f7581963ff26cdc131026606040ea4d099a12000c03f88851615342603f83250006366c4428a9d15aa2d5c1fb83b71d722bcc7ba86830d121a1c5b28fc90b1617947cf8d09175e3f044a18f949e7f17845d54d9b864a16546cd902d153a297c5b2868307ee0edc42f8a1b143228844968943115236241a5848f07220e4c8188425040604ec09f83131e7d3fce4a589b49e7f03744638911111e3d9414c4d9b80fe16542fe83f7205a3cc456a8a9d0b0a1654192885f197219fc34485d7182a03f46cd8af306de3f047e48bb31286253c79f4d9b90be1a2465c885d15aa2a742fe8325076e40c4810895312a224b44a18d9b06963fcc1c8502d80fe22140015027a03a399a7bec5ed1fbd3dc6733901d1af13dae2a784fa9e27409c311407f800601fc41a888c9cb31e943924bcf9196037203fc07f16dd0b26505878a80ff01fc7be8b5515a22a6452d8b8d161228644ad8a1b125a26741928f9f179e3dac5b185770c5e257430886130dbe135c09f813d05923c4c5c38b790f5a1e2c5058e590e552f3e7be807f16aa2c242fe8bce80ff3df42ca807f0d063cc203fcf7d205a2c245c68b63206640dc5c08ad11532165451088a91432250c50d8e05125a0c9424783f7076e3e9c79f8393072210946c4834b00fe04ec09f820304c2095c06e8dc71ee140de5848a1b125a0edc7898d8916f208047a9c6f31ea540a631a9028a06b2e1c3718b78a0672884454903187ee40be1db8edaa05b17f42ca8f311efb3df45b7502b8e062092814c13b0c253df67be8beca04f06cc3145025916a23ca286c6c30a1a1afa811c4d70f0940760bd80bd01e93df67be8325070e19fc3418b8d16c619746bc813707ee4074810c325076e3b6c1c9901f9286254280ec68316c6161433f8af10bb240744958fc0a03b161432e8e430b6616d46bc8623019605ec05e815b0882146c1a5809101060ed427d87b310a53aee1928ebaa0371efc4294f7d9efa2dba7cac32506960e4c1c880d1033a3e527becf7d1ed62fb280cc7ad10a53aee1e08ebaa02f166c5d150158a2a22527becbed1efa2d54809c4071d713df65aa86870d1217f42038baf076e3df27e1c03700720dd26cdc3250782366a75cc3251f85280e1458786838f0f1441d82bb0721000e00181c71646280c5898c8b1d7128063ce8a00a02303f474cc32b1d313e2e1fb900c9d73000c58f4a03955a28dc58b83870c863ae458a86830aee3e2c50d8a19143e324c4ad8e47140620f43098611058e14241e3838900be23d44c0843b0ec2139429886bca01f14642b94eb9962e190c5568a75146e2bdc58f84071d7228345038c93133a3824627885d10be32e4344858b20162b7c195836f1e1a3f0476080ff046617845d188bf0d6e225c58884530b3940361de8edaa017162c2f28ffb86563f027f8caaf0026005c00a89b09d732c5c321890c92c71bec66f4003838e000c4b18ffa91a3190c75c40038006071c4688b0115fe101c80148d18006071c7f88b6f11a2322c5a648d196b60c941e186391156234450650058de633c27fac68f0e4d3fc600181c7080e1d9c8018a47150a2af45b18ff5125231b46278a131fe2217a7fad003157a2a145238767200a0c941e183871b12123c1018d2115ce3fd442f8a1b1432324c4a18a0311562f341c983910a2a15d445b8fd911ea246403d8fe4a013160c2db5007830a04d2802c3250786101c8018a47150a2af45a586431156281c4a08c4f0722217442f8cb905de1a247e550038c661a0c4558d2910bd14f629e843b174940060cc80b302853ffe1a580cb11563ff63168e668a6f011c08b40038a6e000c7fdcb8f1a9a20a2621c6e10ea21c62001c5370bfa071c0018b01080e22f65608a4b15120c941e18c43141a281c4968941189e0d2c1c9885d10be32e40b280ad1c76067445e4c43864a0f0c455883b0a2a) (q (ReplayFast.packedGroup 6 0x120c24c89a70dc2296406b8a3106fa265c1078751079a08e4610834894b31b84008800f001a29644cb90a3841e1d446114a59a116291419088230022003c006837d079a0d2c4968a0d212218b431c864313222934348862520aa333251ac821126629448458a451482118452c892f12622f5c63190a3214a28d4853882f0bba16943218a4ca14f422c52288230022003c006837d0b4a18b431c86431322293434886250bba41542e550a5904224cc528908b148a2904230820f1aa61c6440b85a0a147290452c892d141a24bc5eb8821126629448458a4508c20c845158a250022003c010800d01ae034406c8a310bca20bc1be8997079a42446a98f7f1c06192c3ce90a18dca1b9c5db4a59904224cc528908b148a0c84008800f001a428406b8a310bca20bc1be8997079a2962850c321213f0f341a5509d9286189409b8d58a1370dec5185099826a04c40d481d4a12f1e9c3c24ce799ce1afa62ccc590b39425606c909388c6116c5db50918022003c006890d132a0cd46c389b0a11f37e4503508d8aa218a2845c8230bae3aa2844c1ad03a9421e3ce83cf108542162e98fa89ca7084472947af8f621ebc039508381e20d8a840c3e107c601ca60ec84f109a0f841f18c1c9a6b213c4268727031634d283fc3f120ee0dba7a3c5771e8d41f60a88628a0f7283441d50798ae2134a83bc95d126d41d61f88b36a0e70eb416783b2a0e30bac0f282969d8f32bc1d883031d8d41be1e6820f20d141b641280bf0676010a743c3fd06463a1c5d6506b86de413c1fd88baa0d31ddc496871720cf20641a444658a0a1192832cd4f0e29418e5618015002627da830c6e7064e23d25dac20917693c6e37d8f1aa0bf0f4c3ce883aa0bb1b9c193895ca0a300ec44a9050a0b72ecc6fc836f06da1bac07f810117cd41661e1863920af0d2c62c859ea0ab06bc08650538dfa1bfc4ec50518a7e068e0d18ba2a09f0dbc1788370a09b0f34496877706a20d2406980cd10320c9c38b87190f361e7422a8bb6994b16d42db818b1949412e02684d09ddb2084776504988e622f2823c015002e00fa822c68b19ed410e3ec8746a08300b401885baa07f17342aa8d04a07b11e4392502d8f6e2132812c68b10b540862bb8612a017077c15c829883c7078c10a4fff81ae04527fcca07129618427fac91d14253f962d08fe198c623da7eac43f08f93f2e2c286530b693f2662c85a09a9f2f5c4784c9b841e09a236ec0d71a9d1b6e3e08c9a8cf71b6c05180a70cf61b727d4c5830b691b6e05180a70db53e9602f89929c570c941e08fa897571bcc66f46bb81ae168212fc5db1755000e12f8b23162e000c71583f70d7619fc3418b151f923e944864fc98c5a190c58985d71cce30547b8811b105d3e965098c9311523e2c8058ade8d770fdc1de8b1715ee217c50d8a19144238244b88c931152243441d862d0c8618cc3c78b13162a16147d28b111f162b7c2f885b30b6a114407280ef0d762abc51c87550ea62c6458d86f30e4e11c423c89b1043e01ca35dc427084a3c3435d825d09753e9650c8c93121a18cc58a864316261614323862d077a20ec7df8a211152286c7028e090eee0fdc5568a371efa17b458c85b31b761e742288b1d112a3e947e48b1b0ea21b846218dc50e6d3f263ec8fc89f4b0fdc5568a750f8e3f2458d87d30faa3e945d14fc98df61d1c1188f0c9f7f19241e3883c85e70ba4179826a8007097c0018b21110a38aa6f2c62d1bc93a7e19983929c77072c2154e2b84be2c7a6a2c5b318cf110428d847c891f0fdc76d425f80b6097c71d42639c561b0212fcb0d171e0f0c56c8a6316e60c9412f8b7d041e29ac4978929126231b44958bd71282237c509895111563b1441d8e9f1ffe1e3c4718911091e098c57a448f9df62dcc3218b590b0a18b453285f11f9616cc072845118862e143ec86fb104a2e7c3c381fb14dd098e5b986430396403450b83f31a9a3bec5b9864316b216143ce86330c5a3f2c2d980cb08a20464089826320021c641cb86e71fc9097e5c783c304be24c463688df142622ac41d862d16e6190c5ac8efb0b0a1e3c56d8a65091e2bd42f88fcb0b660394077847108f227b40398a498df2087c393448f96e6190c5868d4d0c5a2dcc3218b591df616147be8b491f96032c6e5425f971e2dcc12f8b590c8622ac5068e09064a0f0c6c28af5184a0804247867f1f922674192859d1faa23d2247ca63161a30941018643115628344ce8f9f15b2123c55083c3064a0d2c0688fbf142622a48108ff503862924503894b141a2674189841f086e319c29885770c21097e7f08b8f0b2a353412f46b99c561b1212fc583184a08041e183250696032c6a38b49161a2dcc7e585b7115611445068a1312e222a4524826104be12ec35c8d449fc32c345c78c2504020f0c192834b0196351c5a48595091e35347f04ff59fde22aa7f0c0cb07862c3456c8aa114c62dcc7e588ab2042284450985630ac2391c4548d090d7e29247ecc89503860c4c5d14fcb8c5a3f8477d4d478bda11dc6a387289c77016c0018b91110a38ea7e4c5750bca172c07e8dc09f8f072c06e4fc387e622c27afc5770b3938ee02d8b8e9a1307240b986be97bf11dc45ec5830baa16ca301c0ab020910261008bde80ff17642da405b864a000c03f805b1512292c5608b01110a) (ReplayFast.packedGroup 6 0xc408490e5148a29340068011001e019c015802d025a42242e5858b132218bc2ba81bd031e0c8c512802107fa1a0c6928a1b143228844968e0911ea256c4548f0f06de0db40f486112042364c21d80b31e4a050252ac8a9197917162ec9008812b190c6c3403180d60254006800f002200c44fc89f1110a437a04aca310022003c0068f88806300c453283fd023a019c0ea82f714aa3a32018c06b14620034008800f1f1224cc0358a31023a019c0ea80950b8a2094018802d0b6e29140068011001e02543528991023a293431790a9001a0044007832321ce28346c390dd13f11716016802b0b7a171409650e78dbe23d2872c5d91d51025686e8094a1c314fc39a50dd8022003c00682b113e129560358a31005a00ac008800f001a03f47c4812c812b047403381d500d628c41a080690022003c00689f907da025452a8f898bca27c26e2c895119d295608e806b146200b40158011001e00347c4812d01fa27c41e6811d149a01ac5188011001e0034859837d148a265c3218d8706d70c8c5068a13125a382445483491b8a0daa08ec06900ce0d0486e83ed21c2299434d806b1462295408e8095926601a4008800f001a0fbc1f889950756025443b4a558bbe00b401581cf021204b208ec323001a003c00890dd13f20f340358a310bbe29548708a650d36439407e811d1d1a18b436b888113e143961e685df005a00ac008800f001a04b463b8ccd037a29144c884270c72438e4a88c931b0d4386006800f002243744fc83cd00d628c42ef832314562894016802b07fa43841b780fd025a06f42138953129e24b4627834b10ba32e420780ab1e4543861e68a2b144a008449b8e09192624ac4a98a1b175a361c1a490d1084e217c42e8cb9058a14540b782e9032e22c286ec88921b9437e4148a5ca1bb0034008800f00d628c42ef882913e1436e154878ca1b30c2c20d50d7855210441d950d5879a0ff41918a1b1442434e4968e0911520d241b6825721a30f342124fdd84163f72103c3c9040e0d22787c3cb1e1d364e1f88d92812b0c1404a87f1055d432e48f8316a16b116c44b4efd90be32e41df4db581fa31da035c011001e003403589f094ef21ec439406b86460044007800d1b6a293403589f9216a29461e680d70c86431217bca4d0022003c0068a7680d701ac1588a6480d7433c2f08a411dfa36d452690b3148a035c0e58323126628ac033802100d6432c7d68101076a0f241e5888510a2213c31686750f1e162c41286df0f6e29442308fb719aa26644cf85610ac637e45eb88af05ee1c6a867c88510513bf649980670022003c00683ef07e20ff44ca8a6510f221c443986a50d5a1abc77e8095060a0eca865cdb5149a0034008800f2166291406b81cb064624cc033806b0226236446b892b17660d2c1b783b5076e0fbc1fe899514ca0eb443c885110e6187433a50c98fb60aba6dac5dd1d522914864862d01ae0c8c6da90cb069624ac414888114ca43361fe8fc0a1970044007800d076a0f344fc888710a136d62ee8ea9148a4324008800f001a162c4c886391b6a27e2864c00d001e004486089f9218f0f3419180d7218b0d2c49690c3941a361a860c5dd1b6b221c4144cb581ae32d208ac1151b6a0dc27e4c20f0eaa3f225e6cbcd107542fe316883ca17b1f3c45d440f881e0dbc0d0885ea1771e6c7bf85111071390e056814094ef390c53b50b9881e04041b750b78b0a16e217bcbb3145628940108f85117607740ef840d1d6a3b0417b50b5803e42ce2eb8ea98b063aa229ec0ff0a79390e008800f001a190c7218585003d42c621984e2a0b315dc06b9058a15f37d41b350a98022003c006857721513e9e1f7867f10ed3af61fa8fa68817102c75e416d885605b421250ad8bc6172a855c7c710c542a63528990a1231a5443949338022003c006893313e1422e15487869c870044007800d0c5a190c721801e9d270ff41b64709992620e462a895d0e1216726a9c7e30e8d29ce0dc81b3075d2956016802b026a04c40de80fd1d2528d63f487e7012924ce51a8a39066a24cc5398a5500d2019c44283ea94ab24cc415496d9f0a23e41094933a1221784520908b148a20844998a5108c20044007800d146a28e41bc899706f626ac02385dd1aa6209c19a8a3d07e201a40358e4f14aa34f42b990a9090612dc4b68c4f2156204c3a382fb063d42ae3e387e1175e2992854c821214f1d14852c7490fca0932727c6e104723c3449b893b199222944b98be90e2a09ac25d87370f1e0c3c2ae8e4ea12320a4445908b148a20a451a8a39066a28f41f88011001e00341908823149a221443f89f914ca190c7e08c9321213e26033802d005642626d9c6e50dce223a65ac20f1f120d3251ac011001e003451a89f9110a00340078011146a27e48458a4506422084499882914a217842f285dd148226ac526846101ae072c65a82b114ca0ff47d683b510a218b42d28cd5134612c44708118996b422c52288211266294441485e10022003400785e51356035c51a89f91482118465a85dd149a0c841588a6507fa3eb41da884f0f1e1e9c6d94fc988c2306c1a688171f91396e72d85a4996b0c844e489cb18c631b41a58cb50b4939f62f28c2186fa20b252cce7d1efd28d6410893314a2422c5228321006200ac008800f001a28d42f084d1105e))) (q (q (ReplayFast.packedGroup 6 0x20a440f80a7014a02840428087110a21fc4458ad715b61fe44078ac30f921e3c38f864309aa20e42518c97140d44f60ac8628992f313c64b513b8c8644e62308715226f2f5c5078838a26b111423e5133888a439a60ec0631bc608bc60e467b8bba19ea898c4831e3544be2c38fda9a77114469d8838a25b03c42da512b888e1e126bdc755041e35ec530512987b63a0a893cb371d122cc2892c1891aca006c07b5123a03e0e42890c2ab0f15446e1b28361030e446a88fc3d707b201ca88ec3370df20d941b087270e52061c294911b85ba01ca88cc2a907560c2c3c3511786f20dec0275115a042444e48d8a1ea21b160c88651118df21caa887c5930d4e0554312510d8bae16ca885c52b031601ca7bbc57d1eed442619a9082a20f126461f8cdf0e962a4c08386ff00814416880866d18d2331c881c3dd109d4406428884d07be331a87fc7b307c6214287ec777125a419c38c50fb8ae2179c36950f984921d1a6e1c79b1b8543de7228c3f036e043287ac6e30f2a0a3c3b68395123a278a86ec33706724372879c85d19721d0c1748ba28ffb1ff459a50f186721bec19b8a6f066a3bb422387448e3b00a4013871ca1df0bdc1968896a1db017c4f5879ea11b16148468d7893572a9c00a8017002626aa840c32306d941b60e486450d7d03e606080f8983b02940508282801b003460e5047801a42027e9c00d208d1b6e00686da8f5f00343d74f41801a3d0269ac00d1a6932960068ca49f3b00348364ccb801a332a5fcc00d17f13d460068f9c9df3003477c4ef3801a3bca780c00d1e01022e006808a9de300347784089801a022201fc00d007d0236006808c808300340204eeb801a3baa021c00d008529be0068a6e9933003464c4cff801a33fa634c00d18d12f060068bc09d9700347654c11801a30426bbc00d1aed359e0068d66998f00346634bc7801a2f1a609c00d182501ce00680728f6700343d94bc5801a2f12025c0d70396426c7a881191fa622b402550eb8f8e1da2874c18b02fe0eba873c52908f943962f7812ca1bb003441190dca1bf146c27c50dd8bae3baa6dfc6671b7d432616682ac8a6b05fc0ae41a38a6a068a859c36306ce0de411650af90fa2132421c3cd10852ed6231845b176908361068205176d426e10483270699410606b8a4c99df33bc61250098df61fbc8454c5f8fd621c2526c75508c2317c5264fc98be620a27a8c3c904220d42792c6a70b9532b625185d094cb0c5410682669473011c51c4a5d876e0c944ff4a4d841e3f2440c8c1a948b1f2442e4a4188aa1b9438c4a3d8396044a51cc487096d28d6160826c9463190c528881b1b1528ae20088b0944b188c2ac878492671fc435488768e8706540cb885e85cb1d0c2e841e7907600866498950801f0bc4007401183ce07741a4400f85ca1092006c011001e003401089f085ef0cbc2bd895c80d314cc2b340678d8a14d42b2402f81562eda016c453176d00860348a65004228e4499802d005e0d9c006800f00220bdc4fc83db147a0cac1fe836506f626ac1bc8997076a019c5158a25216617742f08a45149a29040e58047091e254c4a8894f11b638244a18c4f022e0464786840f072632e442f80ff01aa08d465642f787fa0044006800f004228e4499802d005e0d941bd89ab06ce0ed403385dd05ee2932034c067126600b4017802114720d9441380690022003c0068a3107de0fc44ca8871194221cc51a87db055e06cc1d94a31802200340078021147224cc016802f06ca0dec4d58367076a019c2ee82b1149a27e417bc1cb1e4a109a033c00d001e00440108a3914620cac4ca90af13f224cc016802f00ce29941fe9009149a0d941b382f7076a20f450988a9084e29740e5909a80cf00340078011004228e4518832b132a42bc4fc80671ea218b48208a450c8618e452689910d2a27c44408d3110e61b5c20981d2a15f24cc016802f21530f6c1b34f519ea22934804cc2b14b93d460068011001e008451c8933005a00bc8048a111426391c4548a5d06ca0d9c1bd83b51356072c21386bf07de3d42804c021147224cc016802f215d32f622d859c9463008451c8933005a0044007800d005e28c41f88995197a0d9c1da83db13f20bdc41e8cbd004228e40068011001e28c41f88995126600b4017836707b627e417b8a4d06ca0ff453283ef1422391c52e837b1356072c35f8f518cfe3aa643f8872997b28c41fe8a65110628c41fe8a6507de32c2518c021147224cc0168011001e00340178cbd1c12254c5184cbd8022003c00689f1197a2544649836f01fa008451c8933005a0044007800d005e0d9c1da8ea9148a3d446668991219e27e47c4c63910793d46008800f001a3c9486789f89e4b254464982f7107932f60108a39126600b4008800f001a00bc518ca5d18560d941b38a4d06f60ed476d89aa835715dc31c859e823b0f247a8406b87920d24018c2bd084900ae32188aa804301ac5188011001e00347c4806b146204740188109011e019c016802b0022003c006812d037a42240d581a70042299443b8f251b2632f44ca4f25806201ac5188109005600b409681ab00ce0474844802114ca21cc43b90e5148a29340068011001e172c2c589910c5e069c0478951192632f451e88ab13f221e44f84cbd926601a400790c9076500860358a31023a) (ReplayFast.packedGroup 6 0x3a8e0f7824c9bab175c4178fa9187a2b6c33d8ac31556096456389bb156e2a9c02386cf010a020c04381cb1d462abc7f388d7189e454c6928abf0cfe160c6ea4fe78d9e3f9c08c4fa98d9e021404180871c7217c47f88bad079a28344968fa90646453a89dc6e1227545d60f8822ca2e7032c1b4517185561e1a8b7c0f106cd312e2c58c4aa0df0f34837907aa2db006407d516b87e240328b4c3351049459e33d8ac303960cd455983bd07e244fc41d4d57884e10b4173831684b3355c569825905622b6a6abc25915b62b4c43f825915b61c1c05380a510261f6c6ab51658b1e16344c7516386460dc28b0c3cf1075457e3f08746a2bb160c2dc515b8faa0bc642e82f11c3133161b88cc504d1456600d80f49fd738dc42e4ee58be220ba741c2c1058e10b2714c5150a1e1b1215fc2bf062d386e3438fea9c331b8439b44098f221b8c6dd8717076a08041b0425988122aac70d8cfb159609645694cfb87fa1b843a88239186e1cda12cc409155609643aa899b9c322ada12cce1b1c520ff405380a51336221486787d9102a0964567878f0dc633ec42e4e1b9c3638a62048aab07fa029c0528ad71c523a0c3c88ee5159d3a0e7148ad708122aac1fe808510ae020c20d8e9d155e456456786e322b6217450c8c9313ba20ec3b583b5077a0a2c7418ab2a2b7029c0528deca2b310245558e2907fa029c0528ee59dca203a714cad70e0e018c0328e290f89455618988ba9c531024555878f1d3a2abc1fe8ee50106021442b841b014e029471488129d3b083c19183cd142a2eb2714c6cf01060214043867b15861e3c8ab8abf1c520cdc74e883b140e313c692867f0b16375274ec3b5077a3a745594ee58f8e1f6442e8acb14361b843a889d184722742714d1590ff638a4367825b00c2006c27b86230f1a18a449c8ee49c53096c5dd882488131c1c33d8ac304b6029c05280a1010a020c031808700ca38a43e38ad31026203c442878f0f8a2b5c2048aaf06f20a1c8aa825321e2455c55f882522b3164c2c8898ea2af18cc696915288130ff42048a0d1759455605280a1051207bc14351538d0634928a8c447094538a656983fd1c5221727bcc88512d138a61fe80a50142021450d8a1f1c8e3de42048aaf06f20a2414382191c52094a204ce09125a1b3c05280a1064642048a8823115760a0c2048e669ef338241fe867b1586021404180870cfe1a0c55f91531fe20c8c8a8836f1ef22aea8a9c58b0d9e3752714c7070cf62b0c70c8e29157645445578de318a622142f28ad7154e190c70951519c1224b405280a1064642041188283050e08041be8e11154d38a63678065221a160c2eb8e6708fa10fc2e68e29105d453e065834b01e22aba8a6ce39154d452e1e68df2a2930f448a3c64d10794516325845d0b3904ce05180a100c204d409980bb01f54506308883909ae1e3c3c247098e12119a7d2c59110492f662c98bd89d2f299c04b83ff08022e8a73cc22106cd39ae3ea885c8cf72b4c445867a9a77286c50c899d192634ec2ce4e3599da06aa6eac25b0c4a209419a8e789b4f0ef441d4d99879e10926cbc4f70c45360e1958dc09a1b035c6864cdd83821afa64bc449094530be1608424983b0fbc76d4bfd837e109a448c15907611df63c887168ee31e6c41c425b84b62b4a3a0cfa50ac914de4c5856484b72ff46cb8bfd0a6e096a39fc639107114de39f8ac70de61bd43b8878f1b2a2b5c37b8087094a128c5fe881f0bae179455d8aa70c8620e45068a071422267446d8c4f1c8e1d0456d887f039628c435f8aaf0cfe378c2e88aab01fa14da3a0c065010e1cfc56386f50dee13ec56786f315961b3c3e487408ee3029c0528085010e203c40a887f0ff11cfe5fe85d717fa2aec6cb873f17fa1b7c05380a50bba17945618aa7183a1dc4407878f0f4e44ec56b47718d9e029c05287c70fb61dc43be8adb102a22444428ad70c86072c66e4c1d97fa17745618c1d0e7e1b7c05380a5010a021c5678dd522762b5c44282b11b31307639f870717fa1b3c36f808700ca1bec37e8acf04b230bc64b84fb1baa2b6c3e38717138217746278ac30e83224442d473f8e0e2ff403287410bda2adc89a874f0e7e2b2a3a0c70717fa01948a0873f15961d3c6cb473f8e0e2ff405280a10df61bfc64b87410e7e360c5558c1d104e0a1a64bc0a7014a018c032899b1b4d2ff640f86cf192e2aec2d98829014e0294042808710fe2ff456386f30dea1c7c74b4bfd9052222c561887f15b6221456b881f0d9e325c55d85b51c6a2ff473591449c6b019440f86cf192e2aec2d984450e0e20a44458ac310fe2b6c4428ad70b6a029c052808500c6021c71a9145131e1c0c3e28e96a28b2b5c0428083010e03940758aa71fe2072c1e68bad07fa44fe01084269c6b207c05380a50106021c3c78791101e2b3c3be8703131e02f405d86290d62172a64bc8290d9e207c36f80a70142021c0328595192e2b1c8a0888510fe222c26a8ad715b62b0c55b8643227e38d4565874f22721e4456787030e02263c25185cd020e24d455351438396336271acad7158e029c052806300ca1bec56787c51baa38d44075141888a11fa89fc81f014e028c0428083010e019433f86d5158617242e586831122112455f84fb0c4a1c0c061898e9123207c4484c978dea2b3c3798acb0dee)) (q (ReplayFast.packedGroup 6 0x13a890c547201d43be50c8bae86eb101c1958374a193000c5875059907241566948d24816f02dc0a0505385161daa81ecbaf1a52369a7e9c24705093f362ee85c89f6b257450c88649c6338c45e14f6f9b4e3d466948bec9e131f2467d4edf8dc63b7a77ac32b1da53bbe1958b0e9dc3147427d4ed3a11e20e274bcb2d041e2be2743c1b50829394e315862302fe056a71ec06d0cf938e6061815a95b701844398adb10dd375656f916b161d374e03080131fa5365658d8b6b14622bb26c7c8d1169a18e45ad4bb98af208245dc4ce787d218ac311817f0a4e19f266bc1cb19ce362a51ec0d7147932d60c383ec97931ab43f8886e9777018400a8017002627e223fc4d109a6148423f4bb585fa0a1a56dc1b518012b5e5288adc95a701341434acf861201960308064956f1d3c55b4acb8e9e44ea02dc34100b52b1e3ac8ee095871e54729467780c205ec03946738ce601bc33b4abb903243ba55bc6e122712ace3aa8cb4841b009c1064aaf804e2ed202dc85700b52aae1929058954f2eac7da4a298b0e3c22500ca531edd27163dc903c93771564777499b8dd22f22492c75114011c7e3f290f88347027c0d146cf8dfe3bd233dc70322411196219846483d70aec0f5436b86023f3212dc54f22a1096638f9132826707c486440c181864152053c6fb20a5021e03080150026005c4d3408580c2004c00b801514dd020e0308cd680cb00547a8406195a60184053406391c2268a030c087010a020c0318ff104b22b1c33d8ac304b601841e6878f00ca1c9c55d82010c86028667c8e2680cb019455b8259158e096c678406395a603045658d8f1556028450d8e09133a0964563825b0266018a060c0651335029e0538ad680c709645638065156e26ec55d867b158608e40318d951baa2b5c43f864315b6167440d8e928143028456940a784b22492050c259158e019455b867b1586096c05380a1010a020c04385e1105213542358bbb0182364443c8abf22a62b6a060c259158e019455b80a70142178426a846b1776096c56b80610f1e1c9c11080c08267114409940a58d061afa032c06304b6096456387270402374c56b80850106021c4e28a1b125a01947f88097879a389a032c097157628a45698d8f1556018c4e28a1b1c0a267450c86cf014a029c40787c706d611442ce8065102e37245654a2995a6018c6ea887f15b6271451088a907fa19ec5618dd315ae018441b8643084e2aec0e5914c8d9f018c12d8259158e1c9c1008dd315ae018433d8ac3138a286c49686cf106e190c55d8e27012e2aba367c9c50d9e28624e2cad300c6375443f8adb014a029c407898f8f8e34ca367cad31ba62b5c6498d87155e363c555875300ca2b2a04bcad304b22b1c031825b0e4e0884367836b08e2263c0758e6680cb374c56b806104b22b1c4e28acf0f321e5c56980631baa21fc56d867b1586324c6c380a5014e203c3e38097145220f41e8889515662a9c0e5806511ae236c62789b910ba386c74b4ab395a6374c56b8c931b0e2abc4868ab3066a20f41da8c5506d6114471c837b15760d8c06585a480cb025c5148dd315ae018412c8ac7138a2b3c3cc8797113a23345698aaf1b1e2aac031825b0e4e08841b584a5010a01940238119022e02ac06f8595049a3b4c23d4dd384b2374c5634e0d867620926d4c1c31b51375605380a51029329e2c1882494cf1a0c31986bc942f16fc414436b84b22b1c12d813380c61c92051c01901e9018e12c8ac70f1e1edc56b806195a6096456380a31baa19ec5618abb0c86018c0998a0d133a28447238a1311520184110825b0183459441240619b1e2aac55d867b1586096c5338097145201841da88250aea03041b2837b154e072c50b859f0b3a1b1435f842706260c5406a850b112a068a060c57517ca2aea030c25b00c20d841b3837b01ee030441241338cf62b0c6ea8dbd1575028e0518dd5157619ec5618643133a329a051cdd5157619ec5618643194e021c04280831fe2018c6ea8abb0cf62b0c321825b014638f46c540a3925a2b4c043808501063fc405180a1154e179419183cd0696032c09680fd1d0e30f456d406380c62b4a07dc3c31799018e1908dd5157619ec5618643010a020c04380fb0032006c05f833d018a0ce45598ff107862104506892d00c63614553406384b22b1c12d80a30142018c095812d06fa17e411589a081f703ec8b38d1f154d03ee07d8aa71baa2aec043808501063fc433d8ac30642294207dc087010a020c7f88dd5157619ec5618643108628344968dd500c203ec7068087010a020c7f88aab06422aec33d8ac30c86019441a867d0146028409983cd1086047478783490696080c068836b0bca04b21b5ca111c8e19ec5618a67012e28a407e812306d60fe41fd83f115660cec4c7842f1126223c5d188af0abe1af4411867b1586021404180870cfe1a042e48abf088e188a706c087010a020c6c78ff10642375455d867b15860f345d68a0d125a38341be8a51154d383619080a50142383414441338bca04ca6eacad30d9e399c5698dd522ee363c12d806101ea162405f8824a3030ff40888d249b1f096456380a50142363a8bfc68719ed45f6078917b86ee0d9250ac3cd1429363e1138d8ea2f30f0c41d51778be2453e1be882e9fcf0ff48404dd59baa2b4a7d4c1f90499) (ReplayFast.packedGroup 6 0x4a562c8859301154a4e5be8b5916922e445c28ee715962dca771cee317214a46037807107d54a3e3bb871493ff2df45918b0d170a3b9c19183cd13fd4a367a28f8aa5170cec18382a5854a07fa944c41108260052943cb0316ea2ddc5228e071d114a1618583030f0d4a0e0bd815aa503000c59a527f864a343a93ec6e90e6d46ee8dd8b00a4f7162c2e4526da4da2d3a93cca1b10bd49de049809108353fb67f68b86a4eb2ddc3e48b74a4e708e4736527186f20d8220ecb7b17062c2c5908323083949be37f88249d2b3a545bb86e916e949b63218b68a4d7131c82dc52108f51bb682d8df9081a1bb2934c0131f35499e03984ef1de1499619a87870f523b2c8b2d11f22c9498e32f8e669b2f2e0c31c8b5e880b16446cb4403880610145d15261903e1bcc2e685cb0aaa325a0e0c1c10d7e068408b525f846e1f3439b5221802a48825dccc1b1daa16945dc859ca1530cd4854525d8b0a423473d8628a4b748041b352598fba1f7c6e94fd384323f4a92bc3331bf149563f58876a4a7209419b8339008549464108364a49f1bcc926c21b1341492e2c185d9225949262ec924301e216d42938c99208e491e1118368a48b17242e584a10212374a921c0f10b89490608385d0a47f1bcc3a34f2b82763caa91ec4990e9548ee9148744a473391461f86af0d5a374a91bc87b23e948d634d8e70a4671bcc8c55231878645e4917cff5072545462ea9150a45b16dc54380f4a457080467746cb8d961b242d95229893e010a913c3cd084d48965678748a4470bf440852218026005c4f6403180620c541364de9838a37a290fc58f0b1a27b290ec7ef0fda374a90dc7e30fca374a90cc81310160b5c18f521791fa22ca90ac4f72325484e24f84a10026010a648c3bd201a32444a84069896e01a425d5211809e134a907c07308f216ca906c6ff0dfa00fa905cc931d5548262f591990b69481e1108364a40b1f7c18d880e8e67077417582b90e65480e66d86c0a4030ce419b89eca17b1f4485e51ff87b6340c1b180ed198d47f631c8616a3f7399c88681870a5201ca80ad0150c4943ce2c28d79202b188c0a884ef00e523e61e6800f084a0d2403582570e67090c47c8214805f0ff439986eb005d05be1e68953141a286c8688427175a361c16090f302de40528fcc425199f333c1a451f78bae356a764c3dd1d9147d66bb91e9078d47ce2f68c3c878f213c426866f208d00be1e6832310ba286c50c8a21125a382464988a906da0dbc6c38bad00d60d2c00881730a2a00ba1e2c399072a0cc419983c7078a2eda8f8c21b0e5139b63e48e6d1b8d47be5018390a3db324c48651eb90a221348f4c7bd208d479e2478f4522a54796110872a854f0a9c00a4ef78fee21c22d4c5a907c20f8c77b45a990460d9c8f285a90db6214a8f2c82301e60d9a8f1c85307bf0f7c1ee8072a3c3214442683df0db5477e26d88b09def207c03986db1ded477643d91d91aee476e1ee8c98a3b321ec8804e2186c238841b3510591124412602c6e31b761e446024c2f858e30ba018c2c3006108ce19682331d25475e50c89431ab147560ae807303620f7414f83aaa3a71f743ef8012a217207c12f406180c2442a88bc061222d44160309104a2030184880511d80c24472006c0610019411e03090468db7018436d47af80c21eba7a0c0611e8134d60308d34994b01846524ccb80c2332a5fcc06117f13be60308ef89de701847794f0180c23c02778c0611de10056030801480270184009401780c2005a782c0611e0932660308c9899ff018467f4c6980c231a25e0c06117813b2e0308eca9caf018472b4d7780c235da6b3c0611acd331e0308cc6978f01845e34c0f80c2303a609c0611825013e030804e80a301840284c0180c23002039c06100e51ece03087b2978b01845e2453587620eac0d88534a3a315e42bd8be6a39f01840328013002e0054021874aa39b1f848af8745092e020a8e5c7a70f114726030865f0cb601ca8e3c8230b0e16241b28219007d420e0788183030a420c41185b4827322cc09c88be8efb1b8c3be422f85b208ba8e2c061208e213c8e1c2db06cd3e6e03080171f3547063c88ab6a37f207c294852b0b71446e03082271a361ca4294911aa37b307c5d9918910320dc28ddc23916d546e637c86f3049d46de030869b196221bc2098c010b92173c2c7810ca36b222c63f511f80c2447a8d9c2d92363062c1f551af9f1646b60108da6a3571af46848740a353190c5e151a780c21ecc3c351a58b9217442f1810c9fef018400b8ff6a347154c8d0c58b0c56312c311919f82fe38e28cecce50b96160c2c780f699cb02ec0864c4399ca310a20ec2390ea21b8410787191382272c5d9890f18da0db4133841d0691466e410874915260c24126519980c219943348072a32f381c70c51958cb618a28c9c78b0f0a0c14156519180c2005400980171329463e3c2918f0f11232646488cea31f1c0c18182aca1ff018487f884ca31b01843db8d7f1a69462e03084771fbe1c943948a870a560b6c039518984721d4c39c51878a9e111c27c5185867a0cec4d851838fee21da71cc1af1c71459e36b88070da945960a883b0a2a312542e449018f922c7247cc90111f12aee55d895c9c87185c308819d1c8545363f3886ea277042c0445139836a0322899c06104fa))))) (q (q (q (ReplayFast.packedGroup 6 0x327c1d986a70552004a780c70306763c029fec33d27514fee506816f14570ffc5154de180be22544c98ba30aca37824e8c9d114354fd6492879d27e94fe65d1856503861b029fbc79b27b64fd65d08dbca7e724dc99a53f1924a2e848b050f3a39243ca9d7c70109ee4eba9f7c09b013a10aa7fbc0131fed4fb62b6852ca7d7411c4294f2f9f7e3cba9f4d11f066a0eb41d5815127c145863ce9160945b1c0451653e78d0e1a245d188950c920f4441e4237846e1f5470c53e58a2a1c529f1c23904d54f861518072a7bf00ec01c8738a7bb2f1c80a4d99862a36628a3c3d5228d1dc63238770a2eb0b348ba4a2ba29228aa9edc4630f361c529ecc53b216110266648c9308114f5e1e5842683a7069c0bc81d2a1f7194c87d53ab93ba324c5e193ab18114f5607e8116a7a703ac85b53d1a7a208a45e39018a7a30b643d686f50442411c2779192a79f2ebc58753cd89ae1da29e5c9e114394f26315817f0f5d2e562f78585172916060058580a78f05fc31544b9913e264c25c41978342065a9e2c3c3064a0e420cbc197022d12e625b84b90a16159a9e1c1c511614f0685e88aea77f324c5d653bd87fa2e3a9ddd1c91af14ede9db8b46a77313ec89e53b79672190c59e52b5a56a2f62960cdd325814ed6354914ca76708e4744832317d63a4a448c33d11214ec66818229178d34b6696885ca72f0cd40ac939717b14ebe248844ea75b4c642db53ab8c5a135c31153a982b22f6483983ad0c564724968818b0a3a19f2845c7df21154b4632a92d0a74f096c2e84cad802e374c65653a589ea1f743c253a38faa22ea9d0c229257d4e7e32d92bea73b41cc8e44e3d80e238f29cdcb011d122db29ccd38f0ba14e5e315851d223e4e5665783b106060aba9c9c0c10ba14e4616c83eca71f1bdc37c803ea71b164400b81570c554e2e6698baea7130f3458f5387880e41d2095c05302554e16965867ca7072e3c6b88b32a70308e457e537f9b0e2c729bec92d012d4d9e95f8335059a4d9a9bdc3f116694de63748738a6ef010c01f85cea6eb0b3c3c55373964a2bec99a8b40a6e32dc49b7cf5116552ace5598b20a6db1a8c353801695672d1c5ab8b0b16f62dc45598af2a6a74d4c5b6536b87e22cb29b4cb13041e2bf29b3d11f07554d6e126935aa6cb152c2ac8810944b16447898a252626005a9b1c87f194139fe1d3878a927324e43c546219042188473f535786764d5a9b0cb050f922c1a9afc3dd10a54d7619e8824a6b715542ac874c8497092c00a52e9a5d22c2a9acc9dd0ed54d5e15583b2a50f0ff4943535588f24afa094c36702520d829a9c64316a54d465638ba11b754d3e5a88afd1e122d4a152c2a500294d363ed9266a697286c7029126a5ef161497b85b4a6934abc5c853478b0a4bdc92e8e7b268b0244941534396ea2c145308b1aa6832e8438a533f9e62243299ecb51262b4c545c1533b86ce0d841bd80f6a12322048485339921a4cde5068e0926693d467a8890c9ae335c448653358472270a999c83d077a361c58752f1877a0f3458752afa55e381c9784f6996d63da4595533196622e245b68f8b15dd4cbe1fb8b24a65b17ac896532b8c4e056c2c98622a653172c993c55509454c96061803e98eb162c63a5323966a2cac3218b26a6430fdc5974a2589ea289213fc051070609fa98fc39707260bb414c412b870204aa98ecf2915814c6e90b82128d9f02143678a6ea63302ec01f5317870a29a298ac64316d54c4e3c283050f154c463c4809305594c3e10b81fea61b0754872530b82aa0222984c6911ab54c1e2a98e7aa60b0b3c1b35303880e349478e8394a6033c741c852ff87860e5a97ec5cd01763baa97dc703054e1e1a97cc01513e14bd60a5815525ea01ca97bc623036618a297acfa301113bbe1918eeea5e73d1424741b383664a0a771cb7d17162e447718ba117854bc659a8b831ed22e226bdcb3316f22e1c5a28b09171a2c7c37187911af54bbe2e98ccca5db319c23e85270c454bae1fb8b34a5d3083c59052e78026056a4e9d2c7107a2f0c4e952e5966a2dc4590902f15e54b8e6ea8b16a5c30a8c3c552c583724b1296fc82525bb0cf419d8eeaa5b703042e752c990421c0c964527b8d4a49ec600886ea4f71a9493d52bf866a4afa96cc1b51ba526ee00e92c3137606e400b52d78946173a7fac3bd1fe94b5659988ab163d4b0e2c8801b09ee4b0a969cb7316b22c8c66b8af4a5a3196403952cf866e0ce477552cd96a62d645228b50a59706240c583669feb22ac7fa8390a593032404452c7921a2cb2240c527258e1202911c30b24454b1e2c28c6708fa006c961d2c30c554b1604881b11cf618aa961c17f0362056a960c04318954afe88f8366a57b435469252bb8fb61e1a619c5931866004a95cc30b1e16463a95bce0714894a7e5ec929f0c454ad60098551227b164c89e48f9802223e2959ce670bae02ec2e64e238672388a958c75f07214abe5c48b831d122c2a956c5d10b9217940605127965e449c57c52ab8a36110423d52a996662c7c1928392a54f3ae45794c6b98d628ba952c325076e0e4a78fc6e91e3e2912951c003166d32366468d84a5431614412529f9cf61104046501f8726407c247490192022c6a946d28d17d94a765c487c917054a6e1bb8362a533286442f52979c12368a941c0bd2505) (q (ReplayFast.packedGroup 6 0x8b44ca880b0672148c9c24c45988a2dc45448b7326e22ba4a2d8d710656150c50687d51c1242e4a024c45988a0de480986e119e6309c83a933795ea3ae45914c27880e309c5798eb91641309e2038eef26660ef45068a07142624b447a8c4f128222a42bd8a45081621741c883931baa51943ea900b1f3e309a679cb5716b22b945899333004240c2622d479188a2e445318aa115b22df483a8b49077a352492b4c45988a2dec5858b4715e635246794c45988a4cdc5814c45880e1b846a483bd121a283450987771c1238144548c4526e64f7c9f79256a8f32d5c5ac83f115ca51e465f8f8aa9971b84a6554d396d22dcc5808f0916d950c65b48b4d16e62c5c5808b6d0ea250c2a68c52b0a462052a67c003164d53363a98b02a9971184a6154c98036164ca4b862a8db305f40c1844b0c4e151c36c54c780062cba809cb2d16322df45a78b6920262baaa62ccd31f6d530e7f0859ca983221468c8bc723d547a68f488508b0308242c04fb384123ecaa5fc58b0c4a188c12d92aca97b0c1c12954bb966a2d5c5c894b996e22bcc59094b7a5d63ae2988c7030b16467c2e88c970aae4c4254dc6f9153552d6044808d0116376aa59c5850ca617a42d954a588c22d228b9ccbf2669393e705837299e711847274c4d88c231341908df91382266460d91730b413136230836306c2032c1008cf2945b07bc02043eb8b162a7c516825b0c56188c0bf8e3d1d960fac1168c4d23252a3e2c594a50b9528b62c58a9f19ce17449568a2d233e189498c84ef1c7a19f40c58a8ea66f4cdc96354b1a3522e846b14e4f808e101c72754af876e380aa56cb57164e2d4c5a78b5929421e4481e54ab836a52a600d810ca94f101c59354a58b92096c8cf490192022c8aa51cb430f922d2293ad27516f952865a987c916b1527e3e08661109952765f99268a33f188c8cf862aa9370fc475c5499928a0e4a917c32b077a369c1f8922e843f1f0c10f872aa92f154c27d4ca99952214aa4acb7f266a2c1aa49cb6d03962bbaa48c23f12d9523e048801b09e2056c315548d85b205f40394fb3884a109c17181911f65309e6138142a7cb14449f2548b96321b8458d51a38aae468aa44c49123493a060618e810c56147431253c9880a38f427b8405279248525e8c4ef17a1521ea428876a65701bc295932aa90b024c0488414a90724345068e0929034cd45c0542790f6509a5f5d33517d64622a3fc41301124ff62c993fca8fb1eec67f815127754c5637a93a4a5cf2d4498a941082f3069c0bc92e6a8f714743155479964e4e0478654779fe20f0c8c854758fb61e94a3a50b79af242dc0d89282a8eb1bd4942878702661caaa39cbc70f7e440a9e3c4f528de4f1c5d84a2389ea288aa38c87b0fb621baa37cecb2749495e3708643107a28343bb93db140e25044ce846118362b2c2ce85a50f3a206c2bc8393072205940ef925694070ef464989431b4e0e443c78a02a73b18749ce546d9c7a4e5a9a9d353171151ae04880930fce105443a4e5f803600742268e5e9bb74b9c00b8dda9ceb274c991926d1cea4d4aa34c4111e02022aa33c5850c4a4a0c2dc4a258e0213dc5125465984a4b8aa31c8251d1f207c0ac8e8f1121503e5a393b7281d518635f945aa8bf1a944374a2d8b2228b2a2ec107007d516e4868b2aa8b3220c3ed869510dd515e6e68a44a8ab206c7874aaf8dc22abaa29c7b30cc62f144284aaf98322abc38a541b8b6a506ca28d01d24b9513e33083df109d51360ac808ca89717bc2d9544989de0f7aa23c7b310a507462fa837701da07447675445844601ca511ca2321e54b3e15581fe9b9f373c967544395c2243457954218f7e5082a20ce57109950fe05880dca87b20448078788a86b1a8c3539434a8772fa455154398bde44b292bc8af1f0a495c4475437890633a2a06c7a9281950d6a0c922113da0aa4448543386760ec2628c71918a2389aa18c3230dc2083c7448439139d50be18183aca85b0c946fc542b93aa24fc1b95429926e0db2a13c65d1aee25a44268cc71cae05f492e90b6a84b407485b5063802e418a21cccc9125610e44ae535d803203da6fbcdf726b9508e8388da0a8430f7415192e110420ec2a0fc1cb01b550765958325162d501656083bea747027c04d86c4a28f082498f4fd79b86205c8a24347868e168270ccac31742417a1e2c4610dc24fdc3218acb0f3a38647978a0d140e1ddc4ce8e0512820f1270cc4610dc2286c50c8777133a38144a183c598360f142ce4bb98f8e35ca1e2c96d0af207740ef8e1910b2150c1e2819d1fad0bc623086e10d0e1a249fb864315960bc43ce8a0d0eee26745dc42f18dc2417c8a388af11761f549d189cf14320bc29d1c461199231545dc4db18b4a167406c8db09f7f1eaca024f2f8d0e1a247df8f2f115e4e8c42e541b8b0a16ca7ebc81b0af625b40ee81df1c3221643ea8399072222d40b38fd6a8331c0c9d29419002945ce1009172a42b00743809214a8331f7c97d5417842e0a8416f54158e0213dc5115413833a0efaa08c90d165d503e4868b24a81b13bc33d540b89de062403953a9803e190c4fb5139867a4ea489c8012a8131c0427b93a521164e32a03c1510c55459619a916500e550161eb831d0546088c16f53f993164fe2a01ce1315e1500619188f4a7ff162c0ac833d2752) (ReplayFast.packedGroup 6 0x52e45ab509da9ae42749188b27169a538457243c590de21cc9da87e907893a5e2c585e10b9212441788829279e21fca718dc19b822cd45ab8b7116422e4494092eb1d2d538e2c585cb0dea1e944128727018a07cc9bb4dc1a79e162c2e580fd1b820df495190c900064c8c7324dc1a9ae48c45938a4315722a0458994a71b81535ea6b8b58a79f536c9e782f1105e179470a8051295a538ca78cb3517224a745d78a1b1c122e0ca6a94efa66a2c2aa71c2f11c2a4f3ca6d94ad105e179402894e316562dcc7b4cb6d1ed2286c70494e996d65354a73d3351601538e178882f0bca385402893cf29b652b4a71934b964a2cc459b8b2f29aa2be41fe875326962912a71c2f1105e179470a93cf29b652b4a718643270a0bc441785e51c2a4f3ca6d94ad29c6190ca73933180a25354a749495197e4cc2a76c7531b9153ae57794e98f9235c2a73c2f1105e179470a93cf29b652b4a71864329cb504457a54e3964e2d445a68ae516b253865a983bd29bf0fdca6ec1cb28ad4f3e178882f0bca3854a6e94db0592535c91894b9166948c684e93cf165648c457453cfa9ae190c9998a0d140e284c4ce8c4f11524cc43e493cf1ae228c457054d796462e4459b8b7329ae2bd2a6ec2f1105e179470a8b57164e2d445a68ae5077a072ca6d8b5905920fdca2b8b52a9b721fc415511d84424472a48c6e91bf10b26a4882c8a9b317dc61054d5844e0de4a67d11d050b0a24142831b04a53ee61fb83bd12a6283450d84251b4e2174187878f1f71531e1008e2685931bd43d287250e4e4aac164531187ee4c42a56c6f50f4a1c9439392ab045208848c954918dea1e9439287272556089410d9192a91b089c8bd547984422682a15d2ab28274c4c099878aa823485448653a7989e3492918d41d077a292c5448ac1162e48c45b9537186f63a9a990c37d1d4d316e3168c5a9b830cac6e05311877a0c9480942f1985a0bc2918c3f72025485650988a922d542765978b5116d62c6ca6b8aec8b0310d42c042f185e241de43f8bff10e64ed43f483c518793656195907726690f162c585e1195a06c40da93a70c550bc61e28d950b16343c1788b7114962a245608b4d16562dcc1fb83bd213a2c5ca0e800320260df4574509d96e60de45809335213a24da687c58b17062e1499e932128224e1464985e506f63bbc7e042f19b2a0f141788b3516ae2dec5c892eb1a1e2c849408e979d720df45794d0f8dc22cd42c5837916161d4499a823912762fa4312873909064ab2178c58b1b2a0f1490a8d0f0c864ccc506899d05e22c8c9518a3106fa2bd2178c64326662834704858b05e2172c07e8e971d322c3a687cd0f16b148562c5837b297e18942f080c10b954706a3c8b26a36323d40b74d95878a36526e0c16f1c123702809c0d70ecf1d9c0b74f2fa9aa2c8a178c643266628344ce85e10bca231480982f114ea2ab45878b1107ee40ea687cb2714862ae45408b4f16260c941fb8625026e343c9188943123a1e6c3ce8a1914263cbc5f64deb984e0d8c1b292912919365641785e1297d309e05e817b01ed0f1631685fd184e0f145b88a8915822cac5b9937128b60ef41fb8d710a86281c3ea8941065633cea098392984f18b45c19411141a26745a88c27298e3654622c5e5229d309e3168c27105e0dec9c24c278c5a17949c243c58b1618b41e285cb0b9220bc07e8483184e2cdc5968c451d2e2c3a622c37915f21d441fe8239285633a2613c3c5105e162c2e580fd0c5a17f46228003299e3a5c1be8b232916309a622c3c5105e162c2e48e3d2362445c5478dcf0922357c26a85230cfa06249658deb21650fae3a8877c878b38f462291b10c5a209c2f085e5078a2c9c59a8b2d164a47045658b310f1e0fac1788b0e87d748542c58a9f132a0ce41b1882526324e9c98843c58bca178431685fd07d6404c1788cf300062c445918b21146e29d455682550e9e0f147a843eb8bc252b41f58b9114c62a8456c8b7d20ea2d2481dc3bd24ad0fae2f2862d080e0fac5bd92c720762baa1f5cc450bc21794a5683410c5a1b84a6c8a5f153a2b545a38af308c21d3c19594c307d6095495787771c121c5460d8e93058a5242957c1cb080e254c4dc8a1b091e10ac22b86c508162ebc1dc83bb05d2158c45843eb8bc2209c1f592aea9b3311471e91b1104e178420394ad0b1618b41de890d1ae2283450387c9133a25044628be5072604dca6c8a9f0c56096c27b85d1263200fc19c90b2a9b3528c54a8acd24af1d3c92b4be58642206c5f28362a95b17942f08c45104e18b45ab8ab915022d3c5ac94ad15ca2ce41de890d1ea20fdc6b883eb03961d3c5068a130a861a243ea82550eee22a445d8429123e0c5c16082bd1831535e1928a50a9ab294457a4e978bfa533ca6a8b3526660f34506899d125a28c4570837d1dde3a5c1a454d5a99e000c1be90130dc2309c5c890751d19533e59394cf06fa33ca178c2f1164e2cd45709465a6664a9e6768a3085e333cc1788b9125d64a9a178c325266628344ce88c514a229b45718aa50e9e2bd41788f50988b18b441485e5188a4e165978b83170a2dac9908aed20765042622c62d105631fc41485e50b1638f42fe8c45164e2cdc59a8b2d16562c9457091c115962cc43c79215270a0de47778a51161d4e165968e3d15f20dfc67d8a9f0f8e))) (q (q (ReplayFast.packedGroup 6 0x4edc9a983fd2aaa2b945ab8b13079a3b6aaaac8db18d60ff4374864305ee2bcc59081cb0646420470d8fa121722f9aaa5c62d2aaa1f24aa555559db218b4028955107fa10ac1878287051208c40f78dab04a60c8418083070755554e35f955183962b7c6c38af2a59b0f141fe92cd10ba2914480929d15de553e1918a50aa9b33fc392554ba6fe4a72aa4c82b188a01442c586f51cb21e9468a92ab21160cec3c2825310060a1aaa3c3fd06dd4cde59b907516b24cdc5b9554596562d345748b17076e3612a53d4a715ca2c4c8178b269d733ae4592546d8b1651b4a5f554397122c845c193b31615550615783aeaa7f0304770c62b1dc21892797c3231e5d54f69ea85d0888b1344222847eaa772dfc67d8b06aa730894396553781ae0452a6ec3fd29b954d63318bc70db6089439355338b1617242e584472a63030431554538b16172412d8622a89f514ca27552f88de1c92a00d401143554b6311862b02a219f2938c22724e125661fe8ebf1a4a2e8c9f38895142607241e88958a16b267447a859d065e0cb485a552b87fa217465c8ebf1a4a1f549f38ba30102284c44a8927115207241e8926aaa532e4494e93a4aa4f21fc6f155258f224162a8fc32f112d50361af83b0a4cb0cd438182ab2a3e49943ee801502ae0ec4a06911eaa47056440f8e8f2a3618aa9d2cb8316f62e4467d8b0aa56b056420d8013256a0eb403093a4aa430ed471b551f8fbe0aa4932551da2ea08b416c889097a32f44039551b89de447aa3fc6ab28fd35fe3dc8d7ea59f1bd419a8221259d546603682291825545e88f807302a24e52a8ac7b908ea1cb29d8c6f50f5a4ec43935513852e3e62a88d073055d543e1bf882a812b02545c8550da3824402a85c8191d2553ce19194f3236154263558843882621ca35cc6b9108537860e5850d1bc1541e4ce88db125a012aa27d44f109954162099504a75f4ebc19e815921ad54160ab9357011e1aaca3f950389ee4e329d7c7f305524ebc380950189ee1e32a39c88528e64402a7fc4f50fba3e94606808ca9fb0c8c1fe91b11d7e0dbc42e8cb9016a3c8aa7dc85f10b60fbc3e38f00a3630c8c1fe91b09f4b1c047d254f99b0e51bea008a0ca80f13d4a03946ea9ef023c0ab86250c56147476c8e3d0cfa0ec40c4913929ea13ec00e82aea9eb13dc15580889e430cac79054cf844e533a8f4d1e91bad396637a8e589beb26742cf4be598aa324c4ae8df517c93fbe0e58feea9e700bc74954f19b0a2bd26a0c88b0ae23502a75cd8515d553a640985258a4a2032a4fc013002e527aa70c87f0fd221c2a5cc599069552b60098017002a26f2a4fc015003d3cb6713834b04123cb2a35c6f50f4a4a12a34c3b7064a36145308adc878b22141e28828a8bf221473e54358bf230f2a18c8af111e03441a5542b87ea4a92a02c0d90c8a167a9ecc0d90b3d46ae01291aaa0270f34809530d809a4c320afc01902bd4b2638092c8a4930ddc92451fd8aee47f28fdc06123f5317e3f5945f0df6317c671886f0d5e0214181878d250a147c04191870e993e564448d1918d247aa794c5431f2937867948de0a3573ca48d551d58d4a50d289cc159227100be01c802e9feb0c947fa415fa3aa057a621c7511885470632b91c0a79f2a24a02496d804e25b29cac335272947fe19a91fea38b01c48e251bd847246f251cc75314713b1e19a8ec6a78f1aa49e353c990f651aa11bc751046d4d9e0389366a68f16c49a349bb8e0226ea964c81f25910a9619d82a4a49f0074927525f8dd2497a924c5832491466e00e919aa3431a948d040fb864a03ea6e7c8231b9d4ebe3f99468a73316449d75387903e4e62959c58925654bfe19292fea613174c98452c3a58610128fdc2dd23f54d2e2c19150a32b16148ca4ef38e063bca9a4c387270d087e37c821e8a0b14149ec5207866e481a858c505216144962d89124938b1bcc4e25185866a461286fc44121bd018616e8060a663026c04e842c9fa31eb47e8532f83861afa98ac3ff0faa218a93ec7cd048249f2935c317085148c63d293149f73423c9994eb9a65e2cf45888eb915c53c7637a87ad1bbf1c94a15872699970fdc5d78f1d25491b6650d899d17c90b2616486d917f322144b4865724611b6616494c1110a332c32b8ddf109a305c36c8cc6878b22145fc87b7078a213437b8bc705b20b54396926b1029332e16488851f72332c918cc7f2381332e442884d1996214466387bd0b2205f4415862708960df4a4b80930a8e48628e0c6610cc62f1c663884f05aa3da284ed43116d53ee616494c1110a162c63f882b19960dfc3308663178e0c746638f69902a15342b94d0f869650b449443c5a93e1edc69a42f191c6050a164cc2d279e0f1441382c9222e0bc443f8fb929e20bc49e783c5104e3ee443f858b0b9603f4164911706f20dec7b48d0e9f73162c9e494e29a1f343c9e74f699d2e3da459b8b3115f20ff411c8e4f14893da66e08f690c8653ac010c90d00423e2a74bd1c116990f1617888290bc24f3c1648379295a0f1474b8b83168e4d243a98b0a9d2f0bc416493cf222e20a42f094ad078a4d2c1bc837b1a1e370474b94e91c123ee274bcdc12382190c9984dc196e62bd483a8b0d22e64032164ce97279e0bc4164909d104e21fc6e0509d85e23a5c16488290bca0f14a6b909d166a) (ReplayFast.packedGroup 6 0x24d456e4b41967a4edc49a8ae295f74e944fc8bbb0f8e0aa4448911f0f5213bc3c44ad79a3e09122e1c37b105d0f165a094a319f62bea122d47301ee09145c88b5916e62c34591864317220f345c28b490ea62b645508a6316b208e41918cb716fa24e45c586e9107a431450680d101b226744968e091c0a389c08e908124be372410183fb0f9610da122d47301ee09142e19557078a2b5c07b83fd1a922c6c57b8b1112022c7411c875310ba381c6e34d498c864a9c5768ae315ba2acc57745c3848a03dc2e18ad796a22d4c57e8b3916262ace3a993b28b8703dca398245078a17942c585c316d62c5c5b686e92055170e07b9473048a0f1432185c30cfe349450d8a191c0a324c9bf8d8716362bdc58889b18ea63a222e1c0f728e609141e286430bca162ca5f85c90b9638f4241825b01fa041c315815100e614ac29385c31d2a4b348158a0716362bdc8de8b108b874e3c39243c597062c2c5a387532a85091607b8939048a0f142e189b116a2290c55c8a81169e2b9459c8b1326d235241fe904d02dd26c649c82452aae170c2c58de10cfe52fc76c955515662c6c58889b115961e3ca044ab38646553c1e68ad715da32dc57145c396ae2bcc5598b2116f62c2c5a3881b20810f1612289390b163cc407b83c50b8619fc8098de115fa4af4589501396024af458b4de18c860ff469290591436286451087771c0a324c4548d8722924fbc53a8b1b15ee2c64a458b111a921e6c17b91891836121c10645c38bca162ca5f85c90b9638f412d81070212496401f862b0e02054493343c596ae2dec5a3846108390916442944e81ef03dc1228b5916e617846298c4518fe22147978b90848b170c1e280f70bc2314c2c58c4518fe37dc44293cd2aae19fc35186a71d160cec00a8245104a0c6c0fa8283008a3782747c79116393786aa88d248b870f1407b85e118a6129412a858b188a3cc463f88852aae37842e1867f0d461a9c74593ff067a056400983ef06060ec442f83b51432324c41e86432a913a2e775810d1d15170ea99937717b23b642e14de196ae2e0c52f8af316422dec56a8a9d06460ff4a838fad1372286c1da83c90796170c33f931510c61f4c6f045c38b16172ca99937702164ffc19e8e8f256a0c0c44840f7878a162ca8680f7170a2d645b98b9125262df45a48acb0f1e404c19a8c5306f22a7c6228cad1f4a170c02889ed23aa0a140ac835f0191404ea8680f717222dcc5ac8a3f988a3cba07bd50d078a162c51f833518a60de46228825202637dc60882230432545c382806f089a112407b8363076a5034a5c867f298b41549a9c83d10764d4c3c8926ca973162c956862aa81b2e0c5b88af329ba2e22809c0510b160cd44128a9f1f4a0a141009013195a19fc35186a70b865314a5c801f281a527aa62c335134e503404354b98dbe518aa06c15901920aa4a0654639a4a286c50c8a1f0eee324c7238dbd16d22cf48c2c74f183536f63218dbd0d7a1afc3c7855d039648144d54cad866a3e942c58a9f104a548ca7f808b011232b2809c9f927fe0564a918c9f0d4e020c5dd831b050d28fe1e2950d2026311451f502b86460f341fe8fc1192624ac4ae94b9107928feaab8a3f16a22bb458d954f170528feaab8a3f16a62b945ab8b13079a537251fd55700a2095451f862d26a652fc3e4867f0d461a9ca9f885a947f40ac51f8a1919264b32815caf316422dec5a3929d01ae0ff4a62885ca027543462290132a1a3114aab902b14862ae45408b4f15ca2ce45ab8b130dc20ff43a7954902de32e442e904d0eee1f541088dc312b140ae622950d2aae0954815867f0d461a9c028953f1a4940aeaab87590b1652fc3168ed92aa628fc50c8c9310721e3ca048d8713633cc48c2946313613cc619d902a947f55543708f31147e1d3c55b93f70f3a4a9c5568a75146e54aa953d2a71b0d3cc656f8a2f154a29b46c38f3129f95556575954f1631554e52f8af316422dec5a38ad501ae0c8c370846103960ff43a78fb719aa3eb44cf856307920f2c5eb87a10e295436442950ca59b20e46c3937f0f222c6251fc64314fa2ad451f8b11167e541c86143c5878a31149668b5916e62e44797954b98a653542f080509e5f3cbc59152cd988a0f142c592cd0bc2314c96e93cd0cfe1a8c3538d252aae552c0229551943e391c50c8c931436236c1fe95492aa2190caa9555195e62c840e580d70231552eaab953f943e391c50c8c9314360ff4aa4953f2aa555265728b5716260f34088553f9c1224b43218af316422eec191908106363844118820105054f362c585c90b9654cc24a953ea5bb178472c8d1508d64b72966cc45078a0144a6a92cd2027294c5488ac916a20ff45768b1b20262e0a966cc45078a0144a6a9557127255249668a1b1432287c5108c9313ba391c45493cd0cfe324c70495552aad4f3649c83c50b1652fc3169531104e55441fe86c508561574187881510261e3c67f87c7107205445c4862b0dd24f32a98c58b2a614b361e28939259a555aa98c5c90b96096ca9849398b161bd472c87a52556422c49c862b0c524db46b25549878a311402894d52aae55249668e0b2a95555e5a68a4b15122b045b88ae9162e0ff4809c3232025552e1e29549188a0144a6a92cd1436286450f8a211926391c454954b297e19fcaaad31d2aa6)) (q (ReplayFast.packedGroup 6 0x54441d952cd8d22127295ec2ff05f61d1a953c301060a1d1a24ecc2d09394a565a7922529d54a4e15187ab0f0d139e2c59280893b4614a39849d103e1bfc37d8e4102b22f64367862b1c7a024c27392bc9c83207c92d46cf82b239045ec449da30a34f48c2849d067651cc95386ce88973b642258ed780de3b5a24ed18525264a543f191d50e8a18ac24e944ca52b51cc3679185159e06d40ab92950c560cf4044844718e94af633e82af0316224295ac29f07613906a3d8e40a54f2b3c2c59295a2d253da949c5910b260102567d259010630043a34a6f8ed24f2c42e46cfa30a51cc9fe858b24b634f4940947327fa461436780410b2229bc5678447271a18ac3f281510e8e19f417d852b0a46203a020c04100861d22537c6230c4a055c92c844700851b3e9fe8de10d9e1f64765808514de054494a8c72959f51cc71e91850e921d1402087e5159e1644157815722d23b641d74ba7893a2e9a940c33b24dd49ce00b80150489496e37e86ff048948961918b188d9f4ff46f09009002e005402192250d9d466e249919aa4b31d245678744a3ab154c2a78744a13b18ac0ac83a3213a20928e9c88b29b147062a784caa30b30b44de513d85a2224286dc6e90ed543263bb8d62a14726c4448833b0115427637b86f90119340619e8d009a97352c84e8b3e861b0a2c186509da99a2dd283bc85f1a5220ea826c2d5076141063d286f5211540ee4948e26a0273834392851f00e53f5e1918d849d2f1d0c2134e0d8e520b6c3924e07864643126f0cddd02ae4ff49ab80889bbb023c04895029b8308a41b34dbd90fe2b6a4dec0f70d4a41da4d3c0d7069d265ea508b50878b27b44de899713b2269c3a99272867f295c54a8acd11610b265278a8d158a22c2122c043007e174207bc0f7059219fc12294c1078a0cfa6a4cb9113fe32b67058d24991f4b9c5c1433f9a3e0cfc74b8cad191e32de6e08b36991f0cfc6478e96995b2e44647cd251436382450f8e471432324c4ff8bf915f7190c57d944297f3539c5954afb839651824ffd4ef16690f1612294c1068203dc16486a70d4619fc2c5825518a631141bc85e100a2533c57d8d2513fe286c50c8e950eee38146498e75281e2d5c5c18b35153a4a745bd940d078a3c843a783b91d4a25b257dcb3720ea2e145ac8b7314c62a8456c8b49172240ec5be49ff9a4a288445489ff169a2b945ab916b164d27fe02894cf1a4a2864649940f14361ddc54f828504020f1497389ff16d21b84a3149ff9a4a287c7238a19192636f21e2cb8316f61b848c2433fa67a4e12122c0f705921a8c33f8245110a2fe463f91c10b1621444268c17198e05f431484fb00360074226833f1b2109161228c4525024a8c00190c9257a2be2122d4d72976555c6928a191442324c45493330c86529a07bc2450bc203dc2c59473105e0f1419a911706f620944ff8445092a124452a93cd1bee54a4382867f0d4e00540fa8afb076a447c2b68faf08a253145c28b0d17162df43a8935095f70cd499d8151136129562c58335104a3cc402181592a461a9c2e3801301920d6c4d849ff86f60cd42f0858b0dea2a6c37b93cd1dd61a8c3538159002626c488f83592a290f1612285e1105e51cc07b837f078a2954a94909d13fe2bec33f8d251432324c6088c43a69e2d3a608c64325992bee2f0882f28e6162c67385cb0b92047c24a84911f5e15b427d952c94ab51cc2f0858b10961a8c3538a5515ae3bac37b846b1ead2b5e37c8e0c94ab162c19e8159020e004c06480e119fe26c476c9391227a39ec39649b1a85e0ec2425c5cb0b92041c248938f1c1a3baa1e2c2450bc220bc07b837f28e6162c96e8f31089219fc35186a713623bac19e8159020e20942e680c90dbe120c06583c5170a2c3459190a316f90f169ff83ef0eb20f14809884b0c86217c57e90d5162526c638084f726da1f7c86d484ba7fe004c1f782a910be548444847a1876a323a224c58b19ce172c9cc945c878b2d5c5c18a5f16422c2c56a841d16f60c8c11c84631d2624dc664892b1bba3c3c08e87a0848b03dc2c59473048a0cd44128ad710960f145c28b5916e62c345a48b9115ea4a4c3a986430396011c37b8afb047219fc35f89b9136e236c4858c93023209a441e80cb04020ed492d43c5a8e6212c56b80f7048a162c19a88250dbe24e452a84490cfe349450d8a1f1c0a391c4d883c48893162c6fb8335104a51cca5f95311c7a112438281f503fa30448b288270a56148c5a0c81510160bfc18f4449889a1124a5c43c5878a2cfa52ac6df12721bdc37c8afb0cfe349450d8a1f1c0a391c52a89b198862d045a88b5313622bf2621cb6b16021d4c9cd4b418c8632dc35f81cb292626c45764afb8df21bdca368043270d29564de8b410cfe51b249ccb8316162d1c94e8b890ea637241fe92b690972b5c07b82450b160cd441286df28e624e47988fa5195a19fc35186a715f6212c5c28b5916e62d244f68b7d1a924882425c84b169a2b94a4f801f03960ff469282a914422954448484b9682212c5b583fd15da4cf48a1885e9097212c5448ac115d246ec5808b6913ee3494023875308c202a450d8c430eee267446d89711fae37a451c820c9097190c65b8d250472286c50f899d1c1238147238e932312206c425859c9a932b2c8e982a90f1e2244a8d8788996f) (ReplayFast.packedGroup 6 0x404c35280c30b0a17bc96a8f9b02ae104c8e0862b10e63f0c40084caa5ab1b3c0ac8e810c553e6e35280c31b7a056c2c28f9aa383104c43b4f9ba2a23e6a740c56b2381056e6de86a501861614049808f151e197c96a815b00363a04770928325df04bc809c0c30baa4f32097c1d50bde04ba0add2d5151e196c32f808f01261a942c28e5309f611348098dbd01861fa40498a8f0cb6023c352858525aa394c27d865f02b63f0c549942714ba412c0868c4aa09717bc82552d58d4a1fa4208887694bb51ec52e51c3809a0a0a52ecb1f16662de45c08a5d161144f63f0874a825f4c341c0812ea23701848e151118bde4e421c1c09109ea394a140c38305013fd626b862a9f87153c2238ee0951f030c3528a8e9c0f01bc275808902b52a3e2c2944b151d303e110911093f722f406149618826055c83947b58de62092232c46512c242c2288c3352739142e288850b0d791aae5c486e316f51aa637e86ff0115030e354945901851aa606187db0d521aac37a87a524623d543c38727101e0be409946ab9b7a030c3529471171a1f6c3548b330b0a2de435580911af6381c316865f2392196c58f92d51d9615cc506880f125a0c745308b088d5736f406186a528e22e343ed86a916661ed4316865f2392196c76589fb09ea1aac3c48b1f051624cc1f78ff493f727ec93447b581861a9460786a98d4a030c6de90f3275e1aa43da8eedaa0a49a2703c585012235ec32f91c90cb63b2c7d18573101e0b2c16a82d3177a388c04446ab9f46161404984f50d5602343c48eed01d604cc9824d7b880a188c31284ef02963b2c97a4c0f8b0a101497694668d531fc427a8c0d0d512a3e2c294250c491ed632e87b526bd288e40d8392848b303c3c440c38d4a030c2c282450ca6188c12d9308848b36f4a138b8d16de2d1435280c3048a2a3c59985d900a22bc4511862d23920ad46bd832b07e245ac4a98e0929020db4584823104460c741414d7b83962ccc1de8ad11532296c58f92d5064a284450990c51c8e22a406986c5205e3af42b085631f85288e0618a8f0bb2161431186250b03096c9c942459b7a509c5c680c317022e1c5a286a50b2a17f4511862d2392196c1228b7928f61d3c2c08bc3066a28346538777226a1df492182012a6216b495f4581971a2e043748a9914b62c7c9c48d87141a1ddc49683231c0e0d247698ac701621602255c483095654f2122c58528fa2b5c6bd82450dee11c470650b7863a088c1444d7b82b21b3ca64862b0a8e203c16582d51121288e06185850c46189412d8a2298e31b6c039885305b21c9a511d4530ba2176406049fb863251fa240c3772235030e35280c324aa12049618a2313f651d42d594e29447030c62f86fb0b0a4f1c44186a524aa120496187eb25da288c32f91c90cb63b2c2b98787181f0b2c4074a23a16e49524fdd2550df616145d8862503622b3a240c7eb0df61a944fb8a2317c2473a061c6a50b0a030c37987e11b5e34f4a178ace81871a942c287e1285e1a944fd87e11b5e303c240865b2392509c0618dbd0b0a44f48e780830ae631c417e86fd24b6203c77080bd05b60b742e28e2304fe35ea89ec6a5281131c66d780830cbe1a942c2874d093e3b8473b8ca6981f27ec3f08daf0d4a16143118c67216d27ee3f086a50b0a27dc5f091cf094217442e485d913f6030408693bb003244f20aac1551dc1030e352858525de31c498480c3035e128424f8c0f0086518c9448daea85f0244a17548f8dfa1bfc0444f438ac63d0a5d3c6fd174e005aa45c6f308e22b5ca458824a27b02340ac862b0a8e153c3a5824d063a203c16e913ca9170cf4020547f8ae6203aa3dcb8716f21e445c65473849248faa36c3f115c136f63528c151b7a47daa31d19f09f63b840378e38a8c309243a5544f8392109aa26c335257e0f5c16683b0a85f21dc0d88ee10c56111c54954098fea521a9fec7e117fd4ee61e68e068d53161435487f109ea288c3158701289906160ea8181030a16d29dac6f523154e961f89190a73716ac7064bb5a90a10540418bb4a72303942db45c38be2170a504c3bd141224da9c7c5ed18a54b367778a0d142624b445492cd25c5096663382590f11397e1918e5e84b3319c12c878c9cbf0dbc65f922690db105443681b10c56397c7705343a6862cba966c3cd069143e619c88248fdf1fbc87c529593423d5c115807108f5460e8ea844724b142463f7878c8d5718ac311817f291d139e8c2849d23061aac209950924aa424443c84e70897055c20986ab011e0244a3f92dd0b220cd4312844b1c7a55028c1c49d230a21fc9b193b51db31f848e74d01a52a2c624fbc411230512768c2849d25ce1bf437f86fb13ee055c0dc937e93ef4b34a39918525ce1bec37f86fd1042207c24e867f13ee05649c280930fca26c476c938f0e96020c680538f8b8e1704064835b105d3b6676b8ed92771047e379881f0932178422285cd105e047c02749f78de61bfc37e80a713ee27b400f89a513f2190ca92538da7961dba9c3cbc71db14e1620d92dc9a030c04680537f811e022419e92dca6ef35ac00a4e379c6e216a9b6d17507614b9e24e9185267a4b9c6b586a700294b9e8c2849d0d4e4b9a9a7cfe716414b9e99e8acf25ce010400992a71a014b9e99e801b25cd4cf62aa85590e894b9e9149258a5bb)))) (q (q (ReplayFast.packedGroup 6 0x3ce2443c88716cd3ce6591832315ea2d6424e8b37076e36144948bb31d3603f46669336910f314c1be882916460c8c5ac8af501ae3ce45b9888717220f3431c90c49e732c8c1918af516b229444428b909ddb35344174ee19aee1fec4294d299a4a34a49994e5390463f6a703c3cd07fa361c0b790d3142536be1a093328f5f38240b740fb966603ec58f41958dea1ebc39582290442464c28e8072832706540c9836e99cf2d64a528b7c818711245aa4085818651640424a7b8f5629ec4064cb184521c9a625c62d23d906464fa942882c706440b18f3a98032b847eb8b0e976319649688ba9844a304a4ecc7970f3222ca499c017002600544ec46958ec60e42061c933010a1a54061858b196221bc8728fc31802154c93d8c4b0c5626ee2ef80c092fb24544be94229267021434a80c30d4b32c4185886e8cfb1fdc43744f18de6494a061c883010b1a9404280c327fa4612225d37d14190e0e4968e26861b4b2c99d412180263b8472980131c0e13ea042c6a5089613c4090830d070649a40428c4b036a26ea1c1c58b0186024449987f109ea327c5d88383029e38f433e932b231d26ee3ed8dae810b0484934808509e22dbc0618b5508962e34321830d1666162c35287db1af63e8c4dd890d0946284c85688a9174f45ac578408589e22dbc0618b5508962e34321830d1666162c09086a50bfa49543f586fb094212641f78085031e06d448683bd1af6172c1958a0d140e38f42fd899d1c1225049a6810f07260e440b0828b0f0e1e9422487470b4a08c40569081028627c679c80da89e30c343529111024249a45b780c316aa112c5c68643061a2ccc2788c4b0212504457844f1861a2ccc19586a516de030c5aa844b171a190c2c5890d077a0fc45038941072604dc96a444b8d4a51c43528bf30d4a048493490e514ed0c360908ba9061a112c9188eec88970c345d484f108950c365d48121061a3bb43f884f5193e24cc606815102b20e948d089f0861b2de45b780c316aa2ea45c686430b160484352947b089602441868ba717022adc5a28c33234a00648a84ba78d4a04840618ba9089602442c58ce7174e454437f8d3c861b2de48d1849517022d143a7830c8897162c09086a50186112c9344ba982421a9443d8ba8a347162c250849f24d2467e0ab8ee0a13b1eec40744f1a33e162c352909d15ae13c48a851a19d962ef28cfc7e71b5d454609086a5018602345ec8e3d055e4e5c9c38890a223468ca428daea1f7091c8af50ad821242b25fccbf916d543962c581b503624b54625501394ba0dba7e1c01324e5112e0ab844b003a3b827d1c7db10ed3e6e0fb824c9cef2d34589902f15c929a637f8a689bb7089c3964dbd8c8222ba5dac2cd055d2ea6a84949c92c3089c1bb836090130fc45984449968a11845bc4179969a2ea45b441218d4a030c09091850fee2ffa090c0c312c22d545b78b8d0c861a946de84111666243450988a9140e25045068e09077a0c2c43783ef0b162b4454c8a5b011e0cac1c9916b026e2bc43128121258605e4a358d5f170252045bc8b0924ae2d142f1804d0892135440394188243162c315841116660c1c185808f01263b847e1880918961724a40812102462ed45844dbd8fd221da619c01b291125863528960972b088c1b34a8f862e38ea52ec3f1165527ee609822500e525863f48bf0871f0ee421282b7071d21b61dc88949013006c37e874d0b22111c72947ef8de64962367c6fb0fdd0c365b78b45171a51ec23094b1170d09164e18b2a83ab0c3c186412f876a389a061c0c3025e1a5444190fa825f1b3c8e4812f0fb6197c7658fa3282a1a94061858503aa02242ea810b0b9507560978dbd0186075436787db2392197c76592690ad613d412246cf8b0a04bc35287db1af607545d88c33002a101496041d58d4a030c09787db0b0a023c0ea865f23923b2ca0a83192832203c2ea85c90b9612f49d641d5825e4ebc04785850d4a189494180c30baa16d20bcc08f0126495437d8ace82b7202417c8786825f1a9480986a5025e056c32f91c90cb6030c36784690b6221b42c281d5260e1fa43f3862b233e05e487284c123410756352812f02b6197c8e4865b01861b3c23485b110da521c352812f02b6197c8e4865b01861b3c23485b110da16140ea92c510ed07562c2846928c63b842d8865b2392197c0ea8e771bb6439488d83190992203a436c0c31b7a0cd488f92bf289a25841b18223043a05640ea8385007a00fc87246cf818604bc5ca886c82b7161406186a50c462a3c4fd412f8186056c23b86a5284e36f42c286cf268e04bc3f093070fd21f9c315919f02f229744368e81809a4392097c86d02b63a0432f86cf268e030c23486a51b7a161443b92c50b0a5214a31812e8d9f030c0ad84690d4a36f42c28f9b260e1fa43f3862b0d9e055c97c4f9b8186056c6de86a51d02197c2d891c125de030c2c28daf082245446e94e818d4a030c0ad85850c462a3e8a88e7a82b7056c436c6a52025056e547865b2392197c7cd86a5018616140ad8cff1492383488886f72969056e06185ef1f36056c3528dbd284e161474087e10fce297402684d5100221b44394e8181862a3c32d865f1f36056c3528dbd284e1614740942f14ba412c6d781b125ab3f0c3154e81818617bc2c28ddb1d0244447294f9b8d4a) (q (ReplayFast.packedGroup 6 0x26746498e47115223148a488390d7e1b149d1842b0a1e3a0c34186870d1222bc542915515fd33665798b9116ca280e0e586b58d0633648a944bb848a30b425f8d1f13fa162c27386b51f9e12ec5068a1b2886274c56a8a5f153a2e4459a8d250cfe4abc79f940e897738244b88a0315aa297c54e8af316162d5c5c88b7b166a1aac119832b11ea3a6497290b90d6e03f4118823518522e8c5a38fab0ac2011c3aa84ba940738244ce90751312280c73a8b2d14762cdc53c8ab115f22b841198fb09f9f3c6c37d8a9f21f2010a7d8c1cb140e284c62788a91d7e32e471d84271b320c4c1e889591f9e15ec78c4a03a9ca382483a83bd121a00846b98a0706563a645368aa5189e25047a881a119723ec24c4cae516b2008459346b589ce41d41228c2d097e347c991898911b638244b886b50a660cac4a883bd19264d4c37d87d914051ad61228c2d097e347c5798b0b16ae2e445bd81cb1d323c3407e823118524edc7d580470eaa12dc25d811909061ad42cc8f1b0d563c824c4d07512a6286c2998b5717222bcc58583f3153a297c56a92c31d7e0ee465c90168a67190c8b58ae4848b30b425f8d1f14962a245608b7316022ba45a68b6916e20ff499b85fd09ce2cac19583bd1ae2192c122894512a6286c1c98d991a4a32e40ce8d3e848b2cac1958ae916d22b045448e0912e2091480990b9046208d407e8c29167a05e40238755096e12ec0348533131135c619593271ea235c450685431c1242e476093cea66f30b41fe8b71097e2da45a691a316b615dc9938a0d140e2674627885d0f8e4cac08f8cdea6572d340bc859ca64f516c41c8bc30f1e2db437d87d920121d1c7cd8786a61b184437d87d920453e1e7c38a1aa6132d3c5e18b52a60b0cd4442910107b6213c66392cb25f305fc9b652f587620eac0d890d8a0eb0ff483a4ee79dce2e4284fcb5d16ca1e445b04fab968e11845bd44bf897e3cd47d586f3003a08847c687fb191631fc4d044bfa13e1bcc7d582210e52007441484bf1916268284fcfab04423e343798c13066e4b2c3fd8aa701e6399a7d5d09f093e1bcc79a8fab21494b969a48f0ca58b4af46ae50a58de6429479a52c395e6123c59a529781260c7a3f7cf350fc61fba84fc6f30082163c87c483f877a20fa031c0630231029642e8a1b143e267472385a516962b940e580a49f57378c3fd8d1a9a0b40fc682809119c93d761918faa995b41cc65a83ac98fb34941fe9297143528a67778a290cfe305407e8cad266618b473380cb25a24b0c63e909e995b4b145064a298bae160c97280cb0b6a18b469440f597222dc45798b21166a4b4481840bb8bae160c05d85b50b6e149c23e801b087e28a408681b70b9102ee2eb8583195a19fc8fb8c15017648b407a843f00de11f2656d201195a24a46278f5d1a4a2e427aeccad125a28344988e471252313c90092f51a4a298c5508ad916e62df45a48af516460f340e58edb1eba1b0c35f83fb07f2158432488bb22c222ba656d20101964bd497792f900a237cc1e68b7115e6072c19183fd069a10ac100830f050608c46568e92a5f329d451b8aad16322c445908adf162e072c1fe8d25084e286c50f83cf07a21ddc46d8e470232044c36186bf0a1a12bc07f84b1106e22bc6d98714a5eb032c4a9892d25de4e9c4a752ef9646452c5c852e59dde4b446928a1b125a427c97592e4a13f3bbc84f92e2a5a3253c62789531c1234947bd9546a4ab495467252c59c124b0a7d5c3b71f56364a961ceef2a8d4b064d8841aa56b06dc672527b962e0ff46d152738c5a443292bc33b256940fe2eb8583207e305292ac091036e34148fb5201910a322a8f6c5830b6e48b405d801b182a4c9c2e64f79971e0c8c5be8b91125a0f341a4820f188a2c326dec49f08f934365c784a519ce2d645be899d1a1a2dcc7bc820f0412084458691d516b22b645508a631f0a3ce42f28af501ae3edc3228dbc9ef326745be8b59094a339c6868b731ef224b43bb8c1b1aaa2c348ea881b1e7217947088af4a3ab16842ce80d70c862bd4a2f8b909ef3205c371859d171618b43218f79172134368ea84a519ce2d645be892d0eee34348e98b0d041e35548338c1a9a1b24b44ce8af51a1a53c28eac3cd076e2e448828b36a38308a403951bd925a3f5c5ac51a5890e12245d251a39b1e2d945b8862f16ad4686427884d07ba31a28c9cdb30dde1e7a888d05d064e1e7c869c6f112b91d9e1e68766878f01841e35083a3aa13ea69fc425084e0c4c9e14ac39042208c22749ed803a086488e8d3f002a125423f43f386260fcc71d434399921df41048ac319261b8c5e18dbb27ca0d0c1ea895d11663ddc7b345bb815e05c45db410b81e6042c2f684771a8e2a1c1109150821703cc0368b4921062bd486990e522220d9c9388221161a011c2dd862d233205fc5b981cb22a22a1c23887210e4627b406480fd022e235c46d89b90d7e1b1433f855d0b92042c24191bd170a486c90992bd101d45462c391508b7716ec2da847122a316244f6511181e6062c73350e58b2a3532869c595104648042388d4d150d420e8bb8053026b03cc1bd85f1210604d2850c31f05f20bf41d54fc39fb61c9404982ff1f86202a7edc7250a9a20547e1c4c71ea93e8e2bb8b669e77083c67e8a4d01a203648504f39905e221e443837906fa) (ReplayFast.packedGroup 6 0x2b9c570883f8d063d423fec9350d06008459447a1857a0de442b85d704890af61438c2d097e20bca6d8db9190e1e844308cf3057a3f4c68f85e100a226243fe868315ce372c59447fd96ce2bd459b8577039626fc48642bd897e30b4143882f29b636e464387a110c233cc68f8e41057a3b9c5c88af5166e0ee690a883e857b390414394db1b72321c25f8861185a20bc3d08cf31a3e178402889890b1619fc344868710b22dec5798b471f561aac5c48b35057a1ff41dc938b166a4bac54e8ad51f6e16745d78949103628645d1894310db0a4c1c843b99bd62cd45a38a9d15aa0ed41dc8ba305260d8c06585a51332300c7fa8bfa8ffb12fc6168287105e536c6dc8c870f42218467981cb166a4bac19084bb0ffa2eba1dccb3507720eec57981cb14be2b5444a85631292335215ecaf303962cd49758b47153a297c56a86870d121f4485e8ba3123e252466a85a50ac6267c4d18bd711c222a44ba8255057a10a4160c3bb10d90af618b82c1057a1c6a4a4c8e515e6072c59a92eb153a297c56a85fd019e03540a189c712be206c2bc86b7052a0e644a48e470d8a158c44a84e3077243d242cc4bf1b72321c14388611c82274c5038c4f141a2674a6d8c2d105e1e846798d1f0bc2262477d8ae1164a2cb40e58fb7019621646994e418b16390242cc7c710b23e5c1da836310420cdc19c923a9f2f44fc41e4efb9b72218425f8c2d050e20bca6d8c870f4233cc34386891a3e17844c485fd121a0fdc1de8a0d140e28444ce8c4f1282391c9d18dcb14da2bac57184610b3a16945d7881b0af60e4c7cb83909b9712fc6dc8c87050e243450988a929b62184616882f0f4245ac679498993122d5a679cb7316e2516c5958a0d140e0ef44ce8c4f1282372c2fe899d07ee2b0454485e12656206c5d78cb907220bbc6794dcb969a2d6c2f08577265521863d08c871b72536c4178287185a12fc19a84e70bc23bec6e58b7110c22d326e5cdcb1fa620e45068777133a404c3418d4d19ce3d7a809cb4b16762d745b08fb708c21b8c065871b04020d927e9cb910d062d926e5cee70d06427a3d0c4bf1b72321c4178287185a1e845a68b571a3e2b940e586bf136e324c48693091df62c9a3d0c4bf1b72321c41794db050e30b46e587a116e617849b78861985a12fc5b48c87105e0a1c2738efb16b62db42bb8bc319da4caa3d0c4bf185a0a1c41794db1b72321c6e587a11a3e178457a8ce703961afc4dc89b7133a324c2ce890d0aee2cdc2738b668f4312fc6168287105e536c6dc8c871b961e8462a899d136e283435f86bd1072143c4308d1f15f5218625f8c2d050e20bca6d8db9190e372c4ce8a0d107a0b1c62a89b7263a26644a58c4f09ce347c77d909f292615dc30884df17861d745468a4f1456218277dcf1b0df616fc8b447a1897e30b4143882f29b636e46438dcb1a3e17843d085a51a4a032c50c8c93107a0ed41b18335066e0ce44e992291e351e8677d833509ce3f4c2308aeb0f422d727e9cae316761e860e581ab0d7e032c4db87a106c53bee6e8846115c63fbca074dd195d63fbc9634dcb96e22e4468f85e115e63eac0e586bf137226d44ce8c4f0b3a2fb42bb8b3509ce2d92354c6ff291e1aa404691ce92eb2bcc5858b711b962d1a299cefb17210a1e61684bf12ea0de4a938c531b7231142eb85e1234601442c584e71fa64c8c1438dd10a6639d4720cf1b093e3f3a299ca071426313c4548bed0a662dca6e8d1a309ce162c316867f0c4a37ac956833924510a1e616897506f236e462985d72346139c991832b2a4e41d462285e100a242dc2c5862d15aa297c54e8af316e22d5c5c881cb0c8219143fe8d2510ba3afc33f87c7050e08c41b5836d1c12404c5c48fcf09ee302a143c2870e8e1d2c18d8e410942443c8e747fd9436288470488a90ffa3744215501392a6286c247885d07724f027f4c87f19153e4625588d69f0f1bf47c349758c5a25d47c889fd21ba399c2c180eb24de3baa7c8c5d712e93e1e21f90a692eb18b46168975048a22148f54f4395ca2d6459391e7169525d6316808510fe47a48d14069932601a225dc245219e178425f93052982347c61684bb16022ba45a68b6916b6358459581790aee011c3aa832b2656530c4cf86e312e62db489884b6897712ec57a8ae515d62b9c57191530aee3e1a25dc1cb07e625d45ac43f3a0ea0fcc5b38a85148e2d7455e8b2915fe2cec19592af0eaa11844ce8e0912e21674786823321723e4435b82351fd10fce2bb81cb20ea1ad41f944ab989e454a1f9ca6315422b645868b371aaa2d2467380470b3a267c4d18c55114a25cc47088a9136e3e446f483f3006207047a142459a3e013c61684bf048a12ec8d18cd909562d6457a8b67039615dc4df890d10722cdc3c78ee70df61f648b487870556487a4dfcb59141a28444ce8e470b3a1b14673855d1c2d12ae61691a3097e347c2558ae515d62b9c34191530aee455c50c878f0f22256c9868aee8957347c61691a3097e072c02784ab12eb1ad45a544ab87fa072c7d891531a4a32e442e8a85148e2d7455e8aff09561b144db89bf192622a441c908708561e6c1748958895719fc55e8a47150a072c2ae8e171676011c3aa84610ac612ac5088957210e4f9c189842a8957318c46f89750b3a12dc2ba84aa9f63286c50c8a1f1442))) (q (q (ReplayFast.packedGroup 6 0x22462c18e59276a40fa26ccb8315e60ff44a98a1b1db6454c52283b516ca2e246a48890898313045c1882f06fa3e72260d14f16f61b843978b2116e22e441fe8af30396160c07a8387127208c411f824109b23a445c4940d1bee29141da922d1442144421f88a9172e27e4251842b06761304187882503ea0a0a26cc32317220ff456a8a9d14be2d947e991531f82257463e811112b602d47bb810107920f2c47388bf1166050431884d90c293a462c18f310e5e2c8419183fd1a9222441da8ed7045e109c4a9892d1c120d2c6d180cb01fa16dc93185cd207e130403982d50505352620c86a71bc122462c18511172e3cc45dd82a9112248b4745810d207d2e5e2aa84952a6124e65b880f50b062bcc5c883fd269e38244a98a1b1db6454c52283b516ca2e2479880bb0a2212444fc889127fe0aa420c841a8a2317242e686a70d4603046e98d6f136106562eb8e910bae160c28889390dea345486e819508e22a1a49ccb830bae160c5c88b890dd22e5c49c45119706175c2c18b7b2a52352419a8f31152e14444fc80eb1df716dc2938e66972f462c37b86f908ee2e5c4fc4d4996161d4411c8d4913fe19fc49d91f717d250da288c5d70b06447c798851113f1385e5b885d7105e160c579862d17223e7477d804f06fe27f42db84bf0a4e11f47228e170cfe15744508ee89f3b0de459085830bae30b477d8c3d0b6e2e4407a8f9d291602ea7cecc3f1c8a03f433f8c7c9df70d5c1bc8efb0bae30b461e80f50bae160c41292df017e43dc9168471017503d6590832301e93bee1ab83790dfa1bfc37993190bae30b461f8c3d01750d5e1ab80eb06fd0d5e1ab86fd0dfe27e21abc37f06ae329a76fc5db0932173a4f6c5e3009a0ddc084810713da010a75ccb590c862e423fed4e90ffa486201fc109020e4ddc01f4e538e8a207c920925a8a4b4b1495e87e50a49171e2e381b724b139065a48b110b2a1acc5718eb9093a2cec2bb862f0d06335a711c0d50b3d37ae1da8f889b970a1c25d4db986f20af26b8ca1b1c1238141b98c610e7935868d68f0299e7013c26a4c5f9f7a337c54dc1092435274e2938367259616c433a45578aae134a4e3ce15222e3eba3e5c4df0f961da24c4c06103161c044c449bf80c2062c380872b1313149c220937500e51c262c384710b7201843954345957a021456c4007992631542bb8f891072167416381710a2622bc44e805f119a25944f589bf000e036c1a2898923262572003c007015e1c224dfcc550aee1674289895b08c2114c3cf898901b602bc056895d0ec247f24c4cc550b3a144c76a9111111d218600380ad23fa408429d84e490b3160c73385b708f219e20cac58315062a6c41291691dd611c40ca8e528d5341a483d42719e6a127c5d586f3154e07bc1389294814f17a47e54031857a0de41438c2d097e00c40538b6916e62c04993887f187a28343bb85e11ac2317c645875516da05e476f40a78d5219fc9fe80a68ffb15cc038831e814f029c354867f006220d415e8379050e12fc1228b7d161a160c0e589fd0bae39146ad8c151692355424180fd008e045c46c88dd192625cc4868bc3096e2cdc5c584510df63e742db46a9806220d415e8379050e12fc05386a9048a2df42c181cb0d7e26dc649890d17862cdc4ba8b8a8d53029c14384bf010a21fc7f786a916ba317c5e18b608d5312fc14382bd014e3fbc3f0887f06f23aac3c7880d1016157435e89b712b61aa42bb8c5f19164c22354c83d076a184430984d7026e37fc4e9833507620b2c85040a780620af41bd8287097e2bd457580a7010a21fc5068ae718fe322c4ce8ae3190a2b92053c2bd06f600c457a8c3d097e2bac1438bc315de34ac2e08f1a806320d415e837910ae091401880a70cfe3912288c335003203ac2c487fd0b6e16d48598527046b01b433c40a7857a0de441a8857048a00c42f68829222e0dec61685831c2e391424c8c3f21ee15ac400874b036e4acc04186b10a2241544304031857a0de441a8857048a0dec1438c2d097e1e8435480a714962a245608b6916022ba459e8b5b07fa4c9c0238755141a281c5098c930eee242c7048c4f115200c46928cb90cfe160c3468c150bae03f47e08373103208d46e18ba31a7e0f4444a40a7897e0a1c15e8379106a215c12287a10d520dec6168859014e1bfc2c1916890b3162442c89758df645a242cc94912ea2b9c42c8aee92eb252441a897516762bfc84f81cb008e20e482c8a0d0cfe236c9ea8c1492eb1a0c8a98a19143e324c7238bc329261afa4a4caeb14062d72053c4bf050e0af41bc883510ae09143d086a9014e01042c384bf050e0af41bc883510ae09143d086a922d2029e37e80a71322269442cc79122ad1aa619a858522d249bc37e86a91432324c41e83b50ffa029c5e189a48ffb547471146a98b0a45a419a926f07fa1bf42c2885f10ba19fc3e392ed0d5203aca8e939f27a51e8615e8379106a215c122837b050e30b425f90750f4217f42c287fd10c2281c5088a1310b2313c72388a915c22c945588a7914762be40e58e3b1b321b1470d885d05d2158c4ac4861850e12fc41c89d30f1e3c6c37d87d922563f3a42cc85720ea324c19585d71f811ff65b48b2b1ae22ba23d0c857057a41d41bc8835048a0dec1438c2d0f42160c3fe945b1656324c7fd47fd8ffa) (ReplayFast.packedGroup 6 0x2b9a3ffcb670aee4b4a376c413082200ca07fc4e70ce603fc5a68b4b0d060ac45ac40ff8cfe139c33980ff10de21cc185841317e600ca07fc67f09ce19cc16880ff16ce2dcc59185771cfa2bd47a382e5934631b44708b7318fe18b457a8051147a03f400b8fd704020ed44278cc7031205fc3c78c7f16921edc4158b7d06a62e143768d3d0ffe09cc12394e9243e0b923ffc7ff05051bb640f88210192496a07fc4e70ce631fc168862d014a15dc341868d0d162a245258ac1162e0ff419190431332268c5d98df918da368c84086df0462517c5748051002e3f5c07f8201076a1bb4141884f16d61ffe3ff8746a087167c06b8e7d15d1029658a8b5b18fe2cec3448a85157a291c1fe832328be2b9c06b81cb1f5a0ed41e583c9109e1e9c3db8b611292118466a80a50ac64f02820c6831c65405e32f918481d303a40444bd98b860f5c19a80c1104a18ac1d8878325a910162028bd90111404e6928ffb970a2c3499a8b3698e711c4394402d8aee06ac2ce914501aa033c01645918b2231ca7fbc2ab28653fd637a92310f4a410494987850f0e00cc93394f50b262f649ee818922713fc63198ff91d553d8e3758f62842f16242c38089103e11dc8f8403d842e00f49874fef8926132e23484ca9f9f4e0c5c64fcb8dfa127c7dbc5c90d323eba1d4c071053e447c1d44faf8b9a171c2e44f9da332483a76cc7270e4a08a423c80729d2303cc33485b49cdf4d6c0194e178de6383a16dc2db0459383e99e92588ee71bec28f91870ee538063418b4c9bef2df45b4868316b917ee2c98591011102362e885cb093217ea045c1b91cdd0226044808d011600ca3b9c7730e89374e41c8b9092c71f644b14a0994124b926b2c14b0c51352669e80328bef17dc6154c8d96aa18e45b14c298fca1f8c0194bbb8df6410a5dcc6ad0d5e1264a3080328503470c1404b97846236aa55fc7e119bd21d6441869b10e927e62fa804d20f127be2bb8ed293db149c4d5c18b0cf1269624889ec932b0824002909b069205c44f744819296281a020c377009a089c240911d299e354419c846b008126460dc90ac930f18cc40b8c9312b620e43b08610929b1abc35680329267208c238922c8f4300dc01c916285eb216c17a885e8cdb21443368f408d4b0d041db83490d4a51a49b446bb95fe29845ae46a5a9d62d3a2f9d48510e2156443945298a5216ca29ac5cb0bc2325a290c46115c50b4644282d0861b16cc2da85290ced0b461ed8851061a0b44042865d09390c361ed884f10a214ac25c833500320c347a080731d8e02f48e2430d80da062485942d187b6213c428852b09720cd429a82d1193201cc186818903e242ca25cc33507b6213c4288c3b0db61f0c0bf92cb04424e521e2c69b0d490d6602384b8825f04041b9408799ee1f4c29f873a80cb0f6c72840438de61d2201ec2cb050500ce0099268803f18bc2bb8310802f0c8c70840158cfe2fb2009c017002a004c5cb801f295a005400b8013008600f42f98dd300ca30a42f091850b9e30f4358401f802e00540098b97002a005c009801f0066269423084a5008601940438885111621fc5dd906324424ea40908991230a12743a587a1132a51dc5dc41218aee38048a94087825e021c6f18ff0810f04bc0908abf002e00540098033134a007c2308359010e1b842bb8323298618bc616906286b315dc00a80170026010c03287491bc61b7c7f8882b06460df46fc89ab13321aea090c015002e004c00f804300ca02148c2849d24421d2c78d8749132a4e946f187c7103e0cac7f8882b02420edc1be867f13563234432412f802e00540098033134a007c0218ff7025e26440429185093a372c85389951fe23bbc36f94ae825f005c00a8013006626947fb8755003e11842528577185a418c3fe862f0f8e16744cc8c4f183e454c9108ed91c1e021a019c015002e004c00f84a5008600f43f78087230a2afc2bb812f1fe253541ac8bbb0c72148472c8933078a30b43748ff70ea6129400b80150026261c4a680330ffa1f1c6e489cf18aa324c17b895d0b3a452441c832d08a6225c4ec43c5802e0054009888b10fe418c91086830789148600a80170026007c02187ef230a2afc0978ff1007a53541ac8bbb0c7215dc228847b0a4214a42ce807113322d04627888b10fe418c8a9922086b322143db835908f614840388b4086b31cb44158359109d04be00a80170026010c3f79185157e007c097862d0c7227e4442902c98b311ec392412f802a005c009801f00861fbc8c28abf0aee021c62c89f9110a1edc6a48323103a530c63684510e5a0804097884e9a931edc00b86df0dd21c944998d6512d1316600a80170026007c02187ef230a2afc2bb8087079a53e436f86e9134224cc1008e591c4e114462c4b978bae2e5a2f9c5f320f13366333896898f30ff41918766972f160c7754a5f8cce16d249cc7b71bad13661ef9018848b36e412244c1966a0d5e6928c791b0503d607a8195093a52ec62980f5032a1274a5d8245230906565b891a319b103d62c180f5032a20bc70b83570b6903d662984c116e2160c57981cb17220ff456a8a5f164203d41918387105e0dfc12a8f9d17061364704934f1b4608fc12080fd182a19fc4488b89253a503469286e91f820f241e58a2113ba22a42158317123e248448895131129)) (q (ReplayFast.packedGroup 6 0x1fc43f9803291f721fc64a48d590fe23541bf882d0b7a4ff246ac58f142e3b72263c4c716a5228e8348b58910b390459c46cd8b1a007400d85e1092217242e681b71d15190637c924c8bff3114aa5453d8d063a82263caef16c23d1c58e43f3848e30d219cc6810c210bae19c9229214d0b9626f91de85732ddc58c8b2d15d62da45be83b729bd0ac60018af8840f532c58841e587e237f20c1ce01169504865ae8577169d03fe23080b481ef35dc333944114bd02d63178120809722144158829009603fc8f585e506fd029637e91828097221436680ff10a2395c8f591010f7a131c0258575014a30e44a440a5a182012c2ba86cd198e221407f885122020ac483a87a728be47ac777817d076a1ef407b8fa318fe02d405285ff162a2d6c5738fad169502d644280ff220247ac3668cc710a2517c15890752182012c3d387bd02fa15d407b8fa31dde0ed40b0853d03060dbc45181e5016a00dc7d18eef1436286449689432a8a0fcc6ac8f430c5e19040cc8579162a2af4103814283cb217c7d14183a0ea382493c40c98192022207bc0f70c5218942a884fb0dfa27ca025c8851052177444288290bc21b34663888501fe214488082b120ea105c3d3882928be47ac7778255030605f41da81610f1e131c900804b0dbe3a5469e871f006607944948bb306de0db407e8231037617043a441e585ca34043718aef1b0a2d4a025ceef103a31b4680804b0e5e41d477788f5103a23dc478894518da24fc6318bd72a8a0fcc1b7836d07260e44059819903ca0bac1218903120a239447d88d5200204142fe8f43178e3d1c15c8212809741d47779185103a23dc4708c6d127e318c63595451e860dbc01b8c0116222b8c55a804a980323dc63184610b3a4194317874f16bd2f1e38d8d891e2925262dc90e7226a27ca1f9cc01164d0b967258b1881ff1b343df8c99178e131c3d38d670c5a221441483f31292517c07f8eef0562178429e867f014a2c8c5b98b591f46339c17291d4814b131c6fb8885014a1a0c5b68b4d02f21b8c62b40a5814a2d2a809c871037221ba621cb37064a2c8a4a4c3f3110a20ac690837e87e7221441486cd0f7e32645e384c70f4e359c663878f05a2378c69782b10c5a372c2f083f320260c84965820112920cac59b49499a963a5462191c312922da28e1c71719fa27042308bb326e50fce7d18c430aee2d6c1f98ae69f473e8c5ac50139d2a41d447b881d18c624fc9958ffb20261a0c8e18b5ea0273a5447a881d143624fc80951e986f20d8a366c885109a213c0c5882923d201cc16a88150d9a17847b451e9910a062c038866b0cde148c5a080ff1bc60f92263c8850f6e131c415884d109e062c16a80730a4e148c39682771681131e3db8885102a20a4426884f0d9a53440c58f6900e6131c16c872c9fb70c2417d880c9f873f6c7e18726a3cf384c58b497f8bc2126479f85591f5d141629d8297123225fc040868d0a092c1e58387911605473e238872a8a431484572500781da401a8e2c49f09e1470e5e98afea35b007437c9478a227444c308519388de01ca8aac239114a2fa41358dc9061e1f1ca7486ad17fd3f0e7e182d3063d44e618f880ea15f0cdc19c808890fb21f41f083e30db642ba43ec87d227145464448c69168221542b79046a15f31a485749d393a6214a4f5c9eb0f4544fe042887d0ce944e642788510f8631a2073c0e7011144c63e18cb0a0b735b45a046a1897a416a34fc69f0d41428e2c791688d431a8401941fba14626c40fd833d867a0222895c5e91855444639085b89a9b17b49da493396fa24cc1a091110b0a45443d28a5585561bd43928a5521be19ea499c34116fa16548bb85831e62345419e80891a9a24ca888c6f51e6234547ab833d08e20222887d48b1ead43e608b81190156037a516c01d003228b439350f78fba1f7c01950f58b1e1ed222cc89308b2225286ec335076137f61958dfc9e7b4efc50c4eeb8aee3cf252ac81f0a6b1e1c2a9878a85b70cd416d85350df620942c1858f1fee0aac61390f506c50b6e19a8093055226c41d5830b01823bac1b383630a3e3cc44128a55045a0b6c38085d700e23c2c27384f88a3f207c2c6858b0f0e1e3428f84f894ab024c19a8f31104a173411682db0e02295403884f91e153bae19a89b1017a309c2c185d7152e3cc47754535866a14d41b0836322ea0eac1d881b121ba00ca29ac33521ea45d415583670b1e20943808089263202f41d690f7006606e429a808aa1ef024420d86ad1792209c2e550f587560ec46e281b1018200cc35687f11792209c2e585cf103e153c3c650dd817a05ec613815d0bae1a8c8ce50cfa80234922c7c58f0b1a022285cc86f10e232840dc8032a143447c1ad85b50a4e16da83dc0ef031616d283cc4a1267a47da834c62f16cd410e1bc8e1481ff139c339888501fd37161d883ab0362106a103c8e711d2225c103889c81ff139c33982d10c5a03fc29ece7d056214f45a68b4b15ca2d643ffd14322a514f61588e7d18fe1ffc5448a4b15822d6c58b8ae916e615dc19183fd208626646278bb3129637e4432927b1d2642e430881e91d8214f23ffce410ffe0ff46928a1b143e28844ce88db125a382472388a918d641b47c1931d0d7e072c0e18adf0646368c76a806b1b8a0412831c57719ad415658a8b5b19ae) (ReplayFast.packedGroup 6 0x142429882c70e8100260258b350aee2cac319859d094a13940048a071422252c72386110d7a142c219853108ce3abc2b24009965a2cd42bb8b2b0c66167422881ab094a28ec5588a79107a20e416381710f1e144c02f872512ca1be437b846726e202a40048afb1fe62eda272c04b166a15dc59586330b3a06ac2ca84a514762ac478c845b13062f0c8a49087115e238c4bc84e512b626dc50c8afb235650d48228b3689cb15dc309861110c2050403e84e493072c9c31c8577141a281c508899d1296391c0d5859d08c2118c592920f0c2618440568165236a2cac8a686bd028214c44c1520fa41e46d4595520f8d06320459b51918d5a1abc8c845a98b5208840754edf8d3a042476f49058d123372003cc55000e06aa21cc817103610e2121c905048526ce4d987170e2a082422c520d8dfa1bfc98c51fd8baa462a436c32b112e224c45f840310d9479e2ed8fb6a3bf06dc90e4147828e03228eac5eb0b6a44bc07251c3890619fc6ad506981d62092031c0630b3d2ede0128bb69e533e7c7944bd997b2139a263c0d5098d14462c585108b7700942dd4f87803a3e1a25dcdb909753ce6a0e95449e0b16347824641803a19023e5c6e90f950bfe0428f3882b70bfc0ad4c338b1a30ca0a9c15326fd3f2e2c792fc9bff17ec94f41ff866e07fa6e5c58520d10ea619d83a88fd716347e545899b72372a0aec7eb1bfd03ae2c3815c811303ac044414d829a02220a3c1470111054e0a9808881c3038404440e581ca0222071c0e3011105660ac8088818f031c04440bf817e0222062c0c5011105762c48088817b02f404440a98152022200dc01b02b9006600c815c821b006408651b795ca2b9c7c48af2a307173c2e686af0d5a0a9a8a6c62f265d34e607786691a71447619e8d149a9b085c6a6510387fa2e4250ac32314293c1678285c8a20325344218012a1830fc464841ff844207fa647cb5716962c9c5728c91169927fe8d18999133a2ecc5068c8f107227fa541ca83152e02226cbcd9716a1425675c8b72829f053c0445079a23a039c1b14dc18b6237048e4433d86760cf2834c0ef0cbe16d2820c6332081415619186e10ea23db27ecc2390ea2326a492c9231aad15063708239107a283450987771c0a22a44928dc919d2109c212854103923f623d7c7af210140ee0478dc49ee30c8c7b84fada12a0d425dbc6130c2205942198bb69eeb382c5e94f4190a20f745e28c991099214642886711e813dc61078edc9e8731747bf4f258646083c6fc903a9c3f0f341918e1e9e2b3ef46808107820e483267cccf906913b760b783cd1d993aa69738e8ba0f24b7c24f8fae9ceb361c7ba8c789c9b007424f90a4942b28546c34b978932337c3a487c7172d392e0dc8ace97ef18bc230875517ed39062c291c90b6616d492e84730ced38be07890988bd3140c5b540a7893a17a44458833093a0df41bc80a68a07140c5b94e018bae31148f68df78bae314a635cea1133619fc24191f682ab12742eb8154892f30a43a5427587fa2c8a0aac275092e1f943f18154892f127424b8df692ff2c8c7738bac892f127413a858512fd09d624e882f0b0a3804717827502aa340213ac4970e9609d42b584d282ab31ac0aa80329c5f3804124923c9c0312746fbcc5322ee021405d86910ca63dc2053c0a72966194ca284de98b1617940848f24893b311424e4d0192fe337a24ed1850b1637a424e8f3f247a1a9c614449d810a12746809075009637dc1878c2d297639d450988a921a24b8a6fbc0511bd2021424e8d0100960a0c1008c2d29764b3473a4de9810a127468090751dde012c1188c2d297639d450685939c120db20aac6a70b26006c04881549a0336e48c24ce190420bae19b82ea98d71bf437f8088986b127c5494c01830e0b641af83e497971614a0d467d90e6338433e8bc7882600ca481c3b113620aba3e1d1e119321f0c8814307860e0942442c0f9188a03e42fb888491b31f6c34d886e91ab0c8c703488581f217942c1858b14962b045448b1716020c8c02591a316e220a443f8e0716e516fe2c78edd0b7e20ba1e2cd8f1c6a361a07ccc2d078a160c07c858f03b6162c2c688230aea207c02591a311aa22145748b4d16b62dc46c380d71c6922160ed804b11aa468c4428ae516b2060c7178b56910b076c02588d5234602544428af31fa6335a04acaf5012a33b46c5488583b6012c46a88850d06553c5734885809622140ed88d52346415446c85211e8e3b542ce9405118a361c4d08a6d08a6281c5088201112e252c7238cef11ce184c35f81c30281236602586732346266462a899d129626dc50686110c261afc9998bad107a135c09b81bd0f1e0ed433d818d076230440f88c1291ab468c5568a75146e2b7c58a8b1716262c445918b210d06479c4dc89b7133a324c01683cf10790c4619183108a43362c2ce852115d5131e6f4863b179623621e2c58d11aa240c43f84c70bba0f1434d91b71d0e521496b44c78096131a2decae715c6393457544c78aea163c2c5858311aa240c43f8a5f251220a42de8d2b1292131c5768b5f16a22c6c5558b2e94bf1ab48a64a17879e00b2481c9030d5a3aa2263d1a31dde25249998a0d140e267449695452922131a481c9031d5125265798b2116e22d5ca4d8b3492071abca708032854f163c153851e8fe3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41745978c47106a51ec533909f1916139a533c83528f6299c4dc899d1e8e322c5a141218242311c869c835185a51ea090c83528f6048482ec03116613f6e41a947b0f1e021443f909f10163f6c623867d001204845988d2f21822cba33ec87f0cfa152c85c4fdb906a3224a3d4fc99106328434f886e9f7322a46174f7ba216337a757c7e117c13a3e3cd879716ed318e2aa854f0c451a9634c869d0065153661480830e95127635386a300650bee406854d0ff10ae62f28c3c82431acc17d883518c6427c5838325078618cc67c820f1892283449682b90682048424e42b9864a0d041c3934310620ae47f486a498c70bec1a086b3010a000a260cb750f222dfa24ec2fb06821acc00142fb906a0e1c2608ee705f6427c4c1849c898320d4042909f05f720d41c38c45165e2aac5a185d7187a260c773412190fe1e3c09087e1101620343a2874705f615243f08abf0ff90486025812116f62c8497484c08a4330f400144c1864a012c5858b7b103e1b7c2908b470eaa1304a578b5689830c940258b7b070e322c2eb8e1d10fe24dc50c84c11dcd148640f804b18fe178478a887f01e904865838b31064a0f0c090887f0005048662386df1052322c63f85e516862cfc59786431b0a380c498812118c61482090ccf70241383e6fc8999035536de06b80629b5f267447a832d0059351e41a93b901ae51ec2f28b2e9063043c5628a4f151a20d42f28d4723a60df46108c471dca21fc5a1918524da3b9c84f883122a5351e583883528f62dd46a3823906f636bc5988db7286a3b9a6dbcac5149e2a341fe87ae9b5f20d4a3d85e51a8e0df46a59287187a3b9a6d4c69b1ab5001e31c80069a8f20d468e947a99ef02148c2858909ce1274001800899b30cb48694107973217342e48109020e383a5ccc81f1732163a01fc49f094200fa623cc4716d132ce6378b770f3a0cfa637c7990f220b22623c79116d92d0e5a98791169d2cfe5a18791167d2cc67478b18965f2bbc3c88aea965b48fc7ed8ea2835f2cb40d78018965b4c940d7801a96531af435f850f1b512c9e0588fc6961f149c23e4af999ee1f4c8704ae19112336251dc7d3188d28a6346840110bd285e06b83c489cb080467c400989ca002451d8ab114f2012c59a8a29164e12fc6158b0f187a285c59b8ae1229e235457c4b2780962cd40048b2700622c3a593cb2715c22cb4514804b166a139470f914f15f12c9e5148c2b142d28a62f285dd142e2b82138c2710e8d285e595804b166a285c59384e5001200c4a328b0e942f012c5148ae1142e2c3c2728b3525e244ac5958daf142622a476d85d7187a41d2592c21723152bee0658cf914cb08046a34a29a2ee2be450b8b0f0be2139451d8ab114f2012c59a88d5187a2cda50bc009009600c459a49ff953e0222272c4e5164e44ac2728b270bae2cac0258b350c662ca40428b3709ca2c9c2c28009050e2c3c3168a3b156229e42da80cb18f122460f7822a89cb165427286b300964c8a440c58b1a0113966168b2a80130024440918516522c9c51d8ab114f2012c9078b350c7213940879435166e3494418c007143113964408b2715c230b48c28b2900962cd431c8009241e178461e8831166d00264408b27230a2ca42bb84e5165e30b4595862f00122c3c777804b166a4bc47dc889119f100265148b37185a2cac5928881164e4614594862f165e15dc2728a3b156229e4025887f2a4e2cd46978af915c21d4c02389ff001219fc6958b310dd2455450788f11f120cb450b49ff90fe30f40259185133e27fc8aa878f0dbe3f0a514cc2d16562204593918516521a0c8a98a1b133a0022448c6e90402344459848819fd228a457c8a65161e41d459b84e5165e08e444885ed144e11dc88b8e5909a22cc42418881198522465148af914ca2c3c645888b165641d459b8b2f0472139459285c30ea62b8402381cb0bae2204893889101fa36dc1b94a6580962cd45978a2915f208e459b8a3b156229e483a87ae945348042eb8b35187a260c59b49658dee0222272c9651fd21392428d03f0b6d0f1e42883c721fd2596596804b166a2cdc2728b2f13062be43a889649307175c0258c4518a630b45144965965e2cb42728b370472175c2c19075110233a424191f70b9a19fc07e89359c9e3492440c9d517d224fc50e886186e63dec69244e5965e461459484e5166e2cb459385770dc228ec5588a7900962cd431c8983107245248b0879b1166225485a8a1b208a3494699868d18dd20c649a8b2a89cb1394430887f106121862728861165622047e44861809613948c28b29164e2cb4597896506f2218457c4965966a46145948b270c72260c9994861965a1d4459a86b30c7215dc3708a3b156229e41bd8ae10472142c4dc8a0d241e2bea285c99d121642d478c859f14ca035445944e5965a46145948b2700962cd431c887f164a11842bb8b2f06a616743c7879113322cc44a58d2b0fb619fc438861109ae4ae48c84439841210e482e44678a860ba445d4171a15e0d9a004c5770c5e1674228804b166a00c45978009164a11845968e5916621ba468f8ae103961afc4dc89b7136a3814649895b189e20e43088ea10eba2cdca9394ed15f10026359857700962cd42528b2b0c6628ec5588031165e00244cc8c55133a252c4db8a0d1966184435e883d1072) (q (ReplayFast.packedGroup 6 0xdec2f881351c5d2cfe4e9926507de341c2024ac995222b2452983fd1ee12a9e2ee858d1f9a173434e94a8850f175c2ee8d8f137a0a1c2f085e5154e2cfa630c1f310492a9e6c784e7001226f441a90950c5a101c6308ca502aa1bcc3208d3d1eaa2a9c3e38baf1436288449688a91e72190c73b4aa7994a0554379871f1a7a00cc24e923f186a2a9c985826f0c4e203c3dc9082994b162c37d86cf0fb234f424e8d7b006531866dc89bc85d71bec1758d90988f1f643c34bdb97b626c431286290aa200ca5edc15717b5308e51488bb217a40925fad01d19591c261b48229194a16dc1b18471215d0da61b2870906d12fae95084e693a716149f4926509de1ea432d8629144a0562422cf570e521c940f787fb0e8d1c264108709215d1f0e3e1821f99320f8410f47c38b521f0c36d80f307c616e4391847102e11f0e42287c31952259637c8964908b16a42dc87c388f24faa10fc67119321b6c114821f06ce20848e790ae843f326411486710db616c410f47c18f860cd43e08c990cba211411489d306ce087e395821f12c91f0619a85a91a061b6c3e080f3257e444441241f989321bcc3a490a703f22fd25e3cfbd0bc6042470b85c896ef1ed44fe833c96632cc458f4b4390de21c4208894c8aaf1a7c2ab4b3186fe536c5988b1506fe20bc61685d7167f000c273800896630dfca6d8b2304ea2b7c2fe804b105e30b459085d7162e363c58981cb1f62454a597c37f190d028e8ac80a31f952c1e67294a908fa16da566c32307fa40dc5d64a398df64b7a49ac187075d23be18592d8805b18e401648a195ce035c5a54831865600223fcc7e70aaf2f1c43941219992324c38a883908a249ca053c83528f623bc7738121014e2cbc4188791159a2a5469b83fd0aae2cc47b88c608aaf20d4a3d80a71a3e2cba053c83528f6029c59f8557168647cc77387f91116311c08781cb11421a0c84f867f0bda4f32450c0a7167e20d4a3d8c4723e63b9c45086bf106e0ff46e68d248ff320d4645947a8aaf043c0538b3f106a51ec090878f11de178449a888b0ae235044198815101644cc2ab87f8926b20d4a3d88ef1dce04842ca9185213e18e45018c4691df20d4a3d887f014e31fc59f4811885a0c3c408480986ee38ba265c491099508362939134814f20d4053947a81ff100474b40a7894a20d4053909f01fe083459880f9079a0c8c40485771686175c5bb8829126a21fc773480996620c8c1e68b2f02423a5460888f5168628345bb8d86841b20d4053909f02423a5410685d70bba2d0c51c8c471b1e15dc1bc952717ca3b9c50c9152841b20d407f80a7213e12942608c53160e28e42c18b771012206c10683d1126a3b9c55d8009266a0fc409d88ee926b0ff481b883c9013129441a80a7213e03fc51c8b7709822c1c11c8b2f02423a5449a8c2307a207144048abb1dce0ff47cb4b778b06048431686331cce44346238d05207e4ad47e6420d947203fc5978b07008e04842528d4b106a029c84f84c11d2a206c2be857f041a3b9c55d800907e22fac64884831b52311a106c4c1160e08e40908e8f250e3a4c3c8893b152a2b34452820d04d124d641a84c1160e08e407f8b2f014e427c0908e951d1e308c5bb879d10122aec7738cfb07fa1f543e9833f0d1a040449a4809801220246fe4c23947204842528d4b160e20d4053909f09823a5469b8791151a2b149438ee7157600249b59335077a0cac5f58e0923863d3255dc87f26c6297c8804a3981fe2cbc5838047106a1304053909f02423a5469b8e8f168615dc31c84c714722ddc5468ac50f32276445784a908a6308c55d89ce984720d4053909f168618e42608d370aee03fc5978e8f160e011c2638a39158a048474a8a8d16ee1e646d789a9094a352c8c48dc924be12243ae8cb30c22067430b44a98952530a51cc7910f3a1184a658a95159a22bc254c59d065a0cbc4cf888f12e628e207fc835014e427c09088310bca12a45988d310b8621fc4458b431dce03fc62344a989820484418874f0bca129474a8d4708a211843898b43012e160c70085b7125e2c1c06588a5184612a47ec4d47879a130409088310e9e3a54628820f18c3311458340a7985a311c41a80851dce1304630917f1a6e3a3c1fe80a7148a21744a98a95159a1f54617895898c3286c053c121230a02142528c61014e02ea630c835010a3b9c1fe8e051c12130409091850bae162c74a8b07047246246308372817737dc62280ba99ef1244234904a93371e647508a4520a2266a651c63f1d85130609084c098230c8c6518fd68243351c41a947b19ee055458381210fc23b9c60890d51661351e41a81210fc2263c7734cf7906a427c41a81210fc23b9c3e3947b07fa217450c8c9318222cc41e690d51f1204445838b4322ee2cba608c835006251ea090c83528f63f6c77381211116311c608909f0c66454c50c8c931b0e4172608c83528f6304467b85d7105e0554018837e99ef20d4a3d8c110242222c6238fdb1dce0ff48bb8ee5160e0dec598800321aa00248a9885f213e19fc2c18c3523ee4a040ac92d4982320d4a3d81211116311c7ed8ee71686162467b8c11213e299e2558a06824320d47ed947b0f1e202c2ae81210012434c53390e119ee468c41a947b21c22d0c6978b311a8e20a2870c5f11051299e41a8ee728f6) (ReplayFast.packedGroup 6 0x1bcca9a8b91105239f47978b59273647225d4c085171d2c3619e83b0934f472432f8ba88aa702145ac872704022c8c273800918860f0c2a98a0d125a269c6228af495f717ec6ff8e850c512a8e2f184d4821b391461f81b702190bae07585d5248622f42db8a87009e0224039849105d5271e1da892e93371a148a6453f891a14e429f861092ff20841908be28867227445988e9112e10cc721492f8a6620f45c847df8bf6062c0c38d6509ee03223a0c0e50b6d154e6e08b36899b1e5c4cd449385b2061c039444b8bf60564314944917b508de3ef8787053a499a0fcc2370faa0ffc61b41c18f3644dc9ed4147838a0f447cb4133a276051a085c6f51fa21eb4a09872521be11d423580930266154a022c1c1008a07e4591844b0bda11dc513810b222e33fc26a872d0ada4702225c1f91646347c61681c1008a07e459184bf230a3e8c5b3804b172242545ac8b85094a2dcc0278af5196e1784225859f0b3a032c2288e59138e13442b68491223e4afc114822100e605349ca444b96b2072c5c88ad914c631544ce89b7141a1afc3629149107a374c34083cf1c521d020fcc04b172201140e08c2d079a112c84a8d87141a46f457a8323185615d47d181f92309112e0258b9106462bea022c1c1099a2c8c22584930bda012c5c883cd16fa2e143708b0d0ea2083c04b8c51125e11444528be91fb22a8c022848309a1124e2258c2d16fa2c342668b231b5e2dcc8c288a316b22e143a88ad914c62a8410783cd1b0e41bc67c8a0d0f3a0ca4193892d1f5a43f2225cb0d16fa13345918c2d00962e4422590951c3d112e2668b2300962e445868b7d041e124c225897e892730b40258b91099a2c8c5be8b0d092616142998e1e8927070478d84930df630b426692a3173b0cf44124a158b063402266c4cd009600c45c8450ba33642ba266cb85185a347c2668cb71b5d13362668c2d03822df45c286e1161a08e468f804f0bc21d441688b91105e1bac053850b024218b429989cf1cce1ce41ad84a08dd7160c85082da8a172e442f08b7d0dc2029c771812108a2273c5ce84d0899b30b45be8b850dc22c3411c8d1f15ea1d445b98ad914c62a845ac91851f46228c5b381e500120b445c8850b141a46a47c48b8b076a0b6a175c52309990916238911c840703c438441c19b5e07041018b590b8630b495182450382080c5ac85c31646160c2f282eb0de6393496f41ad819606b409642eb879a20d42f28b7d1ef228344fe8dbb14722e2a122c1c104062d642e18b0d170a08e459182450c5a3bb48868e67023640fa122c3232772361c0658a0d0b8a38246d4420383822d246168b0d15b2298c550859500962e4484a82eb09ce3e8c1228b851b924ee46c383cd064633e406c8a0d0406082c4ce892d11ea45143759430848b012c2ca81c1185a091484a8b910de6393468f89a11646080450a42eb838230b42ca804b048a42545c88009121a28347048ffb0de6393468f89a124562c8a122cb0d1aaa2df42ca8c2d009642545c88b49038209145c291850dc22d9c7d18dad190a2c8c4ce837b141a20f41da8c4c848b2c346aa8595185a012c84a8ce71dc62df45c88b4915b2298c55082eb16ce3e8c642899f133a09145eb8a0d164642ec82f8f3a85d7139c1758009164622ac6868a0c895300241e190c488bb16248c241c1978630b4586804b212a2e4457a8b7303962d645a4804715b2298c5508f2f0b122e148c28b671f4632dc2638063066a033c25491ad0b1e34545c586e90382114c22e8c1f192627d47c4832d079e16ea60fc9b7139e39cc253918883831ba43a980470b3a530c4cc89a318aa0cb460f88e1136e462493e81c1234912a65ac8b4915b2298c5508b7d19ce2b2c37084a89b8322ac5914bd98396045a5e1c5830bae2f0c7478bd90b6e2a1c8f689652a992f667478dc117b234147334e8f9786175c41784bf06fd2f665e1847908e237042c185d7185a44940258b91105e0dfc25f810b170a128c81f885900e632dc2aa8bd89b832f0c2c185d70b9a47dc0db8ce50b6e11e4733810d29520314616804b0fde2e444178b8506fe32dc085911f1b8221625e1c5830bae2f0c74791f70b9a06dc6728efa9d1f2f0c5868d5516fa2bd42c185d71692011c6168b7309063a5c747910d0b6e19bc0658b910396387c08c8b2311ba00c4a1d4e8f89062dcc5a48af508a2149c25b8e6712ee032c7474e9789062dcc5a48af50c5a44347338451019612dc4bb8e8f91c2072c08c4bc3960e2f0c3168fd522192c1e2c185d723ee17340db8b069787120c5868d55165e012c5c88b7d185a00c45c28aa3196e273c88f8c9305b62f0c5c544a989521e6c7fe4e2f8f1e210270bc0e50b69380616787889b5f012c5c845538f0e1e2c2a984f8985717e461585f9187a36bc6e4cd1f164536be61e8b73009620a41e68daf1cb2344423b82011d7233e26d7c3cd16e6012c5c58afb1d7220f467c8a0d040223d436f86e90e4e2e143fd8baa95f72bec31685330b0a3df257dc3cd15f64ee26d4ceb7207d29a691f85ed246611dc07581ef1aa1144641086ff0dfa022453444a189061442106c5830bae399c10685b68497207c2c787450e8e12841254d918aee27d26a3c137019135068198c7a9a6f1bf437f80889a0f10040df9226996717c40c280e5025932a64a089c0826b))) (q (q (ReplayFast.packedGroup 6 0x16403a807700f201542af82c90fb22ab42998ad50df62eec11885f9121207ac55883b118161e1c76581510ee517e6107809d013209922afc7a5135d042e7e8855f22621eb439294130216146c9558c9927d5157e9d893d08a67012c56844a9859e31a222ec4690b6d0bfe37d849f0e9a17248ef85cc84a71bd4658406780ce1afa0f1c2a3076102560399199198101160f180950bba0254022888b0f3d078e895809583c62dcc022804b04a62d6417f90951f46117404a8c531645117612981e3008a221c68e4253808a31140228df703c6117459184a904a62f2a254c04515ea0c8c0258b9103c60f345b981cb08ba2e2c12a8a6315422b645b385330c4217e44978f9719f2034c5088a1307f20fec4548583085a36942db831705ca114448f8921117622542af879711d91176022804b17222dcc12a8a63154211745b3853311462bd425485f903962c8c06683cd1b0e3e5c5038a1320ea0fe419188a919f210b46d283171266247c49182091b663ddc6fd48a3988a0112310c0cb0bf3012c2998b9109524ee459144a99bee011222ec04503c62dcc12985850b6a032c22e8b3725ee13bc27b84a915ea072c7ae8b2301e601cc1bc8e150bf112a602585c31b9603941f38ecb00e60c74a0b445d83c6011422e914f15e9117612981e30b0a16d402281e3021e032c129804b17222dcc6298f311646407420283cd0c524bbc27b892b173a254460e862083c743942f0845d008a078c6d7445d8bca2c8c5a4805108ba0114591837916b22dcc5b38fa31146012c2c48b85299e2df4642874f0dc226746268a0d138d0ac627b833c83c72d645b98341147d02e6254864f171e193c54c82b1004e07ac4a18c93078645e441e82c50a2a30ac20393c503be02e412a820f21da1d8c1588027192645e41e1883d0a2a0b140f588af09520c941a089a712ba000c7c28be28173324c8bc83c3107a145415882c5004e07ac459864f15320c940f18bc301722572615c92b1d7502e61588c9322f20b141e1883d0a2a07ac01388b7123222cc47e889d11d2250c19282151b764c7c05c814300f6066c6154c37a64a17425f1c6b31ecd2f0e64983c3107a18fc8bc851503d6250c1928be3178530ae80593c49787078c4ae49a783d6324c1e19179107a18fc4ec851503d6250c1e1832517862f8c4ae44a999260f0c41e862d134e0214327892b064a12a46464bc38de21e645e14b4f969e18e45ae4ba59532296c5d24c258dea4aea60fc477042e16e25e1c9431eca1d8c5e14be38c0e3ddc0ef92fe97873cac1cb49a7810a193c64983c30d773c1c41e464f8d76193c6499179014e250c0e383c3107a18b441941e3858a485c0f1483390fe47cc3ed887107de4f14145825922191aee0e386bb0056324c1e18835225624ba0e3c6bb0056324c1e181c716ce3e245ac479f910e20ca0e3c6bb192620d464481c68d77193c0158085008a1e7c0aa86bb05fe2eec4d382470bf5269e042804502aa1b3c12987d91e36318c91085c11af51aee015808504a624ac1e183250d751e7e015808504a624ac1e18325230a1aee2c28bb100564392327c64f0d760214143879e91574cf472546bb878600ac32786bb191220d43cf85d723451e7e64988aa8d77324c41a85dd125d193e4958c93078620d4192882922f220f4612834b0f1e18b410080cb0e4e207c37985b5230a222c8d142b1925630920e3d1a3115500ae4a18c93064a2eb41fb8d870f1e4f1493f828b0c9e1c1c053802b135e071c5a891850dc2269c5a541c7864a324c6c38bad0f1e250c1fb93c50516193c38380a7005624ac530927f02d214540e3885703d60d041c386bb0bfa1e7c5198f670d660ac25d8ceb10b691aee6498d87175a1e3c4a183f7278a0a2c3278707014e26bc93f879f0e0e24ac1928341070e1aec5d893428f3f0e1c4c1402b9256324c1e183250b2a00ac6c28f890f3e46144d7c6fb188d1e7e4958c93078620d435d8b5b23a646da327cc931b0e250c1fb927f02d22eb428a878f064a071c0f5892b078620d46208c25069622dc10089e90f3e1d640538f8d0c9e16542cc91851e3e365a327cc93175a0c944a183f7038e361c28a81eb24fe05a44958c41116e27a43cf8c25278a1d8c47f81df042a095402f89af1926361c4a183f724fe05a45d68515064a016c4ae86b30c0e193a0f5c1eb15722b4404d8c931b0e18b473380cb1eb92ec637089a78c0e2572254c34b019642120f5cc9303d622aa0f1c70b03c507ae6498639068a45e403b807500aa250c49583c3064a101c1a593c524fe03442cc814312ba23a448b81ea84a70214022862d04a6461425d82ff0bca0214591804b1722139c6218b5915ea035c2544253810a194c5b9865f0b0a012c5c880450c5a094c2f68e1506fa0de457a8b2303960f344d38bb120ea3e5a5d8c3cd0c5a0cf45d483ef1f2d2ea68e4939d20e6030460a49a788d245642db4253810a094c0228653017517e62e18051216d154e0ac83b084a7154c04285f90df22ea40229017230a33fc8e4865b0ca645dc112831d0e5a11dc028828304a6024c1848573213917e60428553171e021402289a72309154e0428b8f0de602140228bb1010a01143799535172212fc59183cd064618b45b98bc3134e2d6417f8f2f19f217e42a9820113421fec6a8843f15252f0e04284bf008a) (ReplayFast.packedGroup 6 0x9c4542858b04aa00ac3aa8a7d1c2a3c541bf402b90fe2a8408a8a8d06ea2a440188a7504e22a142c58039006a326c8378909098200ac3ec86fb001230d496f427191162a2401b868318f904563278a8512aa29d408a8aa10f4224f470488df14361cec414888b22a62a2208ac955022a0dd454886f310fe1f8464582708c9f0dd454884bf00962a740428aa114ea1e8449b864f0012221c273473b806a00dc2ee85e515122f64536411586ea2a4439d8c8712662a142738a791a3a29b454080d7064a00e401a8037022924ce41785dd151234745368c87150200d401b8933134623844aa8fff14e925561ba84bf152124ce1ba8a911e8e1cee25f8a7486eb2a641ba873b19162a0401c8035006e31fc4148a7d0bca1d4c5368a711bc629d4497c3232a6d1cee54c8375007200ec49986df0dd21b8454a8a8d0f4a24bc39d87c71a2230b4406882b105209dc7e1493f90e221bc942894c92674f7c497c9d5127e2a6401c803706e20dcc195800907fa2aec55048b18baa40e23eec47712ca16da1baca99116221fc55087dd151a00e401d8a7511162a2449787c9152a0dd4674874f0ea229f48218a7086eb2a8401c803713aa2fa449f8a1d12660dd453c49339266163c2c594fb0d062a12499c3350e5e3cc441287011266454c5424933a30a2cfc0ac80890cb651348e4492f80962a74370872f007200ec39e89cf17d228745d7885d10b600241f7867f0d062a142c591852756274c54a47dd92aa24cc4978857007200ec6168003001225c46618a950f4a39646888a0b0dea1e1c3c587dd0882437c2c5911c92e329d44ea893f0f4124ce499804b153924ce499895590fe2a82499c93311162a22499c72f12662a142c591850b8629b401c803700760ff41b9893b1c122fa44a98cc31f162a547308008926700d401b8d1f14da3e445ec492f8e5e22c42ff8a749163012c54e887f15421cbc4438a81230a2a1431c804b153a00dc732488780962a7401b85d70b061e841918e65126e0f34316892b17610036113800d0e5921e67f1822519311e7e02a86331d5620f43088613058e14240b390ec8c43462c2fcc6f90dee1d022abc32d2a3d14ce6ae82fd192912d62fd814f01910d160258b6281371ca421f89a080f336e458a4059929a491202bc64b1e2d008e02a8023006a22c202acad1110e01545548ad100b20de4556832306fa2a941e6805712a625444968c93069636140658ab9217e399a02ccad1190e01e4560805915a201545548ab9230a2af431793a3137226dc025899d19262b540d5890d1f12361c0658ab1076a2ab419a91e880f301e44458ad080f320ac568405995a201e4560805922562ae202cc05915a201545548079158217746298aad0a662b5442b809b0b2a0d1431c8abd199a139c07e90751cbd0d165688055155201e456085dd18a62ab42998ad5188a431c552407980b214cc56a805515522b4404d834518a62ab419183fd00ae0f344a980791f2e24b455e862d0c86162c5d88ab8868b2b5402c885715a217942eb8aa515721624aa78aac80b301545548ad115b20d146448ac1096a2b5443c8e7d1bc62a945568c8b00b112d656c8ad119122b041a2863329b62b4402a8aa906f22ab48718056867f163c164c499178d09962ea8477042e2a1a0f5c81f145a163a0b8c21f0b7211e4238904702e1079e4418fc919421f9c2ab409f842e3f7a04ec9650b71026611383611042350c857407580ee01d203cc09b013e1a0c3198263107901de8be821901d501d6078917d0446482202acad100aa221a02cc09901362ae42bb862f1b6d015e1e6933080ab015499893ef077a2ac41fe8abb15b1015603a807700ae01e402a805903ce280404e809912a6253c4ab890b189e391c0f587530ea22ad456291b5059230f456c833f040208e4132433f80ea01dc02b807900aa01640f38a011a22367c19f42c9958220d404d809f059217b43628085234507ae485807500ee015c03c805500b2079c500809d01324f8a0f3c07900ee01d402c805500ae07ac19f84b5064217e45568ad100962b541e681e7266218844a982011d991b7623485b2896b2b440f5805700b201d403b807900aa12d419f804b15aa31bc0258ad50062079c55644b595a230b4568879f040224bc25f8aad12661bcc4aa892f097e2ab40258ad5156a1bcc04e80990136099411887470e92120c25a82c90bae17944dc8ab9154a236c36e44b5897e2ab40258ad50de6026404f88290ff61c941e684512662254c4b884b492ab2b0456c804b15aa2424649802b15622fac6938abc925f012c56a86f3013a026404d809f10ae32243f0834515821d1c3198231125e1b12499c2550f3e126437987450e921f94751492f9c4a0992476cc3914d21fec80248a381fa03223cfcad10f3e221e0258ad48f3f07ac2fc8aad00ae01e402c807700aa01d419f862103cf0f340f393308c4301e403b807500b201543c78f8d18dd17e6568804b00622b52164cac1050e4e8a0f5cad10a662b5401881eb0df609545dd92a71f3507ae3ec8aad0a662b5437d807900ee01d402c805500ae157c164879f0c4207ac2fc842384622eea0f5c3b5013a026c48488a503d625545588bc107de108a3cfc05700b201d403b807900aa157c164853315aa3c6c5dd8c0b088e08c419e85f9156202e4484462180ae)) (q (ReplayFast.packedGroup 6 0x22823fcc34510561fe40228d2116ca32c458a8379105232945af8ae707fa31fc64585dd050e2d2c8d68b5b0042163c0e580091f620cd465bca45196b34545b04cb1948e2abc64588a0994b0d1441485dd16b6322c5a58d2115ce2d94aa780311629082e10588ae8ff332245ad8ca500962d9415c8ae703961fe41de8c8b23460fc47cb47f980124d8c3fc886e994b322463f894d0d5a1fa4a708c9b85fa53a2561c34516c92156561833c87c706241f183628b8f337c7228c3f0fc6171a3dec7bd10a93236149828f05c931e65c18b6b251a2bb263ad255207d31be5748aed188e2b9a101c5f106f6080a09acea700a604d2631c979115d317e700918e94e729cc3584bdf97be21e613286db10f131460788c99109230aa626c6ad2695311e11c852280ff160c03f4c4381261f9c89c423580e208d2620c33724dd30ae1bb9246984702242da420381e2080c90380ea983b0b041c94c01812620947d48d5297cf11c419e4be381e20ddc2f7804d2872471c09848238cde1ef423993ec80ef208c03b4bdb96de19fc3418de716c52f2e0788377044e0da25e3cb411ed24a5c2b945ad88f216b22d7c5af29a92f0659e875316d5148e8a98e0b1d2509ee23b852b0a4609ec7f140f59052222c61e80f4976301b484e82d31825211637988448b5f089c62983791cba16bc1b4416382c6109a57dc81f23ca03aa531cc010e55295e0db8d6e94a71bdc37c80e28b5b1ee439642dd94c6294c3e48a568123161404781570122007416e8afb066a4b740dc81b51af24eec96a865b289a16b42e74afb85ba024400e81570b0a2f0432e8f131af22bec2758bb107be406a5e0c2dd02ae023c5e08bc38b0a127496a91f697830b740ab808f0b0a12746bc92d50c5a021463a80fd171a2c7c9de8e8c85bb02442c28ddd09ee1c0478991c905464b8416e8a728247048c08d85b68fbf029c41c409182ae1f7c6bc833d277641cc04881b50b0a3cc406485ad0b951f7e048833d0b0a06e40db939d0fbe3c4a048c58501221a9c8cf4bb7971a36ec5bc47df82ae0eb483984ef26ae1f7c0394bb1803a023c2c291c9055e3c4c2dc8a7309d60f7c65a415395ae44740a94ba58bf605643144ba38c9e37e25ccd13b01912e2e3cc8797115d2e1630c8615147e18d445941ff8066020c18181fe96fb51742e54b738b0a2f6a178c1c903860bc44574b67a2c245244574b59a0aa24da5a7c3cb289d2a460b78e0915212d2644788ae967f001c50c4b37939e2fa46498a1d229228a4594c8bb115d2c8e5a7892e91c323845ba4557a2323712015c02b0aad015602a8ba495eb015487644338056015421940078056015400344cd80aa133256cc02b00aa3bf256ac02b00aa2ca2568c02b00aa308a436c02b00aa21b2172c05500560b924d9c055005626ca233c0550056119a564c02b00aa2eda562c05500563dc23d7c02b00aa1eba560c05500563b7246ac02b00aa23522a0c0550056150255ec02b00aa39d2282c02b00aa1412160c0550581116602a802b08b1265602a8994957301540158fdc956b00ac02a91a4805b00ac02a802c8b7700ac02a85ba956300ac02a9092955f00ac02a8c788ecf00ac02a8766955b00ac02a8d3e955300ac02a8e0686870154015834286b300ac02a835882c700ac02a8162954b015498d49d980aa2762550c02b00aa50c254ec02b1e592566015805512b12a6601590b4952b015401591b0952300ac02a94f2951b00ac02a9310951301540158aae950b00ac02a93fa92db00ac4b64a81805601549fc43bf80aa00ac1df4a2b805601545154a7d80aa00ac9f34a7980aa00ac6d8402f80aa00ba201c0550056100a53ac02b00aa3caa0b7c055005605ba538c02b1b6529b60158055217904e602a802b027129a602a91d0947f00ac7bb41a38056068a4eac055005641aa35bc02b0d6d274e0158f848b3701542cd49c780aa00ac79449a780aa00ac7b944378056015421b49a180560154791489b8056226a005c02b001522660158898912700ac449497780aa00ac7a64971805601547a748978056225a447c02b111d25560158055174522fe0158055117d22ee02a802b1175227e0158055113d22d601580551169020601580550101227602a889c916f015445b405f80aa017a459c0551165225602a8894915f0154457493d805601546be493380aa2f9a497c05500562c649128a4f1606381c5bd48e196362c145648b828efb1df45bd8b570d563eac38c488796f22e04370873b8e762e023d0d19921091cee5998d951611193e1958b32896f2e3c5998b8116f21b84790445d8dfa1bfc89d41af835e17321bac5e318be12644fe85cd0dfe5172138c3910732059c8004115a15e208c2f780f108b900ee69e8f54807342bc83c402b80562a6201bc4991732097a01ac4990bc6041a015c035006e00ec08a8a8d005631fc53e827114da00e4538875506ea2a0423084b712ee23845ec8c2d15110dd60158c8a807309c4536802b007200d401b8de314ea322c4978a8084e300ac63f8a7d022a2a3401c8035006e17946978a75064630845388755041e3312015c04b11162a2401585d70bca29b454e8a8106ea2a44018954f14e900ae08a8a9d06ea2a4401b887f00622a8453a8271150a00ac5388155194a13063168e64805721fc5508115151a0dd4548803114ea) (ReplayFast.packedGroup 6 0x2e0c78a8b470eaa3f044958e1d14c21b7c7458b34826b0c8c5ac8bd281f308dc25f80f915e62c846168b71026a06b4414c01f17222b9c5ab4135803e30b407c8af3046e12fc5908b71026a3f4c4148b572346418a414c0f9035b175c07a40f9846e12fc59080f915fe014c6168b71003e2e442f28829108a0c8c2288b4b026a3f4c8a9852318fa286c11880fd125a48fc61487fb1f1a02d41008b57069a06b460a4b4b9c9a17943798d3d097e014c616858b1bd23ebc9bb803f19664a5211bcaff161630b45b880f9168e007c5c88b830ea62cec2f28d1f16420c8c9d98c4717122d9437a87a5246226f46e58de9046e00ca57fcc4515fe2cee6168b15803e03d42eb918503292bfe00f8c2d188a12fc07a85d71292139c0ca46218b1626f43798d0081f330b400f85e1220603d407c858308ee188207cd37116420c8c9908b0b003e2e445b88b5700062cd427380f91fa6311c2bb90cf17061b7c5cb4ae789ce52dc00448fb9b2632fc6c1401f9902007a180c3011f3520c60238bd8803f21fc47d87e70fd200cc4a68873082600243f78b8311f61f6c5c486e910fe021403c8c8919163bac8d18b571b2a2c2c00f8fab1062530a47dc87f19122ffc52f8871193625323f7c87f0fc220a447d8bff14be1abc2e0854c803f2b9c00f84bf1641007e6228af315ce1bcc04280791fd22d5c2bb8c8916e2468c06b8323003e415c10083b701362cd475787ee95cf31145798fe916ae32240428b7100f217fc5908f47134631b455d8009076e3f5a561c6f70b1a45a255ec6f708821c9219bc3371cf129ae94086f3221d29962ae852c9137034406c8b488c1b369c9178a0d0c1a23d2121c89b04850ac62c2865d288e054483e82b116e5126e24d8d80948f0b3464c49598ce2331a476c6710e82057e3378c990cba0f7c0af92568bf311dc678881f0bf120ce40f85b4901315b426a47f981d616d2375c04d06ee401c404428596c601e6375807915fe0a145ae804b16ca1fe458a8833213e41ba419c07915fe1fe458a828516ba012c5b2834510fe32245ad87db1a5620cc0048ca12172152c90c4833841e29ac67789290c5a23444a088328ff323b400487f916be012c5b2834510fe32245ad807915fe22846978ae691db2aec1a248a1a2e645aa3fcc04b00622d92375c28500f20d1457f8b5d0eaa320459d4311841e0c422a0c7d9101905ee19a836306c245d486e903b184e05ec00c801b01c50d1609a8c2d16b504d635980790a820024001823d16961acc03c834515ce0dec09a4345808a0a145ae834516ca00c45af8541001201e457f8a47251a4fc40fc80210d0e1a24323864916511506022834516ca150458a828516ba01e457f8a4707fa2b122a0c045047a2d2c1a28b65050a00c45af87f916c201e42a085ed144e0dec3754541808a0d145b2803116be1fe42a08b608ff301e457f82851e122d722a0c335050a08f45a58a970b062e7454f8089041908f61a2823c89773afc7a28d9c847b01145b285950d66468c1428b5d00f22bfc52383fd11aa2c5425d8b5f0dc21d449fa81f919f64fdc3e487d30a822d844ac83b5077a0f4450d8a19001222cc4ce8e0905ee0b6c4658bd304662ac408780db1036168a03cc34500f208f48d18c89008a2d945a58a471116474c6f18ae7162a16be06b8aae80f301e48bb8ae680f3322c2d78b15271e043c11e862d00f216fe8868c751ccd01e603c85af847a18b452392011cce2d94065887f155e011211ec23d1696322c2d78b15047a2d2c025887f11162d940228b5b079a361c50988a922ee2b9c1fe8eda8b5f08f46fb8b4a847b08f45738e7d047a2b9c2d78b5f0b7e00d459d45bf868a2d9443f80450b5e2d7c6dc8b151b0e28344ce823d15ce0df41428b5d08c216742f285bf102e40aa2d7c34516ca08f4573828516ba291c37085af16762adc3a7879d0f361fe468f8b148ff311846c38a0d0eee267460d820914f116be11e932115cd08f656185af162a08f48218b3a847b16bc58a828516ba291c6f195271b72222c0228b5f16b61b8455b874f27ee1e7411e89b9136e26d47028c93189e2be45b38a2b1d7e21743ea88ba847b2adc3ce874f0dc24fdc0e58461120a384c70d87f90b4a167406780d50af222bc44788bb07fe1f5411e882ba32e21723fcc999133a313c5068a7d145639aa2d7d0c715850a163fc80f910fe011207cca47068a2d941428aff07fa03e425f8b1506ab43543d7885d04621f1c91f40f981f20a1457f834516ca2d7c68f882a81f31fe444580f8834722540d140f9868a2d942d78355097e23b407c8b1486ab16bc1a2828515fe2d945af835510572c54523864187fa08e43d7435596be0ff42c185d7190e190441090af06aa31ca320c28515fe08e43208e091c0a0dcc07e8d150b9a2d842418cc28c83286c65b45af868a215c5738b5b03962d945a591a32a9e2c542c48b5f0b5e088432044cda4be1332320c34516ca553c58a82850042002419a81cb07fa3ec4522858f196916be142834516ca34441fe8b611f622912142c857105616bc32088a1162a0de41138c4500a2162414248a1988a16bc5a5834516ca1fe4573954f11162d6a2d7c82b22ee01441a28b6501f216bc58a40f987fa291c1a0832301f2175c81b8abc90570d145b28a472642410c58a83fd06462abc56080cb14ca)))) (q (q (ReplayFast.packedGroup 6 0xb1c4ad85770d061844309850902ce05ec7a88179001105ee5278af482f3165432180451432324c34185fd107a0ed450f8e471436267464283cd1c262c445718c45023f0dec0bd40998d7e072c0034087805e026408f80450b2a461403c8683010e1c1c0ec8d1f1a4a1a0c2bb8643143628647048c9312b620e47c486110c260b1c28481670d060f341fe8a3715ee2c6c5e9879f02f222ca0ecc087013200bc08f80450b2a461403c87070d0615dc3218d251432324c4ad88391f1218443099143058e14240b38a2f15ba2bd44598c6f02f313840154087805e026408f8595230a01e4022883503b2021c59186830c8605e46e84087805e026408f81d9008a16548c280790d0615dc3218835010e2c145768311163631e40f04087805e026408f81d9008a16548c280790d0615dc37080871e4207860048179a2a6455c50c80a7192637ac16d4087805e047c0228595230a01e4321808702f107660228595230a01e43418577106a190c68f88e1164634a437081d90faa1f4c0f08025277228da0f0c6e10c861a0c694857703c2217c13a83cd28de3e220f0c6830aee190c50d8a1911ea324c4ad832110723e243b88613058e0ed409b8167075a26c444a841b031e25520ecc6831c6e216c1da8a1b143223d4649895b064220e43ef86110c261e3c26b81370cf60eb44d8858f1322106a08fc099023e1bcc63f8499175642943a487fb1459047e04c802f008a165408f84991102337c78d80790f8e029c82041c7a2a6011204cc5950132139c03c81d9005e021c022409983b2026401780450b2a00240e38a1904d61a0c0f0823c84d7349402241d9813216540ec81e1a30a055437d888083b301e4990802f008a190c82181798d061ffc56f4099805e01142ca81790c4201e499086430d06454c50c8a1f1926391c7c48e13076a2b7c1bc809882f300bc02285950c4201e4043c64300d3299c6c3402f805e38542f08c3d008a292c2ca83fd00d22c5c2c4911706f246145b58b01237601e46c78087103205e440f81d916d21a3c6b8885c83b31654383875103f233ec9f8844503821f4c2418b3719d105e6043832b001200bc70a8069162e0de458085e1187a16542c48b6b1a3e01140bc8b6929a60b6c67d916907b21f1c779858e82f3021c19580090b2a00bc2f08c3d00d22c5c2c491851b1e01141fe81790f1e1e942f48d2c82f31c9c11090a2810f165401785e1187a01a458b8589230a01e42bb8d8f1c2a0de48dd8b0116d601141fe8dab17a6140c49b8c9312ba516c39f86df0dc20cd43c7882516d229548514069805e178461e804507fa292c2ca8341155e0c8c3d78bef264246ec08f8b96805f292c2ca8069162e00bc5748bef02f201140ec84e7010d07662ca83c500f105e62ca808503b100be0348b170b2a00bc43f87ef0bca308455d800917f2071c49b402f808a17940348885162e292c1fe832320561ebc5608acd005e1c2c5b58b6900d22c5c52581790fde01146228b0107fa0d520bcc0690fde2ba458b859502f2139c0ecca1700f105e60228b1715d2292c043ca8d001101a603484bf00d216548c28b6b00f2363c2bb808710fe549c61e8b01157600245fc8d95077a24dc36f8c931c5e3f0a043c069008a2dac68f80510b2a2ba48c280790aee363c3838b3d149653548dd8b011782011c2638179121224dc4b789cf143209ac7498233010e28a4189832f156a0d620bcc3fd0aee3154649895b228a06ac2ce8839107a243406782c708662bd41968f1e80d30d042ca81d9230a2dac03c8d8f00d201145b48b3d0e9e1b840e085770b2a05e4525932b06a633f4a658999133a1e740f08c4f141a4114514914916ce2a940fc88ba80d32cf45b485770e9e16540bc8a4b10fe549c5808d2f15d24cac0238353133e131c3cd879d12e6017c03441d98fde16542c4413595ca2bac37085bc81f306040ec40f58096007e07a91b5068a2bcc09a80f916e2107407a801f0cfe3f4c2c58f3e826b107407a85751e2903e600f8b91026a10742c48b2101ea03e44b186ab219d0d1600f8b71026a10742c48b2116ae20a41a291a31fa6418a20ec0f5236a04d48c2801f16e23f4c5ab83450aee03e45bd8b830dc22e4420e88f51436440c42f441d86462c8468f8b3a832b28644ad8a1b133a18ec2cf81650c2503d609a801f083a03d40ca8135083a03d4211801f09ce16244a440f58bba03d2211c41d01ea177458a441d8bca03d607a841d229e2c2a20ec41d003e2e4407c813516ae3eac5a38b7b0eaa23cc191820f0e32108c2738345016a2dc43be888b177608c42a0477d96f62e243558d4f0ef9150607c8b7b041e0c8c00f8b911d2624dc49d8cc912ba22947bf86ab04ce1e3c1878540884723cc20e800901f22dec1918b47003e2e4409a8b57076e298470189290d562ecc2118f4a8e3303e45bd820f026a2d5c40b85770e322d944e584e718da298400441cd916a0732479cb21003e107409a8588883b03d420e8b0b11e6314c59048f3826a2d5c00f9185068a15dc07c8b7b17062d1c19194cb23a6468a20ec13516ae03e407a8fab04aa107400f8135230a0d1407c8b571f562e44698888b016a2dc20d6ca6d115d04d609a81ac916b22d447948459882022211bc05f132504d68bb8b0b0be203e45bd801f17223b94881837b16424ba41918583026a) (q (ReplayFast.packedGroup 6 0xb7a476c33d11d91c8e28686bf115e05cc1e5834a82e316e40b884790e464faa29bc8950a6d23e63d28d1a883f1e9437a8cf104cf1e14890880a847b1c0c8b8420b87fe3afc35f8457083e22ec1058266815f02bc11e442192ca1c849aa42c3a8ba320a136c1c900cd036e62a8cc90b3a169440b857b01b6233444e82c3058e1c6a024cfbb00ce0124210826c91e703c494d48c58dfe43ea45ac6f7239d229643d85dc9143214c68582a3193117a63ed887b0bd221c2445c329112d2216619945c91031c0c38087830aa2153c61b90dc90db18b43ef415f8ce2057a423c87b19291ca60538da68dbb03ac36e8728908703ac36e844a83ab0cac1de89c31e060e4411881d48f5f0f343d7832311f11fe63cd88948dd703ac64e844a86bf08641af87f8898b17bc3758be28083089c262804090530fec4aa47ff8dea2c923fdc5d30d3631dc56d85c88e1b116c386802b1bf11fce37888928fbb12642c785d08f3f1bcc3bec58323f91d2680e849307611cee614923e8e5303ac2d985b508e603a4039444b81d6308a158cf410cba0ac419e844a8e333bdc34f470ba15e2a0a355cbe712fd01e6316863300f216144ff85b489a3013c51385ed08ee13441bf858309221f7492942b18cba0ac44238a248d33324c4ad91408bf317bc2fc468f94b62c7c1e18841141a281c47a89410afa15fc1c993c5027a0a54436444d91ea25da13fc27f089918de9b293c8889b36343f4894d14ed0a067c9948084ff326416c82cf05aa256433891f50c6e305c042948504fe1f6c62f91a7089a35a213fcb8707de2564a42868f00663a1c0dc8e710d322e043748b331bfa1cec118828104fe17642c185ca8d3315d42e585d51ed11a3e3f4880c8c6f476c8ec45e98826104401987e70f4e2fcc2a887890736213a2eeca5f194200cc4a688428b7b32145a24553893244f22a0c7b71ea608a48a845039b222d52264cf8d0fc22cb2263c24107f20db2262ca5324a113063f9894c845708ac7f144bf8646413a230c4770bce15c404f84d5044a013a04fc4770bce15c48cc809f19e511160768a53182510ce93284048847136c31b8610883b0724716435586520502135c045185a0f34017826b0b060f12135c045185a0f3401783c506aa09ac33f85cb0b7e03f4260426b805e30b41e68045078a09ac50d8a19125a324c6c3862d0b6a032c8a543c5a30a2b940c1918086ab20d46168045079a0d044c1822f008a20d44c186cd067a0d541f7927708320d6472093cd0cfe41dc3c780a7071308947f1435980661ac42e58ce5018216d42db89ed136108be366833d1a9a3cc41aa94bd24ee106401990f706360aa41ac822f23f60a0c40784c509923f2c2db43598aa626c453993250b950d562c18bf50b6a16dc5d485270cf205fc5ee4345939e28646354311837e1004a2b430987fa2abc54880cb0aea16d2183c3fd0f5d0ae651490451175093e015898c847b02ac1b741f5903e17342e58699192d076623081c78eaa358a017cc2d005d05ee19190cc82cf093c128830706123c0209ac7a50dea428c15592cf0f0e0c24128402f810e21fc63f808702ce549c43f817b010a01e40178abb1a5e00240e38d2b0fb62f244a6887107de51ac17e83031a9650f43c7813519222bb209ac32b0b2a324409a41c7810e2aec004817b010a01e42bb802f0c86071c74a80a71de9071e0438abb001221fc0b38d2f02f6021403c802f038e430457641c7810e059ca93887f1a5e2aec004808500f215dc01781c70dbe021403c8d95040d071e0b3808710fe34bc55d80092a4e05ec04280790aee00bc321832b038e080439484510b3a530c4cc86e903b1071e2bb81f5040e071c4508ae2840f430456e41f58656242448389f503b32ecca4a41c78ea608e41348d23008e001c9f9416782f6021c04280790aee16540e381d9163621fc61e8abb18fe17947778167163a27d44a892e283b307640e38087005e190c61e85e521860c8c043808500f215dc017899d125a23d47a380970dd208046888aee83b305ec043802f0646294415c8aec838f071c0bd8087010a01e42bb802f0c8607d419181d883eb21fc04280790dbe3a5469587db0cfe25345a1893f10e20c0c978878f0f1a210426b8ff883b3021c04280790aee00bc32188f52185071e0bd8087010a01e42bb802f0c862c6c58c887f157631fc777820682f71fbc04341678dea1e946ef40998c86286c50c8a1f133a391c4628098810f16540178087047a139c0049185008a190c2c480031a524ccc9788407141a281c5098feb188a24b44a088a9138e3752043c17b143e391c50d899d143215dc043802f0c8616743218045192620e4341857712b61844284883d058e184c0b3878f0e0e00a422888af0f3e1cb439288e3130e07d437b88f501520e240a08cdd000d05ee0e3802e82f302b40b28140810f021c01780450b2a190c0ec823d09ce05ec00490751426324c454831102f20cac8b5858b1f8a2baa188c4e720ea0024022832b22d6162c7e28ae282f300bc3218045010e076411e817b1422391c5038941141a26742ca84e720ea00240bc846108ae34cc205859d0b4a206c2bd83bd07260e440b282ef02860786472895483b3071c0bcc6431432324c0bd817900f105ee2ca883d230a139c2c492f082f3190c0228a1919261f7c3ac883d1072) (ReplayFast.packedGroup 6 0x16dc54386f722d2456205dc58315ae02ea091c091008a175c2c18013159a24048208b16817702ec19e85d70b06004c09193190b6a04d4036818b120504d62c181232632289403981350bae48046168858826b048ca2e8583263222c402885d70b6a16dc51280bb067a0244009882f17522f0c834944d297a0bf4390828306fd048e05d833d0bae160c0488013182a17340648555011203a407284a31872289c23b804b0d96048c72084d10f760e22091cfdf046a19e413d8359045502ee2eb8583012202ec05e93251162214205dc58315ad0246048878f01761bcc0918f3308e20cf465340bb8026024405380f48123024409181550176160c5354091824606c41428c87017627f405d815506fe048c0db88270122004c09a8585250208bc0198c2900960cf40ac81fb0e822fac76b9107226908be0498c0110421bf40ac9384836f4384a8741b182aa06c405d8b2f024506c60aa804b003e06dc41c8a07189e06c405d81230be230f4022892f07fa454c5258b17158a2c020dbc5fd0362012c00f8a7f02aa18cc58b80bb1d3a2c020d8d12b0245055616880318062007a05dc12322ee004c0d88c8b026a02ec50a810d0f3e391461f86cd104211740aa920d264a28b49c28e6713621b244d540bb824644ac09185d70b0602ec37989c51d52522c54541b1a402048e09181af805e03d2091c0f5024604d63f093fd10fe4d8c85c867d2432536c409855504e61d2a091c83509ce0a140228c2d169a468c8a98a19192616246c38b12802730b4009411f8df60aa480487732121046e22c895480272aec00940a391920412009c04b003e00bc00984e7234601140c18d251432324c6c38b13107a0ed450f8e47169a00c4051811b188a384c572411b8026139c08f82da81470cd4938813480df20844c840138146004c2c18f31036e046c037814d036101be2c185d7150e01b4037870108d211c4220843f160e4c4c2e685c91b9603bc9048f0502121564358411b836e160c79880a30026046c0398a25024606bc0d8c33d0efe2e720d7c583036e046c0398a2501461f1c54b870108da13b419a910d10aa126c392931322b218b464c84830922127c0198109182a19fc260804510b6311450d8d4b1c0a24bc67588e0824702f454b870109da39fa08dc1b70b063cc42eb80130546046c2d98e67045e208419e844125c1046e00985830bae06dc0d783dd054601c408d907310420cf49708bbd1312111c33c85cd0b922a9c09186c91059046e00985830bae06dc0d783dd054601c4798839d0362046a0d7c2a307560ebc410833d25c22ef422381ae836f160c2eb80a300261dd48fd83af1d9601b4874830c8147004c78080eb01460a8c1548245050a0ac44108335067a175c181878f06b201cc543846908e210fc2e685c91e0a2c1c0db804501de01fc3168c990d4a114400f8c45133e39bc4708a0d125e352c370928e86b314ac29443038f0a2e7c2768a8700e50ac60098f0101460a8c54b90690df60ac450b85d70dba16fa158c01305620eb478080eb01460a8c0c58073144a028c0098f010546326415880eb152e27fc65642b18146004c78080eb152e0a8c0a680bd144a01ca122c2a90546024487991c9006615448468ba5074e3e92051c0131e02028c0d888212a020cf20d8ca9702b20eca051c0131e02028c0d8822f952e02f41d941b18362028c0098f0101d6208419a833d0f1a11042d985f122b2407449a41b18146004c874822f1d963c046858787223e0f7c4108701017a32b2051c1b1014608be295851d0f11028e00981b121d2028a0d8c0131e0203ac2da85b90bda091412c40a380e64a4c00980731e0203ac41086f51d92028c08dcc2d0cf1028e41985b90bda0962009c013074a0e8c54b80a301d6056405e814d03621fc476587890236083627c90df0a3a16e208dd2770aa22ffa009c0130147160c7984013856208bc075820d152e1c041d085d708321fc43c68441088e13cc8868a870b6e47dc2e680a300261ac4364811b1059004e20984110025083619e80eb173a08343c183b106063d041ef88490a364432181c5d7067a03ac5ce820d0f060ec4158822f06b23b5c208894d230e1722106c0eb173a44741818413082200cc517886b041a4c6460a420d989a0832517c303145e2d0a181ca2f01d62e7419e927706b2508464c8303006606d496480e90f66511c1cd878886070c0c4d88bc50f110d6693b80eb067a0ac41178c2d146e175c20c8358946f0cf407580e5142e032411a81b507da4b02517c4190fe128b60758a258bae3bea158c583066a2a5c79891691cc227fc06481b505621fc451282a3073642ca512d0dd0f1246fc88f47f18fe24362158c78321ba447c28e851b0b7108be0428091083608bc18190dd223e13bc8ca422f8b0a3cc4048808508364364512862909ee2e7450b86fb185a161479882b1010a16fc2eb822e944b02142c28f310562194c8e49415173a07ec37d80611e16186c2eb8c150b92517412d822f845e0dfc51343ed83160fb250bc0eb0be2385a4f6c8e3115d0d1674a80a716d22db45b58b010ea20d124cfceab10760f3458b434582420d124c8c7010ef205341d84987864a04f447a949892ff070c200842692ef00245994973808a2e3a4acc4e109b62d220d3ccf7067a0394a2e8e810192069c0c24949863a))) (q (q (ReplayFast.packedGroup 6 0x18520dbc0792495007e00f815b9106236200fc0090dea1f6c3d28785010a2dbc00f8af1127e21ec0e58b8d1e0e056c0db880e84070f340fdcf971f4e38b20dbc0090f4a1f6c37a893f10f62e340db82f90596253418f887711f20fbc9c48f9682b702140fd401f8dea1f6c3d28785036e007c042815b03f714642a38abd09f1056e2f1880f05f20b2c18f804d09a6135424a90de803f002437a87db0f4a1e148908b6f010a24fc43d8b8d1e0e007c4a6815b101d007e37a87db0f4a1e1443b801f28d625dc209823d0066163c279854f28ba174200fc0090fb621dc1c3948517e22e341de832b07de02141428b45021e296c41e8a0d140e26744a083910516147c0db8b7904b232145aa85d92486172c58f80fd1d0e007c70f8b810d9e2c220dbc7a5184906c60048085192602e44bb81e70d7506be234844e834b00245c68b8716f24e249a8418386522562070c0e1019105b6380941517a105562fd81b9036a18aca0580c8823717ec24e8c9f280e1c040ac40f58012296c5998b87027e04ec4ac40bb87ae0a6c86e4079a486149c479917d2492447c8d9404b92ee0a140048b6f15e232445c6404587b61f02018c32b20fd00be6a28788803f1b841db83f11b4623ec49b81c9125625747b1857f1539004e53a813480130114a6d804b003e03d404282850c6600bc0188013001201e458980b919de24dc4a8811b13863c0c1be825715f901e67f48045802600240188c2d000630b4022804b003e00bc0098009006203d403c8b1301720fdc4a890031cee0a142c585e502f501e602280130096260c00f4031806201e41bd8ea7188a02ea03cc079006230b400980090096549c6298df7003e01141439185005e060c7a84123810a0a1203cc079006202ea03cd04300f230b402584d10c42046a03cc07902460a1203cc079006230b40098009010a26f40258585008a17b400f80a720ea0cac7e08c931b4d048e82185fd0062012c08d8123034901e60188d1f00f24614025811a80f305542f6938f1a3e00c407a80130012160c0b6832b0096048c00f804520ea3f0464981a51f4a01e448641a5802641d46168045003e002419580f5050a1a0c63c8d251eea081a0b6d0af1b9e124452b8c3082ab321c0188379017504d65c286310c2904863b58c8d0ed1046e00f802f185a004c00483f1191d03d608d8c2d01ea2c040878a4b00260024025801f005e0ef45a68123008a0fdc0908b6b017613448dd832b140a4b445b48dab062a109c50487d3037e1e6c556412181ea048408d810f06fe00c60258030824747cc3f780ba824330b4025801f005e2d3409080f5144e02ea090c0f5185a004c00482bd29b6000a07ac0f5185a004c0178b4d0bae30f44c180448237012c6168ae9003e00bc5a6811b0b8600bc5a685f100261484004411b985a2ba400f802f22ee2d3205dc04b003e00bc6168013001202ec5a68afd230a2d444689338817730b47f480130012011405d85c3000502ee00980090656160c2eb84071f82324c2df862d0096007c009890d001102460f88bb4810f00ac45940138122004c0438e950246012c55d801f008a029c05d85830bae046c93a8b0316ea0ff411c8d2d10ba2b346438c2d0c5a286c58c837b14fe399c702835b09421cf208dc0bb0bae004c043804b003e029c55d80450246024409a815516fe23841fe87d10f9e0cd408d8d4b185a347c1a28aed22ae072c1428e41279a0ad41eb867f093a349482c89b1143e19243238137140204040d2411b8246004c55d8045012204d49b0815516fe1f3c3e883fd0096021c47082dd003e02ec2eb8583014e3a54090893712a228647e082331b323494197867f182a47dc07e837302362f5c50788390c5a399c886912d01e634148ce80c108e6210c20c83a900e5046e38b871504ae10ac0b6874302350556091801315760114048813526c202ec043804b003e029c74a82390ea20ff409089371432218209ac1350096007c05d85d70026021c0538091157601140918e9507fa33eca9d8d2d10ba29bc519862d14362864283910d06121ddc64989dd08a220ec8b0876b0e3605d40ef8aa4826b012c00f80bb0bae160c0098087014e024455d804502463a544708b0507fa34b442e862d14362864510910d225a1ddc09088a908a216fc576871b236a098471d8344824704d40488087017644ac0099201003e029c2eb85831d2a45dc6298abb163a24040228275024634b453782850c5a135c8138628826b02ec900801f0bae02448bb81b6817730b40d784e7050a2d34043801300962aec00f8045014e455a043cc2d026a06c405d84e70122004c0258abb003e0114043818316a62d4457e8b3927021d4c7364135826a02ec048804b0bfe007c0178b13185a0f341e28154836304d405d80910bc206c402585ff003e00bc58981b7957609aa0d8ce15026a02ec27382850122004c1bf82d1236a007c8d1802f14862d4c5a88afd169a2aec02289972082060c29e8c470f3238dc50c881b065a0cbc1e8895b12b2184209ac1b10bee04d407a41b1817617dc2f2914f09ce4dc4025801f234600bc5218afd16260c8c5548155957625ca09ac5e5229e00bc05d809116a24e0457e8b39012200bc5a8875300262d4c2738abb008a060c73640bb8176007437b8471026a080c8bb8f56826b175c05d858308e2) (ReplayFast.packedGroup 6 0x38f40ed807302c2037c4aa82ef0c9e0e4206fc8e50d6e050c056859e81b70024599864f072502de004897316660fdc2c58b8d193e18ac2c8862509de42bc71e807301ce12d489d8033082e075204cc009171a2ccc1de801f12e60fdc5b78683138e2c7a030c58b01b6018420280b7013238f41f68591067a0eb2030c703047a3bcc155833b252605441d880612029026620280b71c7a0fb42c8833d0131036e2c583350866499471e80b70c5613bc9f4911f013102de0a8816d02b1026664f89b10b220554019406f80122dbc00f89730d060a1433f8b8d16aa190c52d8d87121a20f458f8977079e0cd421992651fea38f45bc877114fa0b8408d80331bc2055c6ee81548093007c4b98d2500122d54321801f12e63d444bb806f14b61d6450d8a19143e02643bb899d1216324c72382851b0e20e441e8e130d7e1af458f878f079e2bc40de855d0a1e499444a8af501b622b44c587070e26114438780c300924e642f18aa316122054071827d1d9d021e75f82f5117502163088617033a02da037c3d10839012e075808908962c3c2db401f8012012c12a811f0456056c00f8085050a2dbc5c68b791e0e01bc9c48b1f036225440049389107a28344968b1f17021b8452d83231c4e23d41048211048a28fc0e4892480df0024042815b04562e34783801f16f22dbc025811f0fb60a140378b33121a0ef45068a07142626744a088a9010e2d146428b550c9e0fc48b5839115e20a2c12c9242810f00245c68f0716de2ccc4868a131152021c2628ba6810f0024599890d140e2e043708b550aee2e8a037c009009601bc115815b0fb6021411e8be11f7e163c06f867f10ee1bb40438b45092a4d2c2b58c3304e61744339855b03ae4c6499284e900e6447c0c6408780121f6c06f867f023e01bc11e8877297a0fbc1a0808502b608ac5c68f071702007c5bc8b6f14b6012c12a828502260f441e7808716aa15dc565879b04f5021e004822b171a0214142801f02b6012c5b78b791e0e1f6c037823d0b1e037c33f887707de047ca5e8113079e0f441da8b810e9e1bb419a86e114b62a0c54b89ff11e60d9c440836315e2080413b8789101e0e942ae80c91ce603f44dc87771c12370c520808706dd044e106883c81bf00243ed822b003e056c0378b8d010a3c1c2ee833502ba047c11e8877297a1bb41f7858f06822e045bc8b6f14b6012c12a828504ea20f441c9087076a0f443cd88b311960a1c2ca8a83152e27fc479822f110202a457889b90f12037c0e588db074a228c08942878012296c459852f0dc22dbc5aa857704f614dc35e8a99137109ee370874f29962e4c1968aa484eb002419a80851e0e2dbc1428a0d14222674723820d076a08bc5aa8c851c262d145788273892a178c2e4422f80122dbc4799402841b002450988a9141a267419a8f97084a072c1878af106ee2b4c5a28c8516aa45f403c91090bb20d7a0aec085050a253411782a921ae0ed43c48137107a135c240861480970024037822b02b61f6c04282850096024c04782a725f6057443b867f04e60aa468587870f120ed4410870109ae435c09b80bd041a468c30a891b142220f45c64273823e08ac0ad808500122e34783826b80122ccca418b0882bb012c049806f0fb60214208928505fa4ae438084f90a32203a045c009110d012e3ed894d10ee012c0458033036a01bc042815d230e01c428c913882bb1f6c43b86ed023e01bc3c28789231e207c64b82cb0986203a045c06f0fb6153c2a48789101e0b2c621404b80121f6c4a6887707de01bc115815b003e012c11e8be10dda163c2e880fd011620843809325263251740eb931716622e340ae87890ab60e6c151856900e606343168e8c82bb022c410806f0fb6151c3c1880f209a310a045c06f0fb61e14949815c80971f6c4a6887700de08ac0ad8415290a022c28f881f0b1e0a843c2831f0096403c407415d8a8e310a025c94d10ee0fbc0428e872306178c025411f8fb602140ae8be1023d095e4f6814082bb01bc0ae87db0df61e1c042825706d601c48c38f1a84af1bec8af406f810a1eac03782570ee62eec1b58c0a84af00240378ecb02c21e3c115815b003e1f6c042828504ae2dbc5c68b7916662e047838235077a1b845068a07142624b470489411152193ca408ba307e22c242bb824507222d5492184c50516096212bc06f0f1e08ac0ad8009010a0a1412b8a5d28da4dec905895122d62cca130c5b50b721754873425780122dbc5c68b3319222bc211acda71d562caa08fc6fb023d01be004801f16f21f6c115815b1d961ea45b78b8d010a3c1c142878f1d5628344968a13115201bc11a86e117021b7c5f0811f823e3522037c161010a0a142ba8257048a0cd454f806f10490916004857d0afe15dc40d8a5b2712091212bc0090afa15fc2bb881b14b60ed488f8245963e387c04b8a9d041208440e58a3f124908d6004822b171a0214142801f0f1e056c5b78eab140e252c506899d1e0e2de43d48ecb0fb63b4c19085dd100e0c8c58f911f045e21dc376823505561de43bd8a830ab62d5424a85bc846b0ec409b861709ae3034037878c845f25344358eb284571e9c6ec887b12d208ac3d385e90fb602140c583e505aa0b3c31b91a70e0235a48e5422b8f4e21ec2f487db1a32213c87f904710e214748c7420789ae)) (q (ReplayFast.packedGroup 6 0x340c44e88b3016e23a431a86e300f61814830818311e901ee03d876f052228fc09a835511e901f61c58707045e036c009897702ba10544b9868302aa1e543c986e302b61e3c1c684df10b6286c50c892d13ba1dbc03e862d0c6a214c68188b7076a02dc48c8297064e077c1a4407d82aa1a0c42d8a1912b6137c03e897702b6184430a81af0afe072412b41af82aa137c297868310b6480c50c856112b6277406f86110c2a1dbc2ba813705160cec1ef84cb0762208419e8491035d0e361c5838c872b07240e18b28871b1c1c117815d082a25cc34181550f2a1e4c0ad878f071a336c56a438d8d06056c316863510a622541da89550802070c6e6886287171c1c117815d082a25cc34181550f2a1e4c0ad878f0f9e1f443ae838b071a0e5430a862d0c6a217c429889514420ed44aa88a912fd0e560ae868312b64a621c6c75d12e61f443e7815d0d06056c2008a6d115e18d430a895b136e2b521c5c1550eba10544b987d10f9e1c1c11780db002625dc3ca8793041a05744b9868302b61e3c42f8a1b1432287c51088db125a256c72388a90716340c3168ad487171a0c0ad80b7169e0e2c45b889503963b6c493895508560ed40cc831710a620c43168a8087171a0c0008b4f112a22cc4aa8a3f12fe3794308401382ba10544b98503082a25cc1fb838702ba1a0c383822f02aa1e543c986e302b61e3c4a1895b0a0e004c3b2851f09fa18b43048853076a0e52009c41512e60fdc0ae868302b605543c987950a0e218c50d89dd12b6250c1c38707045e1b8c3c7876f0a220a4c14a862d0c6a004c09a8853112a10bc09e838d0716255427f843d0a5e411c06f84c11045141e4ad89430d061f3c3e8875f0eba141c31a889512aa04f430c881b073113f630984fd1f69147e40d860f073114463b78611052a15f400945078f9e1f443ae8615027a04ec594448592b6250c814813b144510f63c9879511662254371839107261d941498295027a29d451f895508aa121421e44ff92e625dc1fb87950f261b8c0ae815b016e0c9427f850712860e44952875f0c0e3ed2283c97312ee140c0ae44ff87ee13fc281ca1918f513fe192894312b60e44952893d052a15f453a44158e0e08bc3c7887b082a036c6bb827f1bad10560ae81230c5e1c1c2bb8155045e21ec3ca87930dc6056c20a87c70fd21f843f3806f00661abc2ee8a7712ee09dc1f7895d2986207447a94cb139e1c3c22d891d135233ac752853f14ea30744b3441590f6105433f886e882b0574091862f0aee21ec3ca87930dc6056c3c78b4310e2404c4bb841509f2488c4db8f6089fb25dc19880f489f3256c27c84e10c2113e64ad895d20420cc453a44f78fea3cd42a483452a32310a230c71910e50ace18e8a49101a0acc1bdc22512910ace18282b2813f027c1bd8cff0bf1027e230809f0f763f8a27ac95b19b227d41978959010913ce31c85770d3113be2bb908f1f1113b6041873a89d70c9468744e98492125a181c701060500061938000810b206c04241718b5205c2273c5fd0cf1134e2fe8674803317f400c401b8bfa006a268c5fd0ce5132e2fe84fc898717f427c44c18bfa13fa142c629050912de3128284896b4c2c142415982b20a120a7c14f0509128e30d82848943196c142449d8cbe0a1224dc6630509125630f82848297052c14244818c3a0a120a8c1510509055e0ab828488e71974142445989d60a12227c66105091126353828488671a5c14244238d260a1220ec6910509106632c82848827195c14244118caa0a12202c65305090fce27a828487db1a8c14243e589ee0a121eec4ef05090f162fd82848753162c14243a78b0a0a12181c58706050e8e1fe8a90800300044ca43a18bc6212a1cec71d1365024e049852486eb18cc41f41958aee065201ac03506e903de44480f681c3163c07040958bce02520b8c21f02e10e6e2bb8422804b009444d42ff8b1a0bfa013c027157100a60148ab0870b01c4a2643818e02126a0ffc6f903fd042e37a810a86ff1754265437d8de614421bdc5ef1a710de637c91f086bf160c458404186ee01021adc7e1247d0cee337904882bf0cec0af42538f62094a1acc6ff07e50d163798d1a861b10fc35042fd8c460a1217ac62705090b76315828485b751745df42d581e60982070d45d01c10b4637d8744859f08fc4e942bd876e4c02004c0091fd90a06004828085630024347427f801209fa155c0090a050a9e0048bda850f00245db427d80122e8a13dc009262d09de004864e811b002404640558012015213ac009096d09ce004903484b300247e740fb801203ea061c009018509160048448845f0024a3d422b80125202095c0090255083600493bc83af00249c441d580124aa20dec0091c4106c60048d74831b00241c2416d80122c220aec00916dd056e0048a5a82ab00245c3411f80120e0208dc0091119044e0048b8c81bf00245a240db80122d5205bc009163d02660048af080df00245c0406180122de2024c00916de2e345aa8643003e25cc44680490cfe1a0c142858b00c21f1c87b8fcf1bc2055c1f7862b0c4a3fac27787811c7a45949c440618012007c4468b6f171a2d5402489730d060a142c586890d0e19fc3218a5b00de28345038a13133a24b47048941115201845998fcf07ee0ef404c80db026e18ac31280b709de) (ReplayFast.packedGroup 6 0x1e4c3ca8707045e1054009800500f608344bb8973016e340c00d80192152032c3c78d030c5a206c2ca815d1bea286c5229153017601ba031c85d0fa2066a00cc977016e0f6c19081550dc60d740318291003205fc09b862d12e605740f08073089e1a0c88a915283c325cc9b3822308360b840f0401982fe006410e822d889e01ca0f0c32f065a05b40bf82010c5a1c1c2ca815d02b608b403884d302b210bc0158893131a22cc0cd81c91436287c3bb8e471f02019a00dc00512ee1c1c117878f1a0618b41ed8415002601ec106859506420d841b183e300c60a4461381e100e6113c00d801901c50a4686e89b101210786197832d06420d8c1b0897302ba056c166821d1b8a038c170842f11261b640cdcebf19722552031c08f012240ea011c40107fe335c01186830d0e07840a2402381ae072c20083ff19ae362c03186871346008c1e588b880f710541068013033610544b9807b001201bc00281550f2a1e4c0ae82910d0e219450d8a191c1227741b6897302ba1a1c2bc857b001201bc0aa815b047e274c44b88af122a19148388bfb0a62072490142918af215ec37181410f2a05740ad82910d12219450c89dd057a08fc44b897c857b057434488650b26286a148c14102b629a495b85790f261b8c6618dc70e9e1c44246896712d6257c35b889f09c60a445fd88c313c5066e20a897300f601bc0aa86e311ea286c1068a448283057434185771e6d01ee002801302aa105403d815d0aee1b8c7f0862f0aee25cc34187950f261b8c0ad859f11ea26a48108165113a23a42bb88f51352286c30890210eba02b40a0819b10c901ee383822f000a25dc0098595082a1e3c05d820d00f502ee1d48d03066a3104412849b089e1bf40398159070a02ec071920d05e2023203dc013082a25cc0aa87950f26057405b807b12a6286c11dc0b702b6217465c81ed0fa20e549eb88ae83db3afc536885c80f70ea43ca879302b62674496807b0132035c7878e11213622bc38989d30b4101ee4b986e302ba056c01a807b0c8a22bc0d6c92d11ea166484d89d280f71c1c2ca80c301be043c704899d0eee05740ad8ed514f2169410480d91f76227445b88d3124e01ec18b8da30976041203dc6e30522082411d81ec801716540ae8099011a03f451e40058e0e004c0aa841512e608bc3ca87930dc605740ad838b000a19fc34186890d0e140c05b83f7035a24b428382bd12aa0a4c47a86e30af615e4005805f113a26044748da1028601ec4f1400b8af215ec37183c11c560e441048947001627844c08da0857b24b42cd8895057a38ac10486b68a0f24b437187d111ea3e842bd8506835b02dc1d4815502b625144ef851f072214441e081ac8a3f02dc0ae815502b60a4c14a89550d6e166c44a80d90782415a288c3990ede04dc26b82dc8a0f056c4aa8055112a0824715450392e6057434386890d060e2c0aa86e302b60fdc27e806f0012291450d8a1911ea3e844a189dd0af6140c149829500a9140e1c88da10776318a27ec97307ee057434183a90d0e1a2433f86e30e0e13f4857849f0ba203f461a87c710ba286c7048d8289fb0ea462083f70b2a05740ad88250dfa132c0468fbd0ba2038c06180c9026e12d490982e112aa22ec1ca82c10b36247c6ac94c3128a250c35b8e0912a208cc93544cb8752209437e8c4128ba4c9490684b704f6126c2279047172a01ca002c1550e0e08bc20a8013071600121f6c0cb1a8d0bc622483ed00650af606c899d125a168c3898e2a800b00144b94139880e0af469240058f2a1e4c371878f02720a547908005080e05740ad857717da286450f89431c8e0e441cc83b510a618b417886be8273101c26587cf0fa21d7c790815b0af615e44e98897115e04e41dd9302899705740ad8fb510ca274c50f88af1c8e41b221ec89702710e363228e2287170e1c13b407b923a0e62009c707045e036c0aa841512e61e543c9878f00260e9c2398853076a01ec4bb83f7087a132c2dc85b5071a0e2a265c97312ee0fdc0aa806f148a288445483b5074e05740d9846d0b661764265443d88e6214c1d38707087a061c0d9846d0b6613f425b8e3909ff17642e8901d093e211227ec977076a25cc0ae867f0bb202649798d248997123c04c41b385fa06cc142446d9d0a39ec9a284b6887b25cc2398853076a0e9c2dc85b5071a25dc1fb838a871b3a1428d8c67260e12dc9f58eff02fa37ba1c5c473074e0a14153813723ae217a03dc47310a60ed40aa8d0307be01ec0d7809886ab3c4412bcdf3016d077e2f78cc0835f11cc1d389730dc61c1c0ae815b0bb20cec03f85b301be319c23682fd054e03941f6844900660b8403e806f1d421d3c5108e3f041a22a41ca842680fb1bfc96f407b841a05740878473074e25cc76d894f189e217c33f82a7096e146c80e915c80271c1c11780db02aa10544b987950f2605743c7868300260e2c03e83ff10c6287c723807b035e384c170803312e61a0c1ff886301b628844548a1b125a25dc0aa86e30132000468183db066a45bc64c82cd207506be0ae89730d060ffc4318a211152287c7238a1b125a25dc37181830132036c4b992770002340c1ed833522de291c89440018d06056c05b90cf00022d3c51f88b28307384c0ae407b92e61a0c1ff8863143227744ad8a1b12ee05540ad862d0c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x72c498892b1c8e254470d8d071db60ffc45d417382b62aba032c59502aa01840ad809900ca02dc0b9806f0dd2367c50d88f5287e2aba0b9c0990bf2215c41a811b0b2a056c37989c51f1a1c947b4847105a62f1c10d80a901ba2aba00dc1550f2e1e6400280610b2a004c0ad878f0036026403280b703ae361c5068a07125a313c0b9816d1b3e01bc37989c51f1a27ec392820104360584238834f01522f3c459417382b62352032c5f901be215c41a811b02aa2f2c016816d00de00243a9820d1735006e42b8835023605543cb8799000a01842ca801302ba056c3c781cb00360d04016806f001201941da83d104b2017c4c981ed02e603540b641ed866a055406f806708ee33c47f189b5181e1bdc1488c4f0a7a05620b9c7990f2e22cc46580470ea643e446e88d717d2313c266406590ae20d408d802d00de53740ae402d8f3e0d1419f401b8396056c05b81d71c5a3e5c86286890d0e0ffc0698b28802700140aa801b013200b44b9806502da004c0a2817307fa0d042ca815d0396206c030815b071625dc022802302261e647cb83d1116622bc02f88cb03da264c50d8a1f11b6391c87c804700cd05ce0a283410026165400d809900ca05b40168973000a01840ae815502b61454189897707ee0da44a78173189e011c52280df0f3e01ba1b4c1cb1d06403421383bb02ed05ce0e58953129e236c627811903da05cc46390f886270014030801b028a004c04c8065005a05740aa878f008a044c08d8837062601bc3cf833f9f1a271419f431392e6072c11bc20d28ad07ae1da83cd10a6044a0f0c3c9079605da011c78f0a02143c28a85090f2e044c1ef885308e61a0c3608ff30c21004e00d809900ca00b40ae81cb000a055406d81e1016e000c06b80230026143c28a851319a9008e16282c719ea3a0a009c97302ba553c194881b02b605dc322802300250786002806103c208840f5832121e907ae00d80db013201940b6802d12e605740e5881b000a05540ad806f03d6515c52282c71436286450f8a21133a324c72388a91c5210ac1898237071a05da11bc64314fa384a0f5c02d041907860028061003600b40ae881b02aa1e3c7c6806f01b602644b981cb02b61e3c396845103c2044c1069457148a0ed450d8c5b10a507863cc87970c8607aa032c02d12e6006c04c881b000a01840ae815502b61e3c03287990f2e078406d954f0c8602dc1a2822700de1cb422881eb8b3a266462a899d189e26dc5068457145629120f0c00500c21e3c13b814501ab089c68d84210e59019600280610226019413b804502890196032814480e30564064406581b60014089802d103601840aa878f068a089c037827712e6340c854862d019608342cf8cd3148900b600d8321000a01843c78277064602dc016822700ca044c0228d0307b612e485492cb227e309c9ae80712729019619180b7000a01840168227065e0cb419582770246206c0ae815502b61e3c3198d1b0e5a114421080db03d61672016c005064602dc13b832f065a0cac00d812301320c84030815d02aa1e3c0b6818d06ba044c31981e106b601bc11c802d194e01944b280df06d20d8c023875304020ed413488a7107900b60ae86330f2e1e6404c81cb103620640ad80db03d62f940d5802d136e035411b806686bb01141ed82eb86c60d84613829080cb160c2ea8477117a303c543821f05d601c4273401b8036036c190800500c209dc1918065016d0cfe1148bc680cb03c465384210b8900ee2c785cb215a221200dc321000a01840ae815502b601944b9801b00761454317864507521ed40378177041a0cfa15ec159076500ee002801b022601944b9832100c205740aa82bd007608341ae8999189e291442f806f0d060e861d487b486bb206c3c7859d08a23ccc037833f948a3ee451042bd90362064190800500c205740aa85010a1e1424289859d133231546278c03136e1af434183a90f6a01bc0048a45175e1dbc1f7897705160f7c1d5403b92e60574106881b02b61e8c0bb89e513d2279c0e481ed130a286c50f899d1c8e167403384530055004e4b9881b02ba056c1928329002605dc50d899d2809006e0328973103600140ae815502b61e3c41a87990f2e190c01d838700360c9c1948d87141a281c508899d189e391ca028ebf0026115c1ff8436803720d408d815d0c8625cc190806102aa02dc15e806f0012083400d8feb02da0ed44b0401b92e6083419682390036291215ec3450de63e34a8c8d3d04422d0419f8f548077046c4b9806104b21f1c0048bab0de600ec405406584ee00140ae8065064602dc091810f02b6055400389cf136e165441a84d10c5e206c40c832100c21e3c1c3832d065e07ac0d5859d01961144a468c0f158651742c780c9029a20942ee816d03c20d6c03782bd10d617441d084832312037a15ecc0f0b1e2b0ca2e812326ce01cc15e867f0d5a1af42608a64857b21dc2e883a10fce325a0f5c799133226744a58a0d22922e2c4ac88e3010907868dc81eb22d10196002806102260514032827682ef017c4f54145864602da03dc8b50111006e40d8a1b143226747028c930b3e1674661883d086216ea00cc4d705f9001603d83230009004e1a0815b10ba3afc65c885f03da018c3e883950d0622bc472859b047603641e5814502ee2542002c78f02aa) (q (ReplayFast.packedGroup 6 0x43044bb815302ef2b0c45a80b703ae13920a9c123013243044bb858315ae17740e58633067a054c10180b7011205dc1da81fa82ef0d8c1b382270319054e3f487e710d2054c019405d90f624e413f8e50801b0554013806f0dd2006c4b98123000a01843c780db0aee0174089887b127239440c584d30bba25dc60b8d95001a05b202ec013003625cc013805d016e055400d89730246009c009800500c21e640ae80db0c5e15dc03786e902b61e3c47b895d09de246c49b83d1171605dc113872d03231144a61417781b618bc2bb815b02da08e40c884c707f622ec172833880bb048c06d815500de1ba41e684ee804f001403086f3003625cc3c7805d1f1a0d6c3f087251e6a05dc2a4802682ef2ec4407826f112105c622189f280bb0014030801b12e61e3c021c3450de63e341ad87e10e4a08841268f3509ee4af44078027897a3d5200dc00500c21e3c02e801b016e010c01382211f19010e002805d003602dc03080430f1e42bc0a0c6f31f0e1c92013c00500ba43d4030401b80ba001403086f302aa004c00d8043028225dc013857513fa2e7208ec2dd096e14748414091867a00cc9bb92a70579009e03086f302ba009c34189fd07522e72013c16d01b605740b88999136a241c4948177143628647d088f512b61bc43b080270a2a191408e402780c205b437980db02ba362c308809907520b244fe80df012250142ce8ed50b3e1af42578027004a12b451a417782e224a448389b5133201840b686f301b6056c42d885f0f8e1d6c5d58c350e8e037c0488231280a0474a6186bd095a082a08ec15b0c8604740bb4171989e37e43ad885a8283010c02d409180c21e3c2808c588087017400280610f1e0d1405b86f302b6010c0488747046209bc1838f53022502461878061068a02dc397885702b61f1c401820d10ba286c510892d11521ebc2128e550225010e3c7800500c2006c02e814110ae004c0b887c70436205408d8f5304020244030878f068a02dc42b820d10ba36ac50d8231125a0d241da83b712ee371419e849f0085086e03088010fc60d1405b86f310ae056c3938f5504020834560918d022505c6379880f0e4a0c3479a41418de61f94124831b0e96203c186872480bb006c06d885700260014030815d02aa056c3c7806f001205c40a0805d03da044c08d87990f2e190c10f82e10636205410d855d076a38dc41e868714220e54724421f82ba036c42b800902aa01bc030814103da044c14d864302360bec18e82af043e0ed411b429b805a018210fc857043e08de1068fea843f075c19a8dc48437205417d880d06160c141d783ab02a220846b689fa83db0ea43748169005a05cc33f82f11d420c6c50c89dd03c207b424d844f109201cc112829b129107b6429828507be135c55e85190ede0cf4407828b06160eca0f0c48102b2214c37b952f07bd05ce016817302a2056437b8abd0e4a27ec29382fc82e712dc16e849b089e2af427d949700e6151c18e909c80bb0014009801b02e20504004806f01b605544bb82550dd2215c030815d02b61e3c0b98baf106a286c50c8a211f4223d44a189dd115201741da83b7058e0eec42980b70936113c1138073129205dc1458f9880bb101c2bd839107260a4c15d829513a6225c48f89e511ce0c5c3d1842900ba070c0a141738226190c12c414182aa01bc0a080da82e300240378013008b05b442b820d008905a68f0884f089e0f7a08fc0b921dd011611c8daa805b1be463240238dee11c4392401b800a0554009801b004600b403780091b3e28844548a1f143227744a18a1b1c12011404c40658b063d6a022c06110ae05740ad878f041a01144bb933502da2f2c05b8ccb2102368c5a783b7098e30bc75e80b3047e10941c887650bf205dc18b80df0a1e247c55a88bb0d0e1512022c857041a1ba4089806102ba056c3c78045016e2d3c6178bd302ee05b42808f9907be0a2c429837b193100b601180990036044c00280610f1e1bcc01689c507be1c9442985a7291500b6016879f0de61e3c032866f0ce227ec39280530b6216ac08f909880cb00b43c78853182e3d4c249807e805b03c40b840238036044c0028061002605740aa878f004602dc022821f12ee00b403789c527d500b61fb81cb28ae29141dd8a1f005a391c714402382ba215c0b98023041a3b6a011c01b022605a44bb8155000a0184032815d0396056c3c781e103d6143c0118c9908e615d4341920300121bcca458e0c82e705a44bb8155000a018400d815d0396056c3c7895312ae24b472383fd02e638a40f041738396515c03785830d561ed20b4c155000a018400d811302ba072c009878f20620fdc1db8951129e515c4a18c4f00de160c1c886f3138a1d7c3928d3d10c611c427d82a680cb0014009801b00ca02dc28a815d0396044c030815b0f1e07840b48177058a333c74141698c5a05740e5815510ae05a4429817307be271410d4173816e25dc81883f712a2250c0ea40658a2a044c030815d008a25dc1fb802d02d205d480f402d82b600b41638176805b0fdc0ad8177091e0aec891401b800a018442b801302ba05540ad878f106a1e643cb811b003618b441b86330c9222cc45788cb00ca072c0b980b7005a086a0b9c15d03960e9c42b815502e6032c2dc847701be07b41a482011f1a086e11b806e83db) (ReplayFast.packedGroup 6 0x3e341b3806f0012032c7f5815307a2206c5c582cf1b55009e3c7800500360274101822f0246044c19a820d02aa25cc00980db02b6009c2ba841d0f6a12dc17e806f148a286464991491716274c0ed8abd02b1009e3c7800500360274101822f066a00ac01380cb06ce0cdc1148215052100ae0aa878f000a006c04e820302261e641178123066a08344b983870026036c0ad83b5223e15bc09281291e66303c296802b00de00241e284591e3e3fac0ac832d0c9a0ecc25b8b8b197624441708296825311d428d846f025246b40ac4129866a048c1d9828505ea207c1e28cbb04424a2a092d11f0ade048c4b9828b073e00ac28d828505ea207c1e28433084608840fb82a480570554799852d00de002426b86e9271a2912013c78f000a006c04e8203022608bc091820d02aa25cc00980db02b607c432689d903fe0a2c0138f33181e01bc00483c50dd23c7c522802b143210bc4ee81250ede135c142402782aa048c0ff8335041a086c09289b1195e49dc65d8026824b0cd41d2815102b2055c37c8221066e4d74756829f054a0d84094812500e615a421186d48437048c4b9815b085e1bdc2218441087e00ac68d82851e3e0c040ab849700dd07fe19a8123041a25cc0ad83ab20760ec493b81ff02b210bc0158f1f00de3ccc21f854c83e31e3c002801b013a080c11783350246054c0f883ab20760ec493b81ff042b05440ac807308b215bc237852c83e3054c3c7800500360274101822f066a0a2c10a8f8d1e6607c414881512326056210ac09d0246044c106815512e6004c06d815b0429054e3c78005003602741018113024608bc19a820d02aa25cc00980db02b6054c11482df1f1a0a2c10ac06f00121ba478f8a451fd60cb41978a1b14320f444ce89dd1716168c3b78979111e137485842038826340a04ec01b013a044c882800482a70b2c18c8dc4813b02744b9801301b618e40aa80a70aee006c1c3815b0f1e08340a980090eba3ccc2288203171605ae8a483d1141a3e5c4ce816b0b45080e3e88a6d15a21a348894153841a25cc31c87990aee056c3c781531fd6217403783d1143628647998b8b133a38244ad8cd908a2238c2d180af12b2390a0a9c9730f32056c1068feb10ba0f4450c8b8b11c613d204ec01b03ce001204bc4471ed5006e00d80b712ee0fc400980db02aa027411781130e0e02e44a88a190406048c2bb80b9126e1e6438383b707e2056c840823106b601bc11586e9047e50b4275892901b2054c04b42038226056c4b9816f148a24b43d7409d800a1e3c444809d0826213204ec977003602dc1db83f104ee004c06d815502b61e3c2bb8203013a01bc37482ab04fa261c27588f5006237f44e78929019603644a280fd048208fc71381d50722080416281370ebe082c3c98711004a22bc39a848b1175082e030802d0e4e207c41086f70191027610182550026036c2bb8977003602dc1db83f104ee00140aa815b0e5e48d44b9820b1e4e50b447a8dfd143224a44a28e2707220b1439987930139082e4bb801b016e0edc1f8827702aa09cc3b18f53072208041c189448407004c06d857712ee006c05b83b707e209dc0aa816d03ba07ec0378f530402389c49489410d2a50b20fdc6e91b2907760b680db0aee25dc1db806104e63c9200dc00500363e54117409d87260e4409e813b0ebe0a4c45788650d1622ea00dc97707e209dc00980db000a05540ad878f013a3e34037801b0dd205b468d8f95005a1cb440f88210dee044c22883bd03ba048c44185f30c7215dc226827d11ea19fc4cc894510e621bc2d1839311de0fb20eec113077a055403786e907e225cc0048a451ae613bc50c862d128610741c98161826e12da04ec22702da0884114827712ee004c06d800502aa1e3c00d86f30a823ccc08989fd215e0ef43da83c5214e18e41868b41110613bc3ad825880370fc4037822b0dd2365470485771436048c5228972802700143c7801b02c2004c3798f8d0046546411080890f41004e0b0801b000a1e3c009832104ee027411482212332174c897844a813b03540de911f07ae0f6433284791df22bec04e401382aa01bc0b0878f000a006c6df81130f2e1e6400980df02b607ec4bb83bd0406346c5e58227004600b44b2805103ba02a4105823105060c743d0420b87e21ba44e189371276250c5f4839307221d7c149873d0912121c21e420387e201bc0b6822b0ea608e449b89cd12864ac20fdc06f01be03540b687530472079c037815512e6083400489cc83bb0fc411f82950722251470489c282c305543c78005003636fc08987970f321c1c0ad80b703ae0c8c0ee89730246220c0f3897707ce0fc405c893703f6025c1008f8d00de08ac4e1816d047e0acc10a85ad00e623fc0b088b683f725dc0ad892912820e4c1c8813b0ec60a544ec8a3f04f9077619187990e0e056c3c783fd060e2abc560816f040207747048f8d00de515c5e9816b02a7085447e89d8804f39ec17a401b800a1e3c00d4013800a1e3c009801b9b7e08ba009c09f000b006c4b98005001a004c013878f02a505de9218471215e160c2ec9243225a149c27392cb02fe088407041538b06048c0ae806100ba044c31981530bf217640bb826b004600b4a2e9329058505de2ec858315ae05dc19e945d24c2329a0a9c12302ba017408986330132))) (q (q (ReplayFast.packedGroup 6 0x21ec73887e119c625345dc831b29d102f61048a3f1132248c4668d5703922c9a007c00f0485028e1ca86c50d8618d444a82c280574774000c9730b0603bc07b81150b2a057405180010baa045405b80ef12ee0edc1fb84730b6a032c015867f06a900ae23988bd08d217542da82c9067612dc09b9283017a19dc0a58ccb0e060a8401540ef8b0625cc000811501ee01840ae833b0baa0f7c07780650d06258c3d3806f03ba214c0af81df143628645108e0911520ad4370815d0d06175405b815b041a0c8c7f390cf098e415411f816d147e069c4918a8f0131077e42f885b07de1f1c45040ef800203dc0ae811504e603bc3418d25143628844968e0911521a0c0aa8005016e056c1068b4f064631f47f390cf00d603f42bf8c3f00de002411f895914dd03be2ea811508e603bc45e82df0b6903be2f781df0b6a0f7c07782ce822302043eb406588e61e9c429830b07bd00062c18973000201942ca811501ee0574051c68312ee0fdc05b83b71a4a0c346a08a1b1432288463e8e09090a22a405580dd1d7a028a032c11508e60b8433f80011dde41d405b8977076e2fb40888a1b013224b4758807e800325cc08a8065058a018415d85d9021e03dc0ae80b701be1e9c10691530646148c50c8231000214041ef81dd10a60a8c15782f511da0bfc181874f00dd0c0e7b68e1d02da08044a44001816e454c51088a9169e0c8c50d892d00d6056c2ca8001115e1b7c0d88a71252608f418180a8858b019408a80f70b2a037c030800502aa09cc0ae82c5021e02dc10691530646286c50e8a21125a22a4035800108be136c2b186310a2d0b1603282bb81ee057408a80b701be02640e5868302b608348a9832318fa04040888a1b143e28841e4892d1c12391c4548e1b0e4610ac75a88ba80fb17242e5849f00fa51720d7d2130ba101964b980f7022a11cc170844905e20b1433f883502b6037c05b8061000a0554139815d0626286c50f877711b6391c03282bb0131019608a80b708e601fc03280ef08a20b3c38d83b507be084428081ae857716540e586c3063204640658d090b720aec22882110e350c6625884af1ac50c4e106885e858b11cc15482c50f4e0f748f142bb8d7e143415d42e185c212dc17e85d9203a319c8ae430d84ae12ac494430b87ba0a1414fc29f02ae43da182c5b918ce0a1217dc5830ff50bd663391350f150b9620e82e1874e351417e42dfa03a0b5207bc5830ba603da0c3c3a7030e05f416a85b885930e9c16485b485ab0a1474284b685a734dc2e342cf998e214a165ccc71a050b261d381b308da16ca163c367043a0d9c111827a854f298c2dc42618dd601ca103c58304c1045608a83c70f862b8491b87a702ba25cc15380f1249618b42398c990ce2212462891530d0605b450d8a191c12256c103897704561bec3ec91a70f0a0b340de850b18ce490a103c33505460e1497a8137040e472a153d237041a25cc08a8ae102ba1e9c04c81cb054e18b435a8472854f160c68193eb10a609dc4bb83b5091e25444a78943189e0e4c8a9813707ba0a1208ac115246e25ca08acf9502ba0a9c239915314361ddc64c83e10f8609cc002815500c20b1c921924908a205b46b1871b0eaa080406f811522dd0b1e0ae82a708e6454c50f8e470d0618b47098098854f0b243e1924b0b0605741fe8155058e217c8a98a45054e12dc03780c1187e172c63384ff0b710b261fe867f10be05743e182c7a3d628844548a1b0eee00140aa80610b06492c04c81cb084e0ed44298ee1198e201c16a80f306fe30d42dc80df00de11443a78d62858b43dc8e540dd815e0372161c68512a909e61fc882884cb391491c87f7177107760398c990b6a061c42940f58baa160c7ef847706be2f7c3ff826506f218b4002877d022633fc37b8fe307124c6403985cb0ada202433f827929a2203c3e388671c6625ca009c01300de31a43df866b111203d43798d3481eb03d4009806f0826199c63487bf11120b0c06d857704ee1d641398df9125223d44ef8977000a056c7cf81dd0f8e30a40c7812083bb1efc444880d063a077207acc690f7e22248d040138f921ba4209866701b615dc63482b50c5a1d64002815b058a23d44a289df0ed2436c270910512ee0fdc00982950d1a03d2162cc690f7e22248d08c6912ee0c94161cd17016d0af613b88f48577194444e89ac85670fcc17e40f592ee0554002876b05261da40ad812109be03d41dd8e9f00a90abe36f81b10f0d0a9631c89ee853f054414d8ef302b10a6e1f287010f090a4620687d5048220aa135c7711742370a131c6ff1cd10936410870102b20ec2124cea50e6e1cd41208ab4846f177c352858f024a2df2117cec50c92098a0fbc6fb0fda07da10ac2150f09087e2a585491ca5086e3c29293042b0f74039416182c23562101c14b096d07fe3fb947283ef0fcc3c241f18de634f20a9c07302a212da094cf9d01de1e82092c5df0fd502761ee82fc80571f1c8d3402782b212da00dc30d1e65004e2bb83f710ca28644ad839b09f10046208841900e50016013809d024608340aa89730036004c06d8005002244140894011816e0c8c0ad87990f2e075c0b78307155e24b47d0801101b22a82013c09d024608340aa89730036004c06d800502b61e3c19a8203045e044c013862d0822106488f80730452) (ReplayFast.packedGroup 6 0x3d4c0f986f30f6e0bf416e849b089e031c4fd8140817733841d04045808a09cc000801302ba036c03080638c5e15dc4b9868302b6083442f8f211436286450f899d1532256c723859f11ce40844cd8178808b25cc031800900de018413981550026000400680bb0002036c2bd881b12e6004c0ae815b041a01940228cfb1436286450f8a210eee38244ee8e471152436c08c810f01da02dc6d19081098e08fc35b88cf124204140e1814a81db15ec0ad834101da25dc147829512da1adc60c871b13161d3c231859704da00a208cc81b02b602640e58dab098e052c11f86b7124102ee4b98063001209cc05d80b712e6500403240bb8002004c4b9800d02aa09cc031806f001225cc030800100ca33ec50d8a1902da23d44ee832104ee436c1ed80ed05160ec40a88c2705960b1c116406384e605540098001001a081c05d800b816e036c40d857512e601840ae815b041a002c42f8a1b143e28843bb899d125a391c454812100d6018c04c803501be09147c1871b115e08244e94063925a05740ad81cb030606b4391400b841a036c2bd881b0aea01844b9815d0cfe1a1c344800b021e00d4122806304121c6c4e08c4f1766268403240638af615e40ad86b700aa233c03181051436382425f400b81b6002c04688d701fa2ecc6d140bb8002036c10385750e5e01841398155002600344b980bb188225dc10682151a4a286c50f8a210eee236c7048e471152046401a80df048a076438d816d04020ddc10b86fd093e30d438f8c2905e204242e84119903605740ad80990396060c1b6848f08561b0c28685990b2e0b0408c8d6313ae097418c8756842b08342ba800101b6310440d897300c2004c0ae815b0cfe085449b8a1900ca018c3e386b7052a08cc0b68c35215e132c04687dd06ee038c1228217253608041da871b19520e4210ac67f0aea000406d8c4100c233244ee8215006a037c12281d90e3605b41008377042e127c61a8a9b0ba1085e85780e306c90856009867f0aea000404684cb018242bc16e8c3509ae43aa103c06104e60554009800101b6057410a8013000209cc10389731a4a02ec15e8a1a840f004c030827302aa000406d815d040e085605b8973041a0c8c4ae8df912a228644cc892900d63c6411d4207802625cc0aa806104e6000406d815d02b6081c05d8a19041a09dc4bb80631bf223d44cc89451e3213f4160828f0721081e05d827712b907b64c6806683bf1b8c36285370f2a369438b40ed866a0f6c1bb929b23fe0d84076844f288907564ad859f02f240820b4c081072a249c0a540bb8752310405d83db198e0544763413f889e0272090d4552809025e1c0803280cb083442e4031a3c205a424d86da805715dc31d93d88027222410680130f4e00ac4268097082500ae7ca80b706461d6400080db00c2081c03786e1220a25dc1db81df0aee23d440e81e5006230444c3894518da09040ea83911b1204fc082900b122e234a009c97311120554009902d04e625cc0aa8005041a000406d815b220a25dc13b80650aee25746fc881d11ea24dc494891d13be3e5405b83b71f3e4a940158fd7024204fc3e789a0812f3e543d38889220a1bd461d884d012e305c0f68c68840f1e9c3ec86fb0f0e025e4448969095219b2032c8891f2a104c1d4841d00ca12dc10a8097040e172210acc170f79081e4dd85d083db0b6429a878b137e130a0efc889082625a20eec157086612da0d9c68b0a7218420b8c3a9083a17220a5c42b057e109a09ec3a904bd00de24c94610d4a00da08accc918aa25741a38c1a81ef15dc7a440a98f660852032c41d082601761d482fc804f0f14013400181ee000402e800100ca02a43d686f519e102a600080650f3e01bc4b98115016e03dc002815500121ba40548977064a0fdc6658baf14de286c00188f509ae085c43c8c1f0c1e06ca054c00100ca04543db817080cb25cc07b815d022a02dc00080a90f5a1bd40328977064a0edc1fb813d18f628644a1839105161e2c29a80230e4a11e4261413d822a02dc0328977076e0c9407b800101521bd43d6897308e60e9c09e9019182e0a9c238814b02da01bc1fb822b008a069e49b87c7128647ba0a5c6f50f5a27ec7e8802d029e504c25b9121240a0bc2032c0f7000202a437a87ad12e6057408a80b7029601bc0328323188e05b47e88725044a11e464c84d880cb0e9c03240a992e6045405b800502aa02a44bb832507ee069c0378009175e1ba46658a6f143623d409b84d70aea183c2398284834f02a44bb8973022a000407b81a702ba1a0c37980b70f6e27147a982011a7a15cc1fb83b7064a0d248fc8929061e313c855880e834f04f400040a992e6055406f814b015201bc08a81a7016d02a64b980f70002052c004800502aa01bc374815d01be1edc0ee853d143227743b48115016e008c01680a912e614f451088a914363824496815b041a42045a78323047e01ac4ac41dd800201bc0048155022a02dc0f681a7956605b20bec911115d05c667885f91fc620841af833b17be282c3a4415f864e222a0a5c0010f6e008c4e283df067a214c0af90f4827b1edc7a989c50de611cc1d3885318e20b640c3817d03ba26bc3ec84b70b820dac3a5402b827a50aa000c001005603dc08a887b1aee09fc60b8dd71cae160c10385b50b72175489a817081df)) (q (ReplayFast.packedGroup 6 0x361d482fd096e096c96d4001801a004c00a81230002394449c818b0146004c00a80b70646048c00f8155001a24e43168e51076a1edc00080db18d20b647a9808300dd028e26988a5182d020e2bb86e9298620742288c6d298e1cb2035c68503261afa015c035103e2afa00bc70109060b6a006c01702ba018400080db0026005405b81230106007c0068155015a24dc4db806f0c5e15dc1a986e102b60c8c26388f1103a00aca6189e118da118c3e5806b0a6e028a056c013003e05540418015016e048c000806f06460aaa041c0130246005c0ae800101b618bc2bb8061002a02dc43d88470fc239c4809867f19ae026404189b70d7a1574009887b1ce214cc4a640838246057462a8bd501be473440f8034805703641e59056802f004c00f8013024605541398005002a02dc191800101b615dc030815b002e01bc1558df911ee23c449b89991252246c4f084c7005603dc3e5806b115e22544ea88bb04f2066408181a106da186411f895880d708441e48e26802f48d400940158026007c00b806f0026048c00a897704ee000406d806b10fa0574317857702aa1ba40fd94c302da11443db8dda802f004c035887d002d01ae009801f00c201ac03786e10026048c00080db1f2a05743178577000a05541a980df002a25dc13b808b04fa23c4a618999136a278422d859f13361f2c065887b23d6020c2f1804d06ee401c84c408382b60264067893303c901ae009801f1f2a0574030800101b6004c091800504e621ec52f88471ce206e4077808302da154c5fb80de80b71a041614031866a063417540178f6e010a00ac8a5002700540098001002e056c0ae897301b602dc341862f22a615dc1918cd718fa433c50c852303d2256c3089021087602cc0cc889911a6041200bc01700b61bd400a801300020d04689815d12e6036c106816d0d0618bc8a985771436286450f8e0912b6391c308818309ae425c3ec90f7045600c202dc015002e1e9c0098001015a016c0ae897301b60184341862f18f615dc790806b143102b60ae897301b6018405b91530d0618bc2bb8a19219e01ae4ad86df0362408c308405b802a004c000834102ba25cc06d820d12ee1a0c317857722a60f6c19a8a19143e256c7238613030604dc65589b1083600c60c78a1b1c12267450c8577032a167c0bc80af13e1005600b80310dea1e9c0098001015a042c05b897312ee0edc02d802d1e3a3f4439283c51afe0804112846b13f636240a78929018e313c00a40458fb248fa018c0610002036c4b980170f4e1d641068031016e0c8c02280ad12ee0edc42f813914362864510828b125a250c45482af1c4e3c3c0358d5905ee3eca056c0170f4e03b400b87a7053e0f7c7fb83c5016a02b465d82a9049a4a12056c3df075e0a8c05d8852808b00c405b8323041a018400080db12e6004c0ae815b002e19fc3438689008a0ea4056806f0dc202d44bb8281076e04644a2895314360e442128baf05de0adc23390ca816b1e9c14f83df018e0b7415183e5161902b600b87a700261f6437d80ad12c61e1c3c289772242000c38f8263101e0c7415640458cfe0ea409f403192e6005c022897700c200c403786e104ee083400080db002605740ad8759016a217c7908a1b1432287c51085790af638244a18e4711524b9474c84c720da08fc44b88e7122a09c4800838f053102d64b98017008a25dc030803100de1b8413b8341041a000406d801302ba056c3d387590cfe1a1c34483a9027e4fac316849b00e60ad408c894512a626e450d80b502421f545d741218dc222ec4aa88c711ca244c4578463298615ec53481431e960e6449b900b1992315438d89a7283e38a208cce0911ea29a497240ed889e0f74185867b0789031e09f84b70177126c03940b583920eec21340ad802e1e9c3ec86fb0f0a0f7414d829f201208f410d833d07be0eb465d849b004d02a6343868902d101163d3829f07b6340c86e849b089e4f82018c0170f4e004c3ec86fb03ee425c14d878707ba42bc82393eb0936128c24a80a904360a84166829d082e0d9c01980e3263203e40dd40178026000400680db02ba01143db80170aee18bc4b9868302aa056c106885f016a286c50c8a1f08a226744ad89dd19b2391c799859f20420e6c308899b00de00240568ac909be1384374876b11260a344aa4017808a1edc3838013041a06b450d8a19125a38244a1801712ee09dc01880b700060edc9528e9b06920d2c09b80fd0402032c105403192e6000406d81ad1436005c13b8977008a28844548e0914320834009815d0f6e00c40b680bb045500c612a8345044e346c03780090dbe20844ae8119088a45ea00bc04512e606b450d8e09125a267450c820d0002036c3db801301da02dc7f383231b4603f4018816d047201bc7a98121040225747138017069a15d40f580990196126c7de80c7211204aa076c045035a287c723801302ba1edc19a8d0302e618b404c835d1c26063433f80ec835b25cc02280651a4a002433f80c682f315dc62a81d482e71edc681849b089e01cc11484452151050648f814a818f0ea43db8f33074207c473d80c68243205c3db8f531e66080422890671bca1672018c03107521edc0b9802d05e2078409088531362126c227882113f504861da88491c4e0b547ac40ed8f6e05cc01683c4818f) (ReplayFast.packedGroup 6 0x165400f800504e60c8c3ef8ed3142615fc2be88a903ae2f3467c820f042202f2040c0810236044c0eb897300c2002c04380dd1432324c050883a81bb002c030897302360204043897302ba3afc08d811303ae02dc0508bad141a284c4968e0911523494343820d04ae019419180af1db62682050c78f000a258c06e40878226075c0ae80b702b616540378751010e286c50c8a21125a324c454905f0ee23b1441d811f113a1c4449088cd06920d446ab83291f8d021e0ae8ebf00de45fc3a8874f0dc2044c0eb80b70b2a02a40438bad141a1ddc0508155001214f45228c07180a0ffc23289550e36244c1088209052d028605b815d015225dc2c1816d1a4a19fc341810b020612dc16e849d07ca3b2c039833d20e60c741f78e631019021e05489770b06044c0ad80050e22021c33f8683020612dc31680a08103046c08981d712e6057405b8081028628640b441439926050c0a2815482d3057408d808112e602dc030811300160514002815504e62eb470c8a131152349433f8e4501be09ac106823a828b044c0ad8bbb04620c1a06ec7d90df6099a054cebf0226056c19280b9175e0fdc5f6893712a2150c8178767015e2682040c11303ae25cc05b8061001616540378081070e02a40028155001205145d686a91c32301c6028a0d140e08247028c4f22b6141475040a98226075c05b815b0b2a02a450d8a19144224b47048c931152417c3b88ec5113a233410682571db60372054c58312e6044c8bf8ebf015241bc5d686a9141a284c1088e051152456c45d891f062e083486840a992e6044c0ad879d0f36021c33f86830216040c25b82dd0c5a12741f28d8700e60cf45068a1320e6381445483ef22b603b405440878f361e743c78ebf22fe4c5442d8087072a25543e388af023e08bc509855d1152204208fd05f0ee23b1444a4081816e044c4bb80810f92047a0b2ca6d1da222ea000c00102ed054600084e6809300040244145800206920a1c001050d04fe0008258827b0004948411b8002046a089c0010225048600087c481f73a847368a1920e24d62040c0010dc202dc089815b12ee0c9405c83c3139e286457c915b081622fc040895511962464090813d107603ec3548a0d140e402c47a894125fe0594a1f413d87860c943ce81391d8a192450390c519f225040b291468243000408980b712ee0f0c0ad8121027220ec07d86a9141a03341088777073904e63ce87f882430f0c192864901a6431208ac3a7080a0bf2085c4a10f520c2a083c7c71811041634d8e4481b3220c17d40d79766313c1ab40d187fa1eba053c78f014e01f637d80638fb2017e3c38a7b101a0be418f40378b8e391424c8c3f08ba13a417840258bce15c47f78359006e30fc89d8c288017000408980db004a02dc024800504e6002c09183230549002e000802502ba044c05b80db0c86361c5038c4f009225cc005800900c9002e000802502ba044c05b80db0c86361c506899d009209cc0aa800500be030c005859c80bf00040ae811301b6190c6c38a0d133a28c404c804904e601840ae803500c60ea2012c06100fa01bc06d80b70216037c0618323004a00040898123003e15dc31c800506a50096000806f0e9e1b84089815b0d6625cc02f857b0af200940688209112e035c10881210c9622ca06bc3d50c9a396a068cf8f1835009600086b302b6044c4b9805f0af215ec3a78599156e035c06c879d0f36225401288cf087208fc49b916306da067c082405f8e9e1b8408a94cb020e37e48328fe512de273c32589c10f3a034451d8c1b0412017a085c06100fa036c05b810b0002007c19180050226048c31c85770ae201bc3708107027a035c09c80990ea217d40b6804d0322135209ec0010646048c2bb8e0f022504e6091857700de1b840688d4f1511042e0a2807d00c2036c085800100de25cc37080db016e044c0ad8139155e00042bb897302261acc2cc8d87141a281c1068e09189e103c2638ad88273000405b81131bf2281c49481d710761c441a4410b92e601bc0308145021504862bd89d3005222bc2d28c5d27b5042e00080b70226042c00081130dc204d405b811902b6075c090857b0af222cc44b84390412273c50c834915f224b454241358c960702090c6e112ba37e447a89cf14322704503816f15f24f6c515411987aa193406c90c482171e741e982110d51041e1ea864d01b2415a02fc05f115e264c447856708aa121c259410382a23b2c14f40bb875210742ed85710daa074c25b407d81b602dc05d80c701860c8c03e40ed800225cc089815b020501f600085df022601f40b6810701da00fc13980cf0c72315a03ec001018e037c2ef80b700c2044c0858575102e15dc701841d078601f44bb410b8eaa042c1078a4d02421b9c37281188243353c7c04119804a1e6c7a180568217083c3ce83d314b1040e1068ac481df220c3f0801f0bea15c4299881310161a7c16b8d670da503b63ec86cf04c608da067c41d0752172a063cedf006a30a412540bb800202d409180b7003e079c08980db013200144bb863901ae0f0c71a8840816b000404c80db016e044c4b9815b0b5d02ce20e813c815b1f3c26f8cd127961da202dc57d0afe224c4b8895900b604d2051c90b04d100561d482f10029020e2c18d371049005615984b702ae00ca009c0c105b9)))) (q (q (ReplayFast.packedGroup 6 0x31c086827a816f160c01a403780060e9c2e38035006e02da021c0030f1e0d140218883099102a608d905b178d004e00183a9083a0e848e280a9215e17441f280128153000c1d491c50bbe05c2022c0bd0abe0dac022401b8c7e18f445780a9003500ce0018ecb0fb21bec38f8d3d04c630d487880330b1e039c09940c9882e000c3ec86fb07520b4461a871f04c6484c85782f1227612d42e581bb019212dc09386d101f1031600183a90fb21bec54f8c350e1502fe24c83590b1e479a05ec0030de6546205cc14f05a902de0c6837c816b0cac786836f020224ca057c3f517f902ae001877d12ca0d7a054c333111d027e20c8eca813b000c111821923320982036c54305d20efa034c0030b06174c20285b3265a107408a80bb18cd01661a0800280a7190c0ae401b8c7a18fc4578a7512224c7a005c3a9083a00440058152801b3aac39f8b4c80170ea404e40038016003437980030fc2007c0028155016e0c8c0918abf1a7a014c00d81e710ea027c56781b518ed006e04c80df0226075c0ad815d00362eb45e6863303961bc43778a1301a6033467c86b9111e22a42b18da5115d014e005800d0de634f400187e11e6a00fc02c8c7710ea014c5674059821e002c006800306b608c408981d7003e00140aa80b70646056c0918bad179a2834704805921020dc406d819f0156180c1528fa10fe6233a006c0030016048c05b801f064600140aa806f0dd2003400d81e700d2027a00dc0990226075c0ad815d133e13bc5e686330396284450980db0196034c67c8f971c8e22a41af842d1b4a037c1738e730d7e158c0d1400d8006044c0eb801f000a055405b83230246006c0f38977001a02e41f88639126e368c6da80da8037000c00f815500de1ba408981d7000a02dc1918123001605742778bcd0c66036c06585830bb201fc2db847908e20544036907b02fe006c006408f91061f8423088ab10dd01a606c800280b3002c00187e11e6a00fc61a86f3157e160c2ec8059011e07fc6b5818501ca04aa00dc33d15ae240a006c1131082281c4a08a0f13c225dc0ad806f0dd21f2c13e82b10afe15f42018893052a0e5c307876c8007002c001800d00d2006c02980b4813f02dc054897680a71a7404786f3018e177c0e78109046e173c927809b00a607bc096923f22da062405e86d68037002c0f886f3185200cc92c9377175630d438f92bd00161bcc00d87b908f63d5a00dc00b0036203a034c6f30b06174c3f580690d3a172c0d4913b18c21bcc7c6809f22cd01a60f8937721ea07c49bb8c290ba61fac2c186f3017e03143d090850b961b1c5d8400d801a000c0058113016e25cc0eb80af0dea01bc0ad8113019e01a406d40cf82b6044c2e98641061205b4332866913f502be037815b0226055400280090dd22eb45078a0713c2313c86d87cb0ed228a47508a4505da138430088bf02be276a054c0db02262aac04c409f8cd2304a034c57707450036001800b001a02444b980690132000c08980b712ee02e449b815b013e174c54680da813f40440674069801a002c379806900050246379841d075234f404f89fd0122055c0ee811d08321f643d2821a81231bcc2768090813f027c3798d3d07521074059871f0066055c0ee82dd083200449558cff2a71027e1d484050ba6522c2d940698752177c7db8023807e033a006c11303ae01bc4b980b7001a000c359800b083a0ea40118155000a00243748bad0032283c4a88a1913c203fc42e885b0ed20ffc03440199926277441c87690c5a0062011c7a502061bd420e83a9096e0b74316841900220f9410d82a3067a1f1c2ab83b3076a0fbc7f58112801b25cc00680030d6602dc03780db004625da034c53b077d008e08980b9143225441e1832502b6046454683f7175e03fc2138cb90faa0732006c0030016101404f83a70ba6421420e800d004601a45248128801b10142e9841d001901a667f818122cd008e20285d3083a0e9c8ea800c8007044c05b897302ba000c3198068800705744b980b702b6044c011872f00161c1c00180db0c86361c5068a13125a22a406840038016008c0578003015225da057c3a70016271437989fb093a34f438f82f1040600ca054c3a716ed008e0118113010f25cc0ae80db0c860124016c0050012083469640238016044c0ad80b712e601bc011864102d9008e0ae8973010e25dc08d8973022603d4011800500122eb45038c4f00c9008e3d28e59004611e40164087822602e450c80a881031274039402d867a160c37a87a504ce27ec01690f7029a03a45cc400f893a1284039400b801e020444180870226003c05b8081001602e449b8db51d35021e2ee8976801f003c04080b70016056c0898973041a0c8c0a2816f000a09cc47a8bad0aea324c2e9817a801f01bc0078973016e0184089815b064608341838ac10e621c4479e885c801f044c0eb897301021acc05b806102b6002c2ca80870e5e08340768323060e2abc0b78ac10eee382410480af028a00140aa82730e2a0d0c54a8951086a003a05ec8010da902c638084c2810f01bc0898061016e075c040800b12e6044c0ad820d01da0c8c1488307155e0e8c560823f01620844043857d147e223c491831721a22544649883b19461e6c45740878ba61014184408182ba044c04081230c6602dc030815b0016) (q (ReplayFast.packedGroup 6 0x56c31c85770dc204d400b868d117e255444a9149012b2a645064017822618e46929059143628643c78e0509e608f439c881f002d022e010805d803601bc03086e112e6083400c405982da0454030897300de03940788583034a4824332810d029a04a467d91750f8e002468585570f1249dc05840078226056c010810f0036045403780610dc225cc12a807501b6083400c805d0d1a1a2c02c808b000e055450c8a4480b3044c06d80610dc2037c061874f052222fc4aa88fd00b24d0439f405982b6044c3ce813922920f4450684ef0eee0cb402c8c1a8117039c08a80750bbe15c44fc804d027a13540ab84911d960fa4071813080bb056c08980db021e2cfc6924019822601bc20e83a9001605540028009148a006450c40218226006c08a806112e6057401086330d06037402480f1034a04840698527023e054497c81288043006c030897300de00840b6808b00920172045c16d00de020402ec00919f50086089815d003604544b9820d01a6036c0248643000a0024696401b8226006c0b6805d013201844b9806f03f20084359897707ee0ef4115808b126e3824649894312a6286c4868d59015e181c56c405d80360084359897700c225cc087811300de05b40fc83f7077a08ac67d89371c121f4c4a1895302c6356200dc113012a25dc03c806f00c2006c04c80d100421acc4b983f7077a10741d480b50176037c3a7829100ba18b409f8f970fa606fc1df405d8752107402e8581096d02ee2b880bb0c5a004409f87ab063a37b2068c11301b625cc4bb83bd0dc213bc31c85771f120ccc198813f1ea228343e987d50d1a267465e8054812b044c00d80db00421acc4bb83bd00de018437089730bbe09dc27783a9083a025406f874f052202d4068862d027e24343e98a07077e25040ce8d5881a3177c02e825b02e102d60898977077a34947a88a190c5a250c0b040958ae227e402684d5087e01de1f48d5f05f9006e0ad811301a225dc03c802100ee02643ac897307ee0ef403780610dc2174c2c181771d9609dc00d80df0e9e0a4404a860d0d1a1a2c4aa81390c7e07147cb409582b601bc030874f12e625dc1fb86e11a4a09d471f8a1b0afe15f470480b48037056c089827712e625dc1fb83bd0ae2025415a831d101e1f1c09f8d331b56286411f89431ec6006a068c97700f2008403b84050ba6042a03bc0f100ee01d42f5812b241205e42db8989032100860ad811312ee01e44b983f7077a01bc03086e102ba0124010816d0ea24fc40fc80d101323e2c94681cb12a625447cb877719264f9453e40d192ee044c0b681a5045618b499f4079822625cc0028009207900864b9815d00c201e4089815b013225dc1fb827722d646bc0108953129e14543ce86491c12313c44a84c7033501e6089897712e605741ba8113030a0e9c4bb8973034a0484316807918ce04fc7a888210f8e19fc06840f393a2216a06ec11312e605540048e308073047c039818d0071035637b8df080c703cc0c08cff02e5017e37981a30f4a002c08d8062802b1e9437a908b0346040c005805f002a0bc416e851d023d02962c185d302ee037204ec0ed01aa16b467f80f3025101ee2c185d302ee05fc03d80ff01b9002e005810d022a040c0f1800a804f0ea420e805d03ba02946148263004d00f62c185d30fd605dc025809d048e1bfc1318d6b007a0a0c352919910062014369400f8b0604540cb800303261bf40ac800e821702ec17240818b0604540858103023e26c40b48015054602020cfc1a1033e01cc15182f481c3038400041498e1a22fa03fc0f100fe160c0cc886c801f052400783a70609065e08a83a71049038e33d80e28107065c09440038106000a018c0310005035606a80028353376c00141a5a496000a000c0010005012e025800280f301e400141a39a26000a0d0c6eb0005067e4218002833325d40014197888a000a0cacbcb0005064e6208002832330ac001418b84f6000a0c4c337000506162628002807300e4001407580ea000a0c1c253000501de03b800283032594001417f8e12000a0bdcce100050226044800281c7038c0014179a15e000a0bbce91000505ce76c800282df46b40014169a1ba000a0afc3450005055e4d2800282a713c4001414fa2d2000a0a6d11b000505261c28002828b2f940014143a59e000a09ec1d1000504ce2048002825b3efc001412ba65a000a094d2bf0005049e0de80028243490c001411fa23e000a079c0f3000503c6078800280b30164109411d86c6000a08cc3650005045619a8002821b0f5c00140ff8452000a07cc221000503d6111800281db089c00140e98432000a073c3770005017e00183a902360cd437a81032116017c2ab82f10f020b72070c0030bbe03c49218583025211e49d040418006010419a86f504a6059c0738d7f1be24b3c87b807302920382073c0030f4a1bd48458253227103960018405074e4cb2038c00301e20e9c2f794390b6e1274250846900e64afc10e81590709017620e805c807f000c1e28335186a00fc071807080f701ec00140dd8b06174c7ce4033800630d413190af01c600cc09e929a80670374409880b063a00cc09040dd843e15ca01fc109007e51746148a9281a706dc00140d185ba0bf40bf8ef0819f011c0cb82f315b1033600185e70ae23fbc85782d3004a) (ReplayFast.packedGroup 6 0x9f45034009800e0364000c11302b6001c091815d0c6601bc00f81550dd2001400080db001a15dc5068a0f1422284c4ce8e0513c2391c45487cb00120a94196832f003605b400b8015013200c40e5838d076a047c362842d0a020c5429b401782b61ba43a9918924fa266c55a4015800e048c00f8155000a0574000800901b6005403780df002e178c33f803b0df203e46bf80828037044c0038123003e0554002815d000200240068a0d133a036c00a863301da3d7c0d58451019606a43dc81288003044c003801502460574319801f000a01bc2c18001013200644bb8115013a053c0b6818d030208e408c811d06be08041da80df10821d4c02380a3141900661dc8112802b044c0ad801b000e007c002806f00c2057400a80db1596048c2bb81550c6620e450789e10f9628347028777140e005c342801902da1d441f5927d02922b1a00dc11302b6001c00f800500de01840ae801501b62b2c09185770c6620e45088e47141a26740aa86e90132072c02b8a9903d900660898007003e0014037806102ba005406d8acb01be048c0aa80170cfe00242ee85e301ce013401d801d01d211fc144815710062f846cd40178226056c37482a5065e0cb42bb86331072283c4f087cb1422391c503894b141a38147f8839b09c2224c4b38a81091a1f34120873c802b044c0038123003e0554002815d0012045403786331072283c4f087cb141a38143bb8061002e05b43a883eb047249f45638201040a4de42288127086204841da8099002a072c2bf8f9707f6015200bc11302b6001c091801f02aa00140ae8009022a01bc3198839141e27843e58a111c8e28347028e090eee01840698099002a206c2bf857d002e037c3a78e7300d62b1c49984a726f1005e08980070246007c0aa800502ba002408a80d30c6620e45068e0900de005440d84c70afa15fc04c8a0f13c2018462686ed002e19fc305810710ed005e089815b189a1bb40e58115194e0014091806f02aa18cc41c8a0f13c21f2c5088e47140e3ba42ae837f0e0a076c0fe889300aa0ecc13c8101026e230200ac11302ba02640e58123001201bc3198839141e27843e58a111c8e2834702877700c21ba447a832d065e005406f874f0d7e49f4563868508aa015200ac1130132160c08a81230c6620e450789e1094a175462686ed002a19fc2e5887701821f1c82983b2802b044c0ad8633107228447238ff11dd2136c270824f0ac90026089815b00de18cc41c8a0f13c21f2c503894b12821ba44bb827704fa0ef41f8922f072204ec14782950526016a003c113002a002406d863912e600b4089815b002e005400480db0c7215dc00d800712e601bc37a87a50346422c0b68251041a050c11c801901be1d4c01087850f8e43dc6d5885d031e20641978a1b1c0a0922010c11300de05b406f875304721bd406d825b25561cac10080210132063402382691212241c0a28bb32a1500862c786a50bbe173c084809728b90066003801b0f4a068c37a80170ae235fc06a8183008200e200bc113010e0026089800712e6005400b8005001241040ae801b013a0454052810d01fe049a00bc06f0036001c04e816d0dea1e9467880df0ea600544b980e102ce06340a1807b02ba005c3418c470f8e206407940178236107a00ac113000e25cc03783a9003600540aa800500121ba400b80db041a34b400c8052802f25cc00383a900360054004815500de02740b680651436381400b8e88803725dc03c811312e625dc1fb83bd000e01bc37a87a5034605b413b822b0472069c6d540178ea602ac06f40078226056c03780610dc225cc0038099004200a40b6875127e207e400b80db0aee18e409a801b07fa08e402e8895115e255415c81011c9d006e82287d314362864702895b03661cd200bc06112e601bc014816d002e001c00d81150ba6160c0bb8cfb0f8e002477980590316022438092928053044c0ad8021002e001c00d806f00c21b844b98029041a02040aa8005001229146968a6f1436286431f860511ea324c66c832f22c22562040c12d00b100a6089815b01320184370897301b615dc31c820d00521a34345805d01021f54696885d0f3a1e6c50d8a9911650206089815b0c7201742bb88bf12aa04e404a873e80bb051c0894029822618e42bb8d2520b2286c50c879d133a23d464982f7065a45240148f5e80b3174c2c1919902ee16cc76580730a3619ec0cf402180ba005e0898007013225cc0ae80170c66280a00bc113000e026400b816d00c225cc03781f927e21d440ae801b070e0084089815b00de0184370897302aa0014004805908020c443448d2d02ea03ec323817c80b3044c4b98009000a055403780610dc201643ef80dd141a283c343877713c22554563876912be42c202cc11302b6192432388b7112a24644aa868701f5005e0898007013205740e58973002e18cc35a401784aa001c04c815d0396006c03780610dc2083400b80218102012200bc11302b625cc0378155000a0024a2b8a451a5a05d41e78a191442191c45b89dd1152249c3b5842b05c6052a003c15b0226006c03780610dc225cc01085df000e05b43a893f103f2016406d8135011615dc31c820d047233ec3e380090fa6005c06180af0d1a25540b58894815f044c4b98d251436286470484f306e603f40fa40178226))) (q (q (ReplayFast.packedGroup 5 0x55400287df141a28443bb88db1c8e0ea400780990396384c362867f011a03f400a80df0632045a00ac11302ba000400181230092036c32187df140e313c5088e470752003c04c81cb0d8a15744b98e130d0e19fc4828a131152055424c8015009e27f403b84ce802b25cc12a820d00ca05943e88140801f044c00180490246036c0ae86430fbe281c6278a0d0eee00140aa811b12e6018400083a9006a037c03281d90f8e05b4131803f0065002600087d90df60ea420e85d10e9a030418084b7013e1e1a003c1791049000e0018001017a02940008003000e160c0bd87b4800f044c0008003000e048c021815d0c66065404e8099003225da003c11302ba000c00080bd0f3e1bcc4b9800722a62864905878f02be02a2003c0010006271405e807300c60e9c24e85b908e2001c05c81870311001e000800300be0112001c0010006007437f8179194d000e00480010fc2001c00181050ba631dc43a94ab0095000e089800701d6002400f800502aa0004091809900c2057431990c103963aac4bb8a0d142204543bb88db1c8e3abc001818b04ca037c73986bf063219fc08b89f701fa06ba004c113002e076c00e820d000e006c0078009022a25cc03080010b06174c06680151472037c0b6818d02aa00141398755015a04cc50c8fc100ca3494514881b065e1f4433f80550b92138422a84831ac623ac4e4401781d6003c00380010ba60334025849f002e1a746ad401b80d2003a00bc49f29521732007c113001225cc000815d023602848ab8037001d00264b98977001209dc08983f7077a00042c185d3019a3f0464989431b4e1ca448683910f1e1f64316828b005d00560008007004a174c3f5805102f200f2004c11302ba25dc4b980070132000486091af018a0012003c007022a000405b81a50242329c29386fd08f9001e0038001001203bc2f5869b0b06069409085c90cca36f2004c113000e007c0028155024601840008235141a1ddc004816d016e048406f8451038d002600380010fc223140c285d9186a012a003c1130012001c0b680610002160c05b812100fe066406f8451141a055400287552191002600485eb12e625dc13b811307ee160c0d28c4b1f810026089800712e600040ae811b001218cc34190590f1e01f4002400980120004038800e8013044c0ae897312ee0dd4089800712e625dc08d8001074e029c6d38a070bb2035a003c001000e01d40928178800f001c08a80d2800f044c0c2815d000225dc1de80071432324c3948c490189001e4b9811b0002263c01940018226001c000888300de007c0aa86e9000a048c2ee8977077a002406d883b0aee) (ReplayFast.packedGroup 4 0x1c0018049000a036c0ae86431072281c62789730de6337c004c7c700c9001e089800301b6001c2bb800b0012007c0f380168013044c10689730016000c06d80070c7200040069059107234b433f8a0d0f8e3dec4ce8008801b044c0ad8001041a25cc00180db000e18e4030872f0f1e00143c8879d0f361bec3ec8963001a030c345868d1ebe26644ce8c4f1766252c506885d121a452408888af11c61e1426b80851d81003608980db1a4a13cc50c400b8226056c003800301b601240028639107228344ce81ab0196018407b8a1311522844723877702ba455c4b9800b01be05542bb80010e5e00ac55f809910421bfc0e5838d1c26062c033868104aa26340ef897b0ead002e08980db02ba00346768bd48013030c7af40078006000400a8099001e1acc091897300c2036c05980df041a002c0b68755000e055400281d9138227244e58c4f11be243c03280cf1a49001e00083a90df6002424f80068017044c00a8123041a003c00080b300a20264359897300160554002801912ee009c31680110fbe34b407a831d141a281c3e882831c12313c56c8231025d0066089812312e648bc6b08f6f207a0674036400b8246000400580c8802f09cc4bb8277211e1ca200ac00f0002177c0118170801f044c030800301b600040ae80490c86)) (q (ReplayFast.packedGroup 2 0x1600486b30002001c048801312ee001400c400b8012000400386f30ae2031c2ed8499017e4842004c0010012001c3f080030de62afc61a816f02f243d2004c1130006012400280db02ba190c41c8a07189e25cc0048001000e046c00186f30016024c0f88f55247e3cd440987fd04de026a005c1130002) (ReplayFast.packedGroup 1 0x2001c3798009011e044c4b98001000e1bcc00180db001605bc2c7820d000a15dc31c8d3b10ba1f1c79a8c3502a5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h56 h58 h59 h61 h64 h91 h107 h116 h120 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2893 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3861,Z845,Z845⟩,(R u32 Z1544 32),Z2278⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3296,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z999 u116 116),Z3957,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1745,Z2384⟩,⟨⟨(R u27 Z480 27),Z3498,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1148 71),Z4040,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1905,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z670 70),Z3670,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1423 u91 91) u96 96),(R Z4155 u60 60),(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,(R Z2086 u43 43),Z2742⟩⟩,⟨⟨⟨Z35,(R u121 Z2943 121),Z35,Z35⟩,⟨Z880,Z3886,Z880,Z880⟩,(R u32 Z1601 32),Z2317⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3331,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z3977,Z1037,Z1037⟩,(R u107 Z1789 107),Z2418⟩,⟨⟨Z562,Z3546,Z562,Z562⟩,⟨Z1216,Z4061,Z1216,Z1216⟩,(R u70 Z1944 70),Z2577⟩,⟨⟨(R u7 Z704 7),Z3713,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1465,(R (R Z2141 u44 44) u58 58),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z916 27),Z3916,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1673 65),Z2340⟩,⟨⟨(R u65 Z403 65),Z3386,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1073 6),Z3999,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1829,(R Z2459 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3589,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1269,Z4107,Z1269,Z1269⟩,(R u7 Z1977 7),Z2633⟩,⟨⟨Z746,Z3775,Z746,Z746⟩,Z1487,(R u107 Z2201 107),Z2796⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3235 u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z964,Z3936,Z964,Z964⟩,Z1707,Z2363⟩,⟨⟨Z448,Z3439,Z448,Z448⟩,⟨Z1110,Z4018,Z1110,Z1110⟩,Z1869,(R u57 Z2490 57)⟩,⟨⟨Z633,Z3632,Z633,Z633⟩,⟨(R Z1317 u122 122),Z4135,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2016,Z2706⟩,⟨⟨(R u1 Z800 1),Z3806,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1525,(R u107 Z2257 107),(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2900 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3874,Z854,Z854⟩,Z1549,Z2285⟩,⟨⟨(R u71 Z308 71),(R u120 Z3304 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1003 u116 116),Z3963,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1752,Z2392⟩,⟨⟨(R u107 Z507 107),Z3509,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1155 71),(R Z4045 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),Z2547⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1434,Z4160,Z1434,Z1434⟩,(R u121 Z2100 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3900,Z889,Z889⟩,(R (R u32 Z1611 32) u64 64),(R Z2327 u125 125)⟩,⟨⟨Z368,Z3339,Z368,Z368⟩,⟨Z1045,Z3981,Z1045,Z1045⟩,Z1803,Z2422⟩,⟨⟨Z569,Z3563,Z569,Z569⟩,⟨(R u57 Z1226 57),Z4081,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1950 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3737,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1475,Z2150,(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z163,Z3200,Z163,Z163⟩,⟨Z931,Z3922,Z931,Z931⟩,(R u65 Z1682 65),Z2345⟩,⟨⟨Z417,Z3413,Z417,Z417⟩,⟨Z1079,Z4003,Z1079,Z1079⟩,Z1838,Z2464⟩,⟨⟨Z609,Z3595,Z609,Z609⟩,⟨(R (R Z1291 u28 28) u58 58),Z4112,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z1991 71),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u32 Z755 32),Z3782,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1492 32),(R (R u107 Z2217 107) u123 123),Z2817⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3246,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z975 u28 28),Z3941,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1721,Z2368⟩,⟨⟨Z454,Z3446,Z454,Z454⟩,⟨(R u7 Z1120 7),Z4024,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1881,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z642 6),Z3645,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z4140,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u120 Z2040 120),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z808 1),Z3816,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1530 u96 96),Z2261,(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2909 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3878,Z863,Z863⟩,Z1575,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3318,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1017,Z3967,Z1017,Z1017⟩,(R u107 Z1774 107),(R u107 Z2409 107)⟩,⟨⟨Z528,Z3517,Z528,Z528⟩,⟨Z1164,Z4051,Z1164,Z1164⟩,(R u6 Z1923 6),Z2554⟩,⟨⟨(R u7 Z688 7),Z3694,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1450 u61 61),Z4167,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 Z2107 121),Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3103 u116 116) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3904,Z898,Z898⟩,(R u1 Z1644 1),Z2331⟩,⟨⟨(R u1 Z377 1),Z3373,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z3987,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1818,Z2432⟩,⟨⟨Z577,Z3569,Z577,Z577⟩,⟨(R u57 Z1234 57),Z4085,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1962 7),Z2601⟩,⟨⟨(R u71 Z726 71),Z3756,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1479 u125 125),Z2161,Z2786⟩⟩,⟨⟨⟨Z189,(R (R Z3207 u122 122) u125 125),Z189,Z189⟩,⟨(R Z949 u91 91),Z3926,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1693,Z2354⟩,⟨⟨Z431,Z3425,Z431,Z431⟩,⟨(R u70 Z1093 70),(R Z4009 u60 60),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1849 u116 116),Z2474⟩,⟨⟨Z616,Z3615,Z616,Z616⟩,⟨(R (R Z1295 u28 28) u58 58),Z4117,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u71 Z1999 71),Z2651⟩,⟨⟨Z778,Z3787,Z778,Z778⟩,(R u32 Z1497 32),(R (R u107 Z2222 107) u123 123),Z2821⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3259 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z3945,Z979,Z979⟩,Z1727,Z2374⟩,⟨⟨Z463,Z3465,Z463,Z463⟩,⟨(R u7 Z1127 7),(R Z4029 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1889,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z650 6),Z3654,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4145,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R u120 Z2054 120),Z2727⟩,⟨⟨(R u65 Z824 65),Z3830,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R u27 Z1535 27) 32),Z2265,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2927 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3882,Z873,Z873⟩,(R (R Z1583 u91 91) u96 96),(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3323,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),(R Z3973 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u107 Z1780 107),(R u107 Z2413 107)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3524,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u120 Z1193 120),Z4056,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1935 70),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3707,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u61 61),Z2124,Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z907 27),Z3908,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1656 1),Z2335⟩,⟨⟨(R u1 Z386 1),Z3380,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),Z3993,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1824 u44 44),Z2444⟩,⟨⟨Z583,Z3575,Z583,Z583⟩,⟨(R u121 Z1252 121),Z4102,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1971 7),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3760,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1483 32),(R Z2168 u122 122),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3231,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z3930,Z954,Z954⟩,Z1699,Z2359⟩,⟨⟨Z440,Z3433,Z440,Z440⟩,⟨(R u70 Z1100 70),Z4013,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1854,Z2485⟩,⟨⟨Z625,Z3619,Z625,Z625⟩,⟨Z1306,Z4122,Z1306,Z1306⟩,(R u71 Z2004 71),Z2700⟩,⟨⟨(R Z791 u96 96),Z3795,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1513,(R u107 Z2253 107),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3291,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z989,Z3951,Z989,Z989⟩,Z1736,Z2379⟩,⟨⟨Z471,Z3488,Z471,Z471⟩,⟨(R u71 Z1139 71),Z4034,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1900 u69 69),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z661 70),Z3661,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1416,(R Z4150 u60 60),Z1416,Z1416⟩,(R u57 Z2072 57),Z2733⟩,⟨⟨(R u65 Z832 65),Z3839,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 (R u27 Z1539 27) 32),Z2269,Z2858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2894 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z847,Z3866,Z847,Z847⟩,(R u27 Z1545 27),Z2280⟩,⟨⟨(R u71 Z301 71),(R u120 Z3298 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1000 u116 116),Z3958,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1746,Z2385⟩,⟨⟨(R u27 Z486 27),Z3500,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1150 71),Z4041,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1909 6),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z673 70),Z3675,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1424 u91 91) u96 96),Z4156,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,(R u121 (R u107 Z2093 107) 121),Z2745⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3896,Z882,Z882⟩,(R u32 (R Z1608 u28 28) 32),(R Z2323 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3333,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z3978,Z1039,Z1039⟩,Z1795,(R u107 Z2419 107)⟩,⟨⟨Z563,Z3547,Z563,Z563⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4062,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1946 70),Z2586⟩,⟨⟨(R u7 Z706 7),Z3715,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,(R Z2142 u58 58),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3184 u58 58) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3917,Z921,Z921⟩,(R u65 Z1675 65),Z2341⟩,⟨⟨(R u65 Z405 65),Z3388,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z4000,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1830,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3591,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1274,Z4108,Z1274,Z1274⟩,(R u7 Z1978 7),Z2639⟩,⟨⟨(R u32 Z749 32),Z3776,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1488,(R u107 Z2203 107),Z2797⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3236 u59 59) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z970,Z3937,Z970,Z970⟩,Z1710,Z2365⟩,⟨⟨Z450,Z3441,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4020,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1874 u5 5),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z635 6),Z3633,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1318 u122 122),(R Z4137 u60 60),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2022,Z2707⟩,⟨⟨(R u1 Z802 1),Z3809,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1526,(R u107 Z2258 107),(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 (R Z2906 u116 116) 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3875,Z856,Z856⟩,Z1550,Z2287⟩,⟨⟨(R u71 Z309 71),(R u120 Z3307 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z3964,Z1004,Z1004⟩,Z1758,Z2396⟩,⟨⟨(R u107 Z513 107),Z3510,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1156 71),Z4046,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),Z2548⟩,⟨⟨(R u70 Z679 70),Z3690,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1436,Z4161,Z1436,Z1436⟩,(R u121 (R u107 Z2102 107) 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3901,Z892,Z892⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2328 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3341,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z3982,Z1048,Z1048⟩,Z1806,Z2424⟩,⟨⟨Z574,Z3564,Z574,Z574⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4082,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1951 70),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3739,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),Z2154,(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z164,Z3204,Z164,Z164⟩,⟨Z937,Z3923,Z937,Z937⟩,(R u65 Z1684 65),Z2346⟩,⟨⟨Z421,Z3415,Z421,Z421⟩,⟨(R u70 Z1086 70),Z4004,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1846 u116 116),Z2467⟩,⟨⟨Z610,Z3596,Z610,Z610⟩,⟨(R (R Z1292 u28 28) u58 58),Z4114,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z1993 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u32 Z758 32),Z3783,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1493 32),(R (R u107 Z2219 107) u123 123),Z2818⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3247,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z976 u28 28),Z3942,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1722,Z2369⟩,⟨⟨Z457,Z3452,Z457,Z457⟩,⟨(R u7 Z1122 7),Z4025,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1883,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z644 6),Z3651,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u27 Z1343 27) u28 28),Z4141,(R (R u27 Z1343 27) u28 28),(R (R u27 Z1343 27) u28 28)⟩,(R u120 Z2043 120),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3817,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1531 u96 96),Z2262,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 (R Z2910 u116 116) 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3879,Z866,Z866⟩,Z1576,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3319,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3968,Z1019,Z1019⟩,Z1775,Z2410⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3519,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u32 Z1168 32),Z4052,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1924 6),Z2560⟩,⟨⟨(R u7 Z691 7),Z3696,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),(R u121 Z2109 121),Z2759⟩⟩,⟨⟨⟨Z88,(R (R Z3104 u116 116) u122 122),Z88,Z88⟩,⟨(R u27 Z900 27),Z3905,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1647 1),Z2332⟩,⟨⟨(R u1 Z379 1),Z3375,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z3988,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1820 u44 44),Z2435⟩,⟨⟨Z578,Z3570,Z578,Z578⟩,⟨(R u57 Z1235 57),(R Z4087 u60 60),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1965 7),Z2607⟩,⟨⟨(R u71 Z727 71),Z3757,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1480 u125 125),(R Z2164 u122 122),Z2787⟩⟩,⟨⟨⟨Z190,(R (R Z3209 u122 122) u125 125),Z190,Z190⟩,⟨(R Z950 u91 91),Z3927,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1695,Z2356⟩,⟨⟨Z433,Z3427,Z433,Z433⟩,⟨(R u70 Z1095 70),(R Z4010 u60 60),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1850 u116 116),Z2482⟩,⟨⟨Z618,Z3616,Z618,Z618⟩,⟨Z1296,Z4118,Z1296,Z1296⟩,(R u71 Z2000 71),Z2657⟩,⟨⟨(R Z786 u96 96),Z3789,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1499,(R u107 Z2250 107),Z2823⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z3946,Z982,Z982⟩,Z1730,Z2376⟩,⟨⟨Z466,Z3472,Z466,Z466⟩,⟨(R u7 Z1129 7),Z4030,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1890,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z651 6),Z3656,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4146,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,Z2059,Z2729⟩,⟨⟨(R u65 Z826 65),Z3833,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1536 32),Z2266,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2928 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3883,Z875,Z875⟩,(R (R Z1585 u91 91) u96 96),Z2304⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3325,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,(R Z3974 u60 60),Z1032,Z1032⟩,(R u107 Z1783 107),(R u107 Z2414 107)⟩,⟨⟨Z556,Z3534,Z556,Z556⟩,⟨(R u120 Z1196 120),Z4057,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1938 70),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3708,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1456,Z2126,Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z909 27),Z3911,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u1 Z1659 1),Z2336⟩,⟨⟨(R u65 Z396 65),Z3382,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z3994,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1825 u44 44),Z2450⟩,⟨⟨Z590,Z3577,Z590,Z590⟩,⟨(R u121 Z1260 121),Z4104,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1973 7),(R Z2619 u59 59)⟩,⟨⟨Z735,Z3762,Z735,Z735⟩,(R u32 Z1484 32),(R Z2169 u122 122),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z955,(R Z3933 u60 60),Z955,Z955⟩,Z1701,Z2360⟩,⟨⟨Z442,Z3434,Z442,Z442⟩,⟨(R u70 Z1102 70),Z4014,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1860,Z2486⟩,⟨⟨(R Z627 u69 69),Z3620,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,Z4132,Z1307,Z1307⟩,Z2005,Z2701⟩,⟨⟨Z792,Z3801,Z792,Z792⟩,Z1514,(R u107 Z2254 107),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u120 Z3292 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z991,Z3952,Z991,Z991⟩,Z1741,Z2380⟩,⟨⟨Z472,Z3489,Z472,Z472⟩,⟨(R u71 Z1142 71),Z4036,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1901 u69 69),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z664 70),Z3663,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1417,Z4151,Z1417,Z1417⟩,(R u57 Z2074 57),Z2736⟩,⟨⟨(R u65 Z835 65),Z3840,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 (R u27 Z1540 27) 32),Z2275,(R u120 Z2887 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2895 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3868,Z849,Z849⟩,(R u27 Z1546 27),Z2281⟩,⟨⟨(R u71 Z302 71),(R u120 Z3301 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1001 u116 116),Z3961,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1747,Z2386⟩,⟨⟨(R Z496 u43 43),Z3505,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1152 71),Z4042,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),Z2537⟩,⟨⟨(R u70 Z674 70),Z3677,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1426 u91 91) u96 96),Z4157,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,(R u121 Z2096 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3897,Z884,Z884⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2325 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3335,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z3979,Z1041,Z1041⟩,Z1799,(R u107 Z2420 107)⟩,⟨⟨Z565,Z3548,Z565,Z565⟩,⟨(R u57 Z1223 57),Z4078,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1947 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z709,Z3733,Z709,Z709⟩,Z1468,(R (R Z2143 u44 44) u58 58),(R u120 Z2780 120)⟩⟩,⟨⟨⟨Z141,Z3198,Z141,Z141⟩,⟨Z925,Z3918,Z925,Z925⟩,(R u65 Z1676 65),Z2342⟩,⟨⟨(R u65 Z408 65),Z3390,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),Z4001,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1832,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z606 u5 5),Z3593,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1275,(R Z4110 u60 60),Z1275,Z1275⟩,Z1979,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u32 Z751 32),Z3778,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1490,(R u107 Z2209 107),Z2804⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3237 u59 59) u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z972 u28 28),Z3938,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1715,Z2366⟩,⟨⟨Z451,Z3443,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4021,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1875 u5 5),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z638 6),Z3641,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1319 u122 122),Z4138,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z2034 u56 56),Z2710⟩,⟨⟨(R u1 Z804 1),Z3810,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1528 u96 96),(R u107 Z2259 107),(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 (R Z2907 u116 116) 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3876,Z858,Z858⟩,(R u27 Z1552 27),Z2289⟩,⟨⟨(R u71 Z310 71),(R Z3313 u96 96),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1008,Z3965,Z1008,Z1008⟩,(R Z1768 u43 43),Z2398⟩,⟨⟨(R Z521 u91 91),Z3512,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1158,Z4047,Z1158,Z1158⟩,(R u6 Z1920 6),Z2551⟩,⟨⟨Z682,Z3691,Z682,Z682⟩,⟨Z1445,(R Z4165 u60 60),Z1445,Z1445⟩,(R u121 (R u107 Z2104 107) 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3101 u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3902,Z894,Z894⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2329⟩,⟨⟨(R u1 Z373 1),Z3352,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z3983,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1811,(R u107 Z2425 107)⟩,⟨⟨Z575,Z3566,Z575,Z575⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4083,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1952,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3746,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1477 u125 125),Z2156,Z2784⟩⟩,⟨⟨⟨Z187,(R (R Z3205 u122 122) u125 125),Z187,Z187⟩,⟨(R Z945 u91 91),Z3924,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1685 65),Z2348⟩,⟨⟨Z424,Z3417,Z424,Z424⟩,⟨(R u70 Z1089 70),Z4005,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1847,Z2472⟩,⟨⟨Z612,Z3613,Z612,Z612⟩,⟨(R (R Z1293 u28 28) u58 58),Z4115,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z1994 71),(R Z2646 u123 123)⟩,⟨⟨Z761,Z3784,Z761,Z761⟩,(R u32 Z1494 32),(R (R u107 Z2220 107) u123 123),Z2819⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3257,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z977 u28 28),Z3943,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1724,Z2371⟩,⟨⟨Z459,Z3458,Z459,Z459⟩,⟨(R u7 Z1124 7),Z4026,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1884,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z647 6),Z3652,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4142,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,(R u120 Z2049 120),(R Z2725 u61 61)⟩,⟨⟨Z814,Z3823,Z814,Z814⟩,(R Z1533 u96 96),Z2263,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 (R Z2911 u116 116) 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3880,Z868,Z868⟩,(R (R Z1581 u91 91) u96 96),(R Z2300 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3320,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z3969,Z1022,Z1022⟩,(R u107 Z1777 107),Z2411⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3521,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u32 Z1174 32),Z4054,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1925 6),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3701,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1452 u61 61),Z2117,Z2760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3158,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z903 27),Z3906,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1649 1),Z2333⟩,⟨⟨(R u1 Z383 1),Z3376,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z3991,Z1057,Z1057⟩,(R Z1821 u44 44),Z2437⟩,⟨⟨Z579,Z3572,Z579,Z579⟩,⟨(R u121 Z1249 121),Z4088,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1967 7),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3758,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R Z2166 u122 122),Z2788⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3210 u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3928,Z951,Z951⟩,Z1696,Z2357⟩,⟨⟨Z434,Z3428,Z434,Z434⟩,⟨(R u70 Z1097 70),Z4011,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1851 u116 116),Z2483⟩,⟨⟨Z619,Z3617,Z619,Z619⟩,⟨Z1297,(R Z4120 u60 60),Z1297,Z1297⟩,(R u71 Z2002 71),Z2663⟩,⟨⟨(R Z789 u96 96),Z3792,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1500,(R u107 Z2251 107),Z2824⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3261 u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z985,Z3947,Z985,Z985⟩,Z1731,Z2377⟩,⟨⟨Z468,Z3481,Z468,Z468⟩,⟨(R u7 Z1130 7),Z4031,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1892,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z653 6),Z3658,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4147,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2064,Z2730⟩,⟨⟨(R u65 Z828 65),Z3835,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1537 32),Z2267,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3884,Z876,Z876⟩,(R u32 Z1589 32),Z2306⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3327,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z3975,Z1034,Z1034⟩,Z1784,(R u107 Z2415 107)⟩,⟨⟨Z559,Z3536,Z559,Z559⟩,⟨(R u120 Z1202 120),Z4058,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1940 70),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3710,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,(R (R Z2138 u44 44) u58 58),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z3912,Z911,Z911⟩,Z1661,Z2337⟩,⟨⟨(R u65 Z399 65),Z3384,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z3997,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1826,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z596,Z3578,Z596,Z596⟩,⟨(R u121 Z1261 121),Z4105,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1974 7),(R Z2620 u59 59)⟩,⟨⟨Z739,Z3763,Z739,Z739⟩,(R u32 Z1485 32),(R u107 Z2197 107),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z957,(R Z3934 u60 60),Z957,Z957⟩,Z1704,Z2361⟩,⟨⟨Z443,Z3436,Z443,Z443⟩,⟨(R u70 Z1103 70),Z4015,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1864,Z2487⟩,⟨⟨(R Z628 u69 69),Z3625,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1309,Z4133,Z1309,Z1309⟩,Z2011,Z2703⟩,⟨⟨(R u1 Z795 1),Z3803,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R u107 Z2255 107),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3293,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z994,Z3955,Z994,Z994⟩,Z1742,Z2381⟩,⟨⟨Z474,Z3491,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4037,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1902 u69 69),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z667 70),Z3665,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1421,Z4152,Z1421,Z1421⟩,(R u57 Z2081 57),Z2738⟩,⟨⟨(R u65 Z837 65),Z3841,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 (R u27 Z1541 27) 32),Z2276,(R u120 Z2888 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2899 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z850,Z3873,Z850,Z850⟩,(R u27 Z1547 27),Z2283⟩,⟨⟨(R u71 Z303 71),Z3302,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1002 u116 116),Z3962,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1749,Z2390⟩,⟨⟨(R u107 Z504 107),Z3508,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1153 71),Z4043,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1914 6),Z2541⟩,⟨⟨(R u70 Z676 70),Z3686,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1428,(R Z4159 u60 60),Z1428,Z1428⟩,(R u121 Z2098 121),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3097,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3898,Z886,Z886⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3337,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z3980,Z1043,Z1043⟩,Z1800,(R u107 Z2421 107)⟩,⟨⟨Z566,Z3550,Z566,Z566⟩,⟨(R u57 Z1225 57),Z4079,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1949 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3735,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1471,Z2148,(R u120 Z2781 120)⟩⟩,⟨⟨⟨Z161,Z3199,Z161,Z161⟩,⟨Z928,Z3921,Z928,Z928⟩,(R u65 Z1679 65),Z2343⟩,⟨⟨(R u65 Z411 65),Z3412,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),Z4002,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1836,Z2463⟩,⟨⟨Z607,Z3594,Z607,Z607⟩,⟨Z1277,Z4111,Z1277,Z1277⟩,(R u71 Z1988 71),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z752,Z3780,Z752,Z752⟩,Z1491,(R u107 Z2214 107),Z2806⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3245,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z973 u28 28),Z3940,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1716,Z2367⟩,⟨⟨Z453,Z3445,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4023,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1880,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z641 6),Z3644,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1320 u122 122),Z4139,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z2035 u56 56),Z2713⟩,⟨⟨(R u1 Z806 1),Z3813,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1529 u96 96),Z2260,(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 (R Z2908 u116 116) 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3877,Z860,Z860⟩,(R u27 Z1553 27),Z2294⟩,⟨⟨(R u71 Z311 71),Z3317,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z3966,Z1013,Z1013⟩,(R Z1772 u43 43),(R Z2404 u43 43)⟩,⟨⟨Z527,Z3515,Z527,Z527⟩,⟨Z1163,Z4049,Z1163,Z1163⟩,(R u6 Z1921 6),Z2553⟩,⟨⟨Z686,Z3692,Z686,Z686⟩,⟨Z1449,(R Z4166 u60 60),Z1449,Z1449⟩,(R u121 (R u107 Z2106 107) 121),Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3903,Z896,Z896⟩,Z1640,Z2330⟩,⟨⟨(R u1 Z376 1),Z3372,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z3984,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1812,(R u107 Z2427 107)⟩,⟨⟨Z576,Z3568,Z576,Z576⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4084,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1958,Z2594⟩,⟨⟨(R u71 Z723 71),Z3749,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),Z2158,Z2785⟩⟩,⟨⟨⟨Z188,(R (R Z3206 u122 122) u125 125),Z188,Z188⟩,⟨(R Z948 u91 91),Z3925,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1687,Z2351⟩,⟨⟨Z425,Z3424,Z425,Z425⟩,⟨(R u70 Z1091 70),Z4006,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1848 u116 116),Z2473⟩,⟨⟨Z613,Z3614,Z613,Z613⟩,⟨(R Z1294 u58 58),Z4116,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1997 71),Z2650⟩,⟨⟨Z772,Z3786,Z772,Z772⟩,(R u32 Z1496 32),(R (R u107 Z2221 107) u123 123),Z2820⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3258 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z3944,Z978,Z978⟩,Z1725,Z2372⟩,⟨⟨Z460,Z3460,Z460,Z460⟩,⟨(R u7 Z1126 7),Z4027,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1886,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z648 6),Z3653,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z4144 u60 60),(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u120 Z2051 120),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3824,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2264,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2926 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3881,Z872,Z872⟩,(R (R Z1582 u91 91) u96 96),(R Z2301 u61 61)⟩,⟨⟨Z315,Z3321,Z315,Z315⟩,⟨(R Z1025 u5 5),Z3970,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1778,Z2412⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3522,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R Z1186 u56 56),Z4055,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1926,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3706,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),Z2122,Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3178,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3907,Z905,Z905⟩,(R u1 Z1650 1),Z2334⟩,⟨⟨(R u1 Z385 1),Z3378,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1060 6),Z3992,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1823 u44 44),Z2439⟩,⟨⟨Z580,Z3574,Z580,Z580⟩,⟨(R u121 Z1251 121),Z4089,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1968 7),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3759,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1482 32),(R Z2167 u122 122),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3211,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3929,Z952,Z952⟩,Z1698,Z2358⟩,⟨⟨Z437,Z3432,Z437,Z437⟩,⟨(R u70 Z1099 70),Z4012,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1852,Z2484⟩,⟨⟨Z622,Z3618,Z622,Z622⟩,⟨Z1298,Z4121,Z1298,Z1298⟩,(R u71 Z2003 71),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨(R Z790 u96 96),Z3794,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1512,(R u107 Z2252 107),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3263 u123 123) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z988,Z3948,Z988,Z988⟩,Z1733,Z2378⟩,⟨⟨Z469,Z3486,Z469,Z469⟩,⟨Z1132,Z4032,Z1132,Z1132⟩,Z1895,(R u121 Z2522 121)⟩,⟨⟨Z656,Z3660,Z656,Z656⟩,⟨Z1415,Z4148,Z1415,Z1415⟩,(R u57 Z2070 57),Z2732⟩,⟨⟨(R u65 Z830 65),Z3837,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1538 32),Z2268,Z2850⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2942 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3885,Z878,Z878⟩,(R u32 Z1595 32),Z2311⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3328,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z3976,Z1035,Z1035⟩,(R u107 Z1786 107),Z2416⟩,⟨⟨Z561,Z3545,Z561,Z561⟩,⟨(R Z1210 u96 96),(R Z4060 u60 60),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1941 70),Z2573⟩,⟨⟨(R u7 Z703 7),Z3712,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R (R Z2140 u44 44) u58 58),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3182 u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z913 27),Z3915,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1670 65),Z2339⟩,⟨⟨(R u65 Z402 65),Z3385,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1071 6),Z3998,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1827,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z599,Z3579,Z599,Z599⟩,⟨(R Z1263 u91 91),Z4106,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1976 7),Z2632⟩,⟨⟨(R u32 Z745 32),Z3764,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1486,(R u107 Z2198 107),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z963,Z3935,Z963,Z963⟩,Z1705,Z2362⟩,⟨⟨Z446,Z3437,Z446,Z446⟩,⟨Z1105,Z4016,Z1105,Z1105⟩,Z1866,Z2488⟩,⟨⟨(R Z631 u69 69),Z3629,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,Z4134,Z1312,Z1312⟩,Z2013,Z2704⟩,⟨⟨(R u1 Z798 1),Z3805,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R u107 Z2256 107),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u120 Z3295 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z3956,Z998,Z998⟩,Z1744,Z2382⟩,⟨⟨(R u27 Z477 27),Z3495,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1146 71),Z4039,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1904 u69 69),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z668 70),Z3668,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1422 u91 91) u96 96),Z4153,(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,(R u57 Z2083 57),Z2739⟩,⟨⟨Z840,Z3854,Z840,Z840⟩,(R u32 Z1543 32),Z2277,(R u120 Z2889 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
