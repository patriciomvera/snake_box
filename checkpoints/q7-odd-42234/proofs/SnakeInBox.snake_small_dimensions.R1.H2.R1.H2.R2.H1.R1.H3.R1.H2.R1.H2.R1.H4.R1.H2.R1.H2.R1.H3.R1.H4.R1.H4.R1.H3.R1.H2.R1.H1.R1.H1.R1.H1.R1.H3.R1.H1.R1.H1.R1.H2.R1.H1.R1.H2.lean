import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2432700 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132506789388457) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 3342685) (lf 10805829789) (lf 10805829789)) (lf 101716973658265) (lf 14966972615)) (node (node (lf 385041) (lf 139104396091565) (lf 385041) (lf 385041)) (node (lf 96218610196643) (lf 10201653272) (lf 96218610196643) (lf 96218610196643)) (lf 1135011022429847708) (lf 119311441764505)) (node (node (lf 117110136316053) (lf 16712016057) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009387) (lf 102264782405656) (lf 4094009387) (lf 4094009387)) (lf 55531042086981) (lf 139103053717709)) (node (node (lf 87421711769747) (lf 3227925) (lf 87421711769747) (lf 87421711769747)) (node (lf 12282405043) (lf 138551887888456) (lf 12282405043) (lf 12282405043)) (lf 128106595131529) (lf 8634112179769926238370))) (node (node (node (lf 873787397950718084) (lf 61030211084363) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013838499) (lf 3342703) (lf 12013838499) (lf 12013838499)) (lf 279256166205636634) (lf 5704933443)) (node (node (lf 1695919) (lf 69826438291503) (lf 1695919) (lf 1695919)) (node (lf 26940786663461) (lf 14630838362) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672815) (lf 136903761928345)) (node (node (lf 84023517546408279781031942) (lf 69826438225983) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15906218149) (lf 117659019165736) (lf 15906218149) (lf 15906218149)) (lf 8412670170696942895236) (lf 14967070879)) (node (node (lf 2214830107) (lf 3195173) (lf 2214830107) (lf 2214830107)) (node (lf 32988906012692) (lf 139652339056726) (lf 32988906012692) (lf 32988906012692)) (lf 120410416455883) (lf 130307766132933))) (node (node (node (lf 1237127) (lf 131407411962059) (lf 1237127) (lf 1237127)) (node (lf 55528894341157) (lf 12080021509) (lf 55528894341157) (lf 55528894341157)) (lf 855787295844221082) (lf 414377900465750036)) (node (node (lf 1812127763) (lf 140203773485231) (lf 1812127763) (lf 1812127763)) (node (lf 128104447385737) (lf 11275477032) (lf 128104447385737) (lf 128104447385737)) (lf 4228358177) (lf 122610245001371)) (node (node (lf 1253401) (lf 2089201) (lf 1253401) (lf 1253401)) (node (lf 12819243183) (lf 128654940913716) (lf 12819243183) (lf 12819243183)) (lf 118210990497987) (lf 14967087265)) (node (node (lf 14832378013) (lf 3162419) (lf 14832378013) (lf 14832378013)) (node (lf 846776247694688404) (lf 138553901154406) (lf 846776247694688404) (lf 846776247694688404)) (lf 5436448837) (lf 495452590436827174))) (node (node (node (lf 368645) (lf 68726792429613) (lf 368645) (lf 368645)) (node (lf 8412490009117514285188) (lf 15435874309) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8389107765) (lf 51682885648454)) (node (node (lf 46732801122323) (lf 132507057856689) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204361732267) (lf 15302008932) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 12839492372788972978204)) (node (node (lf 101715094446217) (lf 3211529) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030833321) (lf 116560715481146) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453641) (lf 6778806339)) (node (node (lf 3468267126628559306774) (lf 3211591) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 101717107859607) (lf 5436465223) (lf 8781695141208057757862)))) (node (node (node (node (lf 548883) (lf 136905372803273) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 3277151) (lf 1335331) (lf 1335331)) (lf 833265998702641304) (lf 1712209)) (node (node (lf 647175) (lf 9298240007368016167084) (lf 647175) (lf 647175)) (node (lf 127005338443943) (lf 12080701492) (lf 127005338443943) (lf 127005338443943)) (lf 4228341791) (lf 136903762043081)) (node (node (lf 7822230220957683957892) (lf 2072701) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7315267629) (lf 119856968712216) (lf 7315267629) (lf 7315267629)) (lf 112713432342723) (lf 52232909938767)) (node (node (lf 120407060603027) (lf 3227927) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550856883) (lf 125358553464916) (lf 12550856883) (lf 12550856883)) (lf 8560262138234951729288) (lf 55531981545509))) (node (node (node (lf 303109) (lf 61030076801099) (lf 303109) (lf 303109)) (node (lf 15235080355) (lf 57349) (lf 15235080355) (lf 15235080355)) (lf 105016045559987) (lf 5839151123)) (node (node (lf 270353) (lf 140203907735787) (lf 270353) (lf 270353)) (node (lf 26391030841380) (lf 15436144742) (lf 26391030841380) (lf 26391030841380)) (lf 105015911309471) (lf 52233044189259)) (node (node (lf 100615985504407) (lf 69826371108926) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719403) (lf 128654135607336) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 17114587343)) (node (node (lf 4093911069) (lf 3211559) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447603) (lf 16107913306) (lf 103916265447603) (lf 103916265447603)) (lf 129207314784459) (lf 1062977070778040516))) (node (node (node (lf 40134926082057) (lf 1071986469458690250) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274414894044227608580) (lf 12482723845) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1548349) (lf 121510330671253)) (node (node (lf 3025491222364862709779) (lf 9372026984762366017710) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 8560081976655523119240) (lf 12215001142) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4161241120) (lf 999920078253801626)) (node (node (lf 18143619751945) (lf 139654890193136) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452267) (lf 102266795671606) (lf 16040452267) (lf 16040452267)) (lf 127008023060679) (lf 1826977)) (node (node (lf 8117414157133615939732) (lf 3309875) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638307680279) (lf 138554169589866) (lf 34638307680279) (lf 34638307680279)) (lf 7315497029) (lf 131407277777123))) (node (node (node (lf 630829) (lf 139104396091627) (lf 630829) (lf 630829)) (node (lf 1368103) (lf 1966085) (lf 1368103) (lf 1368103)) (lf 68723570810909) (lf 51682885550102)) (node (node (lf 46732801187861) (lf 16175145137) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816082649251) (lf 15704662122) (lf 102816082649251) (lf 102816082649251)) (lf 15235342531) (lf 16980353243)) (node (node (lf 7969714099905612644488) (lf 3244301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1080961228892078224) (lf 126456320278586) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 43985364615176) (lf 6913024035)) (node (node (lf 14966595743) (lf 3195211) (lf 14966595743) (lf 14966595743)) (lf 7010591510958326464662) (lf 6375989323) (lf 132506789404901)))) (node (node (node (node (lf 1335429) (lf 9150666052579048063176) (lf 1335429) (lf 1335429)) (node (lf 6644080675) (lf 3195245) (lf 6644080675) (lf 6644080675)) (lf 1116994424494424216) (lf 16174948559)) (node (node (lf 1302673) (lf 9298240007367613317292) (lf 1302673) (lf 1302673)) (node (lf 127005875298467) (lf 12483354682) (lf 127005875298467) (lf 127005875298467)) (lf 8523341879) (lf 16711885013)) (node (node (lf 47830433718291) (lf 8389361724) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686315) (lf 16107372568) (lf 11879686315) (lf 11879686315)) (lf 125907840311491) (lf 69825364451359)) (node (node (lf 120409073901723) (lf 3244315) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824083) (lf 138552693194836) (lf 12550824083) (lf 12550824083)) (lf 50032947060803) (lf 55531914428452))) (node (node (node (lf 1351813) (lf 495455339819909162) (lf 1351813) (lf 1351813)) (node (lf 1351717) (lf 139269) (lf 1351717) (lf 1351717)) (lf 103916399648923) (lf 1744981)) (node (node (lf 1319057) (lf 132507192058063) (lf 1319057) (lf 1319057)) (node (lf 101716168335525) (lf 1966215) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833775) (lf 52232909905947)) (node (node (lf 118208171532435) (lf 17114587327) (lf 118208171532435) (lf 118208171532435)) (node (lf 3154468903) (lf 100067638165556) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 122610245099679)) (node (node (lf 6241624093) (lf 3195179) (lf 6241624093) (lf 6241624093)) (node (lf 103916265447589) (lf 126459138850916) (lf 103916265447589) (lf 103916265447589)) (lf 129207314768067) (lf 1062977070777794724))) (node (node (node (lf 110512261243017) (lf 1071985919098699946) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517413499043) (lf 14227767301) (lf 99517413499043) (lf 99517413499043)) (lf 8389107771) (lf 118761551593620)) (node (node (lf 10403111059) (lf 9372022478413690945710) (lf 10403111059) (lf 10403111059)) (node (lf 1400875) (lf 13422960712) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 51133398294605)) (node (node (lf 17593863929864) (lf 3219847) (lf 17593863929864) (lf 17593863929864)) (node (lf 8781505959783715651750) (lf 119858981978166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023109831) (lf 1810593)) (node (node (lf 4228128799) (lf 3309885) (lf 4228128799) (lf 4228128799)) (node (lf 34088551858198) (lf 138555109113976) (lf 34088551858198) (lf 34088551858198)) (lf 15906480331) (lf 131407277777063))) (node (node (node (lf 1679505) (lf 130307900350669) (lf 1679505) (lf 1679505)) (node (lf 56628003282983) (lf 16912449541) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021045) (lf 122060287959238)) (node (node (lf 86321931657363) (lf 811091) (lf 86321931657363) (lf 86321931657363)) (node (lf 837765199746654370) (lf 16644186232) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734143692867) (lf 121510733455517)) (node (node (lf 7969822190145161560200) (lf 3162383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187619) (lf 139650460008506) (lf 3557187619) (lf 3557187619)) (lf 119311039013063) (lf 15772459235)) (node (node (lf 12819095703) (lf 3178833) (lf 12819095703) (lf 12819095703)) (lf 855785096552431766) (lf 7449862223) (lf 136905372803303)))) (node (node (node (node (lf 1597575) (lf 9150666052579047833768) (lf 1597575) (lf 1597575)) (node (lf 6644129827) (lf 3162479) (lf 6644129827) (lf 6644129827)) (lf 34638576115755) (lf 16174948553)) (node (node (lf 1433735) (lf 61030076833839) (lf 1433735) (lf 1433735)) (node (lf 8486322021408760414342) (lf 14228185172) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 34638576148511) (lf 136903762026649)) (node (node (lf 47832446984211) (lf 16980484285) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686309) (lf 100066832859176) (lf 11879686309) (lf 11879686309)) (lf 125908377215173) (lf 12913288357382577569822)) (node (node (lf 981886983952629915) (lf 3244321) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538661834773) (lf 126458199326806) (lf 33538661834773) (lf 33538661834773)) (lf 12175256455500821782594) (lf 128108474425541))) (node (node (node (lf 188423) (lf 131407546245323) (lf 188423) (lf 188423)) (node (lf 55528894275619) (lf 10200743941) (lf 55528894275619) (lf 55528894275619)) (lf 105015911211163) (lf 51132995510293)) (node (node (lf 1543675923) (lf 140203773485287) (lf 1543675923) (lf 1543675923)) (node (lf 101716168335497) (lf 17046757502) (lf 101716168335497) (lf 101716168335497)) (lf 1144019321196298398) (lf 423388398255423514)) (node (node (lf 7895918115861830975622) (lf 17114833137) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7449468967) (lf 117659824472116) (lf 7449468967) (lf 7449468967)) (lf 98530627489893313900199942) (lf 140202699579551)) (node (node (lf 12684861595) (lf 3178801) (lf 12684861595) (lf 12684861595)) (node (lf 6936804533563976614036) (lf 138553766936676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1679437) (lf 56631493189671))) (node (node (node (lf 237585) (lf 59930565189677) (lf 237585) (lf 237585)) (node (lf 125905692598437) (lf 14630469637) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860077) (lf 52232641470535)) (node (node (lf 1220629) (lf 132507192074417) (lf 1220629) (lf 1220629)) (node (lf 10994736874783114616866) (lf 14362484822) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644342851) (lf 68725718605853)) (node (node (lf 101715094462601) (lf 3293443) (lf 101715094462601) (lf 101715094462601)) (node (lf 11215841098488869093392) (lf 16107618358) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8486466157489772093574) (lf 999920078052524192)) (node (node (lf 6375596059) (lf 3195205) (lf 6375596059) (lf 6375596059)) (lf 105015777091763) (lf 15906480325) (lf 127008828350631))) (node (node (node (lf 1679517) (lf 139104396091621) (lf 1679517) (lf 1679517)) (node (lf 56628540203047) (lf 1187847) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971869) (lf 122060220711062)) (node (node (lf 117108525670547) (lf 1859763) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053944579064422562) (lf 17046839422) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042021443) (lf 16980353237)) (node (node (lf 50031738707987) (lf 3293455) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 125357748158536) (lf 3691405331) (lf 3691405331)) (lf 119310502125705) (lf 15504007363)) (node (node (lf 1318945) (lf 3178845) (lf 1318945) (lf 1318945)) (lf 136901614297269) (lf 16040730831) (lf 136904835915945))))) (node (node (node (node (node (lf 286725) (lf 136904835899593) (lf 286725) (lf 286725)) (node (lf 10805829785) (lf 3162463) (lf 10805829785) (lf 10805829785)) (lf 136901614280873) (lf 16040714439)) (node (node (lf 647185) (lf 139104127590605) (lf 647185) (lf 647185)) (node (lf 100616656707747) (lf 11274616839) (lf 100616656707747) (lf 100616656707747)) (lf 1135011022027194524) (lf 14564384969)) (node (node (lf 117110136348821) (lf 16711884985) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315234859) (lf 109961363914776) (lf 7315234859) (lf 7315234859)) (lf 97926090784102505085681668) (lf 139103053717661)) (node (node (lf 102815008792731) (lf 3277077) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550840499) (lf 139651399532616) (lf 12550840499) (lf 12550840499)) (lf 8560262142083443769540) (lf 1876069))) (node (node (node (lf 1089541) (lf 61030211084331) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 3252619) (lf 15235063971) (lf 15235063971)) (lf 279256166205571098) (lf 5704933395)) (node (node (lf 927837191354318982) (lf 13503516619794991923246) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 22542605918217) (lf 15301640199) (lf 22542605918217) (lf 22542605918217)) (lf 69823216672799) (lf 9150562459341049888920)) (node (node (lf 87421443301523) (lf 8523726942) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906349229) (lf 119858042454056) (lf 15906349229) (lf 15906349229)) (lf 8412670172895966150788) (lf 14967038159)) (node (node (lf 1946378261) (lf 3227941) (lf 1946378261) (lf 1946378261)) (node (lf 29140413874196) (lf 125358956118106) (lf 29140413874196) (lf 29140413874196)) (lf 129206509478091) (lf 130307766132901))) (node (node (node (lf 1368199) (lf 131407411962027) (lf 1368199) (lf 1368199)) (node (lf 88253503491431971867082756) (lf 12080685108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855787295844155546) (lf 50583239688212)) (node (node (lf 3422740499) (lf 140203773452495) (lf 3422740499) (lf 3422740499)) (node (lf 128105521225897) (lf 12080021521) (lf 128105521225897) (lf 128105521225897)) (lf 4228259873) (lf 122060556427466)) (node (node (lf 18143619768341) (lf 2072825) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040468655) (lf 16107601972) (lf 16040468655) (lf 16040468655)) (lf 127007083520195) (lf 1827033)) (node (node (lf 12684861589) (lf 3195187) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163456660) (lf 139653412798566) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241787981) (lf 56631426072614))) (node (node (node (lf 630789) (lf 13429720636300764741676) (lf 630789) (lf 630789)) (node (lf 8412526037914533249156) (lf 15436128358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8389107757) (lf 423386199232135190)) (node (node (lf 29139004497941) (lf 16175177937) (lf 29139004497941) (lf 29139004497941)) (node (lf 102815948431523) (lf 15435874321) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 12839492372788570325020)) (node (node (lf 119307280490633) (lf 3227913) (lf 119307280490633) (lf 119307280490633)) (node (lf 797232803100295312) (lf 117660227125306) (lf 797232803100295312) (lf 797232803100295312)) (lf 43985364631620) (lf 6778806307)) (node (node (lf 10805829787) (lf 3227975) (lf 10805829787) (lf 10805829787)) (lf 105015642841255) (lf 6376005711) (lf 1044962122311188646)))) (node (node (node (node (lf 548899) (lf 136905372803241) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 3318163) (lf 2617548835) (lf 2617548835)) (lf 1116994424628740264) (lf 1513254010252525584)) (node (node (lf 385055) (lf 8855504637150434525356) (lf 385055) (lf 385055)) (node (lf 127005875314855) (lf 12214255623) (lf 127005875314855) (lf 127005875314855)) (lf 8523341883) (lf 119311441666201)) (node (node (lf 7822230220957885309060) (lf 68726792364093) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094009381) (lf 125354526933016) (lf 4094009381) (lf 4094009381)) (lf 117111478853827) (lf 69825364451415)) (node (node (lf 120409073885339) (lf 3277079) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282388643) (lf 126458065109076) (lf 12282388643) (lf 12282388643)) (lf 8560262142083443769480) (lf 59930162274341))) (node (node (node (lf 565253) (lf 61030076801067) (lf 565253) (lf 565253)) (node (lf 12013887651) (lf 1105925) (lf 12013887651) (lf 12013887651)) (lf 105016045559979) (lf 6107586627)) (node (node (lf 401425) (lf 132507192090831) (lf 401425) (lf 401425)) (node (lf 22542538801160) (lf 15704342535) (lf 22542538801160) (lf 22542538801160)) (lf 140200551866551) (lf 52233044189211)) (node (node (lf 118208171548823) (lf 69826371108926) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719399) (lf 16107503656) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 17114587295)) (node (node (lf 6241394717) (lf 3227943) (lf 6241394717) (lf 6241394717)) (node (lf 101716973740181) (lf 136354072559706) (lf 101716973740181) (lf 101716973740181)) (lf 120410416439491) (lf 1062977070778040484))) (node (node (node (lf 79790579942186610048679940) (lf 1071986469458690218) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95119098552483) (lf 12483338298) (lf 95119098552483) (lf 95119098552483)) (lf 4094124085) (lf 120960776315076)) (node (node (lf 10134659219) (lf 8855513644349823500462) (lf 10134659219) (lf 10134659219)) (node (lf 8560118005452542083208) (lf 12482723857) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 34088887386144) (lf 120960977551514)) (node (node (lf 17593863946260) (lf 3162371) (lf 17593863946260) (lf 17593863946260)) (node (lf 12819226791) (lf 109963377180726) (lf 12819226791) (lf 12819226791)) (lf 118211393151171) (lf 1810649)) (node (node (lf 1302559) (lf 3326259) (lf 1302559) (lf 1302559)) (node (lf 30239992635415) (lf 139653681234026) (lf 30239992635415) (lf 30239992635415)) (lf 7315628109) (lf 128108608643271))) (node (node (node (lf 9887797121271134814212) (lf 132507057873101) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 30239321546787) (lf 1966213) (lf 30239321546787) (lf 30239321546787)) (lf 95509714816837451367415836) (lf 423386199232135190)) (node (node (lf 83417800140907063963435012) (lf 132506789224625) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 129204361715875) (lf 1966097) (lf 129204361715875) (lf 129204361715875)) (lf 15235375299) (lf 14832853149)) (node (node (lf 7969822190145161576596) (lf 3260685) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466419) (lf 128655343566906) (lf 1466419) (lf 1466419)) (lf 114912455614661) (lf 7181459523)) (node (node (lf 10671579287) (lf 3244363) (lf 10671579287) (lf 10671579287)) (lf 855785096552530086) (lf 7449731147) (lf 136904835916005)))) (node (node (node (node (lf 1597573) (lf 9150666052579048063144) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 3244397) (lf 2886000675) (lf 2886000675)) (lf 1531963) (lf 14027432137)) (node (node (lf 1433745) (lf 1957999) (lf 1433745) (lf 1433745)) (node (lf 127005875364007) (lf 13422362631) (lf 127005875364007) (lf 127005875364007)) (lf 8523341871) (lf 14564368537)) (node (node (lf 30238650343447) (lf 68726725247036) (lf 30238650343447) (lf 30238650343447)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (lf 125908377182403) (lf 69825364418639)) (node (node (lf 120409073868947) (lf 3277083) (lf 120409073868947) (lf 120409073868947)) (node (lf 6863008549520194945170) (lf 139652204838996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829979623499) (lf 486444291670442020))) (node (node (node (lf 1613957) (lf 486447590205374506) (lf 1613957) (lf 1613957)) (node (lf 29139809902627) (lf 1187845) (lf 29139809902627) (lf 29139809902627)) (lf 103916399583387) (lf 51132995625029)) (node (node (lf 1450129) (lf 132507192058031) (lf 1450129) (lf 1450129)) (node (lf 92919941079177) (lf 16912449543) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833759) (lf 423388948615282762)) (node (node (lf 118209782145171) (lf 140203773386943) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243499) (lf 102266661453876) (lf 4228243499) (lf 4228243499)) (lf 56630151012419) (lf 140202699612367)) (node (node (lf 3394471143134332141588) (lf 3260715) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 103916265447573) (lf 128658162139236) (lf 103916265447573) (lf 103916265447573)) (lf 981897982156300482) (lf 1892455))) (node (node (node (lf 6198790635083801870468) (lf 1941613) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905692565667) (lf 14228168788) (lf 125905692565667) (lf 125905692565667)) (lf 33539064504365) (lf 120960574849172)) (node (node (lf 12013723795) (lf 16175194349) (lf 12013723795) (lf 12013723795)) (node (lf 58827831894059) (lf 14227767313) (lf 58827831894059) (lf 58827831894059)) (lf 4765294659) (lf 68725718605909)) (node (node (lf 88520954929301) (lf 3227907) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450033) (lf 125356540198966) (lf 1450033) (lf 1450033)) (lf 7896134315035445444742) (lf 1777873)) (node (node (lf 6375612447) (lf 3309887) (lf 6375612447) (lf 6375612447)) (node (lf 30239925518358) (lf 139654889193596) (lf 30239925518358) (lf 30239925518358)) (lf 14027432133) (lf 128108608413863))) (node (node (node (lf 1286277) (lf 130307900350637) (lf 1286277) (lf 1286277)) (node (lf 56628540153895) (lf 16912523388) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021037) (lf 122060287959190)) (node (node (lf 99516071190675) (lf 811059) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053937981860438178) (lf 16912449553) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 139103053766861)) (node (node (lf 1269787) (lf 3211535) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 116561655005256) (lf 3557187603) (lf 3557187603)) (lf 128107132035271) (lf 15369789635)) (node (node (lf 14966579351) (lf 3211601) (lf 14966579351) (lf 14966579351)) (lf 855784546461073558) (lf 14027448523) (lf 132506789404873)))) (node (node (node (node (lf 1335443) (lf 9150666052578913616040) (lf 1335443) (lf 1335443)) (node (lf 3615787041520735256611) (lf 3211631) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 34638576115739) (lf 8855378520966094717072)) (node (node (lf 1695879) (lf 69826438324303) (lf 1695879) (lf 1695879)) (node (lf 8486322024707362447494) (lf 14362001415) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705591) (lf 16711885001)) (node (node (lf 47832447049751) (lf 16980353213) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 14967070935)) (node (node (lf 981886983818403986) (lf 3277089) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 29140480991253) (lf 128657222615126) (lf 29140480991253) (lf 29140480991253)) (lf 12175328513094859710530) (lf 128108474425509))) (node (node (node (lf 319495) (lf 131407546245291) (lf 319495) (lf 319495)) (node (lf 29140078370853) (lf 10201636888) (lf 29140078370853) (lf 29140078370853)) (lf 102816351084699) (lf 50583239802948)) (node (node (lf 1812111379) (lf 131407411994831) (lf 1812111379) (lf 1812111379)) (node (lf 128105521160359) (lf 10200743953) (lf 128105521160359) (lf 128105521160359)) (lf 1144019321196232862) (lf 122610379350219)) (node (node (lf 7896026202252887867526) (lf 2089213) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7449600047) (lf 119858847760436) (lf 7449600047) (lf 7449600047)) (lf 98531217785703672605851654) (lf 9371950412022486253726)) (node (node (lf 14832345243) (lf 3211569) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163571364) (lf 139653278580836) (lf 846777897163571364) (lf 846777897163571364)) (lf 5167996997) (lf 61029808136231))) (node (node (node (lf 368657) (lf 68726792478797) (lf 368657) (lf 368657)) (node (lf 125906229469349) (lf 14630821978) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860061) (lf 52232641470487)) (node (node (lf 29138736029715) (lf 16175194321) (lf 29138736029715) (lf 29138736029715)) (node (lf 10994736881380318609451) (lf 14630469649) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5033746499) (lf 68725718556749)) (node (node (lf 119309428007063) (lf 3326211) (lf 119309428007063) (lf 119309428007063)) (node (lf 97318524526761) (lf 138550679928886) (lf 97318524526761) (lf 97318524526761)) (lf 8486466157489704943750) (lf 1859683)) (node (node (lf 4228112407) (lf 3227973) (lf 4228112407) (lf 4228112407)) (lf 101717107957911) (lf 15906611405) (lf 131407143297191))) (node (node (node (lf 1679533) (lf 132507057823949) (lf 1679533) (lf 1679533)) (node (lf 88858040197222780681601030) (lf 1105937) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 851282596235411612) (lf 14564384981)) (node (node (lf 117110136283283) (lf 1851570) (lf 117110136283283) (lf 117110136283283)) (node (lf 1417261) (lf 92369177608216) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 14832803997)) (node (node (lf 10404224882845128286226) (lf 3326223) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 126457259802696) (lf 3959840803) (lf 3959840803)) (lf 128106595147913) (lf 15504007331)) (node (node (lf 2214846489) (lf 3195229) (lf 2214846489) (lf 2214846489)) (lf 101717107875993) (lf 13893198023) (lf 128108608430249))))) (node (node (node (node (node (lf 286727) (lf 136904835899561) (lf 286727) (lf 286727)) (node (lf 10805813401) (lf 3211615) (lf 10805813401) (lf 10805813401)) (lf 136901614280857) (lf 16040845519)) (node (node (lf 253959) (lf 139104127590573) (lf 253959) (lf 253959)) (node (lf 127004935774371) (lf 11275395112) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 16711885015)) (node (node (lf 6641530511650192507012) (lf 136904835801273) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288703013) (lf 116558433779736) (lf 3288703013) (lf 3288703013)) (lf 97926681079912863791333380) (lf 9298154428528259072156)) (node (node (lf 120407194837147) (lf 3162391) (lf 120407194837147) (lf 120407194837147)) (node (lf 12148170915) (lf 117661971955796) (lf 12148170915) (lf 12148170915)) (lf 7969930299079227113608) (lf 59930162520133))) (node (node (node (lf 73733) (lf 59930565173323) (lf 73733) (lf 73733)) (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (lf 270248416591036442) (lf 6107619411)) (node (node (lf 1187857) (lf 13503584176538449985582) (lf 1187857) (lf 1187857)) (node (lf 26940786663433) (lf 15301927012) (lf 26940786663433) (lf 26940786663433)) (lf 96114251522628260181950494) (lf 1794139)) (node (node (lf 100615582834835) (lf 8523726910) (lf 100615582834835) (lf 100615582834835)) (node (lf 8707709976289488486564) (lf 125355600674856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172896167501956) (lf 17114587351)) (node (node (lf 6241361947) (lf 3309861) (lf 6241361947) (lf 6241361947)) (node (lf 270245118056103956) (lf 126458467762266) (lf 270245118056103956) (lf 270245118056103956)) (lf 120410282221763) (lf 128108474179749))) (node (node (node (lf 1630343) (lf 131407411765419) (lf 1630343) (lf 1630343)) (node (lf 88255274378863047984037892) (lf 12214255621) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 846779546229620890) (lf 121510599237829)) (node (node (lf 5570224147) (lf 140203773452463) (lf 5570224147) (lf 5570224147)) (node (lf 6789194545579406164104) (lf 12080783412) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4094042145) (lf 999920078253801626)) (node (node (lf 13745439023113) (lf 2072817) (lf 13745439023113) (lf 13745439023113)) (node (lf 11745452199) (lf 138550545711156) (lf 11745452199) (lf 11745452199)) (lf 118211393167559) (lf 14967054497)) (node (node (lf 14832345237) (lf 3227955) (lf 14832345237) (lf 14832345237)) (node (lf 1499191) (lf 16108044394) (lf 1499191) (lf 1499191)) (lf 7315529805) (lf 60480052314150))) (node (node (node (lf 368669) (lf 13429788191944845393964) (lf 368669) (lf 368669)) (node (lf 8412526040113556504708) (lf 15704342533) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8389107741) (lf 51682885648406)) (node (node (lf 46731190542357) (lf 16175177905) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204227498147) (lf 15436226662) (lf 129204227498147) (lf 129204227498147)) (lf 15235326147) (lf 14832853205)) (node (node (lf 119309428007061) (lf 3178765) (lf 119309428007061) (lf 119309428007061)) (node (lf 1080961229026328720) (lf 119859250413626) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 40136872591368) (lf 7181492323)) (node (node (lf 10805829783) (lf 3342663) (lf 10805829783) (lf 10805829783)) (lf 105015642841239) (lf 7449747535) (lf 1071984270166769830)))) (node (node (node (node (lf 9518817198302440767492) (lf 132506789159081) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2885984291) (lf 3342687) (lf 2885984291) (lf 2885984291)) (lf 1116994424628740248) (lf 14027448521)) (node (node (lf 647199) (lf 9298240007368015970476) (lf 647199) (lf 647199)) (node (lf 100617059360931) (lf 12214919222) (lf 100617059360931) (lf 100617059360931)) (lf 4228309039) (lf 136903762043033)) (node (node (lf 1237015) (lf 8389492828) (lf 1237015) (lf 1237015)) (node (lf 7315234853) (lf 126454038577176) (lf 7315234853) (lf 7315234853)) (lf 125907571876035) (lf 52232909938719)) (node (node (lf 102815008776339) (lf 3162395) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282388627) (lf 128657088397396) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443753096) (lf 59380406698052))) (node (node (node (lf 1122437) (lf 495455339820105802) (lf 1122437) (lf 1122437)) (node (lf 15235113123) (lf 1089543) (lf 15235113123) (lf 15235113123)) (lf 105016045559963) (lf 6107586579)) (node (node (lf 663569) (lf 132507192090799) (lf 663569) (lf 663569)) (node (lf 26391030841352) (lf 15704580202) (lf 26391030841352) (lf 26391030841352)) (lf 140200551866543) (lf 51133398278219)) (node (node (lf 118209782161559) (lf 17114718431) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228259887) (lf 138549740404776) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 122610245099727)) (node (node (lf 4093878293) (lf 3309863) (lf 4093878293) (lf 4093878293)) (node (lf 103915996995749) (lf 138553095848026) (lf 103915996995749) (lf 103915996995749)) (lf 129206509461699) (lf 1044961022799544484))) (node (node (node (lf 79791760533807327459983364) (lf 1071986469458493610) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517145063587) (lf 13422362629) (lf 99517145063587) (lf 99517145063587)) (lf 4094124077) (lf 990910679573102740)) (node (node (lf 10403094675) (lf 9372026984762365821102) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034123400) (lf 12483436602) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4161142816) (lf 122060489179290)) (node (node (lf 13745371906056) (lf 3187075) (lf 13745371906056) (lf 13745371906056)) (node (lf 16040452263) (lf 116560447045686) (lf 16040452263) (lf 16040452263)) (lf 127007486173379) (lf 14832836769)) (node (node (lf 2214846491) (lf 3195197) (lf 2214846491) (lf 2214846491)) (node (lf 34638307581975) (lf 16913399932) (lf 34638307581975) (lf 34638307581975)) (lf 13758980293) (lf 128108608643239))) (node (node (node (lf 1286289) (lf 132507057873069) (lf 1286289) (lf 1286289)) (node (lf 56627600613411) (lf 16643981317) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665325) (lf 122610110881943)) (node (node (lf 83418980732527781374738436) (lf 16174948529) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129205167055019) (lf 1966225) (lf 129205167055019) (lf 129205167055019)) (lf 1017924579749298371) (lf 121510733455565)) (node (node (lf 7969822186296669536392) (lf 3293453) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691421747) (lf 16107651130) (lf 3691421747) (lf 3691421747)) (lf 128106595147973) (lf 7181459491)) (node (node (lf 12819095707) (lf 3293515) (lf 12819095707) (lf 12819095707)) (lf 855785096552530070) (lf 6375989319) (lf 128108608659657)))) (node (node (node (node (lf 1204359) (lf 8855486620552901755048) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 3309933) (lf 3422871587) (lf 3422871587)) (lf 34638710399027) (lf 132505178579145)) (node (node (lf 1695889) (lf 69826438324327) (lf 1695889) (lf 1695889)) (node (lf 6715398561535624495238) (lf 13422878792) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8523341855) (lf 136903762026697)) (node (node (lf 47830836387863) (lf 68726725247036) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992683) (lf 139648178307096) (lf 12684992683) (lf 12684992683)) (lf 117111747322053) (lf 69825364418591)) (node (node (lf 837756402579759250) (lf 3178785) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 119861129461846) (lf 1482805) (lf 1482805)) (lf 50033081278531) (lf 59380406452260))) (node (node (node (lf 1105927) (lf 495454789460115498) (lf 1105927) (lf 1105927)) (node (lf 55528088969251) (lf 1089553) (lf 55528088969251) (lf 55528088969251)) (lf 105015911276715) (lf 51132995624981)) (node (node (lf 1712273) (lf 140203907735759) (lf 1712273) (lf 1712273)) (node (lf 128104447402149) (lf 16912539772) (lf 128104447402149) (lf 128104447402149)) (lf 860289795624386718) (lf 423388948615282714)) (node (node (lf 118209782210711) (lf 140203706269886) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449468971) (lf 109963242962996) (lf 7449468971) (lf 7449468971)) (lf 56630687883331) (lf 140202699612319)) (node (node (lf 10805813403) (lf 3309867) (lf 10805813403) (lf 10805813403)) (node (lf 101716973625493) (lf 16107995236) (lf 101716973625493) (lf 101716973625493)) (lf 1053955576194228418) (lf 61029808365639))) (node (node (node (lf 7379382255801213173892) (lf 68726792478821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229436579) (lf 14362001413) (lf 125906229436579) (lf 125906229436579)) (lf 33539064504349) (lf 990910679573102740)) (node (node (lf 12013756563) (lf 132507192107185) (lf 12013756563) (lf 12013756563)) (node (lf 58827831861283) (lf 14228267092) (lf 58827831861283) (lf 58827831861283)) (lf 5033730115) (lf 51133398294557)) (node (node (lf 101715094462613) (lf 3252619) (lf 101715094462613) (lf 101715094462613)) (node (lf 3288719401) (lf 126456051843126) (lf 3288719401) (lf 3288719401)) (lf 8486430125394151096454) (lf 1777825)) (node (node (lf 2080595991) (lf 3350935) (lf 2080595991) (lf 2080595991)) (lf 34088551759894) (lf 15906513101) (lf 131407143526599))) (node (node (node (lf 1417349) (lf 139104127639757) (lf 1417349) (lf 1417349)) (node (lf 56628003266595) (lf 17046683653) (lf 56628003266595) (lf 56628003266595)) (lf 139100906021021) (lf 118761685827734)) (node (node (lf 117108257235091) (lf 679987) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944579064430763) (lf 16912621692) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412128323) (lf 139103053766813)) (node (node (lf 50031738724379) (lf 3244303) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873587) (lf 117661166649416) (lf 3959873587) (lf 3959873587)) (lf 114912455614601) (lf 15369789603)) (node (node (lf 14966841503) (lf 3342673) (lf 14966841503) (lf 14966841503)) (lf 101717107974313) (lf 14027448519) (lf 132506789404841)))) (node (node (node (node (lf 1597587) (lf 1925227) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 3285391) (lf 11208532131) (lf 11208532131)) (lf 2287666513556575436826) (lf 5839167571)) (node (node (lf 1433759) (lf 69826438324271) (lf 1433759) (lf 1433759)) (node (lf 8486322024707295297670) (lf 14362402902) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705583) (lf 14564270233)) (node (node (lf 84022336846697872777953286) (lf 139104060407996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906250925) (lf 109962437656616) (lf 15906250925) (lf 15906250925)) (lf 7822338331541218279556) (lf 14967070927)) (node (node (lf 981886983952621714) (lf 3326241) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538661720085) (lf 16107880534) (lf 33538661720085) (lf 33538661720085)) (lf 12175328519692063703115) (lf 130307497681093))) (node (node (node (lf 581639) (lf 130307900334283) (lf 581639) (lf 581639)) (node (lf 55528357437477) (lf 11274616837) (lf 55528357437477) (lf 55528357437477)) (lf 7010609527555859234970) (lf 50583239802900)) (node (node (lf 3422724115) (lf 131407411994799) (lf 3422724115) (lf 3422724115)) (node (lf 97318121808009) (lf 10201735192) (lf 97318121808009) (lf 97318121808009)) (lf 1144019320927797406) (lf 122610379350171)) (node (node (lf 7896026205551489900678) (lf 17114800369) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11879702699) (lf 125356405981236) (lf 11879702699) (lf 11879702699)) (lf 98531217821735768159698950) (lf 14967087313)) (node (node (lf 10805813397) (lf 3244337) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163571348) (lf 128658296356966) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241755211) (lf 60480052543558))) (node (node (node (lf 630801) (lf 68726792478765) (lf 630801) (lf 630801)) (node (lf 125906229502117) (lf 15301640197) (lf 125906229502117) (lf 125906229502117)) (lf 4094074925) (lf 47834326425623)) (node (node (lf 46730922074131) (lf 16175194289) (lf 46730922074131) (lf 46730922074131)) (node (lf 96218878664867) (lf 14630920282) (lf 96218878664867) (lf 96218878664867)) (lf 5570617411) (lf 68725718556701)) (node (node (lf 88520954912905) (lf 3350935) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849709) (lf 139650191573046) (lf 132503030849709) (lf 132503030849709)) (lf 1646665) (lf 6913040483)) (node (node (lf 6375596055) (lf 3342661) (lf 6375596055) (lf 6375596055)) (lf 105015777091751) (lf 8707854109071898132676) (lf 1071984270166999238))) (node (node (node (lf 918828892453732484) (lf 132507057823917) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 88859811084653856798556166) (lf 1187975) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1135011022429913260) (lf 119311441764553)) (node (node (lf 99516339658901) (lf 2039929) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703019) (lf 98966247473176) (lf 3288703019) (lf 3288703019)) (lf 55530505183301) (lf 16980353229)) (node (node (lf 10404368998033204142098) (lf 3178773) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 128656283091016) (lf 3959840787) (lf 3959840787)) (lf 128107132035269) (lf 15772442819)) (node (node (lf 2214830105) (lf 3244381) (lf 2214830105) (lf 2214830105)) (lf 136901614297257) (lf 14966972619) (lf 136905372803301))))) (node (node (node (node (node (lf 286739) (lf 128108474212521) (lf 286739) (lf 286739)) (node (lf 725166411895472272) (lf 3244383) (lf 725166411895472272) (lf 725166411895472272)) (lf 136901614182553) (lf 8781650092566125297862)) (node (node (lf 385031) (lf 9298240007368016167116) (lf 385031) (lf 385031)) (node (lf 100617059377319) (lf 12080021511) (lf 100617059377319) (lf 100617059377319)) (lf 4228341815) (lf 14564384921)) (node (node (lf 7822122132367603810436) (lf 136904768684216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094042157) (lf 117657945423896) (lf 4094042157) (lf 4094042157)) (lf 97926681115943859833552900) (lf 1826911)) (node (node (lf 102814874558611) (lf 3211543) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170899) (lf 119860995244116) (lf 12148170899) (lf 12148170899)) (lf 8560226109437932765320) (lf 59930162520101))) (node (node (node (lf 172037) (lf 59930565173291) (lf 172037) (lf 172037)) (node (lf 12013854883) (lf 3219847) (lf 12013854883) (lf 12013854883)) (lf 279255615845777434) (lf 5839151171)) (node (node (lf 139273) (lf 132507192090855) (lf 139273) (lf 139273)) (node (lf 26940786647049) (lf 15435874311) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309487) (lf 52233044189267)) (node (node (lf 118207768879251) (lf 8523595838) (lf 118207768879251) (lf 118207768879251)) (node (lf 1433647) (lf 126455112319016) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 14967038111)) (node (node (lf 2214830101) (lf 3162407) (lf 2214830101) (lf 2214830101)) (node (lf 32988905898004) (lf 128657491050586) (lf 32988905898004) (lf 32988905898004)) (lf 129206375243971) (lf 130307497435301))) (node (node (node (lf 1122313) (lf 129207851638955) (lf 1122313) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 12214902838) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 855786745484361882) (lf 119311307415701)) (node (node (lf 3422773267) (lf 9372026984762366017742) (lf 3422773267) (lf 3422773267)) (node (lf 8560118009301034123428) (lf 12214255633) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4161241136) (lf 122060556427418)) (node (node (lf 18143619768329) (lf 2040049) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819226795) (lf 139650057355316) (lf 12819226795) (lf 12819226795)) (lf 127007486189767) (lf 1827025)) (node (node (lf 14832607389) (lf 3277107) (lf 14832607389) (lf 14832607389)) (node (lf 34638307680295) (lf 136355146301546) (lf 34638307680295) (lf 34638307680295)) (lf 6241755205) (lf 495452590436827174))) (node (node (node (lf 630813) (lf 132507057873125) (lf 630813) (lf 630813)) (node (lf 8412526040113757855876) (lf 15704563818) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723570810925) (lf 47834259308566)) (node (node (lf 46732801155093) (lf 16175145169) (lf 46732801155093) (lf 46732801155093)) (node (lf 129205167038635) (lf 15704342545) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 14832853197)) (node (node (lf 6789122479188201341064) (lf 3195149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1080961229026295952) (lf 125356808634426) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 43985364631560) (lf 6913024067)) (node (node (lf 12819112095) (lf 3162443) (lf 12819112095) (lf 12819112095)) (lf 105015642742935) (lf 5302214727) (lf 1071983720075411622)))) (node (node (node (node (lf 1204357) (lf 136904835670185) (lf 1204357) (lf 1204357)) (node (lf 3422855203) (lf 3178861) (lf 3422855203) (lf 3422855203)) (lf 1116994424628641944) (lf 132505178595529)) (node (node (lf 9961593105864873607174) (lf 9298226494919463764140) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 127005338427555) (lf 12482723847) (lf 127005338427555) (lf 127005338427555)) (lf 4228309023) (lf 14564368585)) (node (node (lf 30238247673875) (lf 8389492796) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315365933) (lf 128653061865496) (lf 7315365933) (lf 7315365933)) (lf 117111747289283) (lf 69825364451407)) (node (node (lf 120407194820755) (lf 3195163) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550824099) (lf 16107864148) (lf 12550824099) (lf 12550824099)) (lf 1663051) (lf 59380406698020))) (node (node (node (lf 1220741) (lf 495455339820105770) (lf 1220741) (lf 1220741)) (node (lf 8338730055520019054755) (lf 1106053) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399648939) (lf 102157552558725185994768402)) (node (node (lf 1187977) (lf 140203907735783) (lf 1187977) (lf 1187977)) (node (lf 26391030824968) (lf 1966087) (lf 26391030824968) (lf 26391030824968)) (lf 140200551866527) (lf 51133398278171)) (node (node (lf 100615985488019) (lf 17114718399) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449485359) (lf 139649252048936) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 140202699612375)) (node (node (lf 6241361941) (lf 3162411) (lf 6241361941) (lf 6241361941)) (node (lf 103915996995733) (lf 139652607492186) (lf 103915996995733) (lf 103915996995733)) (lf 129207314800843) (lf 1062975421309026468))) (node (node (node (lf 79791760605864921497911300) (lf 1062978719843958954) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125905424130211) (lf 13422862408) (lf 125905424130211) (lf 125905424130211)) (lf 4094124061) (lf 120960776315028)) (node (node (lf 12013707411) (lf 9372026984762097385646) (lf 12013707411) (lf 12013707411)) (node (lf 8560118009301034107016) (lf 13422362641) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4026925088) (lf 1810525)) (node (node (lf 17593863946248) (lf 3195139) (lf 17593863946248) (lf 17593863946248)) (node (lf 16040583343) (lf 117659958689846) (lf 16040583343) (lf 16040583343)) (lf 127008023044291) (lf 1810641)) (node (node (lf 2214846487) (lf 3277117) (lf 2214846487) (lf 2214846487)) (node (lf 34088551858214) (lf 17047617662) (lf 34088551858214) (lf 34088551858214)) (lf 14832738507) (lf 131407277777095))) (node (node (node (lf 1417361) (lf 139104127639781) (lf 1417361) (lf 1417361)) (node (lf 30239724216359) (lf 16644087928) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665309) (lf 122609976533143)) (node (node (lf 83418980840616371454885892) (lf 8892402629997261095088) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 129205167022243) (lf 16643981329) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 139103053766869)) (node (node (lf 7969822190145161576584) (lf 3326221) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959857203) (lf 138550948364346) (lf 3959857203) (lf 3959857203)) (lf 110514274869385) (lf 15504023779)) (node (node (lf 14966579355) (lf 3342667) (lf 14966579355) (lf 14966579355)) (lf 828762948696850582) (lf 7449731143) (lf 128108608659625)))) (node (node (node (node (lf 1335431) (lf 9150634525732254580904) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 3342701) (lf 6644097059) (lf 6644097059)) (lf 34638710399019) (lf 16174948557)) (node (node (lf 1302663) (lf 61030076833871) (lf 1302663) (lf 1302663)) (node (lf 8486285992611741450374) (lf 14227767303) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34638576148527) (lf 119311307448473)) (node (node (lf 47832447000599) (lf 16980484317) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218155) (lf 98967321215016) (lf 15906218155) (lf 15906218155)) (lf 125907840344261) (lf 12913148743045081579550)) (node (node (lf 981871590655615122) (lf 3211553) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661834789) (lf 125358687682646) (lf 33538661834789) (lf 33538661834789)) (lf 58829979607107) (lf 130307766132963))) (node (node (node (lf 73735) (lf 131407546245347) (lf 73735) (lf 73735)) (node (lf 29140078338083) (lf 1187973) (lf 29140078338083) (lf 29140078338083)) (lf 105015911276699) (lf 46734814781461)) (node (node (lf 1204243) (lf 140203907735727) (lf 1204243) (lf 1204243)) (node (lf 97318121824393) (lf 17046683655) (lf 97318121824393) (lf 97318121824393)) (lf 1144019321196298414) (lf 414381199000682522)) (node (node (lf 6715326495144419672198) (lf 17114833145) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228243495) (lf 116560312827956) (lf 4228243495) (lf 4228243495)) (lf 56630687948871) (lf 140202699579599)) (node (node (lf 10537361557) (lf 3326251) (lf 10537361557) (lf 10537361557)) (node (lf 103915996881045) (lf 136354743648356) (lf 103915996881045) (lf 103915996881045)) (lf 1053962173398221003) (lf 61029808365607))) (node (node (node (lf 7379454313395251101828) (lf 59930565189709) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 99517413531813) (lf 14362386518) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860085) (lf 1761367)) (node (node (lf 801725406134829203) (lf 16175194345) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 10994520702001000833058) (lf 14362001425) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570601027) (lf 68725718605901)) (node (node (lf 101715631349911) (lf 3260675) (lf 101715631349911) (lf 101715631349911)) (node (lf 3288703017) (lf 128655075131446) (lf 3288703017) (lf 3288703017)) (lf 8486466154191170060422) (lf 1712289)) (node (node (lf 4228112411) (lf 3178821) (lf 4228112411) (lf 4228112411)) (lf 279253416822489110) (lf 14832738501) (lf 131407143526567))) (node (node (node (lf 1417373) (lf 139104127639725) (lf 1417373) (lf 1417373)) (node (lf 56628540137507) (lf 17046741118) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971885) (lf 999917878962077846)) (node (node (lf 99516339626131) (lf 6577340466) (lf 99516339626131) (lf 99516339626131)) (node (lf 1053944578930204834) (lf 17046683665) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530505150531) (lf 14832804045)) (node (node (lf 50031738740763) (lf 3260687) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 119860189937736) (lf 3691405347) (lf 3691405347)) (lf 128107668906183) (lf 15772475619)) (node (node (lf 8191210140627843104918) (lf 3277139) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107974297) (lf 14966989007) (lf 136904835915977)))) (node (node (node (node (lf 1597603) (lf 61030211084387) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 3309935) (lf 11476967587) (lf 11476967587)) (lf 279256166205636650) (lf 6107603027)) (node (node (lf 1695903) (lf 69826438291535) (lf 1695903) (lf 1695903)) (node (lf 1384489) (lf 14630469639) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 16711884953)) (node (node (lf 84023517438318590189256710) (lf 2089087) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684992677) (lf 116559507521576) (lf 12684992677) (lf 12684992677)) (lf 8412634141899923931268) (lf 17114587355)) (node (node (lf 1286173) (lf 3178789) (lf 1286173) (lf 1286173)) (node (lf 32988906012708) (lf 138552827412566) (lf 32988906012708) (lf 32988906012708)) (lf 113813212455107) (lf 125909316706469))) (node (node (node (lf 1122439) (lf 130307900137643) (lf 1122439) (lf 1122439)) (node (lf 55528894308389) (lf 11275378728) (lf 55528894308389) (lf 55528894308389)) (lf 855787295844221098) (lf 46734747664404)) (node (node (lf 5570207763) (lf 140203773485263) (lf 5570207763) (lf 5570207763)) (node (lf 128105521160357) (lf 11274616849) (lf 128105521160357) (lf 128105521160357)) (lf 4228358193) (lf 121510733373595)) (node (node (lf 7896026205551422750854) (lf 2089209) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702695) (lf 126455917625396) (lf 11879702695) (lf 11879702695)) (lf 113812943986883) (lf 1827037)) (node (node (lf 12684894365) (lf 3309873) (lf 12684894365) (lf 12684894365)) (node (lf 828761849185206420) (lf 16108011622) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315497035) (lf 60480052543526))) (node (node (node (lf 237573) (lf 68726792429645) (lf 237573) (lf 237573)) (node (lf 6641602578041397330052) (lf 15301910628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4094074909) (lf 52232641372183)) (node (node (lf 46731190509587) (lf 16175177961) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816082665643) (lf 15301640209) (lf 102816082665643) (lf 102816082665643)) (lf 3615931174303144902723) (lf 12839352759550854397980)) (node (node (lf 101715631349909) (lf 3178761) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849705) (lf 109963645616186) (lf 132503030849705) (lf 132503030849705)) (lf 40136939708425) (lf 7181475939)) (node (node (lf 6375858207) (lf 3162439) (lf 6375858207) (lf 6375858207)) (lf 105015777091735) (lf 1695823) (lf 1071984270166999206))) (node (node (node (lf 253969) (lf 139104396091597) (lf 253969) (lf 253969)) (node (lf 88859811120685952352403462) (lf 10200743943) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1135011022429913244) (lf 136903762043093)) (node (node (lf 117108525703317) (lf 16712016089) (lf 117108525703317) (lf 117108525703317)) (node (lf 3020251173) (lf 100065759117336) (lf 3020251173) (lf 3020251173)) (lf 55531042054213) (lf 16980353181)) (node (node (lf 10404369013426366930962) (lf 3195157) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 92484965266054652776169490) (lf 16107765832) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128107668906181) (lf 15772442787)) (node (node (lf 10625473221738958618640) (lf 3277149) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 136901614297241) (lf 16040714443) (lf 132506789388489))))))
set_option maxRecDepth 524288 in
private def p2432700 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x149c3f34d0b8a32195262bcc57000228e465e8d07995a1a4c5284d0394ca215452e4cbd800228e43438a5498af315c0008a39021a340c522838107da12141598a55195a2944080816b077a07e465e42b3821a0e041f783ed06960acc5288a331456316c52c86750ce61cc430080a28567000451c810d0202342c0b682b3077d340e62b8001147204345198a2b00461d046568a51020205b40b58d0300ae194432786cf0bae070403e82570786112423b891114e1340e62b8001147204343a08cad14a204040b68051147a33dc5308d031a0e29a23a0c10d14aa1d045288c5b14b219cc397870719f229d23a0c00114720434080816b0c9e1d043394d0b800228e40868a331456008c080816d0ca219d42b7805698af000451c802b004a0fdc2008a45147a29a46868cf714c2341c62b8a55195a294434b8d0a9a1b000451c8401147a0fdc5228a690056009467b8a6118ae29546568a510202341c6818d0b949a159464985271a1309a43f24d07912622bc53a8d0589222492681c02b0052340452e879119261d6c13487de9a0314643284c57821a324c1348c5699ff1ddc3ee4cfd84d20fba67dc68d120d33e6248892699e7298466d8a5c992b096c40087aa939b289c4e640018002325264bc47908ee33e2640c76518fb14c43de40018052009c0008a31874e118463040019902045c5228a41070200045308c7d11f500066408a41022e29141c08115021a28c44b989511386000464b8485124e196c678c8f7198f1d6c47d4c978702325a000ca41148a0e04001800111e60dfc63d848b14ba249444a8a6519231dc447d4c81821a29546408029004e00941d383a302a2130447a8c90998b00a4013836d0745326612d8801191b1dc443387aa990329540868c8d14ea1c94015802519e61a0c6404c8d948233c4522838114aa04340138025000228a40a881cf024226244aa89751462298464c8a51198a1d0c6468678993b178c6634c99993219ec242867307e61c8c64e4a31870228c42428c9787e60fb413483f5192d33e643f807c940728945014c8d805600942938549191933de1398c9299e3043452a802b004a33c43418743190332045264cf5941a25ee047895d12f533c652a8cf314ea12446784cf3990633145284cf1998a32645284cef88ae1082676c8f9109533ae0c986cc99d323d431f4ce789c21552672c89f1245338e1fc890699c3064c2234cdf90f601f266ec86711dd32765198a2b052632740514cdb805600a463a4cd98a321ea2440c87f1101335e1c4844099ab1d743de4cd38eba1f0a668c28b0fbd333e1c484ab088133362a487dc99970a2c6434cc98696028a663c5e51245331662d8a5919871c6c3394881910201f2660c5490ced1f1e44a87c6997f1454325498d944a263265ec449099132ee4078c84997307d425e4cb7924e17c44924cb587061102659c08f02fa25cc4c7ca27131d32c633085ef124532be2388440995b00ac0138ca8992b325453a4cab8a3601f2654c61d0c7d329e1c083f907d93296228891099471cb42d786cc9943143c3254c9f910a01f262dc02b004e316a64ec7270ce5326e38389269933249c33d87070ce5325e6498a3c992b25045344c838cf6320a649c029004a0aaa644c7310cf128c65188a29124e24942f88c88992300ac013863f14a219ec33987070e4a249c53a4c8f8cf619ca646c56514990fa61c083f507d1322e37286c6991322840474c8787020fd41f74c858806241a630cc6114e1320e39286729903159463fc5270cf1315e015802518ae29342b285270fc631f63ad876f14ba31ee01580290f2131e6397867898ef14bc3de4c758eba1e42639ca23135531c6225841e98df0ce44924c6d86d623da635c36f18d300a401383a298b3152462c4c538a321632536cc5314d9315e0158029004e152462c8a510c7e23c43c88c5698cf14dc33085f10f7931960478971129a27c43054c638a921f8a4f1ca2313c531864a28a6898bf189438485370cc1317629387bc98b7187c31f4c598cfa19d262bca5d0ede1fb43f14c51805600946284c5587020fe41f74c53928e29a2628c5650bc215a2627c5370eca225c3de49b3932628744d94c4d86de115c1cf4c4b89fe1e42624c75d0f1d311e07d864e988b19fc3394c4386520b5a620c7ad0f56176443e807c987f1eb43d585d90a3930ce3018c32987b231430180a298770bbc4284c39914e214261bc231078130d63af8855105930ce1a780a298631dec0104c2f8b620bbc0104c2d8ebe20d2615c5d1062e01f2614c5d10d95309e21886c6984b1dd447d4c23823604645f24c2181b218f260fc39f183b08c43d74c1b895e1ce449a4c19888207d43634c1783261b1a60ac11707a1304e13983ce98231ddc47d4bfb801a09045fd4c0f8de601f2606c47510e9302e42588510646174403e496780d607fc4b38a27132d30264b98c0780d625444b34c05929a0384601c94b001930063be85b1109d2ffe3be877f00412ff60068bfb80d62fe64a58a2512c92fde48c843e90eb21dc43a807c97eb16bc5f9c7330d852fc647c8bda97df126c4924bed88c2243a5f5c5490ce12fa629f8be78b5613b25f2c27704f22f8e006808f129e289c4b94be192e6023a5efc4e509c621225eec12d0ce92f6e14587e297b303ec3284bd7849a0efa5eac1010ca1) (ReplayFast.packedGroup 6 0x65c00d8c9105e5106e3858625083520a6242809100da12442458ac9159a0e24220819701a219ca20dc8290d6a249c1b58173090a106c6d34c53816a02bc6294def89de18ea6f6c38711f537ae3b7825b0fde1eb26f4c48b1249379e3af878e9bcb0f343e24de391e60f3a4bac975011d378629886669bbf1fa43d44ddd90022b026edc94115d937663b88dd7870623ea6eac01d032635aa6e9c58515a137466958ac49b9f1b3c4864dcd8c4a36326e5c6cf1221372622b89109b8f11244884dc58eba35926e1c8cf1091370608081709b7f30445724dbd8eca1ef26ddc36d073d36262938d889b7303ec1e04db7881e0efa6dac12d1a1d36ce2058101081d36c627786509b5f365447d4dad847e31226d5c8fb09d215526d4c23f0f21210e421844699af2b3466b8ac89b4f11045664da59126248a6d1c8530f1936862a487f70d12162a6cfc0e70745367613987be9b3708fc1cf48298d6623dc491858f0eb620a4449884915d136663bb88489b2f112c2104d95803600743c04d938c3a34b2618ca7d146e1de46184d91847e0e9a6c7c7a915c1363608b86649b17187431d4d8991261ef26bfc485124d35f6224891c9aeb187431e4d7385221f9a6b7c2910fc535ae2da86cc9ad31e0447d4d63912a1ef26a4caf11a73251c5764bf986ea0f424a6c3f907020eea4a5c5310f851f0644a87be87532ba43e08ac11ac635bc6b9894b07522af411f8ac5089208d411e875f1ace2bd42388acd1aea2fe43af8a79146602940fe868f15a201244a64bf98992122c69c8af88753112411f8ac50ebe35a41fb8ac9075211241188d4908e223d45668487079e26ae15084c69297358c3e08ac11ae635bc11f8ac5046a08f41188ae90ebe29e451980a512962af408083f70d2e0f045648ad106d60e0c6368acd0c5218942438bf915ba0f441e78af50cba0a8c3778d6b0ac9252e6b187c1158235bc318823f158a08d41188ae90ebe29e45198d7d07820dac1c08c6d1592189c314811707a600346bf82a31356252a6becd630f822b046b78235047a2ba43af8a791466029406c8d7f022235f40a881fd0d1e2b444a6cd81001a252c4a6896500d6361e42b8d8589fa1e326c0c4f30a5215925fcc75f10aa1e346b384f317f236026bec7c1158235f46b74d838c4e300a6c0c75f10aa11943c6890d0b8e01aa6bfc14d1afb01246bbc68f15a135ce6b78d630cae1f04560823f158a08c46bb8abd1ae60eec1e1836b07020364564811707a60a8c0a64d7b822e35e624383d09ae711246af8d729aef02c4057809114fa04041df8167070e0e0409f4d758c5235b26b9cd6915d135be57482310f822b0411e8235047e2b146b1875f15aa18746368d6f1ae3357c57a4d6f95aa357430e875f14f228cc052806d146e21543c68d2709f22b4434e8abd1ab218f436e806b12ca25344a5800d016e041c1e084491acd35b61be88f69a9305941fb83c11a922b226b1cd6315b135ae27786529ad32bd46b3c855121d359613987c29ac72ba43af8d5f15ea215433d8ad51a4e1a0c5684d618c42188c5fe4d5f928a2bb26aec75f10ae14043c64d5b8c42356653c8a33014a03740728bfc9a9311c45668bf786ea23da3e0c7c115ca08c405980af012601bc6a982c904d20a1414582f30f06354c5768d4915f22b2405a80b301260244038806f097a12441e7892506d60dd44498acd11de2fdc4474d5791261f726aac49107a9354e3fa8aec9aa307f4071814a929f289c4a74c099812023a6a7c30b1a9b0c1426349b7822e199a4aec9b70b3225744f74d49816a02cc038806f115e24e444788ee9357053c4a681fd12fa03ba4b9c11707a51f063e08aec92ab123c08d895186da0f423e0c23115d21d7c3e08ac5047209046a48af9112a0a7c53c8a33016602bc05287bf0f7a09a4164880d15a214ac2978923124a0cdc0ef808f12e625d44a88955129e26c44f489ab001a09ec1b9849b11ee0b5c3168d4b906a20bc2df85989a9324e457a8d4190aa2fb23e0cae91a921d7c3c180b5016602bc038806f07ea2b246a38af912722bd444788551a821e3456884ef101a161c16488ef0a4e09a444987c09a8f22546824d418ebe21546938ad51a8e35026a4c75f016602bc16282690f7e351e44a894115f1351607183a09953039c6544d43889613226a0c7bd0a6219ec56c4d3f8592224c69ec2690f7d34ee1b7844b073d34e649c8aec9a6f1fec3ee4d3592ca01aa699c61d1a63039c31e4d2f866a0b5a601c94d180534b629886609a5711844884d2981ce0e82693c4ff0f19349604788a312f2282c50f4bf997f200324f3ca2513cd11fe27185cd0a4511f623f807708f9348e06981369a430a2c1664d1f91660a3c3ef4a318aa228c268ec5d70a39346e2a78d190fba19e445988b1026a028a68cc01f0a9e1f743f188b30529345e2eb85229a2b1dbc3d64d1380920542607c6f5181d34462a387dc9a1f1a0433a4d078e0e33e265ec2810595324e14183ee98f732b45284a3191621f72159c2b3148200a40138a308e83214c3d442b3800228e41598d070e81315e13487e68e8332f4159cc9314a232b462b8a5518f60acc3a08a449927315c0008a39021a040463d816b0ea2193a63dc001147200ac01283f70802291451e8cf7192629a4530826911ae1fa43f98a5d149a31ec2b2875b1a1b)) (q (ReplayFast.packedGroup 6 0x12e012804a8c1702b4305404f804a013a075c02701d53b360598ecc99bb1fa466e4ce7808a339a68ec0331a39345e0198d169a470104691455b808a156a2a9c0450aa5155e02285568ab301142ac4555808a1552290c0330a41015e01f80568c3702d430d4105805e0412083c02f020d0426017810886c702cc1b1436781660d9a1b4c0b306d1081e058820680a700fc0294055807e0152621c2fd188530ce0228c32826f010409b4139808204e209ec041027904ee020813a8537010c14d429580860a5209fc041027d1476019851c821700bc085436581660d92133c03104cd0a660218298853b010c14e429780860a5a291c0330a45147e019851e8a4b00cc292426580620992130c03104c1098e018826284bf00c412f4e83805e3a0a716c5cd1c5911fe019847e9da320144834ecf91e60ddc121878e9d9b0c441b24ecb87123972764c07b09053b1e2d786c29d8b16bc4274ec38aa21f9a760c5af0eee22ec4244ebf80a2162a75ec5af0c0d3aee2a486830b053ae638387589d6f1a0c3384eb589422492759c05102e13ac641f86ca9d5f0b7c1a84ead8a2e1ec2755c871109217343d44ea983de1102753c62517093a96435886d00f93a8e173843e9d4306bc488497192e2023a74fc31705e53a762b3856909a6141a74dc46912213a6619d8339079d3a5e071846907413a560d783a092db01ac505896c9d271c2c748c6250cc13a3e478878c9d1b13bc2b14e8b8a4e19c2744c75d1711253e4a7800c99db33b421f49db9446276a743c32d06560f3a742c2ed087d276651389d89d0703340db81089d03089c112843e9cff149c3ee4e7d862610fa73dc893126939e613b87690f7d39de44a89229ceb0bbc21f4e738e0e248a738c50d0f5139be2a086709cdb1cbc49a4e679cce1ef2735c449121d39a63128b869ccf23c43334e6590d62122731c5170f51398608683f099bf111c21f81b91815222643e8cde910f221c03d888893bf28944ef4e5f8f1e1e543b085029cbb0a2c1f54e5b86ea126c2104e5985220fca72bc07900ee222a25cc1f103ea311225bc4b9013a12da72ac5310cd1394e2518e518e2a249a6b7c77b1add393e2a985f50c0623ba726c4a91865392e1a482f29c931c0c380807c8dfb1bf437f807c9c8f01e403d847a9c8b07d425d4e43877e0eec0e181069c8311445b54c3f987e00cc3d64e3f8eba349a71ec375090e0f3a71dc24f0f5533260218cc89c7300bc01986509c6f1ff43d84e3586de0db45a44e338cfe193a718c1f10cf138be3ae875f177925c651289709c5b138c2da4c9794be325c59e4e2b805e00cc3294df595ca37d457a8ae111a2106c36786e515aa187431d84ff15a2243457687f3087928665128a189c53023c08e8977143a262a713c36f073d389625583f29c470db460a4e2190aa243270fcacd1c2f1b3c6524dd3816a02bc29385311ba5244e224891299bb02d405988a719b938161c488fa9b57211c3664d5b8eba36a2468cad91bea2342617c67d17d5234657a88d11b552ffe049806f146e29f470b48d19bb61b3c4868911061e214c20d873f146e29f4372874b15aa19cc3388133025a32946958abd159a2b14468854f0a92383c0108ad115c2082427f885f0c76356c32148d18a4e2b947028af9146e29f446887bd112a2ba45ff8849185e212a702c75b1c1523460498a3714fa02544688bff1c1536ae5648ddb15f22bd4576873f016a02cc3678dab1c3a2b543a586730ce204342a4849115a2243449283d110a6224c47a88ef0c761fa47024e1d8dca106a6d5cac91bb62be42488daa9c031d9444a8d9c9b5736ac086873f0e9619ca6d5cddb15ea2bb439f809301221b3c25e874b0ce619c45648ca5159a24446958449158a38041c183d515ca02cc0578a7d012a09a41398ac108020b344068daa9c3703ec1de4d6b803a03446b54e19908e111a70bc22d17fe0bca70ac09100da384e06a81949c2302440368389071a0652707c76f1c15383600e854f026e19e2705c38111f53826449884a9c0f13fc3214e0589fe2b82701c485124938060488a7d026e348c06884409beb1ba420dc06d00e2106c6af870488371be420d4dd1847e0e8a6dfc0b5015e29f404a858b0b1a142c2ad4da795ca2254574496582d22af221ec0b50166214c42a88ef114e2ba220dcadd15ea1b3c21e8ad915da250457c890d1222214c224841a90530a143ef443d8e7e1d2c21e8ae115ea1b3c56e8a79014a28cc576894115f234ac4868911194a2b14430885f10aa11242328acd00d62ba41c18965144a20a44b88925124e17c4388808f114236fa21ecdf30e96357c03680710e0a2bd46d386cf1a723744367873f087a247c57a8a7d012a19c4339810d129237d42aa87ff18a537d627484e10a82194456880d902022af4486814d10a601246ee87a8887b247c57a86710ce6153c6958ac5087a1fa44a4443d8ede2bd405a80b3012601bc51b8a7d1bea32944868911159a214c2248383192223bc3d5889304aa249401082f3090a034421e4dff809215926fec893124937ee1c48df98ede23ea6fbc7eb0fbd369e6d38df39bb62be26d3cd5f0d9e37cc6d34df5923e25226f9c44912222bd26f8c76f0fb9369e56c8add0e16369a66bc4850922122c66b4da781260244037806d124e33e4242848b15922b341c4843f0882) (ReplayFast.packedGroup 6 0x1c4c6724fd592e23f545f04fe18a0230227efc75f16813f7607281509fb713fc2b24fd98fe633327ebc0e501ba3f5669a84f5129d3f4e3b18761129d3f463108623129d3f3e3b887aa9f9b1dbc7ad854f187d3f2e11282f09f9303a40708d3512d2300c4b1826d009a0aaa7e3c61d17413f162438b5c9f870e2c1c68a5a9f8304b47dfc68b0a9219d27dec2910aa23e7a7ddc0a701560aba7dcc1730d8d3ede27f863b11e2312a7dac32f06720aa27d9c4d911ed3ec631e86431f02140469a4faf8c46038431e44f58c4213d431d4f4587a23a647a2811e9f5b13fc3ca49b382fa26cc16c4fab8ebe2e6a7d4c77f1f4f0b944254fa58c3a19927d1c36f08aa3e8607483a09f3f006400a80429f3b01241564f9b905e16fc41a4f938ede219c7c94f998ee221cc3d74f97809215a27cac76f1f271fa43d54f918ebe215c4174f578ebe22747ab4f8f847e1e52659c33519653e362fe8e2c9f1722744924f898da23d027c3c8a70fb93e16277863e88a70dbc2294f83874618de47886370f213e06310862318053dfe31689529efb21940358a169ef7134c29e4f7995c62a9c6044f778d023dd609686729ee71dac7b8c62b11ed3dbe138826d17c53db622583a09ed71a043254f698f5a1ea4190825e9ecf04b41f6445388a63d9611d839e84ff0abc156820b04fd3d8e4c089909ec3126c1e84f5f8eca23da7aec6030aa53d6e3b787eb0fb93d6628984ec9eaf1e3c5f08857180d3d5624f849d18113d4e47c83ec9ea304341f64f4f82f22ff27a6c98112d13d2e2e58d3495bb2b7400c8015002e27da006c505001a27727a4c36f11ed3cf679e817a9e8f13e429d4f45931225d27a1c38b052d3d06280863a9e7f1d7447b4f3d931e2f8279dc6250cc93ce62258aa89e6f0dd41e74f3585c22132799c7370e720062798c5f70c02162a797c48708a2131a796c2ef19bd3cae08b86689e532d5c42a8b529e4f01241574f25911201f428d87ae9e470d241a6822e9e430a3c3f34f1f85de3a944254f1d9d4a212278dc0a10bfa214454c82f09e331fcc3ee4f17808a010433a4f1583e604f2789c6010ab51f063b287c09e0b3c14788c48b124d3c2e7858f0f979621545dd4f0d83de0652785cbcb1e022eea784ce2f1e0f21543c64f0599f22d22781ca2b14223c063af878c9dff2f1442a8bb49dfb126c4934efb97762cbc5e18dc516b93be6018802f077d3bde3bf8ef5870a23ea779c8d711be2122778c77d11f53bbe28a85849ddb1de43ee4eeb870a23ec11183ba9dd30ef41e1838504c1015e05780569dcf06543654ee59612045c5a84ee38efa3b863bf80209dbf19440e2864a9dbb04cc1f64edb89c6143c7664d1980360e1c68c4ed980f2065276bc04500861f9a76ac75d04e63b4e47b87c31d9f19741e94ecd90922a644484d9b8f5e2a5610f8a949a3708fc6264d1981f62ae61df83bd063e098255ac5b10b521aec28f864a95631a54556c7f7120d2aa61b78d9a954b16c42764aa18d2a2a7640189069533212418b8850952b0c4c12f4a91847a3122546c36d1d9d2a263bc8d1a950b1de468c402194d60082540ca57151129f65298a8494f7291c5404a7394e629f252dca7714f528ae5338a2a944f293c5134a2594862892511ca3b144528765318a1c9423297c5084a0b947e282a4fdca4b13f527de52d89f6814728dc05149ed946e27b24f4ca3513d100fe016803e806b28b401a49d580462752517c33d1d99015e016805680a700b40294055805a0152026c0a70099012e053804a809f029c027404d806e0132025c0370095013e01b804e814728bc05140198032028a00bc0170145005600a80a280432ac40104a89953a0082542ca9900412a06546802094fb2ad40104a7b95720082515caad0041289e54a8020944b2a240104a239502008250ecaa900412846552802094172a1401049fb952200824fbcaa1004127b653e802093d329ec01040998132008204bc0970041011602280208087010c010403f807e008201ac0350041275651580208137026c0104041808200821bfc9d506fd01ae4ea806a801b2754006499d93aa2672047ca0b011d256650589589397282c4f6496b943a25aa4adca1d12b5255e50e895692ef288c4bb49539446254a4d1ca231345262651189889303288c4c049639446258a4e0ca27138127265138a10938f289c4fd49c5944e27a24d8ca271361268651389a092ff289c4bf4979944a25e24d7ca25135d269e51289a6930b28944c2462f93ee18ba1bfc9cb06fd270e4e3837e9383270c1bf497993820dfa4bbc9c506fd25be4e4837e811f25e4047496b92ee023a035c96f00d525a64b4806a92b725ac035400d92b600324acc9590019255e4ab800c92a7254c0064c3b8efe30ea68dc0191a35346600c8d18984700e46114be580762f92727c0451c9d36be06a8dae9c1b00647064eab8ee23aaa64bc879192d1f1e3b287c69c9b01147264e5987163962657c383195d347e3bd8d1e987b011461e411f8072047a61cc77718710d66055835883ff02a40ff40ed804e03b2077c02701dd091e0148246848700a4121424980520922122c0290489048601c8120823b00e408e427d807609f213dc03b04f509fe01d827e8a7300f429c453d807a14f229dc03d0a75141601585048a0700ac28145078056141a026c0250099))) (q (q (ReplayFast.packedGroup 6 0x187c31f878911ed42ae0078013002229f434990aaa367217c36d890ca36332cc80151af8bd646b626a8598a35719e433e8554a3531cd436151a7809e05328d2c0e72205468e30f863ca3430124527519f899a06a4263519d927629da8cdc5c10b86362a8ccd197099206ac0d38d74a32f06c40d68d74a32b1a2c3395193885e0bc28c8c451121d463e22b890ea31b11848c5c0e1074146263438672a197004c008800f0042004c008800f2196461e4a28a72a307090422e839ea19700cc01780130022003c8658a7d1c721d2c32950cba306250453b80130022003c1b58a35145a008c86589fb07060e245128a4708c234ac5f6849107a20f3c1cf84c903561b6c4928cb7039e0ce48c2c30d1811432e51a8a2d0046122c2288de9194a405c65b8421083e13240d586db180e432a8c1c94114ee004c008800f19f2249c53d848b071227ea8c0c4a11d3224928bfc2ed109545f63778652a2f712441e75175a2ea24328bcc639074545de4538fd8a2eb23dc3c2863aa2e708fc3c7517183f2059a8b7c8b7116a028a8b6cf8122d7267c12151698ec21d8c601516785960b3c19f8364a2cb09cc15451638d0a241a8b0c8f10c7d457e47f8758a2bb003c008801322b7251c01051598d2238e28abc6db17f945563858a76a2a718746c65151867630228a7c7c3022a3dba8a6c80f120d452e07491498a02451e27c8bfca28b17f436551438cfe38e28a0c67b0c9d379e1208de6a27f21cc438807ca27b09cc3b383d30232254a89dc101077944e603c8077111d44de22483c0a26b14c44db51338a6a14dc5f1513188ee11e403e512f83161b2a896c6190b1544ae270855aa253045c58a5127862e1112892c23f165d448e2208315088d44860f1875886630cc410982d6a23f32d422283471d3d447612d87aaa2371d6c871d0e30f19446623281fd099d445e1e890f9091e25c288ac78f222723cc1cf4ab5a17e1b9481886c7156a1b2a888c4ab087d2fee11c8bfa9f0f1ddc7c3510f88ce4436430890ea2171d8c1b888f6a2130fe41f55107807a301c87d51058cf6192a881c457074144064618934a1ff07ac09b50fd8ef21dec51550fb8bda077c5f050f987a20cdc1e950f78c4e14a433350f585160ff416550f381b60dcc1d04cab8c9e19440e38caaa1e31e8c3d285dca1df145483850ed802e0064020504d8a5214b482650eb8e1e3392874c8a70fbd439e01780330ca9207e40f8862a1cb19d43008ce6a1c713bc32550e18a36377a86fc0ad014e15a456750dd8e1e248a86dc70b172d436630f86b4a1af032c08250d5928a2eb2869c41f21a3083417f82d8a19f084412250cd81ce0532865c1d9066a2f82864c41f10462492863c61d163d43162b690c389c2147a860d0bd17c142fe372864e99eb33d438b50bd9fa623da85dc943179942e627385fb0aa542de84e8b2aa16b1c9c3918f9ea16700dc01d8aa3047e0aaa858c0d90d26193a64fc883193d42be7dd823f15bd42b627d8562a15700bc0198a530df21952854c6f90c9d429e01e80390ccd42964af804ca14701ac4fa4c05980a34d2815c76f2055427684e8f10a14325ac5f08a090e2e187c603909f89f61b4431d509d86de2abc5348aeb0916112c2298d3b0742108420f8cb7124a08cc0ec80bb03460cd4047896b17c2253c4da899305b23dcc0be509b8df23fc284cc0e70c7d425e34786e51fe12fae3418beaa12b1ef44788660a127116c4885033871640ca848c32f06720ab2847c30d121d423642e890ea1171a2c7ba50898ed209b43df50878c96421627190838b9a147a840d0310ca541fe7d28ba0a0fb14c42b1507b92c625a283cc61f0c7541de2949064a0eb1464838507381b2194a838c67d0c9541be05c811ea0db1a04327506b865a0ab281cc6ef0c9d3fde81c81fe843308647fb50698d422a72833c7ab0f5e200c28e50658c4e1982831c7eb120d41864308c06a0bf1874330505b8092416a82ec7f719992ab63508aaca0b73e5c2b384f10a7941663448beaa0af0f445a84c5d8eb6317282acf0d0d95414e34a8ff0a0a317ec2da503ba0761b0a827c8670f5141364a79014a0970e3447d50498fd21dbc43c87aaa08f03646e850458ce6410e08683d0a0830e2c81fc77f11f540f61c58c249a1b09a4686503b83de1b2a81cc96b1335404e0249012a06f0a4c3f350358b1e2122819c28d07d540c60db80cd02093dee2b38f7b0ad140be1398f36a04b0dbc812502d84e62efa815c7ed199940a63b187610b962ff2659c36f0742108420f80e103b232ca813c86f1239409622a8e94a047172c60350218a4e159a80fc233074540760738f6ca03721bc3d74d4586de11546a2501985a2212a80bc459121e0c0c20f5015893e12745f05013993a17bc2b3501190c22a427b0c3751ec1403e20f842306fa05f2806c4fb0ad1402e56280150032005c512500983aa03040be500783b607440a75005931e05f2801c6df12b627fa800c017141533166628a449fff3d340764ff98d023fe27fec6690cc2031408e4ffb817218a43324ff9825a0fb468783f107160e3432584e100853fde41382d89feb009c012800102993fce28c87b09fe314643254fef9c4e114c7f6c23317f93fae31480c10cc93fa6289864a8c5f001c005862e905720ac16c4fe78d1a3dd2658c71319613f962f786609fc7) (ReplayFast.packedGroup 6 0x487c2639229244a0cac911922109fa1e543c6820b05421d7413e835918e626f2911d21f245248941349211098e0d4c535802d00620c141ab8c49147e298c3fa82c8a443484490f84c72452489419584c9146a008c91081ab180e26ec911835914a60a847d65225948e004c008800f2422059c5218f3713f6243c9125229a422291c90f84c9098e059c51a8a2d00460c2491481ab0b9625a469a89a3245e0f541e781cf11e60de41bb895309e61e4412182a706aa15a42b285e112e148be51a92290b96008c908921f098e0c2426481ab180e27cc4dd832b24460d6452982a509fe48b62b4922b8aca17843055229a422291c0098011001e487c26383090992059c52190cb005e00c4913922109fa171442f856914e60a949068a3f077e292c20083751446051c1e8522180260044007921f244e484426484c72442488c53e5227948e004c008800f2422059c5218f3713f62444912d20d14e5488e51a80232446301c4dd90cb005e00c40b38a43077e473c678832b06b20a7c349840ea44733c40fe8693147548869088a47243e132451a8a2d004613fc321863b034e23d431186210c6e25a41e7820b12a5487e0b3921d9486486e865802f006244da90cce6b0781485e38f86c6a42b13c45fe516189fe4584693521384d20f52908ca6b148e1244907c94114ed473e67881671486432c017803112060efa678c1671486432c017803107821124523800f0022004c678837513f64834539891102ce290c865802f00620f04224800f0022004c0b38a43148e33c41ba89fb241a29cc36790e714a61b6c36e91cf14ee124451a8a2d0046243c4928cb7124e1324263832f03a60c24604520da19600bc018920b88e20f02904ca23240f045c1ea520589f218ea678ca4719e21244901d1cf14ed480651a8a2d00461f0c3df85ef17c2301c2808c750f1a08d42e58fd10c7547fe36989109e9b3d340754cf1948e0f4408681671486432c017802d0026004400780310782112426481f902d2288c08b8a811c72294c86580130022003c66189f70c3e33c28fec61f0da618f28fdc8930fc947e63dd86609ecb11747b251f7895a10fa6a6c45d1a9a0e7a8fac2890fc9032607080c8a3b71a04328504585da111a821c9a3048940362f687bc82cf01d40398395208a120c8fa8a77001e004c008816715021c948ed8a3b2086403452390cb00ea004c008800f090a121c4fd843f23ee24d2821c687005e00b4101812b02d14036523836d001e0044009904514e6476c51d81671502410c2308687005e00b480651f5801e0044009904514e611848ed8a3b02ce2a043438a4706da00bc016849107a204348065045948e24ec53b8d07148e24ec53b849123b628ec00780130022059c540868706da41128e9c345109546161a784bc82cf059c8c291d2a3e70bb42568446a01b05a40fc84c89d0f1b4c695499988c2131a11bc2f30889059e8f98a53148e476c51d836d23ea1a74527918514ee3e844aa8167091a3a1c26681ff132e26644b1900c82cf47cc52991db147647d434e8a4f0c3a0e5451a8a2d005e00b411b896117c214b433086670bc604342b3804b053e102c3aa81669fdb08ec7f64237948e0db48f98a5323b628ec8fa869d230a29dc7d08a4f0c3a28d45168023201a257c4b189710a5a198433385e30232158c27d84f112d2253c22e8237073d3e8622f8fa0a01b004c008800f201a118449d8a72a39f2504535500d87420e7c0708a35145a008c8e7894f046608dc025900ca39f28d401184f10a52362c2b185650b86473c02551e78e2614b43305185801e00440098a4723e6294c248919906da0f4408d918523ce29ca8c2ca4709220db451a8a2d004611844928bed1a560e7c65b8e990db64612806cc07233640328fad1e723e9350e2438d42a3ef0d2405188bf05e547d68ed8a3b072a01d4039802f005a004c008800f14e6120c23091f723ea05a28fbca470cae0db486580130022003c086813f03d60f440f88487088227ea8fad1db1476291c865807500e6004c008800f03f2080c2648485090e12444fd8a77088210fc0cb871f126a0d243a882f31d8e028a814ca35145a008c6c5879520521e428f9d1db14761a4c71c51f183ca04fa8f7c7f9120d476e52391db001e004c008836d23ce29cc8ef8a7d23db1b3c71551eb806600bc33d864ca3d31c6c66186790d06149c7ed8a4ea3cf003c009801123cb251401051e3946a28b48f0c927196e33d28edc0130022003c8ed8a5301ce47848d189f6a3c3003c0088013148e0db48ed8a5323be29cc37480e7028234a47d7863d0892117422f88f10c3a1884540864307461c6c36386c321fe163c8f08a270d06330a8f0ca35145a008c70384fb14be25a48138953123a299c10688531065477e2308d28a3b7004c008800f006600bc8ed89f723bb1b9432951dba3ba477c8ed8a76a3bf33e452351dd8026004400791db14ee1c2c540867b1c71476e0098011001e24ec8eccd2b14e5475e49c8a76a3ab1b3c69551d3927e29da8e8c2950fcd473e11d8c06a39b11246e551cb913625c28e4c9d712be01340738502a38f17ec3f344a389460f448e2c1dd124d470e42f8f8f2383171c48651bf817605ea8dec4a302260f428ddc033005a1864341858ca37300cc01888010f6146de019802f22f9273e4ad89cea36b)) (q (ReplayFast.packedGroup 6 0x33c60098011001e282c1dc89ab14be059c8658395047e33c41ff91431446294c07383a70892110292ec9ab14be28d401185c924b713e427a8d3499e31ecc865801119e20a5c1a28446a4b3112448886cf0da647ac53e4f4b82ce432c008809d026a3d2a92bc711124d49562459242a4a704d41f952518cfa38e2927c115249b0444899524b88d2038c1d351d3852e0d348e952498da618ea923c625248d491611f8dd111e6312a921c8951249157e669855f05554896304915586a623ba77cc4f30ec21e4227aca2d00460dcc1b88c0289971a0c2c443b98026004400780210772292c008800f00263be4512844b06de26ac52f915514a6059c86584cb144e489427a83ed07d63ce41d08a3f01ce0a1c9218a3a89eb292c008800f00263be4512844b09ea26ac52f802d006212145548a3f059e0d4c263522589ea004c008800f22aa294c019802d0c1e161c29385450a8e295c50e861d24910ee627a90cb005e004c008800f006249141dc8a2524962a0426591bb144d30160b384a9094e028a265c4f500260044007915514a626ac52f8167005a00c427f8c05147e0b2c14582cf143a0d4c3ae8d27189608e4120923901ce0e7451d84cb2449492e9228011001e004c01890cb005e0ee451284f522aa294c0b3802d0c3a492c5278c05147e0b2c1458a1d0a624922925d15514a6187427a81672196492c29386672492043453183ed07de0a4c2a384a90145492e019802d0c32161a924c9ab14be059c865866719a633f60868cfca48b251492252478e161992922d0cb005e00c403a8073077e120a910cc9d0c1513d6865802f006213d491052438252028a920c493220d48f631a88f7017a083c4bc44f58026004400789ab14be45545298a2d004629ac91b8a3f101a1fd45278a1d09fe1d743c68c4b061a08e491c80e101ce03a491e85c50b9613d42b48c03247f257c025523d946a28b40118c071a6a2584601804b247714ac2b25239946a28b4011863f0c8623d47c085cb1f4234d291bc9ab14be28d451680130022008c007823f180a289c3f98a1d1b5a31d428084f9246a0dcc1b88c0312a647241d3845d08be25a28e4c9ab14be13e4280823f146a28b401180e723923f2418482aea46b26ac52f823f146a28b401183a31eca039c7e44c059356297c11f8a35145a008c27f8c4b1f6e3e3c47888f30ec61d842e5863f1f423d9460251ed8d3a16128aac011001e004c77c8a2522aa47ac8ecc6cf0df247628aac013001e00448aa8a730022003c0098ef9144a47b46955233892a30228aac0130022003c52b8167219646dc4fb862524660fb4086866512764552919c00f002600448db89f7090a4674918c70b124d48be25589faa44f118464b522582ce432c1f6810d025a295c8b8c61d1bc13be68658ef8a1eb1fe487a44cb82ce00bc016848507ce45c426552238c3a199a910c3bf1485487e36186051091484645f87331269483e1d38371053e0912904c1d103a6249a8e7c34106c946e646b89349b6f04b43438cc294df0d2c14b49ab9b6e26ac4a18a6e9b6f004400780131b6e008271bc75b0f7d36de0078011002629cc4d58a6f1b6e289401980311c6e406e4298bec9b6f059c865802f00620fe41df49ab935636dc5314a3784d20fca4d5c0130022003c01080130022003c8658033005e00c44d587af10a621e4539890f17da11241e08a4293571dc4533875b0026004400790cb146a28b4019802f004600c44d58a43078211244a08a77112a24944918d631bd2125424985ed13f625c49068a73121e244442e885b0d9e34d432986dd14a526ae51b877114ce1d6c4d58a57241e1dc4533875b002600440078a37141628d45168023112a24944918d630f82125432c85ed0a6a3dbc7eac37311ed3d2e14b83f2935726ac44a920e99e3059c8658cf093570e540098011001e282c47e816721961efc13489ab19e30fac1f9812d082126ae0b38485124a29dc2558a4b089626ac69d4a378026003c00890cb005e00c451b8449078228942308a73004221e48dc4a378026003c0088a3710a646e4010432b866e0caa64bc21504160e7a195c32b098d28de009800f002228dc0104a478ee2406a51bc0130022003c8dc88791e95059e8658a37005e004c008800f0062059c5218a6b19e2297c1e08449148e28fc8dc8853192e3d2e4878a72948f004c00780111e9628740b38a43219600bc01883c1089248445238a35145a008c26384c906ae0d5413983cf11e60f543e187bf039e489c91285ef0356172c6044f4b99e2297c6dbca6b006600c43f48d1499e3004c008800f14d648445238167148600b4018921f098e0d4c9108a272466295c678880d24460b3c1348401241133c690880130022003c678921f09924884513923314ae48c426391cf0612282c6db835514a648bc7a5869d14753d2e30e9211148e28d45168023022e07ec6c683d50cce17b413589711e963f52919c68319e148c69088a47002600440078cf106f20f44087811914761a2c540522f802600440078cf1242246643418a80a4530de431188f6a39f004c00780112442289c9088a4719e2487c263835314d64894134922314160a84139878f14c61d6c3af87f31456229c48787e114e615c443488ee9b6f473c67881671486432c01780310d2e36da911c02d006220341645221a422) (q (ReplayFast.packedGroup 6 0x300c4b08111234d293e22e8241074d157e2aa8678814726ac52f80130022003c0b383b900e60fd451283fb14460a7c3ae83c5146a28b401180a323d6439c52b868f149e14c466987bd0672157c4fb91b714e611848798c9704f626a44d6894f0c4e43dc6338d2d03ba023a2afc011001e004c5128167078a28d4516862518be34b4385870d14ee25d449d8c7314e6489c13d40a38026004400791d880e70ee40098011001e028c4fb807314fa45642af8a25082242ac3498a7323aa439a2afc0130022003c8658033005e00c41e0865308921b3c37c891114e501ce4d58a5f00e6295c31280130022003c505875d146a28b40118c05144638ac11f823d046a290c6338dad0abe334c3df85351fae35d48fe86d50da229cc6038d35241a2f846018a4b06760cd4678837d083d3f5e51a8a2d00460374899835506760ab40a484cc8abf26ac52f8235047a28d4516802304e20a8c5f089710abe03947eb86d1180d38ae4d58a5f002600440078a0b18ea13e4280875d180a288c0398a570c4a28d4516802318ce36b47f087bf234238ac7da8d7517c21b546034fe180e6295c4d58a5f1b5a18940098011001e282c3ae8c67146a28b40118f6f01ba04448fe9247233a29ca6d6c1151b5938ae06e80e505560aa40a28fe11b5b1c347d24c059356297c0098011001e282c3ae83b91b5a059a051c9ab14be004c008800f14161d741dc81670146294c6028dad87ee28948b9823f1b5a31d4625915c980b01cc52b861d1356297c35280130022003c505875d1446319c60290610f7e40a408a8111237638ac11a82ab055205147f08d7514d61b748c350299356297c0098011001e282c3528a2320c246840398a570eba1efc4498c050c3a319c7d2916f205207f490091bb9142480a8d0c357047a0aa2814c07314ae26ac52f80130022003c5058a35145a008c0a5814f01ca03747f084cd05520cec11a91329fc326ac52f8a35145a008c1ab8355054e3f84814516f8e0e059c0098011001e07ec38a81df14ee132449a8cf1245d4186602807314ae18744d58a5f002600440078a0b0eba319c138826d1c563e9483081fb03be428e0a782a509994186138826d1c5618744d58a5f146a28b40118be12266271c06e8d750c7e157c0a58501054607f43709061189138ae51a8a2d0046493a602c07314ae18744d58a5f002600440078a0b0eba319c51a8a2d0046199c66987bd022a04441388f6f17c213e426f89c50f1a16fc410859c8abf26ac52f861d0c7e13e43ae8a35145a008c0a68151022a04440fe8f6f05560ab411e8355240106ce27f8dfe81471b947154073806600bc0098011001e06cc03991dd14f901ce4d58a5f002600440078167036636dc5118a0b00e6330c8f48683234101ce4d58a5f0026004400783b902ce06cc2af8a770e3636dc8b78073241a29cc5358a2314161d743d98a35004604341ef83e1026a30140518a4f09fe312c0248d271f2e0c340a6885f2442039485140a39356297c3ae80130022003c34191bb0ce2149c2a288e91ac6028c1a882ed145545be009800f0022288c5058a250822450c52980e71b5945762e484f9239213d491a4f4b946e1efa6d6c9ab14be08fc6d68c75074e0e8c187845f24b930167a589ab2196004c0088c05115635a2602c9ab2196004c00880a3115a35a22afc1b300e6059c0098011001e1ecc255872f1e9624d48b7802080e706cc35281670cae004c008800f14160ee4525915d14860fdc511855f00e629da2afccf1091637a426488a103f6478a039c0130022003c1dc8167141606cc8ae8a4307ee288c4d58a5f0abe294c039872f180a1a0c527804923d204d40ca91d78e961b1a8aed21b149530160b389ab14be1d7439786710ce6149c1ef8e7b0f7906ce6028a4b036633c6225921c8367004c008800f141627dc6028a4b19e226ac52f921b148606cc430830914d629cc263848b23ad06ce0098011001e282c4fb8c050366292c67889ab14be1ecc1dc8167146a28b4019802d00460fe41fb8a2318ea08d42af8a530c3e18fc31d80e501ba172c6038d35180645745138683246e149c2c285890c32204a91bc9ab14be1d7451a8a2d19a6137c13882a10b2a2f8424484c6a2bb012491d455fa19601d40398033005e00c48ae41b3949633c44d58a5f0eba004c008800f0f16486c52181b306f609b447b861f0abe29f49288a26a43726ac79c8a5e8367292c0b389ab14be1d741dc90cb00ea01cc019802f00260044007803107ee288c0d98a7d22bb194c1e0891b090133c64d58a5f0eba36b45218c4915221e3411a921b1356297c0098011001e0ee40b383f714461d748658033005e00c44878a73078206cc53e891b0ca506ce4d58a5f146a28b4011861f0a0213e447b837d12a625a436a817503fa03940d94c05801e004c00889f71356297c505816700ea33c424284ab180a129c53b85df06c64964512823f1892214c8ae8011001e004c512816714160ee42088a6b124e249438388931eee294c308923711dd49664d58a5f146a28b400980110046003c9068a73124e249438888a117c225c492c886110be34d4930c46524bf1b6448852599356297c3ae8a350046243c548878d121a11942e38c0699e3003c03987b31e96065c009801124b233c45125259801e004c00889f72196483453992590881) (ReplayFast.packedGroup 6 0x120c42986cf15d21d64383873b19f2248c4938ac9112612142458cd7159a3844360843f03262ffc424527390e21444424860309d949c62288b48a4df11c41c1843e9d9f23d4767508397be420a936cb4916e238045b5526b87de29bc1f65269838a3474933c01d020d4996177884ea4b30efc1dd81c324b1498e1c183bb24bb11b4237807ca4b70e143ba83bf07761eac3d681c30bb24966191807ca4a30e3c1c88a7aa49f12b44608934a49b1fe4642514fa12a1984334889f11e2189c314914ea477100c2028052a4730c341cd806b1a6a23dc50b87870422218c3b58c02a45f13c431c83a707420c34107837317f9489e3ba87aea43b19fc325521b8bb6071c03e4f7f8c563dfa906c38322753aee30c87f3159215243418ebb2436487490692270a4611fc2ec922f246a46ec39392378eb2079433b523591621c8c303522f91661f94915c33f11dd489e56487f30a921a0c30c8ebb241a487462c8c2f03e61c8c8dd8d1f14f6032c327521da4362b243f985490d06186475d920d1a2e1cfc617521b95921fcc2a486830c323aec906858b0ede40ac51887e3116646ec3938677025604c40298285007d483600f84e51dda19c43f188b32169480e35990d9124e17ac0eb80bb03460cec4b5897517c2264c4a98fd302f648061bd88f69e7b1ae435981d7034a3cf28f5c61f11ed47a62938531169e478e33d8670a3b31fd48e4c2890fbd361642f8d84a3772b2400b8015003229ea8dbc7730eea29ea8dac6e52281469e4928cb724120cbc5f0519d805600a43ca519394722aec4b651878fbe1f742a18291008945be914837712a545760358a1710c545663c3911298af126c5f783cf1126315a8a2d1450d8d450e55e801700320054511513f86da0f3a898c57f1a3941962699064801f003c89850b5801e42d2876c00f21d9327e0078c9ea26f003c89f4cab801e32aa7fcc00f1ff13ef60078fbc9f3f003c7cf4f25801e3c9278fc00f1e3d3cb60078f2c8133003c04c4f1d801e3c7204bc00f012d010600780408137003c04d4043801e010a78bc00f1e2d011600780449daf003c76b4e49801e3922444c00f11111bf600786fc99bf003c66f4ea5801e3a92721c00f1c8522060078880981f003c6074c2b801e30aa620c00f188101f6007807c9817003c6054875801e21d2606c00f1819439e0e381bb0885432e2ec851ea1571a3c7f850618e16248a814c75f11ed3f862e685b29faf0c548c94fb186360d9271cc1b9032933c644987e6980b0c4c1784bfb8eee22e43f34a7790d20082535c3bd0782100c1304a678eee1f9a52fc715092a24a248ac4611229295e28084f917f5292e4868911124624940d6830f0c7617244b68a1510c645d41cc81df11e602f420a87bd0f7e17b410a8337078e023c4b747e18eee229c3f04a4398ce14d451dc59d09bd26ae3ae83b902ce18dc4d54a358c321fcc2c34a2d8cce17b4332416798922a440b349ab9ede2f841548309180d18de1388fb50f7d15c608a866509eb074c0a544cb85420a9c3e187bf02a2053419781cf24990ee611e8167846a2ff2051c61d0c7e08fc01884f907460e9c4798373232e1e3c4a9830f12d101ce007804300820dac1b6836f14f638944fd403184720dc41d14023822e052a009c0e72489004609a83ec801f26ac52f81670026004400783b9004628ec1fb83fb144a282c11f84f514ce1d7c8b9885510b229cc85589ab14be1e44265863701d2497447b402f8eee22f48bf402d84d24682011c02d148630140fe81fb006248345258cf10ae226ac52f8073146a28b40118a6b14ee122c65b8925098e0cbc4bd8be11442228c6038d5d005a290c018920d1496004c008800f005e29f48db86f9228227dc52b8e2b14ee028c0104e2b8e163c42602c02d148600c49068a4b19e213242458a7714d729ac051c939006300b452190cb005e00c489b80a294c727cc529c04924563e5a051c07314c6004c008800f14e626ac52f8d67014628aa2b8c0130022003c4d58a5f0ae229cc51fc86108c6243a2b8c0130022003c0b383b9005a290c1fa8a0b06ae48345258cf1098e122c8ce44f580e6298c051d0cb182100ce0f58138805b003c00980110042003c0098011005a29f40a09187072a01cc53183b917da26ac52f816700260044007885310aa29ac51588a70eee00cc03ac7f519a100ce3bb88a702ce01d4009841122861fc47c387df05260d8c4778e4f0ae238e2016c0e71356297c52780e7014600cc016863e806726ac52f823f11ea0e8a016c0a307720e540a0829f0822240c4d58a5f014601cc53183b9072a050414f84110026003c00884ff144e1fdc019802d0b1a186453544cb9356297c51a802307460e9c47a845f0c7e140492d40a380e6298c51f80e71356297c019802d0026004400784f507463e8411c80a30a0213fc27c8a27180a1fec54085490995028e4d58a5f0c7e48e47474073877226ac52f8167002600440078073053e0fec1fa8a23144a028c52980e7149e13d41d1800f002600440b383b900e60fd451283fb1446028c52989ab14be0a7c0738a4f09ea3e848ef875d146a28b401182391f6238ac91c878c9c5726ac52f8a35004614044ad89ff236a1b8227ac0e71356297c51a802311ea18fc28084ff09f213d44af8d35009e07f40a84c05946a28b40118d35180e))))) (q (q (q (ReplayFast.packedGroup 6 0x3624477501f9afa024c048809501b2033407d86c715aa47f456e4ea188d23a841d34eb9826619e21d4cae10eb62ba41d48da790aa1e3a6bec74315da3ae45688d3915e2376c57c84cb15b21c1c3ad80951246224c767864b15aa369c5708d2710aa2ba43bb877f0efa15544f68675026635f26d3c76f0ee2369a767c0b5016601c462987990f3a23ba75cceb915d234e45788ddb15f2132c56c87070126024404a871b15ba3b3c7f88ae110aa446a767cae915aa187c369890d10431acc41089229d7334e45788ddb15f2132c56c870711f202d4057809300e21ddc3b8877f0efa2b9457089ed15da3b3c6df85850b1a149c337880d15820a5c66982731d722b22767cddb15f21c1c484806f00da193c06680fb0906335c4934e7f994a2b326eec1931599374e369890c9b7f13942914d0783261b2a629c4e50a3d30c627290ca92cb034c47d48798dd2252232ec371203d132e2658ae510f249d432e474186ee09ac8bd465d899637d46e98cf90e8230c432e86270c5223d447884cb15ca21e45708df51ba6314c568896515aa249c491833b03b6024c04880951592341c8058dbf0bca158c57684ef0fea19348238ac09b7f29e40528a3317c2253c11c879109de00c406c864c9863132c5728ae11bea374c6298c3115a21d0449389230676224c0ed8a79014a024c0488a33012a479c3308be112ea149c2948dbf1592341c3f3900b0516442c5608953047e02e41b983a29b7f29e45198119079242f2683c4cb15ca2b846fa8dd318a62b443a0896515aa249c242810d07020fcc1f6826905160fdc5608abd1a0e012415680d9098605424b2c10d016202bc30e84ff23ce18ec31f896501b206bc5628169157a045c08a8145159215a42e1838114f2029451989271246121419d83f317c209a41458c0723422b02618c741021a314c56884cb15ca29e40528a3300e21d6c3b7877918622b846fa851f016e374c3258ad50c3a13fc33088f712ca1e4449385290792083c8268d5792ae270a43ccc5315a2132c57280b5016601c443c875b0ede1de45708df50a3e374c325892315aa224c576912b1a4d21e66298ad109962b943a08657012a21e45708df51ba6355c56a892311261f742a984e10c9535f667c8ac89aaf043453c80b1015e0294519861d09fe198431d863f0a4e14a406c81af1ff605a455e8117028a2b242b485c30fc609a41458ac107720aaa43ccc5315a2132c572874114f20294519887915ea355c6e989271246076c449833b1afa214c487890d036236fc56a861d0db6479c5f08463180d36fe7f48657012a36fa6becdd30cae02546be87a90a2636fe2a987dc9afb2b5430e8e7f0cc1355e43c8af5016a02cc367890d10a6355c49188931bb9355e43c8af50e821b3c48688530836197c3728ad51b7e354e27787a890f3354c43c8aec9aa7314c2658ae50e82043432b8093012202543d487ab09de08c46a9900b12ca2b5428985531aae03643248d7d074d355e0498091012a40e456e870b1aae248a4b2c0b1015e187431f80d901ce25926a9c7ab04621ea4277810d15a202c40578071223a09545608d5315aa147430e863f09c203640b48abd00920aac13487e29aa7144c4f680fb0c9e40e420d47419d9e2b546a984cb0e8147ee0b8816f019604fa3a0c61d15ca024c04880950cca491c6e98add0d9e37d4374863b0ede2bd4277874112193b3e70e8ecea257214c4774ecf9aa6314c2658ae51ba6199433488f10c52149c491889323f609a47678ac905161f74560876f2255354e2658ae51aa649d63f48aec9aa7314c2658ae51bea374c33486651f4a23c43148ad52256354c560512b899637d46e989270c962b445708a79014a28cc03884ef0a3e1e44272823f046a2b148268dd71599314e2658ae518a61fcc5764eb99afe0fca629c4cb18a637d46e98ae1016a02cc057858b0b1a149c277866111e2248c449878d10a637764778aec9ba702d40588eb898a7132c57280b5015e1fb4629858b0b1a2b5429384ef1b7f187405a80b10cc21c1c3ac86cf0c75132e05a80af1ba6132c6ee8ad11b7e2b5430e86610a4e44ac2c54ddd94f202d405980a5146614c46968669212a23c431486271126225444f89270f862bb457481db10ce3dbc6ee88ee9b7f1ecc32b8dbf22571ffc5764dd38122024c04a870b15ba02c438380b50eb21b9456a861d0dd22bd436787130e2a29e40528a330c7613bc6e9863d121a24440d685c9061e301c5f088a10f8a0cdc49244cb89962b82683ce1d0c9d2ffe080864e94971e4447983a2899702d40588d5f15ea292c3ac8d070995292e3d9865714f202d405780a514660254367841b121a1b94429885515aa2ba430e863d0c76292c27784ff11262b4493a858489972b2447e8d5f15ea3f8c48f894917fe2b143ae8a79016a02c40528a330eb21c1c4938923090a12542498893112a25ac4b88ae91316132c56885311caa1f0c7fe914f021a09a41f48ac089971ecc32b80b5015e02542658d718b1644ac2c644cb8eba1ecc32b878314f202d405780a514660254038880d11be2b048088d7124ea16142778bdf0f221e34291885f0c9e34d406c8101157a132c88c52758ab613a4708c4e7109135c63ae823504da1e4466984ef1ba52ffe32b8d71072a247c05a80b1012201bc0368095121211845f68d2b1ace) (ReplayFast.packedGroup 6 0x2cc56481171b1a199c5168fe508c601ac69a8969141a445c479916f0a6a428c045848d0e3231bc1ea50a3814a29e45198d35222e0ddc4b689ad180e441c5f083d503f6428c13e4fe5822e28b46c68d5f15ea243c0528a331fca0c240358c07141a451c38c81fb091e13228a3ca79014a12448d384c89fcb29e405284c7091a12442478ddd92f6078650687188167085c30e80b3196237ca059cddb042e357c57a8abd11fa0244049809502fe1b4c56e86cf0c3a195c318807114f2029457c89490996363c3a186a3016627b46ee8be1124a2b9419788930fe6131c8c38451182e2b32059c63111fa085c32b8af909961a8c2ae8abd0c3a357c57a8d8f129207840bf86db0dba29e405a80b3014a28cc4ec8c0708c6243c91c830910c221742638ae115d2124c3ff8cdd12ea23bc57288931fc942f607383a69fcb23cc30e8a7914661ef43df8535042a39fe2828953017a18fa6c7c1150e2a1992562c5f11fc927b653c80a5092612545f0443d84aa0f020f0cd5f15ea2af48ef90bd158905fe4f682170c3a2af432b8d5f15ea18c403880a514662bb44a3894115e22be426586a30c7a0374072863b1222243465284ef0b920c3c429895b180e264c0bf81e11bba2b943f9843d1b1d377653c80a51fc62f846acc4931583228449241e1822a1c54904849503c127b66f98d5f15ea085c7438ac50e1601c467c8e0b1591085e55e821715c22b646af8af514f202940498091146602544f687070e4a1c6c57c8add0da6187c31e863b124613e490149ed91a22b646af8af5016a02c40498091012a1d643418ad109fe376c57c914710be21845608d59189627b456e86d320f127b66af8af515b202c446880b50eb21a0c56884ff10be21846ac885515d229e40528a330d8e1b0c0b985b11cfe381c31f86dd121623d4310862312d2254c104820d13da10946ee4e7f9abe2bd40528a3301ca01ac4b689f5134a48847cb82430412083c4f688f7032618d473f4d5991e21d843b18d590c7d451e27f8d2722c2243c48687950ec21d8c36d830b1ab1085e55e88d115b2357c57a8a79016a02c40528093012228cc04a82170d061d6438387250e362be456e86d30c3e18f4072863b23fe243486c86b31246249c2dd9150842f085c5684e1580d6283210bcabd0122024c04a914715b249d410b8add11a2357c57a8ac1158a01c436388fb07063852560ca79014a28cc2308ce91a562fb427d86dd245d085e6af8af50c3e1b4c038863d01ce2b1431d91ff121a13bc27d84f1061e1ebc6ac823104b62b0402482ab042e49de10a88f6a4eb357c57a8a79014a024c0488a33012a1c1c392871b15f22b74369861f0c7a039431d91ff121a43643598923124e13ec8a8c30f03ae17ac8a8523990a6357c4878af4a28f214c6af8af500e2243c2288461159a375c562512b88c6131a881d047159142f60388e0aa08f124460a501f8b621b0a5edc7ef17b53d362c786c29d9f02d405887590e36132c56c4e1f924e248c69a8493092a472a6fac3bf0196390a674cd2901ce33a26c4c4e90aa935f6274855a9aef0c242634d3f87e60aec1f6407195da01c44a28af4883719d43a18678875307ec26440719a7e1dd43b989ed07521cfc20d8071012a1dc46ea8e1e9a7f0ea44688d771a7e2b5430e80710cae1b3c05a80af012a2b846df863b09fe2b447108ae90efa156c3a585849aef1ecc3b78df49a7f38741d4455f832611121d4cd7d016202d43ac8d7d0126024404a807107521dc43b987750b6a27b43618add0abe2b6469f8abd1b122b5407a8d770ca5362631287730eea27b405b877115d21dbc57280a514661b4c31e8f5f1b1647fc48685c9232e0e6442e8f4c9a7f024404980951afa01c41d487710ee616d43618add0abe2b64312876f15ca1dd44f6806f05e62ba448488f900da34fc56a8f5f1aee194c06680fb20160dbc5668483088935de3b78ae50eb6146456885310f7a2bb44498ece8abf024404980951afa01c41d487710ee616d43618add0ede1dd44f6855f157a34fc33d8ad49a7f187c369876f15ca23e43ad80b5016618f406c80e7158a18ec8ff890d0b921124187885315da0f043cd825b11de2b0444990890f7a134c6ac43a99afa024c048806f012a2b841d487770efe1df457289ed016e407c80582651a7e35dc56a91b31b122b642af8abd01ce47f456e8c17159a3f261b791028abf1a2c093855e9b13443c82380e7221e411c074861d14f2029451990bd09fe13e452b8d891f922b0285ec0e90eb629e40528a330f1a48e43c850478c3a29e40528a33006235d431f86dd0db6451a6bbc0950126024480f900b00de0ea43bf82651a7e1ddc572877d13da35f43ad8653019a032c3638add208e2b6431288f706de35dc566504d8dae2432823c77d0eee46aa6bbc8f90eb6189447b836d159235dc3e1866104d21c2c1f984ab15f135de2988d769a7f2b841d4877715ca1d6c05a80b3015e01c42778c530f1a1e442bf8853047e2bb45608d3f11dd407e1d4877d0efe27b4038901f208e194c3478c52a08f1df43bf89ed15c21ddc572901f1afa242447c8093012201bc036809500e22b546df904d04c2411a826d01f1afa242447c8093012201bc03680951b1208c4823c3c10892120460b91ff15b936263ad80b5016602bc3c78c4b15da214c568880d0b0e)) (q (ReplayFast.packedGroup 6 0x18843118be4a6970904624830f073d4d263f988b10a8e1f929a3cbad24622f4a9a2c06d1f3e005400c8017008a1f929a1c06d0de21bb403e41c1820207043274da78ebe369a9a0c31f04c94cfe1c48c830e4a19ec0998135126a19c430192ad262a0d2422381b9032d4cf61fd8f66a6770c841e05339929e301c1b88f64a66f4a6c1f9533580da392444653338bb2176c329533180da096c88e87ad0bb24962997c491179d4cb63378f14a6573594994c8f307a54c9e24883d0a4bb01b492e532586460c841e1497f92fe265a991c06d10ea212a990c6710cf21a2c09b500180da0064800529d80da0fbc3f1929d0fbd4c7e2ff931d8d9a31e4361931b83764aba98cc673262f032c09b5315895a10fc1a489349d5307d4754531391f21f8c7769311869a0a52987c64f0ca61a3c28f530d80da1bdc37d807ca6171bb4365530980da005400c8a76a60f213c424834905e14c160368017002a00644fd5303909221343bf9301868e0bc297fc06d0a323fc43d487ad1dbe176c190807ca5fb17ec27385b2a5f7007c2d682f2a5f301b42d4807d0dd64bde0c286c698c71fec63152f582660fca979c24f1e454bc61c8838f14494bbe00e8138a5db231449a52af83d64aba471c8e30eb148d62a8861124694bae0de8206a5d307d497052e78fd21f7a972c4ff0ac54b8e3af8d6710aa388444e878f1b0a06c4185895b180e27fc5f087110dbd4b860f686c6a5bf062c22252dd868223ba96dc5450ce14b6644a8b40a5af046c33351bf8d6e1acc0ec91bea5ab04c404b52d383e2035a091c123012d4b461888362a59f122c59952cd818e05ea965c28505954b263428670a58f0a4c3ef52c5863e10fa961c89519a94b0644a80a4a57f249c49186b3067617ac69252bd9e222cca95dc94716853c1e3af8f06a57314c466a52b796660dd459852b58b9e16d2959cb67047e2c6a958c6cd0d8606ec0ca52af81a20652956c06d002a43b2955c75d0f194aa6174843ea54f0a1c1f552a58386120a951c34f11954a86036801700320054539529f8b12162c2e98522a53b07c4619529b869a3e7a94cc1350ce53e7e0368f9ea4e701b439c8f33002e00548dd804300820fca62bc37518ad167e3be859e9f9b1fac7e64f09903a3c226f3c8591bcd3b761c68edc919301b40db807c918f231c05088c8a2df23cc8b743b980520ee252bc02914ad44ce01e91329edf00ec7b7459f8b3e49ca94bc36f23493f368158fcc95c313945704f7994c23de2870c87b21c13c6e3028f1a9ac71d946b151d99166476287dc03d21f53c863bd8f20a4cb1dfc93251118cf642a27e5c3892221086618182189eb31dcc7ac4c31868a3f2a038c5fb00e11e763ce8c309faf08ac7eb4c05843e301287fc0d121fd43f63bb90fca52b16242fa858ca52701b400b801500322872688cd11252100ce0688032a52301b400a8019002e3b5a664c06d19913e7e00b8f9ea51f097c3d7528d87fe41a2945c4ef0f614a263b58feea50f380c1f5528589363cda941c38f11f54a0606d83a2a4ff1a342028906a4fb0e2425583eaa4f70e0409683f707dd49e600d81049c870e047218df5003649aa93ac01d032948e6080922f88020efa901c407120d0c1e18583070551461e1c48c90a28f089c14a510d843e0982884c4711239273e4e7846aa2071a5c3274edb85de212a767c10107813a3e00d81089c3b121c5fc4df388021a5c0808eb29bb71324267832d06b1357e747863a9a930db41e94d398226053a66ec76304161e3a66bc8a1124a0cdc5194c6f88b2443257ac2310f1d2bc600e810495b30c2418784ce95ab0c1c1ac4acd892a249a519c75d0f7d27b61c09108899721543af8d67016b1e3c2248231077502c610e8260814b1d746ce407189ce1552036cdf31a722bc46af8af500e22b34228806d15aa0294519848b0162132c56c40b180da2b540388acd13da02d4058867b0eb22be63838f10957b06ac26444cb89961a4c264890f157a07f46529231098e172c184900295d3045c56e4ac988c20db41d040719a9227b405a80b115d21d643838cd718de2be40388cf91c0a2b2266bc4cb1be52ba66f9806d15aa1a4c55e867b15b201c457488fa95db18943858d2c95d30dac1c4910295cb06bc8014ae18a263b6a56ec5311ccd2b46467884a94f3006c0ca49ed80da387456a40b3924e02560ed866480db357c57a80b300da1a1c34e8ad915a21874468806f0129234623280af8dba244204ac0b300da1a1c56c861d1bb62be46af8af51962451c0a08a79014a28cc04a80af12b6301c4b8899b13da07fc492832f099902be2318a79014a32c4487897110c221742498ae115d22bb44928cdd11422b9204ac0b3228e357c57a8141014a28cc4ca8d35012707fc048c463121e0c24267406f8db613ec31d406d9bb62be469c8af11abe2bd40598631016a02c40578093012201bc036809509962b644688ecf0eb22b7438386d30c3e461c67c8927159204b41fb816909063a0c66b5187816202bc6108170a28f376c57c84951a722bc48a38926a2a30ffc48351479bb62be405980930122025438a871115b2234456e86871d9d428e4cd8fe583fe13327a1c3ed1e860fc2637c0b501622b6446882178e4a1d62059c0b31a9105fe1b690468167357c57a817f0db61b4c36e82170c3a2af453c80a51466) (ReplayFast.packedGroup 6 0x1ccc3644c25871e30949c55475924e51baa39cbb3172e2ec45bc94718a62358aa21c7911e122d0411f8b28a7174514216891d271617f493284ef28862504a37946d8e0e35fa9c5d443228a10b448e8941031610e400f801b090a13bc36185a10b5e147c03e87f3101a4e2c11882511c5e517c717946ca8df3c2c5e9546d8f2251ae4929469976622545d8546797a64f845a35463a8c62d1aa2fd45f17a5519638e86c2a8c72cbc6d48bbaa8bf2cbc5dd8f0f22e62d1aa21c38f184a1c74a2152c3979e2efc5e28bb5173a515c9615443871e510c8a2842d031610e400f86c30b42147c03e880f28be088c47d546197722f045968d5b1689517e0508367064951765ce94570cc1516e5e79459977e1f045e25457977e14c45bf5455853608ba717ce2f17661d945d8545397a62f243e08bc0a89b2f145958bb516861d7c8b954438e3a510ca268948a8a30eec1e08401020d513e3af8790a89b51342d09360a89b1b24a25c42d123951263bd88faa887510ca23c775250551161b68c12a887510c2169144a8871ccc3618733071e007c24285a10be611fc28f91450d1e42fc21c88fb0eb2232411181f9064a0d4c266544188ea01f2a1fc5d30a3950f62e19002a877062c0e18444a8731b943478619217e4bac3ac543797ca0f3aa1ac07d0b523c72a19c383109621ac75292dfa4ba4b7aa18c1f103d6111aa17c1eb01a204faa16c1711da2015a66cc7ff19b1126624b849917c150ae3b794298cea19cc3008d88a84f07740a7542584e2508e44c87bea7ab005c9ea520b8706482a6bcd1451c5a1b2a6a1c4491a860e846bc80d9028642fc3498b14a843194c06c83a0a83f22ac45692aca83b0934965541b90024cc2a0cc68f27c5505e45c8934a82b23ec1c283870089504e47c83bea8231dbc3f7940f849e30faa06c68117fd502e12b83c293a719c4339855102564ab2252c9d3094950263b787ef0fbd3d3e0ba8f4ea80f04048ed53a38a924e8a9b1c76f26c550160928410a8070e341c591e4a7cb12cc3958934a7c71dbc3f692fea4e707bc1c484471d520c541794f339e661ce439b8931125a4f8c93988f925214f8e39c873727ca0a4c9f188f907164f9c3f353e385260fcc9f1866f1e414f961c6801505264bd2799cf3300363ae49f284b109664f129f2ceb9071a24d43ed92f49e673ccc49a93e51cb24f9c33c53c380860fca799c4b1096624bc9e193c52806026c3bc8f3307ce1f9aa01d0ed277950061c58096a5b719f496d53ff937e376a9fec28707e54fee25884b300314fe63288edf02094fde14383f0a7eb1d0c9f853f38ff6150c5f853eb87f64faa9f8c73f0c954fbe986864f275e0412799c0190a963cca9f6c4b3025e0fca9f5c4b327d304a41f853e78a9e01129f2c13527394f8e92983f325ea4e749d693d90081494e2599252a7c3118426453df87f6015c0b453dd8aa2393425384a927794f6e94d87e297b71dbc5ed53d98a9e1f9a9ebcc5902664eb29eac0150032296a9e9cd4f06ae0aba7eec1fd1fb94f4645e88bb25594f3e45888b325594f364d18968a7971ce409a87db0cf14f262d89306a78f0e041fa8e5ca78b153c2a8801500894f0e148877b002e230c76153c1837e081a9dfc019002a005c54053bda68a4a443e58678a7770a4c7de8678a773329421093b78d9e3ee21b2c2cd05960c641b253b587020fd495353b380fa146c32553af80f206f49d753b1890201e40df81c7275f186c3ac53ad8ef61de402053ab809205329d4c04905554e9e3ef82931a214e963a1864ea7471fec3f253a18d264e7e986864ea73b230c46292aca737097492c87ae9e673ccc33c53998a8a19da9cbc4ab12694be639092f8a72b22b49c9c35f11dd472e1c3838514b5466e44e91caa15b466c856539181fa0ef29c7c28b07dd4e3636986b6a717028404f807d032e16bc9c48367110e0c929c4c8e911be0c929c3c26904e649ec5a953859c6648740e185d900f94e0e36386c3031616a403e53818d22193a9bfc4910f6e2492811c461133213245f68d2b0612469c0d59022a6fb0ffc1fe8052a6f719fc3384ea388e63a8a9bcc80f0d2a0ff448342f5862a0bd29bbc24f0f594dd612683ba9ebb1f7c7ae87e2a6e711442458ca52322132426386d70db24dc66bb8c07234d4dbe479841e85d70bac00b536d8fce1f7c3f68552a6d70a441418818a6d3327c48e536787de12f29b2c99b03fd4d8e3f68d10a6c324749afc47526bb11cc03e535b89222d3a9acc4ef0ca94d5e1dd8db3078144063949100a6ab14c43858b769a4b249465b8d249aef0c3c6bb535385c610fa9a8c8ab115a005290dd21b0efa1dfc505521b9092213c1a488ab2001440e07a910280db01b490d523b80da48ea92cc06d24b1498e0369262a4b701b492d400f80da003a85ac06d216943b603690ec993f01b464f513780da44da655c06d19553ef60368fbc9e4b01b47924f1f80da3c7a796c06d1e593c760368f1c802f01b400b401580da005200cc06d00313cce0368f329c9301b4724488980da2222726c06d1c991bf603686fc99bf01b466f4ea580da3a92544c06d151122060368880981f01b46074c3d80da30f2615c06d185531060368c4080a701b4029405580da0152619c06d186501f6036807c981701b4605487580da21d2606c06d18194d3e30e88f6a69b))) (q (q (ReplayFast.packedGroup 6 0x1214a7c850b20fd53e69748485210a523ea47860500324c0aa4ec93129d93b66a76870729263b1c82a8c25090a13bc1a784ad068e526c76c948f0eb623e40c985a9210a11142bf925d0c9e03e403e847329f22024a4e54f9929220344939462a9db3b1c82a8c2509de407c60b93830d8e2844173842d29f2543c425875b29d9543e52d84851bf953e661290551d8e305c80f809901364ba4363842d008a4e0c173804309de2fec949875d29db1e4411893890041524e7639055184a121423f94931a0e1b0c76c948f1266181400c907ea99f20243fb88cea91f213421c86ca9db30d3c5ef80989d8f3b6497490550f32526c76384baa607005483f4ec7a5d2415476c8799184a24c476341d583aa3022763d49b0d8e3b1c0ca80772602212c49784ba9d8f3b1c00a5083a9f653b428e4ed9a1064ba425d8c2520aa3b64974893122071b0c36390852962523a841cc2520aa3b64974834f068e0d04a4d94cf17be420c47c85a9013215fc881864f296203ec363870712624c0c4078263128653e2981c64f01f603642429303123a1124a85c9272a132dc45a3836f07414c0e25b80cb01f60d041a3834b07de53e415f84109db311fca4994cf1db21b0c78d86051b7e01ec9814ed988fe3b6436554ed80f64c1aa67c34f1e6a4c0a83fcc9b14b5415661290550f4a41fca67950929da542c25e54cf81420d1c1a08e2d1a0e1b2c04c842d03161444a67550d802a17f4683550b8f323812a84c71f2a0f305ca6f86c29b730e1c6dc54f596fa2ca45de8b9b29ea2c3aa82d24316d20dbc22b90c9231d540e5e48b5b178238045965501968642dc5b654ff8cf219c434690fea4db2da49368b1aa9fb233494854fb8b9a138c28e54e1a55a339c33c507fa9da41543cc94e1096e12ec0508e2d20fe247436581b92096065283fd4ed29c212ec61284b720aa1e6483f851320960262a7cc0fb01f211f4a67c32500f941fea67870729c24154242907f0ffa5272a79cb6f17a642dc5a254c196c642dc59c507fa99e1c1ca7694e109760d2c1a780a120aa1e64242907f29e653043f3892729d153ce38d94cea0ff5384a67870729da12ec1a584b720aa12141c0871b29e60fdc1f7810d124e41fc5c954f38f3253b425d834f06960284a6087e7096e1e9424284ef29e60fd4a7c87ff129153e6383892729ef2e0c5978b1517422f0ca7ac5311bfd53ce1c08df507dd533ea7694e1299e12eaa78cff51471538649894e0a9df51ec5b18d8d160153b604f8e2d292553aea74892525b2365c5248a8f1596408c5b74d9786de365aa74cb9316e22f2c5d08bc3168e0dbc3b2934e98d731ac52454e797262dc45a392971629539605084b4a9c341543cc8c25296f23ec36386c301aa537a82ad055184a35e40c994df0d8610dc97494e129c652dc25e54e38e3e1b0aa70c707090a129c255871d124e4f52a6fce2d09c6026aa6ed3e70ce9536e1c083bea5674acc59954d98cf6534aa6bd4d70d914b6696c8b3ea9af52c432754d597762e845c192b91785534e3398671255a04cc2a58044a98315b4a655055a0aa4ba4a6084bb299e1d0ca68cd79296242faa67c0a1299b38b436154cb89c2154aa64c0d10271531e5e494c5912a2f02a60c9312981530e20083bca98341546bc81ed29621b0c2e684e3291e147aa5fcbbb17961d7ca3154bd8e3a00628e8c7f923a152ee00a8020a97310dc47d4f03a54228ac50888551e0552de04c94b589ca23ea76cc019002a3b6429154b39c72247282ac47f20aa1b0c4988707090a2514a4e505588fe415436154b1819a4e2a82ac4ef090a24c482a54af9dfe243aa54c5210a4a007476c54a58afa174c292549580f201ec2404ee78ada13842904c25984a4ba400b8ee7294a5254a5454a58eea1e94a5254ad88c22cf2a55c25106493bae4808eeaa9533b9c6bc842d123a309471686c30e0e4ba400b84ad090a13bca3a54a7871e5122773cc251dce4ba400b8347069e529c3ba884b295238b43a186c2a94f5254773809d294e15fca54c01b0c9e4e2c6bc54a7813a007c00d851f00f206546bc54958efe526a773cc25003e3b9ca4a87750f4a5284a528017032207d43648e2d0b520bbc28e884b0fda1ffc46754a5871e0d2ca51c2e9045d528625684af002d52567738c2509de11fca4a86c2a93f1c1ca4ec927179d526677f8bcca92b07d400b84ad292a247421686caa92b121493290558e0e51d2773c01f00363b9c3cc852308fe01e482a86c29dcf3094a4a8ee70f4a1fb440394991c5a526c00b81f529364b8400b549b869e0d1c4255499890a1b0c38381f5002e33241a3822f06d60e2c38f8927292f2cbc5e18c1316b93b9e00f852308fe01e47735495803e147403c85cd1dcf3b9ca49c1f503da1b22773c01b1dcd524625984b1002d522e04f80a109754e2e0db8194984b027c61280a1271612ea4a5cba11786252c5c1538ba7163094050809f00361ccc36191450b4206540db948b291f15fc327548d86de33baa45c01f2916147a9c5cc250142027c9c5948b8eea12d41c588faa91305b40b781bd0211521e3b287bea90b2e3ca41c61d173952065c68765171551fe5c78b4319522c42a3ecb8d0f822e2aa3dcb630c3a2d82362c01f00361b140ca80790a3a51e62bf94778ada19c29c5cc250142027c00f801b0a4611fc03c81950976) (ReplayFast.packedGroup 6 0x126657b8a75156e2eec5b88bc3165e2d745c9837504e623dc3c886211df628cc1e78235129e17bc24c50399af240e4abcc1ef296122dea6a949d2aee1c1c45b8073210a147c3658079123a05cc78692af0892391c06680d52af23c145b88b5d06ea121c21055798f9a205c1fa952d056a0fc23e6c8fb0f9a0fcaa6ac8b72af253543f9958589de51bc3839584a98b531449154d5916e55e4ab1807309de147c03c807b29aa1c1ca3791f1a8ea47c4abe54d58e361c7471687210e0e563440b86cb1e1a557c00d835f050e0bdc1a8889312465352ac6c6cb255e384caaf829307e5562e00a90ed1f3e0fcaac2d58528e95626a4a83c0ab0f18fc30e8b97173e3c245cd5585924655b4a1c9583912a3c245e0557d96de126c5ad51f1aaf6126cabe4d1982e234648f8816c8cb7196c47b5581912a2fbaabed57d16cd55eeabd8b52aaff0dd424d8e5b17de3d842519017196e116c74c8039181155f67838b6aaaf72d5c7948f00aaf3558cabbc6c32aca11faabac67b198550e62458b669e072ffc3618f03287155ce2458b68aae3421428f85d70d8555be2458b6eaadb122c5b5551d847e2d1245bc939116d52763778d16916f54742bf88b7101a01cca4e555f802a0652a4ed49d23721cd4ab4955f29a21b3c43c556996de2d6c2439516aacb1b0c8818f03813e38b245bc073293a46e439a8733116e24e478148b78f0208b400b8229116e23a41a84f0389de23eca7c838b071a026404b8f02aabf345c291847f23521b2ca87c0792a1d5476039949d210a147c29080790bae4c2c8d4950ea93b1fcc45790850a3e148449a807900f64c2c47487350e660654709801b002a0bdc1a887cd11f524ce11f944e90f354544888e211c8101ce03985d71266559427184e52a3a527443c87a52abd44d65df8b7f173a2d64a4291351621559e5df8b7f173a32045e254b9977e22545e2487980e61b9449995652a3a527427284e310f201cc2eb85251012203ca5c95670d9e55a4763556b8e3a181aab4ce0508e612f4aad954911f5559e242807d0316527c366556580e6175c43c9561126655943cc88fb07220e3c010556580e6558e2eb86e50a4555261c19548aac31ff4404851eaabf1bac03e88fb086e10a436694bd2ab70d1c1a08324a8ff51fc5ce54b9aab652e211bc4a7071208daa8ec4e509c6213ca4d8bdf08721b340fa951caabb2e3c6c58b9c90f324cc43c807309ca138c39f94b8aab712b43998018a97352e4366555985ce213aaabc60700315556400880d0a3d554e25e949d83ea5272aa8c8fb07220e3c78b4fab9f562e5aaa7cbbd165251145ab554da486216c44e8f78a92f2d745a3836d292d552e87f8676aa930e3c131487980e61b9443c55479c462c4aaa1c733117e3af2a49c72f0ce13b161c1949290f301cc68b8d1d0ffe3b1443c551ba9360b9c425884f0b5e233aa76c1f125593c6e6958b429d8b01cc68b8d1d0ffe201c3d28799126612b41b385d70dd601f476288fa9db3551c5404ec5886a10a4192493380e6175c76c87990f4a53b4a4d89331e36550c8338649268612dc40287fd2936546c70588fb1d8a3f0ca7c838d13f642dc8054f1b803e309478d81f50031550e03986e500e624cc76c8d1d0ffe21e2a60d4c1174144c635d88490c0a233a322c645226124cea768ed90f3201ccaa186bb12662122aa1d4ed1db21e6403986cf09de550c61286e50dd234743f68807090a5524a8b9529994a54a2aa4d49b096623eca7c838b071a4efcaa3cd8b14f9551647d8ef7070e025aaa1d4ed1db21e64a4d807311f63094aa08645268619cc0f880d31d8a0102612c01d0b623092aa0cd1d226251daa76d4ed0e7e01caa9fc6eb00f954eea9d8b6caa7b2e4430e8b9eaa230e141c38f16a9db01cca8894ecaa632e34a988b92aa7737245a1553999921f9aa9bc3c107760fdc083553581ce190aa99c36f1a5154c69218b8aaa5f07140e383c0a9db01cc37294ecaa5b0fd4a6d552b96c6045c58054ed9db21e943cc80730bae347483387ff29da21e2a94cb6128f618eaa93c22f013154965b08b93216e2cdaa91c381078153b637485d70dd601f436794ed293a2f3425a8347068254866e38324a9db12c4a76551f87ee536aa76d4ed29f223eaa8ec6050031546e82095189d8b0b9400b877f1d8954660f881ed012e0e3406b551796de2d6c5e0902f165954566528b669db301cc3728ed8aa270a2c3f35511803a138c612550f9b5e0652a7cc38b071a026a763d4991d8d53b6a4e8e2d002a3092a4ec09f03da38b4366507f9b162e2276cc0730e7e3b6282acb911b162e7a76cc47f00e6345c00e8c25984a1b32763c90d179930960dd81ed032901ce2428c2520aa3b1c76c8799293601cc28992e9291e41fca86809b2605523e83f8933109610d447d507f8d8e10dc6484073a0aa3b643cc949b1d8e30942428073293a07d4a86948f0a1a41faa47d49d03ea3b1c82a8ed90f32526c0398c25090a53eca47549da0aa3b647638c25203e305c36194fb0ffe0082039ced90f323b1c82a80731266212c21a8c9080e73b1c25784ab20aa3b643cc949b0f4a309424284ef203e305c3618a7d0136010c020804514f616a4a7d8bfb18f2201c9498a8114161874609863f06d601cc06c900b292749741e04ed9a93a524c9748ec729da3b64a869055184a)) (q (ReplayFast.packedGroup 6 0x14c4228894b121e216c42e89110aca400c15295898356133a7a5c49915d21ffc28e94fb03ae1fa440095e71e4a1e9403984ef2b1253a428e807929f63d2c38396179246249cb0c956c9e971b240b992af1c2653acab69573112a1d947a55589ab120364a5886c92c36585ab0ecf9f255a0fc2b0dc707070252541dd83f7124653d44939619912a55cab0bcb931f8e18faac4c3812b1158563008554a9af1c6c33d94d71c5a17ec338561396d2463c59f56119e0a1c1c3649593296f0e14a5b560f8b863e5ab06c7071e0957dea7895f6ac172dac3e08b68ac0f42dc5a1560581a20102b00cbc3165e2d74139894aabcf3c94af34fc59f8a2dc24a5cbcb17861d944a555e7813e38b481d55a7a9722d645f78b6ca60707cc0f586c89f8f3f1c5c94f2589321e64b0081d715d21e94b02921f2c0e212caca960b1e4a1b1c3a1864f2b4e4c1424593029e4b579c79282e12abd582e90f959510964f5452d95a705c2193c3a18f252c1306243635607912622b49828de927a9581624c96010a362ba4b01c7210d8e235ca02560189322ba43ff879929f63bcaaffc0ff0c9d57f607f93a0a43f16bc90f559986ea5662841c2eb2a4d36ce76094fb21065764427838b1cb236cc0f986c8abf70e041fa83baabf3248c5e18ba1170614c484a55f7a04a400aaeed4fb0a3a420c424884f2bb601e400d95dd013e233aafac1b91c2557ce9d0840eabdf0264ae255c9ab9223eaadfd4650e4256fc36355c99f860e2c1c689fb216e2892a32c5af28c9549e425929b2a4e233a574c94903af24ec574417d884a107c0eb817cab3726bc8d454cd9732363458651a9884a108419982d895d3572439a86c72352173403984992b365334a02889303d6078c0b99417013e1e6447d836b280257bc28c85550c3631e43ac869315d22dbc5cf8b5b1af62c4a574d5f316be2da45b18b4915d22c02af9c4512be356dc21055efa9f615fc2be8758a99b1cd404f94ccab371cd4acd55c989321e64039871f12825724ad855bb802a0624add807cab932fd436388fb01aa5722ad8c71f2b6157b62308b42ab935724ae255eb98d22902af4c38b0041579e03b818901320bc2aecd4fb2106576c00b55d5a79a090aadbc48716b1543e31f81af0c7552761fa94d4a2434a447908ed689335764a4e8499207642142bf857d0e424484363550b823244ca24cd5d9293a1264a8795d52b6e247488184490e861c1c85f80d92b4216a4007950b2a1257962458b6cab6f543caea95d9293a126403985230a4211fcadb80790afe160436186cb2b42204c70992af0e0e1c7438d958b0e9205a4af1d4ef1e22454e5d08b9316ba454c58a54efa9de2d22abbc0cb0081543eaec949d00e655dc38e8e2d0d96568481c85232bc6543a81cc7432071578e291852100f201ec2bf85810ff6384c0ca92af003624743e6874908f605a4af0c40f1571577e39095b4abbb065417586050d91569eaed85a92b2a212c17095a6abb721241a4884eabb31264aea8948abaf2d9c5f78b52abab558c38f95710d861b1c2bf857d08fe1d640f19102aba72d6477e8b6caba32da477e8b54ab9f0a0411755cd87422d0aae5c0152b89572646095c7ab2a0262ae2c0170041570e5cf8b91168a32a458955c1849608baadfc09d119e5012acbc6c30b5e193c88195972b7b027446755bb91820b8442555b9831e025aa00c38d280156de3bb8ec11a2e148c23f807b109e40ec1759306ab6b1b243ac81e30329562eac595b3850e0fac1f983fb299156c649a95ab0d8556be12b83baab5b1c6c3385565aaca35e4abc864eab5717fc716441d96e22d741ba8487083912664a28498ab5312445a455a588ae1092acec67501963c5aaccc49b182556563bf959185d6212a24cd5630932555440685cd0a4255c4ad093a4ab1f40ec2d494052b1b1c843635405830a063caca807c9b6707ac0c783f3044a025a45bc3f307d650140204499916e567c2c0857f2b1a1264ac7903b08fe21043278db30e421b1c0db80cd255e078c0b795450209563e24c88b72b3e15fcac885152b1e193aac8c47f20751266ac688b72b3e1fcc24c8893115a4d44455801720024a4c8dd80a51421126645b959f0fe62504ac695690afe01cc24c85150c9e440cad087070b5e5694ad4877f108e5644acc829900fa0d741a8449989de148c23f80790d861b2c4248f0d0e0e1d6c05b8f050931563645b959f0afe01ccace85150c9e563446b958f8e42565aac6c8b72b3e15fc4a0958f00e6567432795a10b5e145488187072b565694ad4847d0efe211cac68263271201f2ad5c8ad27aa3c4498255a99096569417595a705c2566495055a780fa0bc407c8098ab4b040c07d807d1f52296c78889faab4719d447d81330efe0102ad0c6c32af21b2aacfd085102e229c6cc559d8a4611fc03c807b0d861b2c0f78f0d1c264abc9a8884d18620fcaacdc0732371566600a9001260a402c68d8a10ab2f1b1c88188c9019a56567d48096ab2752c41e0559180f2148c327810301f238d450e8a0b13f629ec2438c12ab1f0e041c5838d144a29cc5058a111a3627eaac6c0790a46193c07f810301f21044a6a52b7973e2f046968b809c6b38d495b54d587da0fac020828d25593bee24d8b4c9b5f08fc58c48b7a9aa5274abb88b70afe40e4291847f0d9601e478687f31b5d) (q (ReplayFast.packedGroup 6 0x1b3c2eb86451a2e347492e87a50ada10fc65a83c1077654bc0c986bd1192041c0aa82e30cee3b6269ecbd317822e7c5e49471170114860eb807320ce587c2918521294a3b9c03d91011012203c3fb8d07127e588401092651c5e231cab595cb05d22f3c1b494b9177e34f41a8523d84621e52880d61f0a4248f43f981d7221201cc83391010fe62522a4ec383289151f6a348922a583005c14694a2a47b587c29185b903ae4424290807320ce341c1c1839509de42c4b10949d101a250491e962b28fa1e04361822929c651bc38e962d2582589ab16d4d507e60fdcab1562b9c5e341c118879129c551f627781d7072a01cc83391091a0e587c29185b921625884a4e8521101a48f44a096212162341c1c194e328de1b0c38e947d14563c24539547d802e528c134828d28fa4b06960861d1c5e589c96087912a1e32c4a8180291e121e34abd90a715ce2ef44308e532c53335c60452c197322c845cd92c1169d589e5c58b1f171a4b045a654e39c5e297456f8bb117122c945dd8a11172e2eccac394690412248c9a78715017a50948998d62a47b104c352881d24ca486c53e8a1d142200d44ea89e914e62a043ae8d8b0c3a1e4436e863f047a25a40358d3511ee27bc91e8a4322dd52760eb807320ce5884b0f8ee7294a341c1c1881329c6008493288c72ad65274361949fa93e58969978b58ac43064439086c8ab0f561c5c454a3a946005a880cd070e3e440436492ed03225712b0fc1d72c230e0cb0655df915250d2ae4d265013656fe42495db119d419e1c185cd08fe49743d2843f196a3b140c988c905ce0b8ca6f41d783ae250c8335563a60604e2aa0d5a10c9d419e0eb9067120a558c34890bf2a821fdcacb55b585260faaaa0c1d7128e075c8338691217e2414ab195412b2f4214ad05541920a075c8338691217e558cafc9541120a075c40795b5179e419c28a8691217e558c03995972b7e519438395cb1e0a2404ae4903311f25776abb926aab6b075c8338691217e03ec48295630a2a5504afc95bf28ca3bdcaf75067a0ce075c4828521101e2024b08506783ae241429087f7101e20242bf852300f601e423f94a51a2e5504039949520ce57741118260a0cf345c23f852300f601e4a4a83692bba098410f821d0036213caef95b5118e1c741a895ca920b419c3728904ac332c5c6ce8b30920b24140eb88050ffa5846aa08ae8abf356846bc8e2d296f027ca584905a0ce075c3f587fd0f325504a5b8dc30f4a35e481d95a12c1a57d432789050785370eaed921f1b8552de0eb87990f4a1ff483395f91c5a027c2fe85f3296e58443238905077d58463278bff0206081c3ac560d8f3223eaafccded2bcf3bdc01055dd893256841e055d9844223eaabfc38107f2536c47d82231571550649f81d6a0cf075c3d2879920ce01e44018d1d29f6126447d46c587820eec202810689331b2c81d8e1283af075c37481d709321b143ff86e51a391b163628948a9d709cc71e5403922211446958b32a07311442308b329e4b10745e646c583ae1264372871f1a3a55043ff86c49a8704a495646c589de1b3c3729055083b32945b641d7893210743f787e903ae1b1448e8f250f32350c3f494fb0a3a391c5e78e0f2c1a1b0a20ec1d7083a1264362891d1e4a1e943cc84ef0d4a251440c94031af240e4361858f1c5a027cafa8bcf2972437c49289232ada587cab954038f4a53ec28e8e47179e569cad0952ca1631c6c361441da16212643f787e903ae1b1448e8f250f3201cc48e8449083a350e28d800f2a02350a6d9d40311f5350e5b88b4706de350c5ae8fc311f5107676094fb1b665764424884f0e42224c16886c902e61074a6bcde916d942c624c81d70d8a2474792879921622004aee851b179e2db448e95bf29ad2be647d95f515f21b1aa6bd21f1e221c1c36381b92abe01f41709323112637a2858c91d1e4a251440c4f4b9ede1f0a792c8070a2e1ffc0078ae9aa022f3a362c1d7093213bc79295e715d21ffc3f488010d8a3d2ca6b960129d6586c936950321622ef45aa8b3f09365412858d0b129a153aeb0094f524da42c45cc8b55161a47a608b8f60a163358c9218895093657e45a5870723d13d2e362849915d220043f487ff1e4a075c7a584ef29f6147403c85b9216153465b58b292b322d5a858c71b0d9205cc9578cc30cf21a1c29390b121be49b4a8194f12afe2d546b18b56a1632f2c5e18b2f16ba1d946b24f4b9e4a126457487e91002075c36287ff29f63d2cb00926d2c1a122c364817329d53d2e0eb8f2509322ba43ff87e910021b14b0095e70a3a53ec3d28799292a5842362c4991e4a579c7a5807315d21ffc3f4880129ae1c6c28e807929f61b1436492af1c2619e41f9855501420a5a7a5c1d709322ba4af38f251e9613bc3ff87e910021a94b0c90b10c6220043f487ff09de1a94b10869329a153de1f5815507e542c65b88bd3168e115c1b783a1216253dab0cc6312c32586cb10d0df29ea58846b187c1112a490c01e83372c4614bc49181df12d614c45048716ac47122c5af562194c22da4ab98b0d178211448c88ca5099235dc42d81fd2005587e2ef8d630f8222543b29243007a09a441a81df066e0b44109896b045e282404d8717016e14c45269132ac371a4c5ff561995ee29d45b88bcb17a62f0c5978b831742) (ReplayFast.packedGroup 6 0x10cc426892d119d36961b3807303ae0b0c1ad8ed91b4a36a490dcd0700413696499836705860d6c90f8da52b7e24b44244da585860d9c03981d706b63b647eb436783ae0b0c6d283672aaa1734454c6cb0866235c42643679b4a01cc0eb82c306b63b6445489330a420d9a76cd2650d8215b21b3c44906ce23e46d48d07144a010c0208a0b14220fcc11f8e199b7629ea6d4c8f90d8238621b3c4ef249e4bc4360870728be111c176884506ce563ca864da586b61c1c16181d700e639d46d4955500f201ec2e68d072076010c02080990136369447c83f314f633e438f8a5a9b4b577ca1a8da527a939d61c78e749b5322a41ad82c303ae148403984ef1db21d6c47c843f08823aa44238193243628946d48a109db324cc454835b0586075c290807309de3b64927c3cd06cd3b6638384ef29c21b04220839106cd22a61ad82c31266075c03987990f4a487c45488011db23b8697885cd0e3e4bc4360856d243e10bc22382e705da01f40e180211dc25432217c391085e2b4604c8ad09db33b6438f95bf1faf1b04a52844091531e943cc835b058624cc0eb80731fae493c3ff88a91db30e3c1778e81045d22a690f88a90e0e53842e686c129f61104221839107120b9c03e871b2bfa3b62a70cd072c6e2122454c70711521cd439783cd109256545408a1d1416289c3608531199e29ec6b288f11a59493e1618799243e0d6c49981d700e61c7cadf86c10ada58ca7ebc79906b60b0c0eb8073249e3f5c97886c10ada1c1c648945f872210bc52d8da510954bc63658433109d3f5e3cc921f03ae22a439a83cd1096565404c8fd71921493e1ad893303ae206428b935f0e3e25222b6c38f0ad93b860f980d6879b1cd41c8819323e654321adc2c31266075c0398c170d861b1c9c185cd0b5e0644173835b2aaa0f3421f838f2bdd0f361738191182e309c18f83cd1dc2549a1e6c191249e572a1adc35b0a420b0c0eb938305ce1b1c0c886c30b5e24cc03984ef10260f3421f8ced2a92236419243cd982e309c18f83670efe3cb4791801686cf28945088a1d1ab6282a1adc521058658ec0eb938305ce1b1c0c886c30b5e305c49980730f321e94425889306ce201ca2f843f064a0e3c1c492f106a60d6ca708a1d14e6289c53d8a8108c214c43e28add079a131a1b3c1d705864e0c173879910961e94acf832511b20d0c1b3559f8586075ca2fcc2719210b0e161894528bd51fe59388951651517e0eb947f1f1a40ecacf838f00e65914161945f2aaa01ec29081d728fe3e34b1f86caab632eec5e58f0917a5517ead896410a4251fc4998e2f28be1c1c277962ea8ff0b0c49995b103ae567c1c796411c5e148403984ef2ae21b0c36396350afe15f4406847f0322062c171843f089211cca2f8759040e587ca3f562f9c5e51f4a2192c30f21587e47d864f045253daa3fc64528c23c24b1742c3ac8256c40eb959f00e6587c7c6903b2c8e24740eb80730a4224ccb20959f2b62587c7c686cb0316204481d964708e601f428a84330b0215fc4638813071e13bc00d81090e3a1c6c00b958b050250bc1a882c32912081ca3f5647871e2f34a5784492c8b10fc174871d002d590ea5c8922ac3f0e3cb0f9634ab6301ccad8547fa85e05a4a3f564183ae1e64941959eac7f062c24156358d861b1c2e6818b00f958b62488b56ab3f24cc0eb95070e0e3e346838a1d14561c7c73b8a5a9267075c03989331d8200bcb16959f2c6a0e3c17780172c7b0644223559f8fe61fd4acf563b83ae4e0cb1cc473123958de6d28a5aac6b24cc0eb87772c670084b18c39111f558b649981d72c5a0e3c648562d9266075c3f48c91294b0e44010493383ae1484a52962d0fe61fd48428d07294e24cab17cbb316822ca45ab823f1b7524ce2778932ac5b075c6bc8193294e0082b15c6010c0a1f9ab0fc2e3087e11cc4a45563871e54763bd94a3051e005aa52c1d700e61e643f48d79032656c4a5254e385c608baa52c8fb293b0e3c8804933944a28445058933145551ae15a8350a587547459651018132026c04b94fca0cf24848114ee79902345a73ec49116a9345e5bd8d47169515b617784468a43075c03983830a4215b42eb86492686497473e8ec48c8b2d4c248946a8adb075c290864507061a4485f80fb0ada1fc4a2480208adb14843228691217e03ec0818073127e075cb08856d210a42c48ad9265128e4b0a2b6c3830a2a20242b646458a4219142bf81d70c8e345c3a195709db31c1c5138a23143a29ec54081171ca9345e3d287cd8a363b1235ec6bd165a2e7c5c08b5b1a2e2c4a35ed57b0d7a3c1c5858b79164a345c5cb46bd96fa2e6c5878d1716511916290864f01f603645ff81d7070601ccb0886bd0c8a1fcc3fa90852162558c3e6949d144e288c5058a8114f6345e08b93aa8c8b01cc0eb85210d7a193cb0880fb0c8a421440d957120761c7401083830ef6093414294a28c8b193c07d81030706191235ec64f2c2203ec5ff86bd1a2e421440b80552ae240ec85887070e3a3b645138099144628745408e55022e29ec1fa961c9db30e0c126801705d20a041af843f07660b1268bc64f0d7a03ec08183830a2a250492e807d087e0b9c1718a2b2a0e287452d87071ced1af6b0880fb02060e0c40886458a2a15b692e807d087e0b8c010452183ae0e0c03984ef0a42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148c40586eb00fa556429290c50d9e01cc7028ec7003e203414c88d711d538e671c829691b30b0c37488d8aacb122c7e2552996d62dc45b48d47169152f65908b9917362d3c1399486920b244482a48d991b22414271880b0586148427086cd0d9e13bca5e9521aa524152a5ec1bb255e1d2c33b53898e96524a757d25d07061b1246cc2c30dd20b0c46c96110d9e3c6c5e648d9901601cc8dc88d893d70d7475748d98f4a148440582c30bae1ffca7d851d09c21b340dd819100fa584446c847311ce235ca5e938891b3148416185d70ffe53ec405851d0d9a06ec3cc807d2ab20644270801f10021e94367807309de1a94a9086571c0a0a64475889311b227aca818bd293d72444224832513d634ac59f49eb85f6134416882df13d6177c00c49eb9222549c3b294871f361ef441a859913d6279c4f195570a7227c486f922d0c8600940d68d34aaaf2c7c1398b4caa4f34ac5a048eb8d9a064447595271d5e0062a90c5210f321ffca7d82c30bae202c28e86cd037601f4aac87a50d9e13bc82a952111265584aab8d8b171555866958b38aaaf55546408d8b16e555566c58b8caa93521c3e2853116f9548616185d710161b340dd807d0322138436788eb2a4e006416f9520aa4f1844ab548eb91d60d74aab54df84ae0efa927cec507060c4c927442f8eca1f0a17bd55905ce1afc2d782f7224610bc2214367a8aa0d9aa5ec2df2aad52a602280410ced4bc636682f722460e44a6f50838fd61fdc2924f0d862a213a76cc349210538e61a292f090171cfc16145218dca0b0a17bc38f05c6111a161c2c3003a138c272852105ee1b0a290c91d0d9640ec47d84311c710bde290893f101652f416184e309ca0d6c29080732a4e53a427184ef05ee3c343fb87071db13c3604e94a90d950bdea7484e3003e007440287eb118e1b2c786807705ee0da41a8826928b5549e28986912ac9548e39687310031547630288cca9d31c74390801890170b0c29094bd10155386b218bce901724fc40554cf8d7a2f3aa5fc343067e1f9aa5ec9470a4152d65908b991c022d3a290c2c309c6148436154b39c72564a783d4391e0e55baa52cb7d16524ea4587549f964a2de47cb8b0aa8eb239c3ac51f189162d8a290c2c309c6007429091f10d9640eca59546b889252baa30c5cb121d4d4e7e38d2ca3e31c7c4a484ef05861484271903b09ca0d6c9a984e12b0a51bc383871d003222cc81b91f0a6a72524289850d0f4a007427186cb207638e4ad087e9100242c4383961729d2548cb0045218a420b0c27284e30d964d4c48e545f966e08fc58f535d923a143c9ae54559246249c44a8e7c8a431c7c2905353886223ea978c33f06494aa622483248a430b0c290880aa49f497421f480b89ca3814a4f46bdac4a249a290c2c309c613941ad903b0d96148427186cb086252d2290c5210fea1fcc3f488e911ae062c27284e1003e01cc4058383087e1af403d82f321070d143f34da599f22d4a35ec4e509de01f4292831305be00647028ec50e5a036408086bc90171394277880b0a1e38146d24ee1847e369a6d2d4bf00ae1c1c38d87430e92102c8fd95c319f255ea405c01f04c601f46d283248a4323a446b818b0e0e01cc277880b086210ccb06852124ba1424287871d0e3600647eb8351249e09a478494528a4313bc47488d700e656c4383962f0a421c7400c893d850e0d42405c07309de24f4405946f070610fc49e870709de3b84284850f2105493e5d88b79172e364c5c44ee19b4a01f2405c93d11d2235c03984ef1016203438e80191dc201f4287946f0e0e420e38d90831fad487e96c889508c22f02841c9232b0651a27ebcb7d171a2ef46c98b9a9dc30b7ca358324901724f400f881704c614244054da585be52f249ec7a50a22202e38e807d00320b7c9c44521ab6251d44918e7d112a0d9e67c8b5686b740ec90f95db00310b0e16181d70a4213bc1ad880b08920d9c36186c72a0e58d461385cd1c5a10cca248473063e5584050893d1fae55c249ec799100a22a21b3c2c31286075c405835b1f1a1b2c218818b058614841b394491b4a583449e844909de3b847ebc80f295e5182770cec90a3d36960eb82c310160d6c7c686cb08620d9ca24870709de3694b068ed9ac8656c26d2c35b03ae1484161880b1f1a1b2c0c58ec92ac122a6702945486cf3e3468388a91f1a0d9c6d2480b86b60b0c0eb80731016541cb1a838f26a5202e7c68d072076202c39988a9071e4aa400b48a9927a0082405c8a9101636967c6921a91533e341b3880b871e10fc3fec22d11f50d9e3f8880b0ffa341c3c08a2b14b628745058e051c0229ea1adc2c303ae01cc1ad8367182e1b0c3639383184e064418f88a9126a210447d48a98b9a55842d781d711521dfca8e908291531734ab0802086cf0d9c1ad82c3127e01cc0eb8ed9243622a403981d71db20b0c2fe8da9210a1fdc21788fa915301cc0eb8ed905861e643f5921f085e32421b3c35b0586075c3fe8809210a22a21adc2c303ae01cc73a835b06ce305c36193830132026c1738ced127e233ca6787eb210924ce21d884e86cf0d6c03981d71cea3f5c90d435b80e6075c73a82c30ffa075c40490851a0e28444058a0b0fe2287427785211ab62892161c2c31266075c039835b1db20d9c6d28ee11b52341c36580990136) (ReplayFast.packedGroup 6 0x9cc928c38924a145fe456917e9d0b526c74254678dce54fa675c7ff1002075c67552c5a58a097a9a9c0710cf13f5e2d788ab109133ae3b88ceb0f5e2a54425884f112617fc4568925090a3f5c906c19119124be27ebc491237507867eb87ff170620045978bcb178629d457b81e10e0e4d4c38d96011742252c2988e55212a41dc69688970c523dbc0e7811503b62c54a3384c907ee1124906535397861c1c38d935317413f5e0f087ff1002075ca7a8fd72a9a0e54383871d0e4246dc5718aa717822c9c5bd8bbd17162e64949861d064e32c40378923124e3e940ed919b12fa53340a0954f0dba5842aa7cd75122206b405c80eaa99b2a9c5718b991f4a076c4ba8c730c3a2c34a66804904fe3f741ab8f789faf53d40f087ff03ae1c1c7eb954d8dca55263a1864aaa5f1b9432551b79246249c672889515ce29945be8b9b165241dc2988e55236e34b27ebd52f1246249c7eb8bc116f62e2c59f8b990676226c30e8fa500de076caa486dd1ef24236233908caa9335d448880e908ce3de2a97c923112a3f5aa7ac71b03c146de0ed88f10c523d2a773c25d1d8933ae70287730eea33ac632ceb91dcd13665ab8b410922553a0f0c1e10c621ffc40081d70d4a1b946458c170d86192c32981910b1e1a4c33d80d9027240c426c8af7156e2f0c5e58b2f17062e8458a87650a6201242b385650f7a50940a685e50b82045463244d987061ffc4008783236e0f1406c8d3d09b22c9c5bd8b99161a01240a68151022a01245de8aa715c607f4a7a952f233627e436f85c72c1d54be49289230926130c389897518e609faa7ac911121a0c3c2608925196e553226cc0d92a5e2b9c5558a6516fa2e6c59494f5161e3f8c2988049229e159c2e0922113e227cc4ec8507029a07744b884d911421ef2a97c3830eca22543e09243106a09a424282d107e20ecc21f51b791f61dcc3ba91b7143a28ac7008a0aa94b16ac04d537f8b560062850d52f2a6d3b9e47586788a431b342e7925d06ff32d4222834705e507862908c170ffe200420986a521423b9c1ca838326fe2f0c5e59601165e252c5c18ba11f8e1d941e28c6704da34b47af8de101860dfc0ee81e0a6ff1ffc9bf8485124a54c465b8927294a2f045bd8bbd1732234444e861d0e2a01bcaf754a5924e32dc492924311422b9c5558a6517922df45cd88d10a621c5485689712bbe34d29bfc8010ffe4dfcacf82692a922494a988cb7124e52945e08b2716f62ef45cc88d1113a187438a806f1ef2353c1ab82a8a94b1f044508ae7155629945e48b7d173623442988715244642b44b8810d1a6a0fb46a783f729495526aa48bc116f62ef45c58b990c3a234424a8493196201bcb08cf792c1b118c846559f87d60fcc1fb86a302720794a3a537fa6fe567c5e08b7b177a2e2c5cc861d11a25154658871500de249444e95ef9ef2577e23195b19aee243aacfd24316fa2e6c5948b570a62304c4798d64a6ff23ec24891b69dcf567c242937f07123b9cb00559fab1e54c457b8a75156e2f0c5e58b2f12962e0c5e98ba1168e3f1ca3388d10eca319c1388bed00de34b40e989711aee34d29bfd59f2c02252c134937eab3f563c773937f04d255245e08bbd17162cfc5cc8bed10ba216c468861d092a124c6588f78aa931f045cd8fd7124255229bfc3eb07e610440ad815728e93b9eac783671cfa2484a5e95491dce2df45ab937f18f9563e49292d92ac2490c5718aa714c2408c5e0556195ce2aac53290231791487e47588faa143148436381910ffe42c40388c170cf219c447586871c0a04da71ccbc1165a2d6ca228b4495034824aa6480b863e120a2abca2514f62874a228a0a8a431b9c375807d05f61b3c3ff88010a4229c45598af317222f045e48b2d17a62e043b28895298a34f432b8d63284a4224921852b0a5e43ec24a894f1fa2428406f863c8a43075c40087ff0dce1bac03e86cf2b1e2a04ab0880b0a42155c1c484e911f52a0692e838304ba0f043d780d90ee61dd454084852a6235d45d08b9924862e6a540ccb503262a046ba8a7c90171b3cab089112a4e11242908389101638e2290d5271222580490f85211dce39f271cd123087e064c35f8191062638e43b984ec9c7310fc17182df1c7228ac50e809b144e282c45b87650a6235948dd558f8ffe1b9c375807d2b1e49741c1825d11f60f043b987752aee19e4675c07119d60112ac7c1d710021ffc37386eb00fa1b3cac180711222549cac7880b890a202aac7d5850a4e244422495270d9a064c21f88f9071e0e243d7804505320c642a582c306a2224cac78dbd1785563e6b18e7d0a415616366819305c60b7c022854b0585560e3a5867099130c7c22148eb8ee61dd4020480b8a4234ac5a34521a43e2492161c01903221b320ebc2c30dd201cc40582c311d614840eb85d7218a138c36681bb255e00740ca8c890d9e1b9427785250fe65572290c52111d60b0c2eb90c500e6202c36784ef08fe36fc292857f0fe619c482a86eb00fa5564a90d499121923ae16186e500e61fa43f6879910160b0c2eb86cf09de53ec28e801d09c21b340dd88eb255e0654644952091d71b3470281912aba19c43438e0c80e70b0c374807291b32e2c6c58b9880e70b0c2eb852111b2202c292857f218a1b3c27780730ce25482039c2c30bae148446c8dbf08fe)) (q (ReplayFast.packedGroup 6 0x582403e558181fa0f0aa9fc7670f794d9e33c85770ce538269b380bf2a7e2db43b8848b1c120dbc5a14c1da31e31344298c1c9c132d0c5e68457231e214c7044de5a6ce02fc5b64add8a62379456e553fa6ce02fc7a5cb6d1b3752e46f440bfa6ce529405f877110ce366c7a587af04ba095498385b1239623ea7a5cbd316e2219c3b894a5168e0dbc22b87af168e08c41cf4d9ba94a366c05f88670ee21ebc12e936704aa20047a594d18ee2382a7a5d3070b623d2ca68953f2b3237b4505553f9bda2872a68cded14f546c6081953e9e9737b44fd41d592f627d40ea4e09883e24941688e089b374d9c05f88670ee23f5c3ff8801294a366a283c1dd0a0d366e7a591b11b35509e22b836f083d366e3b88a4915962dbc5af8b6916362ccc5b18d9b1fc614c463e8add12461f14479876703ba3dbc05c925588c20e8289ec76922793d2e35286571e962acc5798bc116de2cb45c0848b2a2e36dc5898049124a249c65b88a119ea4824a134f4b8d4a3d2c92a8ae3164e2cfc5b4845706de36dc5868d291b92463c22985cb2bed49567a5877124aa1c6c6f48893109216c40388eb90cf204d4aca8040a4ab1dc46cd8b1b16be248c49281df15962a3c32b86a51b6e2c04024906b19ea32742978566a0d709c48354f4ba3623d2c5b451b18ee2366c6f44f4b9c6a57ac3b88a8f15962c6c5998b4904e6304c1e984a11e96366e4498d9b10953d2e49187bf21121f1487d8767129e02e460e83a29297012408a86690a0f074c0a741d58aca159c2e0860a817f46c49b387ff100202fc57b8a75156e2f0c5b88bd317962cbc5c18f4b0a0e252c5d082711902225c92a84511222243c2e5885d1046107c21188f5034a07546f05255974209c41348b71156e29d457b848508a2244448785cb10ba495408681db07e22f841fb8c07162a4dc60d781ab1a254956298866721ee395431481df1edd141e1c08bc30eca1ffc5c18801165e2dc455b8a7515ee1e0c8db8e0b07ee1dcc3ba8b1514b6114402480b70266243c48894250b96217492a88970a0e13240fd926d83fa3022283c48509124bd45f0897b04d2276460389f50f862344916852b0a0d49563b294870f7a09a4297852b07e63dbc24283a89e972f0c59794eb16b902fe9b380bf2bdd2a06372961a817f46c49b387ff1002529405f87ff10022a045938b29163a22546b189231902149c38390c916412a063ff925510023d2c5de8a81236f0e0470587730eea1e6caee941295030fdcab98b0d1bd211448c884c903fa35dc65b8a809e9749543c186a524da2b9c5558a6516fa4dc45cd85311fc646dc38a84511222243c2e58de9114224844bd89f51402285c91088630ac6019480b86df11e60df42788f4aa6e329945558ae70702382c3b98775145604cc93583f71c8255b4587890f1222131c26481fd0b964dc2936c6a5112a1d946b187c124865094491803d0a4e17b424f8707219249b464086590a6a29345678f5f06fa3dba936c49f15ae33d292acb5f16d22dac44a8d631902248c2938b630e0e43266328e0a817f49b492a80bf177a2d541ba849b08a2432448740bfa9a2380444a8d630f82490c5228ac716963204297852b093e2d3c7b7837d1ebe188c05f80c52aae4eaca038afea94b1e840395255964e2ca4ac08b18a3634d9c40087ff0d4a46c457b8a7517862dc45e98bcb165e2d1c1b7845707423d7c6e4918f08a618d481285cb200546c6af791b116664b646f451b1ac021a94b058dc9231e172ca5291b124aa2ca28d8c45706de122c2299243124a249c65b8c69204a2b9c55591b0ac1729245658b5f16d22c6c5b5960b112a54146b189231902149c2f6852b0e0e077c5b18f6f06e619e47af810d025a02fc9d58b00ac0349b4b008b41167e2cc47008b16ac035804a52d4a517795806a5294d0abdf2f045b79255179154363679402a94b122ca824eb19d621112a2ad4b912494d9e4a488df03c143c69a186c697e7543460b4429a94a2fca17bcb810a622e7a0f0c1d703c210a43b887af2a9e43c4aa682f7181e409c23a807d0b52341cae442f78ee20c7ca8d82f7204d43c63b8880111ae2a544254429885251545e74429885251540f086e929725804a4b4e198952129c00b442983c2075c3d7954f04625154a5c95ef049e096415a82bf181e2474224847500fa43c470c84291ce6305c970809900824d9a70cce192c0339cc60b4e198136025c04c8a252c3a3862878d20d0b4a1d1c87855ef83c2075c3d7954f28aa52e44638819152a57bc129821d181e247423a836900fa184c2ee85a11c06567aaf7c7af2a9e097c18f95df8dd22472a2ac94503c11366a2a84d8ab3f0e3c22383510322005a2afc3910abd553e884825d181d55362d884ed1092180cadf553fa686194a290c3830326148460b54f58a8213b2a4bc7750ee60082906c6c70d86062c2d2807c9e9b1b3c7a64ceb8326305c8919466991326c487d4be997d2026a0f0c94903ae20040f08ceb1bb21dc47eb917f27aa0644906856d1911483624284a9292d32263d78a951912097a675cceb03c21dc440081d71bae1dc46cd884b112639ca675c1e11bb207843b8917f1fae1ffc40081d719d61dc490687aea99b224c7d4520d952a3004425884f112624942428a95241a2a549498017002a4efc12f8a0b144e14c418f87c5087e) (ReplayFast.packedGroup 6 0x46365518adf14ba408a607c7690ece23cc0ef8975231a254a20acb8915462b7c52e86a52046248424981df0f7a510c2f6853519e9056605f88171c5e056420a8bb3181e54dc6d1952f8d1e54ba6d1c4ef1b4601caa9bcb29177a2ecc71795a11e222dac493838308e21214b16926f195e062c0c99537221b0c4c88655a1971a2f244938923114233945328aab15ce40448c9923391a248ca607c415177a02fc5d981591c5e205c4a28c0eab0f35dc5484c0f97921c1c5948f03181d555613987c307aa5316293810d0ced303e1ca855d181d49de38a8be1180e3e6e36e91971221303e5c6919319ae40445328aab15ce1a944688c0f00d6301c65b89e517c2322438a8b9b1f3647b6005826d0a721f0a8c9c50110be1e327cdcb57196e23445328aab15ce256c6038d3517c23e0490481dd11ee13242288db713862c3c05e814a991309cc3e183d50cbe077467a4c0f971a29945558ae712421ef464491070a021b6caaa441582b202fc20a8b2717623e6c8c98bc1181e249a8c9ca61154e2b8c6d38f091c42359c11e85c71c3f06c470f4f9b976238bc3528f9b214325145e04c0f890a39f4ab9838108e249bc6578193031622048848c0f0dde0c4c8504f9b90aa29845718da71e1238846b3830b046a171c0d8896d00d626d44f78f91186a20cc44e845105ad3e462f491ac882b056405f8817112a3e6c20a8923128a3e4226ec8951466358c9218d470bda124c0ef808f12ea26b44f1827b09ba49da7c8cabf147a2cb44e8cda71e1238846b38d6319ae490c18585c70362441a20ace2f0aba22541ca86a51466248c1398d63082a24247c8805b00b202a402e80a701562b1c7dd84cf070237a4118844908d62b2c90583bb13a203641fb815123253e4692181df0bda09b413982710076225487d89751362278c6f484dd1f2223da20ad2431ac62254519826d04e609c449183950e0e1a9420a895d15e510560ef85ed007643ec4ba89b113c6137447b84151f2347b403482d71f2113762f6865909ba14e220ac413082a359cab751ed938a26c48f64f9b912a056405f8e2f0d4a2b7c59294c528fa358ca1292430bda121487d9439138a49bc16888351f36136c2cc54c5817e2c9444a8159102e1a94ac394c4ab1f1764039558792461c1c781c68f0dca3c0c32554c58aba2e245518adf14ba225471789231ac6509484492430bda43ec0ef89d91fa225d447b89e3298a44cc67a54c597122ee400480bd0a72195c6ba958726971b6c28249ab847e1e4427c91730b9218dca62889f13561254ac749ab92e2283c432806526960dcc4d5558f9aee21945078a1512e225b4904845f0991531611f879109f218dca21d0890f7a1efc49189250bda077c87d8f6f1fa23f520acc94502b14e6e0f181b5040d47b64e080090b3220b441a885906613c1e49187bd124a43ec26989d90a05322649187bd124a13662f681df19e9056605f8e2f0d4a563c0ac8af317822ee45e4956f165a5314a638b450f82358c96184130926379c8b985ed21f61e4442b89b1138a134c19885991859056605f958f1c5e205c0ac84d915ce2aac5328bb3177a2d0459495272886335c24a910f2386118411f86cf09de0e9c06c81af0c9a301c33e8be11fc62e6a26cc159017e205c64488951ac6248c293870709b125767108f4d1869136664586190d1e1b94a3a88df03c606d40eb82070b0a05743264159817e4e6c64488951bd202fc9cd8c890d4a1364ac7815906d60e247af88791e0e18cc5b04159817e4e6c64486a509b2563c24288170c3225743e08d6304d2149c1f583f3082205648f6539b9c5e2ecc5a08b29171a549ca218461047e379631c83a699132cfc6a08bb092bb237c03944d9ab1e38bc32284d9091658b473e95032886335c6d3892110aa1f046b18e211ace134c2e3830b041630d441785ed12ba0b5a57cc10d029d1e8e099854100891bd603d939a8de72da444a8b6a817f02fc6f28bce883303ec32941e18de61e8a05fd4a5017e106443787710f5e37940f086f5049e09649838c0f204e303c97c8af916d91bd6a5280bf083221bc3b887af1bca078437a47a384ba303c81346f590de577ca8086f3863e21bc3b88255001e16a49834419ac1e078405f94a52c220e0420c83f504b60efcafd8479001e327c37987af0ee61dd4ad095770b4234fc64392e919911066b07961107023794a5c81e1017e585ca2a87072ae655b43b2841910a6327c3d186f508f20f040db86c90b1e20b220cc1e11bca5154ab6961710325844b0794b9017e5294aef800f0de6184c2ee858f083131766f48b60883355cc3b281df0e0e1a94416883518ba358c3e083030666084c2f695ef0cb223dc20c8acb19120b5ab08d61d2c21587e6f48b32ac3b07846f294552ada55cc3b288072c46585ca5c86a503be31f43de87bf007a14bc19b8aeb19e958466f281e12a01583e6f281e12c01582e6f49528ac035154245952883c302fc0f08c9f0dea062c6f2886f2972248c38386c69bcb251405fc0bf1bca2f3aaccc7710b62553480f86cd037644da704c69717a937966f28e09017e5662afbc125008157be56b8a9b19e957ae1c087af077e1dcc3ba95dcab33366c5e694a51bd257ac78888930e0e5662af5c853232156663b8954d0f5e212412e82550b52519cacc802098bb382c62e8c64ab33))) (q (q (ReplayFast.packedGroup 6 0x3ea4600884b109a23e44828c172c1f00d44ea89e914e63c1c53e490580e21c1c367874b0d7e19c42228449122224145c084ff172157be1c18a0524ba577c03e94670316407c60b844505de0d1c97080410086321c25e55df85ce095c1924eb187064974758558781ca052aaaac89512b953d60c8912321e1328e0c9839119d6328c223873105da0052796c77f071e3cb2a55c39119d551068119233892648ca29bc89f0a6e1ef2a0fc26907d54e2e9a193829bcb0b94a5547b78efa16c4a7a409391be1edc0494a058706497487647b783ae02fca9788168c2b02a405584cc82b31b1c80f84190ca650149c5409382b202fc40b80930f6e2c9c5d889451bca18545024de597822e2c7888b69124e121473e838921da112492e890f12222cfc8ac823f1bca1e423dbc9450f6d400600a9000a4ef43b47519440a3f3003c48e47b7812602fc0ac88170f6e2e245dc8b250c3228145518adf103a3c444918b67113e228446889271b4a121424a838917c225c44e4899521da112492e890f12222cf436d886304762b641d380e703fd1ede04987b7165a2c7c55f8a83147a248c44f88a1147e3d1c493509399ca3d5449350559eaa26ae36e90928f6f056405f88170c32281404987b70e3626ac05380ab15a62b5c156861d23f2248a4d5cf1126961d747ea8cdb13562e445c28b6120ce40447f18923124e33e44498485092a2d345f08389180e067c752807d05ce448c360884c93571d747ea8cdb103a249c82a901113551ede05f8159102e024c3db9276a1db110421f818b2b411ede87687b6a4ef3c449a5875d1faa336c30c8a0524ee2e445b090672022248c672892719f2224c2428495169a2f841c48c07033e3a9403e8fa922460b9c0c98c0114f949de3ae8fd519b61864502881d24ee40444d59586a4ef18645029055a6961d747ea8cdb103a33944938f47135741544d58b449e8f419c9194093928a024a46cc92511422f844b88c0713720d648cf43d78186052a049c093017e056440b83d7164e23645e042a99f6a249419683370551281643581d7286523665c58a61154e2b8c383881d0aba1a944688a3f11b2195c6448b551cfa249465b927701163a6438b88f31e8e281293bccf51146128c50d88f31e8f464c60348d9947e2e2c4688a61154e2b8c5cc87130e2a187446c8c0724ee265c4f083550926133449281ff06720ab40a481470c7e3d1c91148d99716140436d88d887af024c1eb8b2d163e2afc5418a3d0d4a3c1e66b906711a228fc607896d180e32dc4df8be106b2074c2664c898d06330c09a941f11be3222552c77d1549322633886730a8a1504099959529510f5e05f88170c32024c3ae870702b2368c1eb8395286643b4644934b20aa3c1a9a5c271114228ca82ac4852ade0e0c92e843f1cea1104173826111920f02783c75d1faa336c383958720aa1a0c783955516b541565cf871317222e7c82a87152332302282acb910a0241548f6c5cb0f193c1e65b8fd50e0e1a9432b86831b6e19c467a8b130a4e48243e1934b099932266448f06a1db02ac05382ad04e62b1c1c080ab015243b42664c89a0ce335c808875d1faa336c3528c0f196e49dc20a92090eba3f543528c8923d95686173807ca3db40443ae8fd519b6157446884cd0992301c69a845113c247b47c088f712f202f400485390f860a843c79443921618f2a19c86b0b52470637385dca1db02ac05484850916133c5658449087e39d422082e70326519c80f89e89e0f419c66b901119b61d742ae86a51e0e32dc5698fd521da2e1438a8be1180e2af62328abd122143b665b8ad31faa1c1c35286570d0633d4aaa81cb24122d3426486710892114466185450a822d84099804121da129c73a4f0795a61d747ea892103be28cc3de85ed21f633d44ec86570a6a3c1a833c85f23824aaa783cad32022336c883850308ca31d448282a12b110f5e3ae8fd519b620743db83d7168a26ac5c843d78eba3f5478383d69fab00f401d87c29e0f1a948088c0f196e1d748c98cd719b61c1c2ae841524ee48240ee8fd5167232247834fd58eba464c8088cdb047e02bc3c88c071a6a25a427c89e123da3e047ea89529e0f336c3ae86831e0e3a2c3e14f07a046133459882a51b6e053c57e4c0f8eba464c66b8cdb1242077c51987bd007617b420a47b7a15e2b0a20ad27719e90f5e66b8cdb0eba157459b8a9728be2b4c8e1879120ce3c1a049c0bf02b2205c5d88b25128a2ee420a8c0f0eb635643b4876711e21a941eb87b7012541fe24989248f6f17c42f687c504e6382c5a943d791e61d6c38381cb2412077c38a81dd124a2e5c44987b70d060f5c5a984c90ce2114466185450a822d9c099804105d650ca049cb8915462b7c52e855d19ea25d44b5907f13b6254c4cd806500d2141431f80dd0125303e352855d14ba2b7c5518b89181e24944508cb7288644ac83f55378b521772895c3572255510e49288a1196e2a8c56f87070d4a2e5c67a8683241255542668b531b6e19c458585270f864d2e1528506a0ff2e245518adf14ba49dc36d907f231b17244864c0f9242077c84487bf0f7a09c42f690fb19ea27647e891330a6a23dc05e8d75269618fa20acbb917122cf420a875b15462b7c52e918d1242122c5b39443181e12847028b52815f11a405754438bda1f14702827316a5) (ReplayFast.packedGroup 6 0xe0c1dd44d99c5e237c6d1880d0d4a13d447484d911b22154b098855233a359c44a89d1248620bc20b8aca91b320345b58c6f181d13669a191b100fa136442a8da71ace08c446c44d996d631bc26c83532ada390426344d98832203426c824d1456169447385dc91d320346d184f50d4a0bec1b088e9181e21546d38d670462112419282d1105e4b644909504981f2ef45be8c0f168123a617d825709b221546b388d9889257ec8c8952889b32df45de829f15021b9402a86530c96036433d8b9b0a62334c13482c507ea136227ac7070d4a23a45de8b7d09ea4d0c8788c170d8648340c58191145601f42d0801706be0a0446c8b41221e303e5328aab15ce18c496948d9853e093432980d90202015416283f5147e136227ac8e906c213d446c48e98c621c1c42a895d233a225444d8ae3154e4b8c5bd48d9977a2df45a08a6515562b9c17d86310d4a4b4a27ac07b05f61c1c14f846d04ae57ec762832501b2040416884d910aa38847a6883289b32b9c5558a65177a58b45879067196e23640ee84f4873b0b8405f8093101a1a941ce8adf15462ec4a348b7917661f046b18c8109b10e7605f82e11c5e024c40686a525ee23a41ce8a7115662bcc5e08bc917022e445b789050f82358c9218c4b09fe357442c960e873b38bc14f90d1073a0e548688e2f053e51446d38d671c420c2c6075451a1a238bc5be8c4b1a4e0c34b2448e985c202fc7178093101a0a7c4748a7115662bcc5e08bc917022e4448287c11ac6490c62584ff1aba2164b2348e9a1a223a41cec39d2c962df45a08d27221e5822474d0d1072a1a9447486dd28a2592e42a919d1a4e2b3c4e88b7aa8a3464c3839467182e2b9c5328b7d1896349c18689691346090c104920d14554bde71782fb25ee51445388ab315e62f045e48b8117222dbc62584ff1aba1f046b192432c1f0cdc10585ed220e583c80a545185f638bc14f86a528a20bec3529649872a38bc14f8879181e43465c58b8d15a629444e84c0f981e46746938acf16f627445be4c0f8dba464c42a890b15ce29945de8b7d16d634d44b48c0f19ae312c4d789a321a2090c1bd841eac8f0cdc105910721f6583e7e8950ea5ef1a9497b8ab315e62f045e48d3d0cae1f046b184d9a4860cdc26c52f785f638bc14f86a525ee51461ce94512c12243c3c7919d0f1a06c41cb85c711ee18cc5699002ac13215442f890b15ce29945be8b8d09fe1b746748c0712c227cc025922ca8a32cfc5a08b371586303c921439d9c4224445be8b8d1682312c27f839d0c854bde03b8707053e1a941c1846d04ae23a43678c1728a13c1e04d85b491d338845738aab14ca2ef47838b8c85c3237cb0788e905c21c1c05f93c903ae50cca33807d25ee5824508560f85c2075c383960f2c5f4d0c87886c30b522324329560f91d20b84049829f2792075c383943328ce01f4b0487070d4a583c97bd2f72c071dfc7eb9351a6a2005aa66d50f12d94f2600f877d27914d46456959485c323a438380bf01260b845dc8b6715be297417d881d082a2e249a88b3d1b92463c05786db22b94d465b39351203e591c6f494cd14214d46367951485c323a438380bf05c2105603d86e51916407cb0194b1261d0b8647487070126105417082fb103a203414f8a7115662f045c08b9116de1d74625890526a2357c5a285cb06de08e4aafc86511ee3e04507535196de407cb238de9299a29ca170c41511d2024cb17836100ee1c1cb2486c728ca4abc0c780d52abe4d44170847d064a0ad415f835107de12dab24c707203e0d84352829f08fa5924b07d60f1439592612582e5064958be383901f0d4a591cb1788d71f51591e12b83610d8e5194066818f002a4d44170884b282654b415d84b706a158be14f8a1d14fa00d44f489d51e0d105617d88e9103a024c406829f0d9e1054a868d5f94e22acc5e08b8117222d143ae84ff189618ec11c86230c42254c7c08d5f1426257c321886501ce58bab1dc04b0ad158ce3be85b115313bce079922e882b1a94049829f101a23a417d83952c6610543be85b11de558ce5388ab315e62f045c08b9116de1d7427f8c4b1b1618ec47a916d0416083451989210be2228421381d919e9105612b836105f61c1c3528dc7064a0b9417096332c761b342d7801503961054b22cca516d1105620a9641994a2d8220ad6410eba3f5466b8cdb121a217c27f90df082a303c65b5641994a2d7ab1dc387019a0f02b19cca513f523a646f88e8abdf214c48686cf270524165e08b811c7e2e42474c0bf120a024c38388e92bde2cf2b0ec5a924c957be5dc95c11a561b3c60b86c728ca28440c8963291d31c1c4744a25838a01f2474c1d7286623a4af749058126241431887072b82203435286e51916519460b938303220becaef9633143a00d44ea8a25144e27a453992d38eba2fb4695885f20062af449081df09261ef463e85ed19e933ae1c88ceb25a60052ae0c77d0b623f5c8bf82c2a5bf0e0c96f807c920b1c1c049880d120a58445c58b7b178213fc17383611802587460b8a1d0efe0e3c7d495c111260a0cb1bce7d124958761738c010d9e18ec478961cac671dfc8bf8016ac5f012c2e28568ac3b371c192855f0462092c6258a26a867185ca1955df88da0d84aef49058e0e024c406829f11ae2414b08d4672705241638386a505ce)) (q (ReplayFast.packedGroup 6 0x21041db8a5b045e09a45194c89871e538a26ccc8911be2f4c2248d671796407c60b8a5b05de1dfc26c4c89a39a2f4a20ac09317a602fc7818b712322214c787817d03ae1054b17417d817e024c5dd8bd316e24644430885f1e1e11446b38bc30eba2adc53a8af70d4a2e4c4688d3512d226344d18c89102e2e0c14f84ff189605f4969824282fb001c1bd820d02f932264f38b930eba2adc53a86a5101a2cbca758b5d19122e847e3934f18ce0df41bd859d180613e429a84de9e0702fc0498f47202a02fc0498fa917a63c3c48781b108c62fb45a38bc320aa18c405f809317762f0c3ae8a7515ee1a9478190031b0a2e0a82acfa917a6104c5dd875d14ea2bdc3528b930db634d44d789e721262f2c5dd875d165e509482a509397262f4c7878bbb101a349c5c1505597a61b6c5e58f0f17761d74a3784f90c663d7c3c7820f05ae20bc41988970b31405660b901f14b60bbc1c78e75088a07b40c58ea52c053d1e5e986cf1f5232947a38b709f532f4c787890c9e8f1baca338ea51e8e0b9cae088ab115a157c9ea8a5b03223e0e1c784449e8f0b9cae08fa90abe296a795c34708813ac66bc86529c3f18745a64d619d4a22b479a4d3d9f0623da66dc01b020d303e6ca9630949b26bc19843a592c258ea049c94501250b8622584c6828b2d8c1b78b38812702fc049880d05c205141d28d3d28e638bc5268ae3154e29845bd8bbd1b0a24147108e1f1acd2936717829f149a339460785311caa043401c9067212a336c4828dc919ae358c669892720ee308c134848503b62d5c1f8808f17c20fd44df8c0725b2549c2308d5f8356376a607ce771735293673b8b7c874b05141708093101a02fc1d280bf181d2416430878f11d30c2c48743a5a8fa23a471783a516f62ef45c588551a4d23a6a638922874b38bc491892719ca22544508ae7155629945be88e91719051605f890505c2024c40683a516f22ec45518adf14ba303c5cb85311caa043484a892719ca34b483b88a1090a076c0ea88f111ea18a44b589750f86254c4c582691846082c7fe8b53028a0fc41d183f51679241648282e1124e29341d280bf0126203460795732ade274449188930c620a7c352875d19b63f546e48da31abe419c6728923124e0ceca1992bc9abf1b94325865302063a943a18158981f1b9485890851d61241652683a505c202fc04989d1120a20343728c0f1abe35845e04eb18dca44126b0cb4515e62acc53886e51246249c67288a10c9619ec3498b9f162614c472a84950cc20754062897520ee051401889529abf20343728c0f0c620a7c3528923124e0cec325867b0d26357c5718aa714c22cfc5cc8b0d221e34ac5f685cb20064bdc74b88f51961357e4918927067627443ae8ce520ce336c6e48d5f221e35826e4c0ad014e2b5c29885669ac33f54318829f0d4a4bda6afc75d1faa121414f8ac316722bf42988e551e56076c598808f03aa0e244df814721da28fc2248dda981f01cc842912f1d49241617f8904949b0b840498d6101260e941708c0f101a2cd45c08b7b20ce443c59a8b81159e2a4c5268631053e1a946728923124e228497b4c0f901a0e0c17f9343120a21ac2d492651a0e3bc45134905a686281496f807d087246c47588072874b207417080bf0126203414f8c0f299a3d1c1d28b7917722e245b38b3d08ae0dbc6948b0b1dfa364c5a98db7172d0e9640e94cd0eba0e945388ab317022e444828b6f168a312c186836f0472357c2e5955e874b20748498ce520aa2a5c5698a5116c22cdc1b7845720ce37246378927202a3d544d881af034a0e9411c91a8a0ab1d7467284ff189600a48338d2721be3f54493886125a641545995093949a2a4c5678b5f16e62cd48338c6f015e424aa66cae314c22dec5d88b8b17822cfc88780af1246249c19d8f4d1a6a286445194518bde17949724f4d9b0a23c40374f47901a3d1c5bc8bb91712248c4938893090a3cb46c98b97194628443be85b11532212442882ed2a4657ba7a3c81d101a0a7c3ae8f4714e22acc5798b81172224145a284ff1896090411c8d5f0b9621945078a151f0253327a3c75d101a0a7c352906719ae33944938f4d19b63f547a38ad3166e50ce88792f788c234ac24a900325c7023c0d593fe9e8f336c3ae84ff1896349c86f830d1e8d4b4e05782391a6a3e0447b90d1873618fa7a6cb73166a2b3c5498a4d221e3d1a607c2e1181e3d34ab789269e9b303c17080bf21a23d34ab98926a1a33c445b348e991d2349a7a6cf4d181e0b84049880d13a24b4c03e819f19ca248c49388a121a23c445b050d18eba13fc625802920ce349c86f8fd510c23d5486852d385f63394491892711423c44868cb6114922a3c5658f469e9b303c17080931ac320347888b5e981f0b844938485140a274643581d7286523a64308f4691cf4abc9a944d991ae212a1cec6430c7603a46b042ff90da577a170c0bf0126203414f86a505c238bc17f8adf15462ec4a348b7917662ee43e08d6324860cdc2f690fb0a56077c4ba89b1138a31cc6a5821304f6126c198885d0602243a17fc2e1017e38bc049880d053e1a941ce8ab315e62f045e48b81298e1f046b19243066e17b487d852b03be25d44d889c518e6352c109827b09360cc442c82ff0f1d0e761ce82e1017e136404948d9840652c227ac46d04ae) (q (ReplayFast.packedGroup 6 0x23e43cd86cd0d8652c4367891108920f04a9d52a984b24fb4488879725511ede3b887b726ce23ec95681eb02620104366822110721eba24bc1cb165a2dbc5e08af314e223ec1b5940116b6545c1398d9d092e1f141e987692a15564e1898c00aa6f58bca7cc2591f31368e6d18bbea9531514a4953ed921a214c3d7825b2a754d4e3b894a89da75654add80989b472e745e28b591da62caa422c5af153115ce2d78ecc8147028ca3e8bcc857f4f9425892a0814751f45df94f9012654dc051947d1022204c2b9892f1126564c9a98bb51182224c3ae8a331b461ef41348527154a572ca0083eb1a7e4fb415f80410efe08bc42282e528ce4c0aac9c6832926149c66a8bb4ab1f302c18a8480a6a72ed43ae955e8ae7024ca9b80a328fa24d42b98935176a1d7420e86cf203e4d4cae584b12abf2fdc5b65353883a1b3c9704573a8fa2044049868326a64d9ca4992ad0ae612c4aa195498d9e1072aa1c6c70eb24abc10290fe97ef52145fb8b58aa6f51f440886e519161a3ca9b81e30eb215f4a9755378dca440e8819276814751f40519529a932548e75b8bcca9f3526475bd19116d915ee2a28eb68aef52c432640a3812622fca3e9529126a548c408860d2a8615dc2bd85450a7e028404f84b529f216bc5fa86cd0d9e519c3758751255e52c4191832102d20f040515529a8fa548c2d78093117e028404f88111092213447c877f180a0bc418a8bf50d9a01dc367874f255e52c4ab5874b0ea24d9c1e0857b02d2028e051953b2a4f2e445cf8d331689548e04986e517e9544625794ab012d3f5e3b88fd69da71d94769550983721202a82c79b2b261b1aa71c6c70ca607b4a585277a4ee1b1aa66c771293652a64258c050f5d3c0e2d78f02a8fb2504049501988a2464420f885320313b4e13983751da52b8e5718dc9159d38262e3830b0362400c3198e08a8ef005c00c8a10a37312ac8dc546f90b22a428d7ce211e12359c42a8da70056171c22481b1061610fc69a82d113ce20bc8d7883287971f0c1e588f6a8c72da45b18b5f28f634b2a19d19116cd4d4e39781f103da4bdc36653098a0e01241ac52f7a6ce4d4a969c4ad1e5a026293bd4b10ca50d6e3be85b106b536ae0c98dab0abd46c642588f9088d274603b91b08ab732945b140bf824e0102049c0bf01262f3a0becb710896542205fc17d017e024c5da44dd91ea3e820bec093177e024c05f8811102605f414f875d09b90aee8188d7882fb024c05f881102fa0aec2ad885310ea067c5a1875d12121a945758a69155e368c62492ab2a5e09045c7850114ae01ac4e88fae8ab702fc0498813053e20442ad8e2f09bb157426e4fa9961e2e34a998b6a8ab702fc049881102fa0aec0eb855b123a3ea45a151cb85ce157a876c1930135424e14182c4a0ab0c7c18d82c4a02b2ccc80a8b489f7316a49af4fa988923ea49af8b6d09160dbc78884210e0e3ee280ac49112a130de6f48d05169129de43a891c8ab71ba40be42bb82fa02fc049881105761a3c85f952f020640547178da2857702fc04988110aba204c14f82bb1c5e137215dc0bf186e024c409881102fa156c374901500f247e44299055057608c41268c492ae6249c383901f0d8e062453b42bb80f247e423c95fb2bc61c1c80f82bb070e0e1453b42bba03e01e48fc847907760f0415d80f7036e29dc364877f107e08ba82ac6e900f247e403b838324ee4b7c9c1834705de1c7439093088ab7100475990151c5e4154007958f001e184c028869d0dd216142ad89190bb9156e2d085a50ab54156374891d10a62bd4a5c95fb07760e0cb0550158dd221d40eb901512393ace34e840101fa081475950158dd2003c48c8fa98c2654da61bc17d017e024c4088c3710251376a5c8aeb155e2efc5e284dd12453d1e1c08f7524f63d9c3968731199130de37490b11f5211fc61b8f471c5d3ea6341871b28ee54ba61bc6830e36056437486c72162157414f8c369e8f1a0c38d81590dd21b1c85887b70b52003c8fc887710ea23240c483c1049a52a261bcaeb155e2efc61b8bc509ba39da61bc5a9001e47e442988770f1e232461b4f0395324e2a737d3252685382648788d111ee118c4b4820f1346090a039c8410202382403993429adb0e6c3c84a4380d6274650086e091cf0bbc11746bb8efe08ba0bec09312910566737951081472c046528b1281272514051809302b220345c18bc30e362e8438380bf17761d7435d8da31a5a55247e340a38126028c5b88bd3017e205c0ac8bbb17861d742288911121e21846d1871b2a5e2e845b88bc3156e29d457b86a517263f1c0be40a3817e205c049815917762f0c3ae8da317a654bc38e872127aa1c6c5d08b2f0e0e2eec3ae8b931f8e3e94330853514862744051925d11cd028e5dd9193165e2adc53a8af7168e518c69586390145290e5dd875d23262adc53a8af71e1e234447b80c302cd239e1c189d105da111496f86c10316358235dc71d0e424f5436786bb0dd6519c6b08fa88933126447386c690831a5c5ff4073a64a01ca26cc4151a6905f63ae88f706f60df48c986dd1a6a279c0be8c031e12290a20acf811ada300a0bec4f90c6623dc1be837b180505664a28093017e2eec5e18bd3082a11246b38bcb09b252540be847d1222243c3678853203e1b0c0eb91cb02b2194c20c8893108a) (ReplayFast.packedGroup 6 0x2e4c5d08d3316291bd6b018ae90833106405188050dea580c7d48b6c8ae71dd477a441981461edc2b9960326a6028c201880f2c061064842957103ae1b0c28788910c924c9220cc0a3101e57c4201960313a223fcaf38419070e03eca6f934291ff2a944d985588f6f15cc0519603102a4d4c77b91b709de075c28a850b10a6224419183211b724aac508479babae2eea37ac57301460fe41c087b7294a20143cb86f5268623fc32547978f361e5caf547b7814615ccb0187b726a7221c983c1d7236f1b9489ac6910c951ede1c083f91dee54ec778880f2ae2008420c80fb2686095ca6d4573a7621edcb0185731dd7569c5e74573814615cc40283f9236d1ede051857310065294b0194d10f6e1dc4a8595992a8a23ec34694151a4619e23dbd6030ae6028c40194d1294a1edc89b9135080a1a7c07e820528591ede3b887af2a9a097412a93070b5e1edc6f680988f6f233c9a945738ae6028c3db880f11fe542a3dbc0a32c06205434493670ce2056498d85450a8223ec48095550efe1edc7755555aaee2ae2a64c4ff17054b8618c831b078115ce2b99603179915ceb01857327622db49708bbb292637a29d8c93f01454b862b996032aaa2f3a2b9c5732c062ed22b9c0a3127e1d74b018b6d17ee580c5b680a32c12100c407875d173a2f3c5c7948516fe515caf4848b2c1e4b8434f93b11dc62494449919110a615ca9d8c381080604940798c55056a0efa2b9d495109615cc18a93b0a5c30e0402a8ef711f61df4a64951925c203643678d74a993100c25d828718aa4154a6495eeac1f329cb05c10d0ccd5826051960316da1d74a9d8bf6a8ef0054a3b5555aaaa2f12b01c9470145346608084050d323462af8c67f2a1557a663695c1877608c462550c7a18e2c82a9dc3f91dee0e04abf88fb24d61df4abb552d803a04da77dcefb16c1545e342950b998619c4038931aaa0b2e8444a8b9aa9f34b645a354e596fa22545c15493a8d22eea9f6cb8d112a2e4a98dc6c326361b329dbc88504a61eba97bc25d0f5d4a8e5df9485178a545c5a152978bfe16d28f6cbbf1f532d64a758b2a9f332e6c60a8b0e9c27096ca9642d588ee0b526d1c09f29c933be25889349367027c00e85ab032a1b322bdc31f037201f2051c0a31276024a194c4c709920ca40e689b289b3171c8f64497967a1d7459f42d584ae57ea15fc44b1685028ea3e8bcd014651f416a8819057e125c26c857a983b0fdc09c44d996da307426c8da2983b4aa41c08e0b0ee61074a8586cf0bfe54143dbd4950b6915ee24b80a328fa0b5415f94a516da4aa4a9d91910d9e214c36186c70bfe05cc951929b0af6114471a95f08af715ec47d87af0716384c03b825e8af723e43b98775116d125e049947d01460afc16a8819092e2db426c8da30126028c15f947d05aa206424b84d9126a12145b694a527ca0e04705875b0f2e1e6caf583f7083a1b3ca7886c72a0a05cca5984490842108c05b890f06f62f1441182d315d62efc5ce8b110f7a13240fd913289b31a0c2bd936702b235ac90f449796da24d42428497168512665a192971621125e1b7953b276e33ba16ad47d05aa2f3217cc5ff11950b5605194a528fa0afc17c92a9100e125c47d82d516da307412d8385070e1ebc18188cb0ab20d241a187b68607180c2ff84ed01350b56049947d057e0be4954849711f60dac05194a51f32201c97b8e0b071a36dcaf484d127da1b3c363849902e6067c5b68451232210942e583031f52209c16a8aeb14d22abc26c8b8e9f533ea45a052a9813e02744654497a8fa0afc051880701260be4a4b92a916da1d6ca528f9917ee028ca3e82bf292e1e6c47c82f9092e54b41fa80cb29620fb436685ff2545125e051947d057e0be4a4b8b6d11f2125c242950b1a7e17fc6b552a9a63e35ac6c4867885f351f417c8bcc983b30745a14f998dca49da17cc093126a3e64a7c949303da027405194a5090a0afca3e88fb0d8e2db43679467092e09641c287af05f20c7495454938146201c0498f9929f2529424282bf28fa23ecae084b1068e0d0497b855916da125c12d8385070e1ebc3dbc09909da169444680771c261edc36352f7a5ee1bac3a58e13292601c436652f78d861b1c03892f701aa524caf1c687026d57066648485096a4ab49828c87092d53e60518485057e51f43b98b6d092e53e40f692e10d9a1b9c2da54f98ee623e4a3e950b0b6a1b9ca4a95049f331214a3e809f014212d47cc809f014212d42428e0b092e2db27ccc0a1013e028c15f94a528fa1dd43cd82f916da125cafd952d292a3ec4a5881c30d8e01f43dbc6cf2551125e5a1845112224edca4642bf81460afc049877128fa53e440c95e311823e6495095c1294a1ebc6028c0111261edc24b8b9e9f33024c15f88c101461dc4a3e95e3294a3e64a6655c1a26e20e437595c09f331dc447d95df10e63e64189822104ba300404b818f0d8e1b3ca9d54cd802a0064ae242bf8126028c3b894f92bc6533449a82bf2ad157bea3386c6a99b024c051947d294a5332af1c8bf0b5e211642294670d8553e6a3e94f91799577ea3392f90d8557060c286c8a9f3024c05194a529f2519c80f947d28ca1b0c36385a925f201f40c494cd11825712a66c935299a56ee4298eb6aa2f1d947a4531f8c064c7a6b5c0d11ad61b342e786c6aa17))))) (q (q (q (ReplayFast.packedGroup 6 0x59b2b48c1270ce95a3e42a8b40ad1b04d495654ffa9fe1b32b44c35f059940fe1c7903ead0319c433996810a8a5a22b45c8890f5147b68f68b6c98ab31546648ca6a29b0ff48a65689a1fe4ad636692b50d8d5a1e57c8678a54f0e2425392a6ad0b24742ee935e94b709643d84a1d8386042a494c9291cfa24a473b962c94170e441c78a2b24a2282c52d8e0114395a0e12c87aaad0319c433984e721fe1b32b3fc4a709525332b3ec67100e21b0ab3dc323090523fe19188fe992704b464956798bb214927f3c3891fce04b41ff8f670e5a3864935567799920fbab3ac04100860fbab39c18b226d59c624282d124dd59be1bc8952acdb0edc222566b8c8a2eea494d4b9125159a60c98dab18521b32b28d1f3002e5284b284c298b52497247fc89111fe30a2b33c87b1cc5599603c807711193c563b8838304aa239a290c3830a42064c78a837f0766035a898c07704ba31026e1d25d00fa062c1bf459f8ee221c42d495db2b7e370c898859f0d9a064cae45663900a100c99856618706497493183bd04ba03f403e5553aaa61ec2aa7c77110de553cb2fc7af03ae1eaa712cf9f00324ab48dd92511c4959769cb8b58acb7448c179553f8a6a54fab2cc48d2265595e0c58446acab1d6c702565386da1244a1b4d959b2a412a969c4af2ca147ce9698391032647cab28c1910ada544604e87352c9e5442901c6a1101e480ab27c5b105854b4e46082ed25a61df4b26c5b110a1592e29a8502ac9328b429d5647924e248c24288931e5958ee2d882ef012d57d6afa95e6ac5f201488e5613900a3212b04c947179d580e34d8a9cabf3251c5df55f587261c1c4a38f1107261c7c5e755f184b6366caf5c2cf05960cfc14e504f8ee2413aaf4c3850131308647b8dc7184125f64be80eaa7ef0fec9fb55e7928e2db2513c0150032005c5134ebf8d3a186475f518b9a6a462c601500993264022aebc4891b2d56f6074863c91530e3c45446f580361bd23cbc7990f2d52761c8949ca4e707d4939538d8c3e4e32064c37301914e160369384a5eb0e3497a543787a2046c08c9436996717c46594f5791363d5a0b3d19d02cd22a6a2488a8ab67247c35e4ceb832633aaa47c771291d469e05591a69cbf467472f4a8da33a2a3237ac38d0de91e5e3b78796a2db00a48b6549d91f252721bfc38306fd569e04e95b2a77b4ab49de5273813a49ca9d7c1c5275d4cae139932aa23f0e0c88f524f80f6493aad2c6492bf14b061c592c0a9470e3ca515411803e5042a12c76528494f7e9ef816aa627007c989531d8e5e4c7299fc4ab267d032631180c89e8f0fdc7a34d6180ee3582969c8c125a50f361e68c16aacb0dbcad255458cf656b2612cc25203d4e1619193849ae71dec6b953358bb64cd2979c77525e53ef61498fbc9e3f1dfc78f5543882655929dbc775276d3e462dd8f90a5f7028497d51ad8b7646b2934c64924d143863b790e0aa5310c4afa4fe189c63f82036c32300d9521e05480ab099d3f3e4378fce9133226413c94869faf219c7eb55178ee221bc3d4925baa521eaa90fc44b1b750e4e4a18392a3af2464756800e9c7f17444454a238d1219cc3d186708f6f1edc5a34393814638fc51192c90d0a24fc2938907128e0e4c1fc840323ae1dc4a8b815911f5475e5e794b91bd22da45a48b1b04e61f121c9ca231c7e028c34289070ce60e4c1ed8133243d0e4e51186850ce638fc0518947127e4b247a587712a2e23ec069839304421eb43d5856b10e6519caa14f4b9e962f3a8a8c25b2bf5360e3148d829b37095492d4a23a85a028c5118d9b07f20e048a889070af715ec8eb4d9b928e366c5b64de384e6378c6ce4d9b9c7e24fc4a38d9b179e1dc4aa288f317ed55162458de9112640628d2c69b1975288e4a38b6d127e028c71f9545128e366c5a18771209645441b795a7216e0ff448388fb0e960e2c80f8a7d234a288aad3c36f1726469458a51518d3e45426cdcd9b179d56662489022aa8b251c49f8ae9173a028caa2959916e22ccc5a4817f16015666acc8a45158e2a2c5ae9367166156662438d7b15fa2c5451c8a7f1576408aaa6c255187d54a6a7d9527abb630144275069880a41a2a84cda3126950b64a38bcc9c7f251c5b68e3f0d0a19cc0868947014624fca948bcf1ec22d6271fc947176a251c5b68947177e251c0519509127e549ca1689070e961a7c71f55458d3e480a6bdc3751af554a6483952787fa0fe457455098eba251c5fb54df96222d640bf8b42a9b7251c5c753b183ca081a9b3c48b204515ee08383bd077e52542bd5103863e01f271fc3810d8e23ec0839413077a55fc12b9508820f03340db81069b731a349014c2186d623d461083bc93a313fc31d44199c7e2efa051c0a31286106237ac13324d51066b018bbf014624fcb01841901461bd44028ae88deb028c37a89d10dca54bc2be915f1916078c88149d18dea028c37291b72206421481d46f5a762274405186f5101e36e49b349d1ac0654a437a8db913a14d9e20c9603014650b436386c300e253fa4e8d01f0146203c20c960313a24d9ca16cb6d290a2ed45a1875d1e914d9e80f86c311f601c43bf86791d72010271fcb8f176a38fc5bf4db9ac0610643678db89f531a7c3a8816a9deb027cade4db9a8062f324e8c38b071a00824d9d527162523fe2ed88908f6f) (ReplayFast.packedGroup 6 0x30a4795459f8ee2167c505887328ce4b7c176883f2c4212f254ecd9505022a74b62844908e249745e694af0dce2f3471b8853121d38de2d48d072c3a0d6c0104a9d81620a041818a9d1c6d370e3d587a904aa097428b8dc2a34b2efc5e28ebd8eca20ba71bc38320d2580c5f4801b0326448c2904be98706525c47d4a9d8b3e2812058cd9505020c0c34d83f92d422a7405884852a765ad2058c3030d360fe44838a9d12860e0c1f583ed2d8a497423686e70c2602c46fa83bf024a054c8af871d299a53545f485090b4a221c8e04d95850246941814a0ba936546c25e94670e424e0a140c281101f250c5ac8bcd101e2f3a454cbed1685203e5758aaf14d256645a1480b97422d745a38e2316291d5e795855f071e026235fcbd30a7f282c5ad43658a4e358a140c281094e12a424294cd0e3a4f0cb5a428186ca0a045e794df17390a06140809d01420d94181894316b214fc5e784910d7a1c1ca2a82ed29561afc73a843f004223e42d88dfd10a11afea5582ed0d7e01b460088a88d7f52ac80f8c27013252243bf8f231e5914fe34d880f00a2101c6b8875723f50a0618186bf12860d94140869b1016231c97894cd0e3a1834a55853f00420e3c6ca8441087e4e6c17194670eb13656a4c93c10eb21b3c6ca890d17a53656b578b5894171244aa3453f8c1a14fc9bf956a90171afc4a18a0b299a1c742d794ab1016008473a856d2d864992405c5af0e3a250c3be901f0d9e519caac8853121a26ca35fc3650606250c5ac920305362f3c24894551416533438e94ab0d7e0e3c73a82ef0efe522411746bf8c1a1c74010853f1bfa3af21b2c28106060d9404e880b17d22f3ca5c86bf1b2a04e235fc38907e6381413486be97d30e241768ef1088e064c454d03f0131202e1c483ff07d60fb48198269024a00847788e05179e52e435fce37177d0d9634d914d07121afcb5094cd0e3a52ac09c836507e51afe34d914d07120ffc1f58365852e0874112822911510a06181869b1006250c1b2828100a61afc0508d710e9e1d1c60b96c68d7f0a041b289430606200c35f8be905364bc490d871d2956202a5f4d6a1119e52ac38e8014943b18343ac46bf86ca1dc470286be85030d9418188030d3645345f4809d027a0a041c8819301ae287479542818502595e3b9877501310a0604e80a12cae0264140824f2945595e28696b128ce483438391538d7a454a5f4c3030d3645341b2894310061afc978921b0e3a52acb528be92cf6093cb3296570f5a3a0428b8c8900f95a963b98775013559ee71d8be8acaf5994b3d4be997d2143404d52f18e425a9235fca0b24361c7435f4a0b8e425aa21b2c9430606200c1b292f114160284b2b96c7003a0e440c98f2b2246111c241807928ce16d4b6456c7a92e5b2c1c782e9087e111ca44818b2cf61eaab2bc0a10ee20bb4b2b834d2d8e5b2c670c39119c15b1eb638e74ad973da42868098acaf0bb43b88cdf0722595ab63c38f2912528ab2bc2ed0ee23cb44288f6909c60262505d28d0536200c4a192f1299a1c74a55880b0d7f16bc35f86eb29c2519a405d4971016282cb63850d0a2e1e9cb2b809aad8f1eb47b48a952d8d282e3d487ab0a1a2a54505843e90175b2c3d687a92cca202ab65c50d0a2e282c04d94890f56595e644888ca9132a54b2b880aa5e31c840c896a929565ab4a4b946725e25ac21b2d28d10061a6c028840706ca02748fd8749295604fca44436586ca0a741278e811f620b3a181c94706055b2621986caad8f0e3c21f56c5870632d421f818b0326443436256c3831659ea757c3211d5d5b062488f28ad7f2e445dc8b81168a2cb40098b12ad7b0d8c188831b087d5aeea33920caa8f2e7caa38b44ad73007c7b4567f90ce1dc48bf5673982e0ba416f920d0131486e9df93d52376450c0bf900a860757d490d873f060553863b882e7226e213aa67c929179d486e1818707299e0c0c38394e107120c0c38e8ef12cfe38146d4877f24355726b5887a90ba201f270fce1f169d36ae1b68d288d7f407c60b87712b9259cc364441984ba3aba181c9430d7e10645ac83030ab35abc5e74303979a40fc1818391182e23ec3678dc71b550c0e010877d0b62407c37385251d9a2a941818558ad6f1214a2a4419a7861afc4a1949908314f0e1c48ef1207e00840c994ab0d9a16bcb3f46bfa786121435f96b5a8aa2f3a9e1c6bf2956233c8d8cbcf15a35894a2a48cfa88e0e24702877311d64f0a35fc77115a21baca3391372ab20b9ca8d94470b5e1afc2d891b12956026446756b3a4121322568d01f182e1dc4a3286c72706511c648843b10e62b42b58c7ad06421ea2b57d4b91a095ab60c8958cad570e4464856a9ad4e0644a55856d012d5a9e04e809f2c9d5a960c894ab027607dc3a886c69bab305c3738dd4ad47101c76856a183220e24254912328ce5632b4fc07900ee2242b4ed3ed171530265328aab15ce3022b4dca5d15462b7c60456998bb62232b4bc045008219e2b4acb4516b60db45a28d9f16255a4e09683ff2cee3d9ab36c35f050e0b32a7fcbc117721d74625532d91f20fca7f3c38311f640fc02281932cd21cc4996801501ae0ecc795cf2b08893c5e3398671024e150447592831e2d390e27584e929fd30a6614884c8deb0e0c47d8fe707f21bd472182232cea1dccabf910d020e)) (q (ReplayFast.packedGroup 6 0x38da5e3c6c50ef610a25dbcbc7176e21545e8531b8a86160a957d31b0b6a4ad403c92aea85f304445c8777207e47cc1c8942f1dae5224b2754fd8ef2375416154e58dda1bbc629888703ae1bd2a6fc3831d8a11b41898444a9ab24d40f692b50d9a52fe2738eeca93b230ca84549b871651228e8d2b126fe474478353db80660fca908c3c5095647cc81f921127b5525e47c84eca9131ccc39a8018a237446c3678e20a85f1ccc45f85af1e061b343be90eca7b7544471253c3890a39ea9e0c77125fd39be07a865097ab1a645ff8101080a39bc34c840517aa075c48353838d2a32ea989d085109a42143ce8850a5e3100c27a52df8f3a075a8e4c8bd23914a0e2a986f4a2a71b1427386f48a4b02c429281d6a28f1d0c483510190a61ea4a4c5083917a21427d4cb6d1e6e2d62763c01f002e154c4628f20955b101455648eb8ef60e3c00b94a1118a23aa741c92d2689388e25692ec9bab230c2a687dc9b8724fc651c0b10212098c3bc877b0eee328c0c881f5184d338614987e49947251c084871d0162098c47c8ca30326005479580b104c61dbc3bb84490727250ca4c839299471dec3bc8020984f027404b839106492fa668f801691ff12445ad4263928e098a467c6010c0a1f72131c94304c515665ce94850cc114962ec908284c702c4a5380b104c61fac29281090ab2233c01788bd05da214436085b111fe1d5a467c72129d252ea2acc0b104c61fac6eb8b43179a52645f64393921e2f32192d65b088d098e0588dd70a4a042438d87210dea3abc1928393108a098c67088cf008a13842ac8f6897cf1a7cb5145598e0e1d0cb519152872722f4176885119c216c402243258e4253a400a8e3684c702c429281090e423abc37a8dd729fa2114670804509c2139c505839304c6221ca4c8109179a2434a5786cf08921b2c192818b00fa1d1c2ee439381620424390852529fa0e4c2ac4a0b86860cfc3ef4845868a0d243ef455982121c6c3838743120e101c8a94525821202c4050962b0c0218143ee87f911f638148a34109928e02c408487770ef61de42928dd5004114964a180b102121ddc3b7877b0ef2026c60b86cf1d8d04264a3810885732cf45cb8b531c462c2a084cbe9021108b62a892c8821302c40848845128608b43f5888703ae2f9c2ac422d928602c40848dd70142027c2cf86c50d861b34373946703263a0c04d822d0a9a13b43ee85f90572381414a42b98d9e0a2c09f8fa90d7e0ae429282590f56214c48642b98d36162c15c8906908b16bc45d88448213251c08447b785ce21b44254109a506042229fcda7194508b69f392c88213250c058822d1baa440408487f90fd6375c1318887293214fc47d8389179a1edc0c8843b29fa373c90686c3064a139ca5f47b79baa44043fc87eb1bae098c4a188870d9a1b1c273946714160b7caad84428a7f250c22488fb184e1b3c4888bcc821308b44a180b1181e375c6ea93e7008a370c27084e70dd6519c16186cd0212027475792f12d62250c44380b10fbe0d0ca3382df0d9e375c96f843f064a0e24131942f1f5214fcaf686be8a7f1edc488853e9f53101c7d452df813a4b7a978c2df013a375c19f82891ed2221c131832525bf54a447d51cb8ad61d62116c22d17d30e3ca2480b0845b02c45f487eb128608b4b0892df25e2305c8e5801500da00ba978d2f1117a006401052f19dae16c47664be9928602c4116961125be3abca558be91c6e21cc2d88019117a3b3296fd6a72c62025a90dc7db11dd3b2603c8ec8a3a317fc2fd8d72a3830b8c2224eaf8dea332461987de9c870d3c4664e37808601143f14dc38d861b1c0c886f509ce01125f3c54d17cd365600c80172d2d328e7d68b7c98532cf41b68b5297d352acb54802f0032005c0228be8981f1f8c3ee834d11992fa69ed9120953b150c9894a0b919a4742475c7df051e0894b1e93448deb1f8c94d87dc8d8b17fc2fd87dc8b3f1f7c30187e28ab3527447d45218a2e4d7a058c93f01611066a728b7a87270ff4953422d80f61b9c9c140b181621c6c1c986852592251c116838311f613a420c8cbb0dea2d642ac838311f63bdcb34802088331c6c1c9838325921a14b3e80710dce1baca3386cd24ba064c362825100890a06752884c845b02c438d839312861a1433992c905022d0c20c85450a8214844638c0f008a0e3c47d822d0452167c24296b48b3f0e3cacf843f088e0c6cb1f4521821a40fc9e1802116b2328c1b6848507a11066058871b0726250c14086852cfa1b3c20c8ec686072f4ca638302883302c438d8393259201c436681930d0a59f4a3395850502149c81f93c300422d647218851112634145e18cd517750c0e5e08cd517710a0638d92c90d0a511c1408f170a82288cb4096ab00890a0638d92c90d0a19ccb3e80710dd6519ca7086cd032623ac70291b0816357d44a382811b2a02c454e859f06062f3c5ac966b29722efc052c0a516550c0e14080b1153a167c18189430a425994505925d111a10642afc3170abd282e181828101622a742cf85210dce17446838be88a43200c1c18dc30eea525c834960303261484236825d1e56554a2cfc9430b3e282c614925d112201dc8e58eae98531b9c2d496211a0e461425e8c3b068e00843be885094170e0c505877f0efa00840c996690e3a1c84a669185068e) (ReplayFast.packedGroup 6 0x3c9436651f785e63f2a8f2c28900a20b228e8c7f328f94596258828d07160fca84bc3fb00a259b2733cac3215e2afa49ec35f1279008e38f802319161a3c73380cd217d399e8b2871f0dca008c84b893b1916407c5fa8e6723ee4744ae24e67a2ca1c7c6458023212e24ec3728bf5203e4744ae280970e3e24ec8b286e517ea4b4c01190970d8616a480f930f2082036471a8e672b99474604e88c123ca02643bf91d09daf31d45dc419580fa3b5c0ca520d80da4cea8fbcef7012d479604e91f30329474603c80771d9a22442d895c6a38f201c9bb51b589624ff28b2c0230dca1c7c3478c8b212e24ec361888722ca38b40eb809f0c1a17ec3ac858b036a081c0ae90bea2cb54bc0115081a8020fca792c5fb09ce4ad2783d2a91e0d3c0e12a92269da759cc8fb4e8d895e06448914e67979a2d0c22b8b6c9c4b47e4007933a98471dec3ef4a0597921d7c5dc464d8a8613b22abc83317350f36029858683c71de43bd809881a31a5c32640239282008c38f86e5203e322c06881e3079a155c0518c230dca155c011871f0d8616a480f8bf5191649dc71288c11409389601186e517ea1c7c80f95ca940b1dc476991370f4e0624af494b28aaf008c38f86c30b524e2c5028873291d0f360f180230e3e1b9480f8c8b01a20f3405185571847577c0c788730f92025a2abc0d10e3e0f34051802303c61dc437286c317ea24ec2ab88c110724a84982900b0f5608c462645578e3e1b9436183cd191652c485f869303c646d449d802317ea16a480f85572b961dc4add8ed28aaf1dc45b78b9f16264a847699137031229cc6bd903d16b50f3638f802303c61dc4372901f17ea322c068938b23e60f340c896511c4a0b9c43992ad2526289c4f489d5078a212c6418893277e14c484a8e670f8a54fc56e8c230aae178c746953683c7008c372871f203e322c792818f012e3bdc38f80230dca2fd436185a90c36322c79281e30eb21a4c80f95711e053c9638f86e521023c94011508180461c7c372901f17ea0f34b288020a0fb407c36186c70b52061475294049e4b407cab892769e0f07b449a4f03a1021b1a6c1cd8311ed3b5e37788772c71157e1fb83ec80471c7c06886e50d8601c4aa2871f1276034431886a5004625045e28b7f179a2efc7928eb710b621745718b9d14d2400c64093c31579008e4a08b7f1282008c5e242f9891e2f92011c0d10e3e24ec4a08ed715022f341c186e50d8618c4352855f08da008c9cb931505f1008e17d8b5929e22efc5718f03121e24445ce8b1110b6400c0d780229e07119478190030b8e170c83e8b9c9e071d947ea890d10b62e745888d350a6226dc3e182771b05157e068871f1276250476b8a81179a322c0198383031606440c986e50d8618c435296bb2c6a01f432985b90b4203642af939709564cda2afcb5929e22b8c2af890f12222e74588885d2006008e0d580228abf11242af4ed7978a24fc38f86e519161b0c0c88f071d8e24ec0c581930c621a9476b82fb1e053c1e1c49397095617fcad5929b07d6562c1f9841102aa1a4c3264f0396b22d0c5f68d2b08c20db442d94872b9a29a45724ed7ad76120c03e85a10abf157c0104ec792763ae64a08bcc8ac3149c2b096869d0712fc8b24dd586c2095c1674d079216131a612c73516891f263ba82530f551cbe64f807d123a0c7c3d54577886630ac48e455f871e005c17494a1087d0356200933081a30354068855f0e5e15dc37294170eee2fd436394e303da2f1c757457781a2035439794170abe3094ab886e52aea322c33d81f10aed157e45c87770e5e388c7818c1b277912d639780a10aa2527475c91d087c72ee45a291731659034606a872f2aea322caa280d103d615442a78c3d008a4abca508e6c81ab0354372871f19162fd480f941703da154c6648bfa81ab157c38f80d50f921dbc47d83e30dca24ec6ea86c287c722bc49a8d070fbe0f8c25a4dd58ede1b1471687a92cca572225ac935293a12d43bc8eae896b24d425a949d0696154c3f24d07813e5352110c7790ef6025a06ac6e50f922f1c3b788fb0fd21c7c2af86c30d8e0354a7192770ca6192c49a81850442025c2d2807d12761a4c082825d0f5e214ca914221803e088494b85d10f5d2f1e3d081d68f9325043e448eb9ace2daa3e4c6e50e3e157c361858f210a24ec3e4889329322f34a578e41186a50ca3e4d4e312691cd66cb8b6e8abf50bc4a0871f0abe1dbca2386e511f60e0c1c895070d8e194c325818b0d2604122afc55f127e206c38f8e230dca322c3618c1703224dfc39a87c90ef600823e4d37f0b1e1f2476382851186471a3e4c42914563b5c44993348e6b1ccc47d877b0f923c1c49a85d128951cce1c791e48abf157c5e89085178e1ccc39a88eb17d2532c45786f5268a3bb4629809903264c2a5e8c76f0a26511c5e888fa978f388cab8908529f923ae2af87330e6a3e3447594cb0dea1de43b794e51a0e0264741455f8e3e388ca44920d115e24d425793451baa157c3618c17178d157e9a29343294e026c0c986cd0be617ec3f2829506c223bc191855e9bab1de46ea520d8e3e4834a3b54899c460f149cb84ab0712230ca7a8e24a8ef388c3728c8b0d86305c0c8858f26fe2f1c47593451456224c49d9335a8ee30d4950520d8ede511c3d496b111f64cd49068bd18722))) (q (q (ReplayFast.packedGroup 6 0x24d444994cd154a23cc3df832b12b92a962288a69155e2bac487934f0eba1d9c3b48bb5194a534436d8b43073e0c3460e454b8e3e232c2ac854b026a3652515d2ad1f3e321a4aed3e5112612cc0e5861d0e3e247c3528c670f7e1ef46ee82690a4e3e94552810d2101232e4608cee8ab3505c2589290893324ec4a080c9093236f22a5c71f198631e4341874b203e155225ac7ef223912668f9965125a60064a5d41cd8db6301a0d0c1cd03423fda0c7cb011b562cca0b3c85b10ba25a2064c1671d8e032424c895d02e6250438f818f1e0e365498f8da31cda121425a874b216217ec5b684511b2e52bc8648b42896b1c7ca54950a831f25744a0871f096a3654a7281eb031e31e49f38e591ad512660b3871f019225740c88d95032612645fb85fb21621b3c2a580451d8e250448495211a5615cc5a144998e3e3b4a0b3c94102ce2f12214c019002a005c515416792822e747638167019225040118b8f16da1144a428a69155e2bac484891f0d4a243ca4c885b10ba234469a8a0317e612642ef855908522efc3b28f5f0a6a51f2214c94114d22abc5758023171e2db4461842929122d0c61e8b2a89331144011948514d22abc5758b8f0e3e4fac49a88cb09322cac61e8e0f168530f61b78f49074203849444499987a4f1c24c4bf396da2d64aaf95b706ea209c20f44298e3e1dbc705949c82cf059c4a08bc482cf25045ce8d0d12822efc3b28a69155e2bac0118ec71d1a177c5c7861d013e032438f891f0d4a4d3c1b588d1242e2fcc21481670412483c5ac86db09564e5c8d788931c1221744b48d3513b6280c2ac85310a6a39fa2acc5590cce077438c4e09921e469422482d11f95059e4a08bbf0eca008c76385df171e4d3c1b68b43245223441b58a69155e2bac30e809f0192247c3528bf30852483c36d81672d4a0954704890f10a6597a704c36b0c3a112423183c112d234d406c916f140618fc29a906525ae1c620b3c6db14d22abc5758bbf121252645da94af2556312427c81671c11483e48492af2a4134364a08bc512822e74763920f1282187468692178d9e1b9ca3389090c7a03644868911293211847738b429a1b0324746809f17e610a43bd82091d8e483c30e88c30e3e24d424293970bbe250448f86a5195a512c5ac8aeb1a1a2af408d81170232485c9b18b7f00de58344b48d3512a6280c38c9076a55f34ac31e891116860364224843ca42f2bac4849499295e2ed44868bed08c61b6c4b4898112a603ac27c863e9a1b199c68683d4a41f25040118b8e9d1b3b1c06491571282483c36794671a563a341c18b42a41f064490b515792825332769d3970bfe180c9c490b0983b112c7d1918a92bb1c7c3638f252b05032606480231276250404e871f183a36dc2588cef11260d3497a8ed3255e4ac45e68b8f16da2f14588895d08a24324a998b429da7307425880c90e3e33bc1a692f50692224c6db8023127625041c48fcb24fa11245e68b8f15d62f145348b111da6257442a885b10ba595c4688e0b12d22d0c20889a31a52039c9074c1d9276250460e8dbd979a35ae5b695b70e3e2db49dc8b5898db1dbca0a4c1d92822f144a0871f1c46027406484ad29562fdc2938e6d112636f45df4bf78e3e31e4af18670819325046b580c90e3e2fdc5b640c98e3e31b4677834d069212c46b5893b128202741c494ab1f960fcc2238c1d089204340b9818b09060bec5e68b9d00462e3c30e8667007a32b45a18bbf019214d45e28f5f122202bc575837122ad31b66b58023128231b45df8bc50eca557a636c941173a25045ac8023128224ec6b58b8f0e3e31b425694ab2cae375c5e28bbf0c3a3d7c1b68b4298db38bc30e8bcd18da51ac98a4ed38e3e243c48686cf08923b4a6b5c0231276250404e80a10e3e388c46292ed19de12141a5938b26da35ac5ce94990c3a52cc5ad9191169152cea4c94b32a220dd45b65511921e11445b5902916cd52ce5b783752965542627385529ec73d8c07553cba796494a98ec87d11dd12d604f8551096a168498e54fd8ede1fa43ee4da3a63e368c736519582564652a7acd8919ce1ea2799c3c51e6553960f881ed1e4a31e26cac0151b29538e1128294a43f08c490f5291a82e22e43bb84b325212a9680f8aa50d9e37baa6ac75f280151de4b48d3512a651dc08c90f8a967281447b54a18ef62ae2a48c25b0f61523e3b78dd6a3af096c8eb95faa7f70c4c17953eb896652449fd94ba8abf0e042af4c3d97b60a2ca4493eb1879522614594088abf04a42af547d86f61052a3bc97118060464516544b807a00e49118a9aa86f0b5c4195433976a2dfc3af84ff189618fc118942f81b2482aa02c4ff0c7d50061b6934ea643007499053b986ea11449dc52e78ede4b9a957c0a1255e459404c495d92ba2ed2990c54126414f0e71695c8a547310412c807c9ad72e445b08b4d08a20dd499d877720312fde5e28bbf0eca0274050802317ee4a8c67784b107024a6c60e8d6b07e530761c083eb183a0fca226c44d180d4e2e00e87790fce4ac627392b0a6db1dbc9b64c87a016321c8004e29807238a29bfd19116c14dde231969aa6772e345c48d6717214cde3af934e85f318a447a82f9286d198e0868662a3eb1fec8fa53358a4e1f92982cb7f1a4e2ed2011c941004549de472833d1095489e0a78aba9e4b) (ReplayFast.packedGroup 6 0x490c3d9804513d200fc4ea803524621c5491189f717c225ac0618093138a262c7b7811d2aa6289c30c858709de25146c584df25421b6c2ce556ba2b60684800915727aa24940e687bb11ea006400a80172a8e29ec45089270e0e533465b87b3008a27a401f803529b24efc91887150cce27dc4b580c30126262c08e90a5144e554e02481d4839b23cc8ad915727aa006400a80172a8e29ec4938707299a1ecc022803f0f86073453e94d9277e48c429889f7144e024c85241cda2b623cc0d0900122ae4f543e18019002a005c49288a1299a32dc49387b3008a27a401f89d5006a554c9df9199246214c438a89f7144e2f8404986190b0e251427792a11b1644ac0e65553a2ae4f544938d958e0e3652aa3c1a12002455c9ea80170032005402289e913aa00d4956827309221d041ea917b11e60de467c9545124a1f0c383865f03ba22849df8be10cee253c2958683144d5516672889f0bda1f12a9bc8f306e20dcc4a98f6f12ea22843df512d91ea23c46ce892118254296347912c95bb09cc3df88f307a60f3c0ed87670f8a422456e8117023244cc60190a520d554463f79510aa672a3447b552184723dfc47b41a18342455c9ea51bb8d6e16fc48641a18032005c00a92ad1f3e54bc0d049f993f2172c69a86df061a42f2515c6250e163cf433084db0b35068600b8019002a008400c8017002a00d44ea89e92a464a84811891f053e068451584bc8343548c95089252a424a4c4508cb7124e006400b801513d2275401a9537237654cc4fd837508a24dcc25184c9084233d4aa381a0aa67006400b801513d2275401a95232542408c80589270e0e54cc21482ff2a8a48c4b0889f6aa8f305408b88f506f20ddc8998666aa8b249c3839543802e006400a9697277d54dea9192a10032005c00a89e913aa00d49568f9f07e20fd4811900aaa6754cc92194cd2a424a4aa99c019002e00549568f9f2a5f1214245849113f649469288a7aaa5707f46ed5529890a122c4fd9251a4a20fcaa91c9452999548600b8019002a01147cf87f52a3737f43f255138c3220342c555118ede1f8a3f0c7f50fc1456e00b80150032456aa85c3d307aa0de41bb9658a9cb580c48087470b15534607f820502d13bbe3098eeea99318642c254bb8fda1f9284dc68f213552ce03b82e72645152e313854aa95719442eb8e32988f07cc623813899831a0c66054a98d263fa265ec68b00a210040958127197a0112a4ec381266151f6095812717d20102936c66f03e61bd2691c381070a348c9f3926ca0bb15246d0905d0bf2303aa35c76f1eb64c4698887e2a79f3efc7ec812b279d4bd647a83a087b30f741ec84851a76112c1b78231083e0e8416880d92a321dec11752f397b6153c14587ef0ede167ca4492f51c6e0e2c72c92f32d194e3669a9117091a0db41bb83d504de5752840c3fd1da13c3603681c70efa175c2718f0d00f940ee289865300da1eba412cadb00462bda1ccc61f23fe243431d830f035a172469a895b00d6260c4ee8a17104a4e3407583992076420447b538d801202f48ba8504904b187c31d85c909fe13c4431903b01d602f405d88f7104a4e3281dc63b0b923ebc81d8c02a1b3002405d938d21b250562f4859a978f2f1c8db53f98bae193a9f5c691217d1136227844ca7931ddc6eb53b99f0e229c9cfd2fd10914e669a492aca7170e14a2442218ef608840f1809b26894e2615283d49f8f33e45a74e699f8e008c7345271a4e22d6a9b6c445087e07b48c24e699cd238245c24fc59f8a550cad448eb96ce23ac5b74f299e522d6a9b1cf372a560f52787cf0f17a54c7e5d18bad10aa2e9a98acee517294bb68fe863f25af2e0427f8bb8a5a712445a852b1a3222dc2734ce091cd14abeaa18f36a54b1c9c94fc6850ce54a468728ce7013e4c5a7fcc3ff1eee3fe40968db50716180425c9676a513448c9528440a503497428a9406a4db07cc3384bf5968e2fd45ae520f8cea19c40f9920e820b01e403d810500360992908d211262d1cce9af87330881485eb128b4312a22d628e0c38f2381439633f90e51889484604f81f319ce4dea907d317026e193c00e87010a3d47ce32893f90196007462296150ce939be34c8e6ea35f444c62551a5843a3d72399c3910e6545be295852f17c544762698538a1db1c8c9cc50c986da47aa858cc0308be34d2840d1690ed6218a81dd10b06e2218c7fbc76d11ed3b4e36285b49d8f131c264835524d93a362a1850d0b0d39fe01180929cdb2e3c9118b9c9c13187c30e8b94997b007c1268d9b197a005c7048545253d3826020813f1b7b093414182ca9b47007409f4d6b86e64a02686cda70472379c3af8e211ace13641cb846911ee25a47bf900299df1dbc3f687a897fb02f40d68bfc990f040c63cc0770d224e7a61eca0b11dd070608184050d3207040b84c1d86c60cf41a0843e97ef19cc0958d9497eb2b245e94bf387060ef49318103064201f2552ca570c7d257647c9512844f089c47c859f0fbe22f441c903b002d1c7eac993c88ab307440e783d08a971dac47b4499972653245dd4023927e008a064c25d0f55008e06489411276008c24c8b6d179a32943678bf4893316bc45f871f18765844366963321d9008e011893b1282032438f849924221564465854b173a2db45e68b8f15d62abc5df93eb08a2)) (q (ReplayFast.packedGroup 6 0x1de4aef83f507024a749e355df97762d1c3fa828b0ef21f8c2a787df22ae13848ec801f2542577a9f4c3fb27d1577e5d08bcb0ebe35045e995df16e20dbc7a4844b1cd218941d08baf01b245f2aefc3891c9a0fcc0f583249ebb007c3bd8f5cab9b25c4ae5c9b91bb5571e34a93c0ab8b219c5e755bb97a23da2077c14f02a202e407755a98b3e1f8c7ae94cb2d7122b645588ad0029567e52783a300620e9c1b9845f2291079e0f381e507e5564e3fd83fd0d36241aac5d231173956163698ba88853027c21444f7929e13dc6034fe78706111279ac84b0bfe213a761c8bb1d8507361c18f351822073279ac38301420bb4795843f094e0d3c87f958507820ef481f88fb1fce098483e877d0cfe01ec79a8dc30b653f9e0508383207e23ec33a826120fa1df47f3807b0b663cd2ac2c3831e560bb421f84a721fe12b404e80cd036e041c00b871b188907361c181cd07760ef4886843f088a07b4ac28014839b0e0c1fc9593221a0bbc1e088fb0efa025cabb80cd0882562c00a81f5039a04c2ac5c09f2b1612f2ac9c43f088a551c0f690ff002a562e39b89030ce5561606681b7020e065c33f872d2a764c6285ec4612179560e92e83b30c9e175c3285045894e4112abac0ff038e193aab8c699080a04040b6556b8aa2233c9bd4bf197e24e3a11bc2370881551e222843f03da12f239cc7390029550e34893b30c9e3fa407cc0f9012d305e80f8c17012d54bea2b8cd2aa47251ca919642aa533bc404b552387123bc44939647090a59d409283ecaa3b2f0c5ae8b2f29d62dc2a89c3812a3e0ef455c8251090150d63b78d150f56176492c521587020fe43cb88fa9faf187c8fe863b00de039406e92149f070bbc7c14ceb8ee23f5c433967f0f6e21244258015286a58ec60b81c519d51276450849d1249537697e884c9ee31d9c7b854cd8a86142c2c142eb802a0a3c17588bd06a151963bc854f27ab19c439193b897b3147c5ec8096a77319d49368670a7674c349d9534783ca1d62998c7ab0f52097428d807ca5f3040c37d864e9e473c8ca8e88cd0c0619c215bc76f1bf237b415b51298e9e247283ec32104c1348e46786f481331fbc04c42b79a460ada78ed19d14b93b96142822e9d831b4c5ca4e31a7ce1f9c0988cc891db1f7c2cf88cc856f0e14a6e413183ea38c204cc76f2661025e04b8098813748c477286668133026c04c8014808b24349a38b9e80871fd44538043008a21ac30b88ee808b25140218bd30fea1ddc8ec88ed10a6373c9508b5d128a1fd4874826900861ddc8ec828511da214c9578b7110da3a9445387dd1d82005425e94650a9a01140c3839102620ada760d2f91d820804142877710a20bc40c182b69d83061436548ed914e23bc3a787470c22005483e93b8856f2f4c5d7890f17da24342248b470da607240818b9282632f4c0df81b508824ac2021c94511da23941af8361114e3b0403e8043002a168c78e4043914e1ddc3fa87df06c2229c3bb8ec1286a2ebc03e835f06a64a845ae8bd30fea0a1415b8f2f10922dc42e685a7008606341c887dd0086027c89490b5026219cc06b867b01b24f52894c5271742154c312858d0d3a44a433353d5a3fa2e4a760c3610fea229c3bb80791d82212497c8f86a77f1b4c5c94ec186be005476080790fea4ee63bb93b8a77b3a1c5c952f9a5f24bf2956cc3121d14a8614587f521d14a4e11f925186da367a8abc8b3116200528a1d0b50cf137165988dc5162d44862a38f18a1fb2f844bd8c071442419c45150e98eee43a2829cb6916aa35ec586500b960e2c845ba8b8500262e5a78ec7771e3940065df80a516b13ffe5b18375169d3e7e1fb8f669c6f040c03e4d958d3a0144a894d49843a0a5265ec10114fb1a4c8544a7b84061d62539c5411979289e11c800700620e7c0d68ffe9423253c7e889fb89a618fa06ac40100a2201c12d80d51b3657c468a83870a1a38da4fbc0390076352454549e992460cec49349d590062a8428c923b0b1a1d3c8294429814212f20e6c6730d1236220d0c3f90779024e05085b2806b176432540218c96193c2ec88c880331dcc47d40178706065c79584bd1969005600b8019002a008401a894127a900fe06193aa806b00fc94980170032005402292ad1f3e024c449803521fa448201ad523254200547cf801700324ab401f92932a5e249c383809311264ef49df8715008a1f940d09001157a44ac4f489d5006a466ca668d350fd21fcc5088a270ebe36120cac6db10b62432049cde9124a27ec242849124a100fe00c8017002a4ab47cf915727aa551c53d95290032005400b915b22ae4f543d98045007e249c49294cd039a36549df923113ee024c0ca87b50a624d3c51390a514f906563d9915722b6005400b801927aa249c4928cb7039a36549df923113ee024c45089e9006a1c545f094cd008a00fc4ea8195144e18648528d7114fa1a749a7922322861da43b38111129d06568ab93d50342400449288a1196e006400b8015006a27a44938d95277e1c544b5899b248610a491889f712e21c1c01f89d5255a554c8a1954314fa322c3728a810d261b0c80594d10b52408c0ca8a72aa87466485681ff1a6a0d5c26641cda2ae4f5449387072a86005c00c80152ad629f48ad81a12002455c9ea8925039a1eec47a88f32a8e2284a668cb7124e) (q (ReplayFast.packedGroup 6 0x4945c780b117522f3c9188b9d1f3e1b4c6528b6d09525a4c3918f74802f098c5a18bcf024a2e3c0b880b11752187c00b8b7f177e1214b128ca7021a04b45ce85310e1619aa131c171024a02c40e0cba922a62e3a092c1c1024a24fc407422180462ea20e0c6990202194400b8125027e098c08084050d3205c42778221070a2ffc64280970bae07041e1891b1e1a2f345e28f091da22ed20e0c2570582070403e42218202101434c92392276088412b80970a1e55d403e42638d32006c00e83871cde3bcc5ff825b0bae2f6209fc101080a1a6402b81c11b8255c40f282630ea204fc68c83870a3644ec88183be84c755c420286991b8207947379407027d049613186990d4204945ce46a1927e2f3c32b8263236e2ea43858bcf07fe05c4a91961c84c724fc34c83ff120e098c0b880170d422e74a528ba90c4a2f3c385945c880f0404a8f4263928624fc5da8171002e1a845ce8b7f177e2f3c13194b92571098e00b81710d322f3c5e690850d422e742038e0504c51a8609690e4880f3b8c62980f527f1098e5b6848b194a48c43679541175104969fa8f7480e7421457090cb1091005e901893f165605c45df812516b209ccb128017227e41a45a14017824a589485d8bcf02e2101c5758aaf14d2408c5a18383080a098c0398ba924622e743508b8f23fe11241de83bb1f8603cc8868017013a551a350c383250244ea131ca69155e2bac85d8125179e58948118b4302e233ec5ce923117522a040584125880e42ec0b883ff251a0e2409286a11686118448782631dfd1a860b8840717aa2e741ff86a119c601cc5d4893f179e1c2ca914bd587120ffc350812d1f3e49ac8768e18880f101c2c0c93f179d101e0b891ed16da42dc5a184050d4205c46718407175201ce03980b0880f42ec484928d0d422db485b8b4319c6101465286cf0da62e3c08095130caa16040e0412580360494935426387123b8c47d4171927e2f3c1318b9d080e2d0c55684050d3e47bc02b817117aa55c49c88ba882e3101c5a18aad080a1a7c8f780572bbe2ed44a18bcd16fe24fc1318b9d171e521427f8d8b0c7e1b4c06c8ba902e205b465182050406544c09f801b070e2ae25f3c08b011a228a203c395080e2ed47188b8f17ce2ea44a191539d0e2f325f3c93f179e328c5f395009c630e5449f8bcf04c62e7434c88a920c60ffcb128fbf12862f347189019a4622ea27dfc93f15d1101e2038b8f217622a449f8bcf072a54041318b9d08c238c45d4870b2b661e0c4878eff1dbb1ddc7024e318d3224fc5e78aeb155e29a485f80f52b32454c7028b58880f0e5449f8bcf15d62abc5348631080e13fc5bf8943179a3a1c5d48ca32a02564c619d59916b1101e1318b9d0c3a18ec85d8631072a24fc5e786d317521a7c65184072a01098e3e7893f04c51f3e3fb8fbf0af61a3609393ac84c71a34718924d00ae1d444a182628ea310143468bff0ea23702131ce3124fe1fac5e6868d1dba30cc5ac8b8f265e59d43698ba90e36098c3388b6d0f9e0dd42289019295d59d65e693e79bae107276ed1530f965a42718c80f18670ffc3468f7517ba154471881f5186623e4b494e319dba4f9a619c68d17ba15447ba81f52d2630cc1c5838d1c613abe757859f119e0f9c9dd53e7a7ce19bc72c567383ea3abab34d3430c96193c6bc85151191078e4a381e31286221c983894303c659a420183fd16862d641b693eb01b249545e6566983c61a4448342bb83c61a4415d4e1b91f2386c8a950f5a2ae1f92132c7f907fa099282cc491168d0aee0f1924d11524fac8db86e5057522a634c8407880e47ba0f1c1e3080e02c434f91ee8af741646664265a1ea348418c826483c7251c4a18bcd03c6250ca4c88a883c715ec20180b1249a1fe44a387430d361d2c02a941d012e1b0c01185a503c515ee20180b1249a008c6518943070e1d0c2bd565191f252fe1c29650a52f0ff48f751538ef21dec04b4bd780f2395c8fc422188062f5a0f1c1e3297e088476948cd8a9e3bb20f1c5ff119a4a5c04e81e322a5599e0e1831f076e11eab2dc34b053559664a38b58a81f2014a0748c1917e230400a540f8eea503ab2bc28518c559461c0838727ce4c42b27c777068e40dca849082ac7f2bec27f9098a41f19c433a920f03e64c5c3284efb9df62e4a805d00b167158f63bc9152ac77122c5b25639a4622ce2b1acb29163a51c45904fdf81ae025a0c7cb49031e2d82115cfdf167906ee0dd90e7088208ac179412f96e20dbc5a34041825e010286dd0db1745416634487f70a92416430293b8939717a416b89b51396023c3888f90ac671ffcb33563196522154592562b8ed223dc10a87c2a16300c452790b1074d58765e78b6d175238ac5ce56159c8a12ec3ac809f0c354c4698887dcab031004ac05611822e491a8b3c76f0806096c25a82cf063a096c8b3554d803e1dd4aa655f58a2201f2af8c31906c5377e3b78ddeabdb0d8c47755e9870a0e1c04b55e381fa0fdc1de40f781ee025aa1fc88501911cae2b5943e8e531ca439555df880a1a7c8315391821a491a7e1c40527211cae39580148eaf1d5c795822b07230e4404b4d418c0207cc00a40cb9776032c5a392a1179635044a28bd28197577c7e1828b25421fd41fa8ccb278e4a749d680cb077a11244a28bd31e1e243aaefc28b0fea) (ReplayFast.packedGroup 6 0x214c14581972d2e0f64b1481350a9204c41f943d99dfe0f6445789091e1e224c429969703965a541fa95d307f6572c69585cb124a248c24284930e264d6cb3b810d1aa10f6648488531dfe5a5cb4a83f52ba611840cb828b00ea1dec3bc804107e612a41ec88eaad2f0a2c9a487f3002a455c1af861911dd5a561459349032e1fcc72e938f03e200548ab83412cda47d42ba88eea1b7249449184850e0e436ca1c95ef8712064489195eead235a5442a8aab15ce2ef4b488b6aad2b2a8c56f8bb116ce5a4624e8cf4ad1f1cc43968014ad0f2ec442a8bbc87331b4c1cc4bb7976e251c77f5681a2ae2334099567f8a9e154409a8be90265348e1bb8ff697e30fec5f8468d8cea19c4095868d1a4551f62a7855128f959ee8ab88ee97e304b45f8938f0a9e03eab3bd67717662184604567790ba2154b4d567590aa21845739203177902ce38a80b2ac532e6c42a8b96ac3b2e3442a8b88abc72df442a8b78aba75a3c59e55cb961e215458541ebab9607ac7fc55cbac0a07ac00e55c7883a4b9c43c55c58cf6154433855ad8bae147a806cce5113e403293bccd724ed170e94e83ea874b01a42e585c309ee3e3c1d255a389fe23c43c88d27047e090411c8f8112be34d42e585c50c8615a4073804aab271a1c5ee558586da128aabac89f18ed55c61b68e9588d23a544884acd8e222b328bcc78922f1452e6ba863b1f5e452aaaac48525e51c7e06b86a10e3e1eaaaa0c707185d1a863bb86a0827f2ab409f552983f61332a91c381293623ec3bc8096aa2707c409c54e987023042a60cfbd07e5529677b8096a9471a6457854678fee15eaa22d5e911f550ee06e863ea81f1524ad653f981f623ea6cdd49d1c26366c9f9c773012d1ee647987b907a54fbe07d8c90a75b08e48f7910aa72313647a0535b8516065c1f9533f8be20cbc4b8532babd20f0298dd27b213e0a1c85a52e38d1232ec0298da10a921d1c96450d98c3e1ad435990d902f602342cd52af84b21bf2946c6dd01ca18f2940c0d91fbd463636d918d1b1549fe46881951a6a48cc8cd8924a4ef4b8c90152118356572a901d0672c51394624a8e5099e31c1c3378cf112450e661cc91fca3e70dcc07083a2a3df23c447a8d3ca2a726b413e44f79fa61e3c3c6823909ed44f63bc877b2aed36263e58d88a20701040c08fdea1e31a4c3278fe901e943b630d85f50e4619c284fc6871ee932ce7d18cb285f3189c17c48b781f622da5fec02717f9420e07d95a2a0d30f149574f0783de3c1a825d5e92aa9411600f940e86870d0c93b4c938716324a613c18d184d407e1c095e29f3f008c99f4d99871241121c6c3811f3d067645c8d98832f4fcc07dc38b032d025e07d8096830f061c04b41818302025a0c6c18d012d04ce099809681e303c404b40f581ea025a079c0f3012d064e0c98096819f033c04b40d381a6025a066c0cd012d065e1c68096816f02dc04b401d803a065a0cdc01d0339006e00d819a9ff3006c0cb4137803604da09cc01b02713bce59693a9170138c681c91fe9b7307e43ac4d658c3e427a685c86f10ce2f325ffc0ff0df6342a5ecd69517211af64b28805101e44dc5ec86bd1b7219fc8f9908121ca1bec90891408d7b259440780d710de219c4298691210224fc5e69609173a1af43858bed16752f6640295c692cb2f644b2877110ce44dc06b893f1aca2f647028e31101e21cc7798ca7203e2ffa779d4c11e1a1c2c59d90b716c92ffe00d86910df645047798ff926f64fbc0de85f517fd407e6b2877110ce38147188fc38e0e3c367888b6c9e1306fc0da8f829de719fc76f87a1120d2f666b2886f127e203c433877117b23814a794ee3846242f25ecc86717b22e3a768c01716212f66429886701ae2f62737c0d923f938c649f95c49bdb1a4476f4d65927e219c4079625177e2d0c595944516b123fe47f8bd29a3341645984d119a5a2dda67dc1830ad9259640195c68277259409d4ca78df6550a651cded2a51321e385935a97ff240c3ac47498e922f3a407c80f190e44da407c86f01ae219c429880e97b35614486480f979a24343abd585171d1d26ac58ba88d43412c820809688fb472413141898312025a113cd9b01ee0ef209ed039121d042633986790d06155206bc86f10ce008c4a4887328ce035c89b886f0ee204240c486c71bda23ec067874908fa0722084c87328ce1dc40848097203e16c4a74954301621fac422908282130424439946710e21dc446493eb01621fac11388fa821321cca3386c70e0e40f406b802310ce574cb0440d782121c1c6ec91370316008c43987710e36519c390871d002a0bb436585b110720e1c3ab8cdf208a50ec2248cc90d422d1c5d08b5d17b2025c06b810d027a3e944078b9297b3528c5eac2311b751a860849137031621cca3386cb0e0e1a82407c693217d1a862d8883f070e35fc223469f870e3242084d1370316008c437886710e643c408489488cd7187465843918db61184a20897115b226544fc81fe870f0e3c1c842c18a1a4c6a131c01511763442110c68321d905c6478890d0c661e32093cadd2656359408d88f111e644f45628e9912e904961108bce802f1a7c4a1893f179e0b0435e8171024a2e3c0588ba9179a1b4c00b96b5179e48c45ce826316861c1c33981271dc64f9a160c01704c62d0c5e6838102e2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x48844cb8d3514062634484805f1e5233e438396c1196e24943e9808b010e460419c832f11ea0dd41bc837707aa131c2668c0302f6043448581ff028e045cb14871719821adcaf184d50ad11f4e484805f1e5233e438396c1196e1ecc681859f2cee394490481dd094658a426683d506f20ddc3e98beb2bc51f4e01d8d35180e269c60189f304fa4884152856709a615a22a6ce150e2d12ce4578c1a87b3187c27f924882872dac42a8b6680bf0f64b14890909623c3c0a1859f058658c4728805f2ba612cc04083550926133455e892522560ce444e82ad14ca01244b344b3896639442cf854d2cee198623289108967242429684b30cc1167e42f885b1765153672889090b96153498f84b32cee23440d581af2c3a2a0468995ca896714b43358c9d0ace58740248a812b95017e7288d2b215e172c25984930a9a017c33591e718a223d492a8f6515c9017e69585cb215e42cc23089712cee275c4f8805f11a23a840d59221047e133c1538e9c8a9b172c31286d9196259da259cd2b0b96242455e9561196e249444e9676858712c41ec96290a9a050c2ae8eff10a61fd403a87d90ef2393c16185528963250477f43d99dfe24241ec841b92823c3a1ecc41b0a9e03ec1ec84b3026a0fcc14596310fa6396425885270a9a050c07d813507e609a477f88531212167cae5838d2ba611842458c2711d5167e02482ad244a159a259c4b107b2106c2a780fb0aa2149c0a18eff1f7a00541f98327021a59fc09687f52b9658c402493ab0ace053c80385c5193a12ca258c3d90836153c07d85510a4e050c77f84b11f7a00541f98327021a59fc09687f52b9658c402493ab0ace32dc493814f0b8a141c259c1a72ced12c620d854f01f60f6409a83f3051658c472c80b70286249c38384b1031a3382258c41b0a9e03ec1ec813507e60a2cb188cb7039621e455e890b0b9636fa1ecc41b0aa2153477f8909090a12c400a84b309523c3c1ec87f50fa658c42cf83551a0e571a1ecc41b12121544258801509663c3c0f681f5026a12142a780fb02860f6414582912c6202dc670cfdf01b204d433981cb0cae0f1484f867b2b9658749d58121131247f465b8927140e1c5a1ecc41b12121544258801503da07d409a854f0a9a1f7c3bd83d8896312144848327052612c42538f0f0b3f153455e95c7196e242c2e596b32ced106e2a6859f08361f6e6b9813307ce1de43f3459f8a9a1f6c33c859f13331c8c39380148fb73bfc2a687d92c62050c4848d732b26572c024810d026a04cc0a787790fce40dc13490b5002a0ab4a6c9235098a58742d591ff263d1f663fa828b0fc9167e149932d206d15363ec854d2c52153c07d859e8fb33bfc8ab854d2c521c9c09a86788b3f242477f88af1e1e455c2a69629026a224c3ed93028a9b242477f88af1e1e195c8ab889321b6215449290611246121498f87072bde55b21ecd5190ce63c9406c867b263e47f4b0e42c392123bfc45880a11e1e39441ec80750b3e1f74b1882910a9a372c07d82c28cc33a4c98f43d992120d4c05088f90ef61de41ec86612c610f663bc877b11f23bfc458890905161f9430083d9021a58149238f25263d0f661458ccb07e6574c242899882873bfc42995e30fe60f64b4b96290286028445891210a8e183c6b98eed11de25044848f0f11f258c472886619b960b0e1b1831b06225af42228485032648c498f4143abc6050c4848eff0a861fcc3bc86f52d2e58a416195cb0c321a7495a8583299a13bc716961d1b161b3c3699621263d0b0e4848eff0a861fcc77688af1e1e5a5cb1488b311261de437a83d902824184029931f12461c1c51a8e2d05864ad20a1ceff2bc61fcc0a1866122ae338400a46619dfe1fcc6b789090cc21f6461392b583965a5cb14890907b258c477f8dcb1e1e22bc9f24dcb90f2172c485890911d63c442458713157a36fe26383552ced1f6624284b307ba546c7874661921203ec6df96972c520fb424281f5096607b47879231256a4c7a0a1c0fb2bc636fc48483d92c623bfc3f988530286186433083f72ba61f6472c83f305261f6c00a88ef12820d8c78783110636372c0c684429b9711846e5885515522daa6e5caa314ba2b7ca1c90228fb33bfc34e86190fe6214c3ec915725ba00523ecd5d308c2080c0fa8dcb0eb1198677f80fb0d3a18646df87f307da0fbc14887d9199259cc10184a90eb205ac36780f32805050eaf180fb02861c1c77f85271b7e5a5cb14890912823c3c4938661090a18941f9931f05261c8400a41439dfe18641ec95cb0a4e03ec6df96972c5224243f98853128e5a84477894106a63c3c0a1961d0d1e510c2428e5907da0fcc2088293012e4b841b15443a462133498f81f90dca1d620a1c61d0cce417c94681150e264634b3b8493099a131c0a19442ad4336fc4848eff112622bc3ed8f0f2607380c1f94dbfad2e58a46df85270a8e150c08686670cd21c1c77f86190fe6242430e86252c3a4c7c34786e50eb207945f49577217d36feb4b83d91dfe1fcc6b78dbf025201040298eed115e2424787810d2c523bfc3f990a5146a587423f84ef1b16491c3679303263d36fe77f87f31ade0f6442991571e321f9477682932bee0054029860f0b0e23bc1b1807b214a36fab4bceff2d031fcc2a48d6f2d2e04d4b4056978a921a0c33a43d99dfe) (ReplayFast.packedGroup 6 0xf6c5e78c9115a10f6e3f5876f20c64f14505840905120a7612c82c8820b005c342829d020a1cfc37b86fb188a4dec86b90c30ca1041614e8943002e0154342893f243a450406c903107b6138428f807900f6041476492792aee311487292a50e0e4f143e587f9252e0a2416491cf145e110caf395b317a63f245a347cba43a0f6c2709141002e0a7428f807924f255dc87292a5278a24fc0678bcf16863114952921d09c2450406c89010812451c3e58c850d0a5542642d6072bcd24064a18fbd07e6129c5e68fc92bcd0f6e00b829d228248744a18685127e4b2433a8d890e461c9c03c81c3002a4c5c6298901120e0f6c47d490181b2240464292a71686579c1b78f6c990b40c406c8815206e3b6445e8e4308862f3464295e69b132bc493c959c990b3f245a14bb7a62e54b428f8650853b1a1497c801700aa0a7496486750e461c9c39f93f5002a450498b83f90702338c6428815052656d489e8bb70fcd321614393b506820b1412b824d00fa143c099429d92861a1400b829d19c632146c48dcb0d9e1bdc6f08e1524ba073270ac93f0d0a338c8d84de1abce32945e64dcba43a4a448a04d898d0a0a74a3295e91b9636248a04dcb8d0a5194af486f70a3e19446c4d449012d0a76342801700aa24046e593f50ca2192c986829d09623624a9188149b130e04ad79055050e0a0ca6c429d8d0a3114086930d128624fc48080552632027c04e8d891bc220542aa92f104ae007caf3829d058a0d4c5ac8f611e5e2f4a6f0c54f2889372e00b90c509c21bdc2e995e91b961c8c6c488fa9b971a1497c8c452762457a6e4cc93263536fe3bb95509a07070c2214ce18db225a25dbc34f29d92b963698fd692cf1124aa347d38ef204ca20dc90908362eda2cfc6250e1a0454332441b9dfe242420d814391fa050caf187d300be38bc77f89090b3e39fc406900d263e58c4566926112cd167e0a195e31dfe18643e9805f1c5e214c2cf963115ca40344b3849524122494266889322a92b9602f89090286578c77f86190fa638bc429846511a22444b0e86cf0db206ac347931f099e0d4c477889312461ef438385270d8656ac2c1459f853e1f4c6ac805f1c5e167c7ea900d19c2125457296772b96019402c846503fa5732670c7d31ab2340c2cf8615157a35dc6039677137615a6904856895cb2b9414f8ce12ba6050caf18eff15025b02670c05f1c5e1f4c8068fd51ab2340c2cf84611a56521c81184952cee25c4032921095cb1f4c48483fb08023ca4b6095d31a8e5582540c0511b7a186434e8ebf0b1a138407995f702d91a9e39192da89631c9c94c414389622424787814300be1f4c7178d031faa1a9c03f84952412249481189272926574c388931f15ca572c540961d099213fc573c90b0c752b96258805f12123c3c3538495124a524c43087d324862af457246a78fa624242588f0f1ab2017c71795751faa1a9c32b859f2cee016423288d11222587436c931f19ea1c6c33d83671eea3384ae546a78962242478781430aba017c3e98e2f1a06167cb148531214e23dc7f18dc92c561ce4a398d631ca237847498be1018627144a7859d09e6137a2ebc5d718a5050e4848ae702861a9c7878023263e187c33d961c8e731f0c19c87bc8d4f017c71787d315ce340c2cf95750e7235643538911061e1194b3b807f092a269c4938ae50e0e427cae546a792121f4c02f8e2f15ce55d4353931f1216356439c8fd50cae36dcae58ce1290e33d4683c4952d652b9e02f89090fa638bc68196290a6218943138629263e008c6e48fd518fa1f0c78794932aea39444308f6f2406119493b89108287242477f814308361ce6484805f1e5223d43e98e2f0b3e5b04aba8d470946460455e8d771811050e39c890b0cae2424683961d0c3e4c7c0118db70e363c3cae58ae70285341e39c890b0cae242477f8d070836050e0a1805f290e38bc3e98fd51a0655d49b9961709165accb484d078aba017c48487390d9e1f4c7178f9f1e1e55d4353931f0e3659f2353c59f0db21a9c4f48927092a59da670c90b00be521c71787d31faa340caba8923112a51a44938861092a2b949b8927695cf242402f87390fa638bc33886730a4e04343de8893272e3c3ca498d6310c22b940fe81af02951ce602f89090fa638bc2cf87391e522b9c98f861f2c3a2444224830f08ca114423081432ba60e2462895cb19c21c1c33885270f861ef444983390be24e5cb3b87111e1d338648487d31f3e3c3c73b8ae498a30fdc89d4ae7922224240118f0f0fa6340c2cf830f08ca1184ae98f472b962b9442a8d63248639dc56f924095cb1f4c02f8e2f2aea3f54681859f15ce2ecc603920319ae26ec24a81fb124e4c24266473991ea017c48487d31c5e340c48884651faa1ce498f80231e1e351c80684a32cea2eca39cc91108c2574c43c838311ea187cb0e873908c2574c22487d32276040420083c12c6208c47418c128e73017c71787d31212340c77f95cb083618b431588f51a8e45ec80691bd15ce2f9239bc7370e71269e42e8e772486441c6b1496780be38bc3e98fd51a06167cb3b9675284a2eca475c6d91d351f4e02f9686810f189447b405f9212017c2588f0e80bf017cb608abd010d15a61ac84cc810f017cb60859f196e021c03f80812ced021e02f96c11aee167c6818c0713e6)) (q (ReplayFast.packedGroup 6 0x149c480505d90061dbc82e51639006451c3a44c87990e4b4a3a4d6250e91457e5d386d317192596401914712ca2a7464851558c26145c2c651478d36338a4b2c77112ca200c3d587a904ba09548aa851700fa1434214914724ba061c65a5147802e1dc44b288030f561ea412e825522aa014c8a3884b0c0617e434d858aa2ab02c47f095bea28f30c498089ed23d91a2634494e50ce144ee3b8880312ca02c43d587a9152a145c28690ba980b1dc47e7886f2a4e1ea47f085170a1a028460290ba953b0e0454e95e8a20333f4425425384a601f2872c64f0c9603fc43a935ca1bb04046e54bb78cfe4dec33a81f3176d436e289869ea18b0e0c3bf9583012e0f02861c38319460bbc6058f82a177212c42785ff0b6542be3f182252621423e21f936d2a8e0d2c3ef5055887e12a481dc4a700294066050809d0e753f5e90a8ce297c704540888be29f9b27642824f5b81e63f7a794c0970779393e47c877b0ef2025ca504df7abd237e22ebc67f1c66175c3284c338e7e45022c0c581075742ec1c9c393171e0eac5a18aeb14d22abc9b3846116da370c8ff8ba887570e4c48f801729723ca444983ab18661dbc6fb82692c4a393c6e183830e92598c8b18fcd07623524422834b0886249c87f8707253d393e48f96251f5130ce76883ab16b230cc5ce811707262ed47278dc3248e2ea2727cbc50ebe557a619cbb507262e3c00b94b925c62dfc27f8bc50ebe2424a4c878c87570e4c1d5890929322f145da875f1e52338c5c7869b1a4e2dfa1d5cf290726242400b94b911263d6c3b783ab09c244043d4966524ce39ac0d043ab87263ca41fc9163290a2e74671869b2972224c7ad85270aa6583c1c9891f090a522c6e190188727005ca5c8f2911260e4c5a183ab173a233497195e91bf204121d5c91f07262d0c794869119c6589480c94b91e521a44483839316864fac1d583db9e8e23ea1c9c69115d629a45578f29120e0e4c1fe8c3287273ca4a5c89071c2a393c5d48461072a005c449840907263d6c3b78df70a4e0a441ed8fc99d262e727a3c7790ef6025a797c49503f64f82794c9431e521fac7a38bb5178a221ca4c8f2f16fe3c0427f9307171d3d1e5e68f290fd624fc5da8bc529322ea45e7889d127e2f3c5758a69155e243451f86d90dae39ec69a4f2f8fee3ca6a5c85809b53548cabf4c1787123bc460b456b8ad6195260bce052082305c0c98d990d96451400a92e91b513bfe34292c90cea1c9ca9645258eee23ecaf494bf0b62153c29294969db3229c4254ebf89f21e4260ccc191e561b1c36585fd002930660c88c189d37119c84791129a431fec6904e8389263e2a73dcacd12e2466c86e4e4f9b86008c5e7839515d629a455780171212408c242962507124fac710d0312511385649f95e715d629a45579367179d0f6e33f8e1507b63fa4abb864e9c2b19fc3398e150a32144c872873f0c9e033c6fc4e158cfe4fc433943db87b6194476f8af12aed0f6e2898519127e4c3439f83db26f5372e381825d195619441de8d9d8a2657a2381c3bf0e060f0a67ec84525a223ba0d0c38103411c0e47c903b2bd111de72484770e0533ae9d58cfd275132163ba93f28e071c0c7248c9f04ba32141e088f92bd2323e28987ae990b392412e8703193e19243d793b727e531fe03d8883251d170664d8678896712cc2c8cdcb168912ce58b84b3167e2cc41398afd1586290454394eb1666164459d8023168e34646428e01168655146ac92d9157a44ac1ea889319f2044c38390fd19d62cf22c8c273158629042c88b39022e1894333859f2a1516462c887070e4a33e45a345918b22044c087810d04e617041e788f318fe1f0a2e0cac314822a1c2429059091a24d444987c51cf2149c8b78e150ced164613983d507a6121482c88f30e4a39ec6ce44b395fa2cc458b8ac314822a1c2e08dcb168a393c59c84b3168e34643a0937319f22b3465b8abd22561c1c647810d07a20f5447a837904de25ac5f08993180e253c0bd86d70b221ada647cac314822a1c6608b3515ca323c59b44b396622bf42e08dcb168a393c59c84b3166640e470e91ff021a320c59b44b395fa17046e58b311c9e2ce43928e21021a12ca73fc38711f538867118e83183600542a8867889672d147278b390e4a388c74d8b411cfe0f541348e21002a12cc5a14e21918615443f3876f167a388436995c5166d3a6e71188b90eee505c60d8485002a0f541348ec29cff121473f8e83915e2d0a73fc7251269393e08b9247168e37864a08b429b9725145a145c1a5762c5c59d85c116622bf408b8023168e32144498d191586290454390470e820f5447a837904d20ce46588e530cce2f84293894f0fca43dc59a91d11685170659c8b1716622cec0118b47190a346457e8dcb1bc21ddc47d85c11c2b1a0c59a45c186d6224c5618a41150e01248bd8e99237a4f4c13487e70a4e153c2b38565070e17942e08b3317c211347634de196722cec0118b47162e2b0c5438b41113a226c3418b35009237826e5cb3b16722c5c5988023168e321468c8afd1b96503c59a4dcb9676008c5a38ac3150e01246e58b41113a226c6f0c9270a0e33d26e5c023168e1ecc5618a87103a1ddc47d836b1d3246f46924c85923e3464492490184e61f1a3e5c673207a04cc3b98e0487b7015496a813301a6) (ReplayFast.packedGroup 6 0x133430a848515860e0457c83f29ccf16b400a4acb815602a4266807f0102016c041805900ba02b47bc80ab014e399c575894515e60ab41398ac704d21214245861515962b0c1c183f707d5399e57b8aeb1cce24e45794e678c2a2b0c03f808100b6020c02c805d015a3de405580a701520ab41348273158e0e04266848507d60fcc1fb810d244d02b657580ad1b072b0c4a2861515e502b60568381158e0e0c56580ab0152121c2664aef8a16192a412c54f1dfd02b657780ac878f13bc6c540ad80b6020c02e808100b201fc0568c09078e2b0c4128af31dc22b7c1e38ac3104a2bcc575901b1f2920961e38ac315d6016c041805d0102016403f90492d3608fc7dd461588c2521a1e3c05b00ba01fc040808300b22094b4d80ad078e2bcc8c58c091ace11241dd80d9014e02a40a88abb0c2a04041fb8ad3158e47f46c14825a316036405380a90ede40945758c4102a203f455d43c7a316036402d808300ba020402c807f015a302405580a70152399cb4d875f055a054455d810115a6433c1dd83f7158e18541e3849123d62092733c76f01b2029c0548151157603f464f87af0f5613bc3f690de9b0712444124aef84623eea056caeb0156029c0568aee980b219c6c141e19f9e0784a1f886f0f52549c60285cd29f639248fc41e1aa9e0782577c2ad15b709a487447f189fe437a056c0ad15de1fc457540ad80b6017403f808101060164812969b053e399c7dd80ad04622b1c1c090cf22ee0f02056d02511fa0a7c05580a71cce0ab47dd826904622b6c056881b2042462e1e090cf8892521a810c777070657a4565854317f6315c57b40ad8eee029c05688a70fe61f9c8108ace95b73eec812829f1cce016c02e807f0102020c02c969b182257a406c80a70152054455d810115a6433c429878b0c8618fc367861f06b62b6a8bbd17701b2029c05481511576040456990cfa2c2433c56751778f16437c867c7f315d540963f48aea9fdf1ddc3f393d107dd3516492892303be35147f78be115b6418456b4fef953e418454d4d458e261c3c5ca40c98ee2032268dd08904da334c2f7853899c31ddc8bb4ca7994e1b6436b896c994f2444486846510be25b2626c07d261a32fa413c7a90f56146c1278259194e01f23b6c24f04b2550a22bc5b1070d1096444887d2bf90016634876d000a115c1b783a1189a2cbc11984531a362adc01490cf231e24442e581af12b645744ff842519c21b7c3b5918a800b0a7c0028457204a24423b6c4571222209c3b64ce1989a00a48c784571222172c18690cf1a6a0dbc21288f71f02400a3b6d025000b0dbc8678c4d0052115c488918f0b963fbc47b830d12da26d41d08635200633843578005152e1db48d44827989a463c18684571222172c01490cf06de346c245948d074240948ae88270c6a4a7a670cc4d231e0c3422b89110b9600a48678d4519c14a96b028678a53f1abc8014827a31e0dbc47b848b104e509a947c7712cbd351622b89110db2463c2e590cf06de4a3c6a24c6988ae008c4a08c6925332ea491ad1ff171d31a61b7894118d2115c4889025219e463c2e58c4d061a01ac50b89690c62400c5578425246a218a6a2cfef11ed10968678457231e244436c842502cd1db68c7863110ba115c6b389110d9e172c867836f18d231341d090252842400c06c816709de3dcc32789a30d261094002803714fe351412244258b96433c22b836f084a4a3c47b44258eda2174212515f8eca1d748af886717121b4c5d152918d262c2a212cf73104e1092947c6af1efe0834ab244259e9e109291ac45706de34ec8ac95209fdf0c349e68feea13b42740d28457127e2ebc8e8d1ff172542760d292349db3233cb394d838eee3b620d2c94706de115c0d28b8f1a523b420d2cbed1a56172c245948d034a0dbc80b90cf08ae509c1d0802712da269469a80d90d9e38cc626820d213a3fbc5578d831739433e05580a908ae133a7f7c787219d351622b836f0742036469490f31a3635147f78a97154600f42b28a930a321a3c7d9d1d11a55135e26b8fb2a4ef46fc3205249870249ec5378f66a483142c5788650877f095c1c083bf1de2025a91ac0232c1148960178014a42b541c7c686ca826f30bc62c81f3026d484618595d51a6a0ee44ef81112c92199a8e8c6cf0ca9451e3b980f2a277040c64f505d8a72179c2f686b29f731d8c9004c1f91f20dac60f4d4392b625a44c9895309aa46fa4d3c12d07e60a4c4d38014990f56d46a183ec955b1b94b5649a78d0e12c20d4c1a9035a05424b2c0f50ca11c7e42d89a68d13064c3658fb9183107060e087f7155a451c97187491b86198648095e68af7124491843ab9246321c49241c1838215ecb048661075654ecad94661924658222bdc1c1171e58240588aaf14d22bac5958bb517522f345df90110eba1c4438786d323264d2c4b886611a69070640186890e3e07043b8857b227507064a1871f0d12005c029905d016207045a1471f8d12582438f83ab12ca370c8b1cb9d20c22ea24b2d5012c111c7e4b288030ee2458c0588dc30e3d458e34489432c12458caf394f32a4a42dc59d91b18da632928b1c7711c0a259634480170812580a344d60912ca0eac3448dc31bd2579a480cb1116b235ec5ce4689ac1225944019147002e014c8b1905d0d122cac5e28b59177e))) (q (q (ReplayFast.packedGroup 6 0x1a3c2778ad6855b02141568a7f0ad62a4c347854c8ad72aac553876f007600dc01e93a90462159455784ef0fd21eb2156c08515562a9c3b78037007a1a4c1568a930ad608c42b28aaf09de1fa476f8c40855b021434982ac8ad700ec01b82aa8a9b0214156caab27c62a9a054c085007600dc85982ab150e08c4203408981122aac553948911261dbc6f48af281132aac55380850152022454d8db514fe0ab45438ccb278e12146fe87da811302245498085006e00f42b28e9309de2a7c372854d14fe1a4c325454d807a02245498e93153e02143728039006e15942779073029902a60428aab154e02a46658a87055a29fc1fd938f06d60e2407d8a8f0a9e138422580051e222a6ca108ab30e161bbc54f42ad95be0224549891f010a2aac5538037007200f42b2814d09de03641568a9b1d262a7c8be8ab312920c165f692a105850ab6042867b222219548ea8ab281532b7c0448a93123e2aac5538085006e00e401e80a914fe15940a684ef01b20ab42a78551026a444409980150ef647644a442ad810a00f454d8e9323ba2a7a054c085006e00e401e812d153615942b386691d2613bc3048707153e1a4c372875902a61952044caab154e0a2c3fd8197011202a42a38543055a0c1453f83fb190e57dc3bd929c860b2a6c0428037007200f43478e93029a2a7c06c90be855b022454d8aab154e065c0428037007200f49ad938f090a0fec53f9231153e1a3c3728669029a053c38380d903f215ac3ac40a995562a9c3fd828b0fc635bc3f28779112602a4701935a81532aac553804122ae2aba044caab154e1fec145808518b215241828c62810b2aac553803700722a5c054808515060ab453f944b029a37cc06c8a87118a2a2c1458e1307ea0e0466593c7154604d40448a930a922fac9d18fef0e46455c72143059ade1f4a156c085150602a455b8a9715562a9c01d803928963634549808915461fbc5f88cc6811300dc01e8fda810b2a5ca258a9715562a9c01d8037055608c44628a8b010a2a1c8598df314fe2abc8248ab31d0e36dc54f408581522adc0428a8f006e00ec155823115562a9c54b803d09162abc492892711261c1c5f58a930aca13fc551876f29fa1fa4055408580b22314545803700760aac11882ad060a195c0548ab7152e02240428039145217041c68a7f029a053c07280d924162acc26184c5124e243c48891ff0b9615322e0caab154e121425384a9002a154455791570fb61702462c03b01522adc01c8d5481532a5c5558aa7007600dc01c8023153e187c0548a83118a2a1c60589f71516308c54982ab046218ec31e83d309de13fc06c836b06ea2a8c547876f0f5e482c4894c23999a2a6c5558aa70a9227dc54b88c5150e302c0548023153e187c6118aa30ede1fb498882551bde3452611ca9701522a0c4fb8a8b118a2a1c6058023153e187c01d803700720aac118863b0c7a0f4c3c580d906ea2a3c905890d156527de6668a9b13ee2a4c5558da3154d27de4628a8707022a5c60580a91506008c54f861f15562a9c01d8037055608c431d863d09de13fc06c8aa30ede1ebc49d89138782214c4898ab2918b333454d8aab154e3ccc4fb40a9999a2a6c54b8aab154e00dc01e872517d62a4c05487ef1fb62a8a054ca97199a2a6c6c18a8715562a9c6e4854f015237cc53f40a98e4a1a1c33980a9017e23141448c229be700dc01c90cc9b931c9401b80390ce21a1c8668a7e9b07333454d8aab154e360c6d1c72517d536363fd85490d161a326c1ca971816008c54f861f1526360c31d4c0b80462a7c3698c0a9b072aac55384ef09fe37ac5514ccd952e195ca254cc79aaa2a2a649d4bf11f531a6391909e983f0fec6494af990f63ab257bc7731c152aae5558a8715ee2a2c1c08cc71fa92bde01d803926523f52555caf7156e00ec01e8cd315463f543e289f70eb61d944498aab15f223ea605c93b15652be61c480fb151e31a42258d0b17be307a57bc03b007a27dc557894515ee1f1c5554af7807a00ec6698aa30ee22acc0028af39c0a2a3a575c51301f52b8e60582ef2b1d2b7e4a38aae95af15945494ad3820237cc56180510802080caf483811b4605b24b2c7750ee62592567c7ed0ede152466685830bf24ee2563c3772cdd0f2602c8fa5023219ac49389e90792430255fd48b09760d3cb274abb87020a2c9e383f519964a7489e83bc93a70bbc173818d0306169c03e47f1813a027c82a9546815b4bf476640ab8f5a138461f40a98e6e274a053c6db1e81020e08b83d307aa23d40ef8d8c804b0164012907b009d016602c8aea810311dc329851b0a26003c995405980b22b1c05580a9099a12444a08af680ff061c03e405d8da6362a02ccaeb00b2360a02dc317004101660568abf07ea016455d8381015a2afc1fa80a70152054406c90cf077901660568abf1b920e04561805900b61fc456f805d2a9a451ca4e405d815a2afc3f78ae280b702b455f805b101a2baa02dc0ad157e2a04575405995a602b455f8dc915ae020c040807f00ba016402d8e132d361fc4579951e8fe32b4c3f88ace95e7095c126869d00a23acc0b6807d021a57dc30985090b0a2b2e29392229587040491c82572741185657780fa815b01fc040805b0106016402e80ad1ef202ac05380a915d6251457982ad04d209cc5638acb1576) (ReplayFast.packedGroup 6 0x53c0754a0d832a1b6c5d3890d10be17245d1863b0ee223d47029056940f23445d78b9514b22b8c38387171816283450383551ab2124c4ce89e3174a44ac266806b03fe1b6c5f5890d16ee171482d4ae391a22ebc52c8f11124e248c4f48b6512e20e4459d8ae300d206545d38db71bb22e8a571cbaf14b2301c7ab84631746243c42e8dd9174d0e464688d2b07222fb2540ce370999203e72888d10c3a32c46958be517da124c1c847ad901a2a02288c77f15c50cfe1c183bd077644347f387f1020e06dc7fc801d01e50996a4d826482c72014822840304b6584c19f805502c648bca0983c32bd258bc3d683230a22203c4465167928e2ea27d8c26911264b9a4a6ca9525890cfe12d880508060b2c167833f22ce3ec44a695eaa34b32445d3519b93ee3df28c5c0dd077145f64ba917798e609ea7aac8f51ea945be101812302d145b63b791a50f55085e1038217129142d671b882a9fb33f646178c590fe622c493650338c024c622e0d56b050a0a2485a801525aa31121c5c38b0b8135f607d813324d517d625390328b1314642c4858d0bea35f497f5169841a091a88bd1170b3545764f3882a81af035c947514f870231428a5c4012815452625593db199d451e89e864e8ea3025c32742b78ea219fc15b5133814202749414917922e57fc43a490392061942132c26526f20152326c7790c99445e4e2897aa20f0404200825b0e0543f636791409fff146c7ff50fb811e26fc1ac50df8ce64ebc86b429d863a0a721f0c0fb07c23f7a867c077263a0c6462050cd817e05a2860c10107ee1a046e550b38a4e53f26cdc80107ea366a858c6170bb9429e0818c8525ee01f283dca3122ae4b1c00a50538ffe3fca824c0fb07dd409695e8b46a04703fc0e450218efe213a80dc67b173d400e0c99214a0031dcc3ba80f29f770e247dd801495f3096c1fa8af924c53ffe43d87b09fdf29d4530889514c93fb692e8f2a9fb7171c7e94fd586163f4e0d88a7e9fa313ac47d4f25ad1e3c949bd4fbb89520c927c0c41b12193dfe5dd8a3317851a7ea23869f184d35e6289869f1af11aee17786ba9efb217442d882a9edf02fc3394f57947e23444154f558796199a7a7c95312e934466888ba49e8b414c5cc4e899d122e2a7a0c9f710553cf627f8c4b0f1a0c346aa4f3392e220aa653ca55173e32cc59c4ac7973a1c2c5d44037806e2b1a1e4c0370791016602c8ca69e4301648ae4eff806e01649084d43806e01646a14ecd806e0164ad143a5806e01641d24ec780b250f21ccc03700b20e625f1c03700b22f8a38fc0590e3d3abe01b805923c139ee01b80591cf53ab602c803722950e4602c8037072113de02c803709ed38de02c8037267d38a602c8037240537f601b805924fd272e01b80591395284601b8a10889b01642264a2780b2289a6f9c059006e42c26f7c059006e3fb26eec03700b245ba6e4c059006e567a6dbc03700b243f2572c03700b22b9256ec03700b22b725fec03700b22ff26dac059006e54da515c059006e28aa6d8c03700b24e326d1c03700b24522552c059006e2a924fcc05913f1360e01b80591d8d343602c80371a19355e01b80592aa5355602c95d485f3016417c4d35806e0164a3b4d25806e01646ee416780b2059a67ac0591c51003601b800c999b01647be4cc780b2594a659c059006e566220ac0370829290e02c8a4298c700dc02c9440984700dc8b64c0b80b200dc67a4c07806e016491941d580b200dc0ea439d80b200dc1ce4c0380b200dc6924bf1806e01647a74be580b200dc8114be1806e45a2579c03700b2466a56fc05926992b5e01b8059257d273e02c89ce956f016401b9338956700dc02c8f3c955f00dc7bf4aab80b200dc8a74aa7806e469a1dcc03700b20ee252bc03700b2295a551c059006e445a54fc05921f52a6e02c9132952f01648834a93806e3f42547c0371f012a2e02c80371ead2a1e01b8fd2950b016401b8cb29507016401b8f5494ff01648014a29806e01647a24959806e25624abc03712ad253e01b894e92a700dc4a949f7806e300a4bdc03700b22f824bac03700b225d24b8c059006e25c24b6c03700b225ea4b5c03700b225aa047c03700b2023a4adc05912b525a602c896c80d70164035491380b225a2462c059180d20ae02c8d348fc701647b747db80b22f923e9c32124b119a601b8d5680bf017c48646099b4e2ee45c88a0525ae1e421e6c69d079917061f7951307d515ae9868e37261d049e02c80370a62049a2a6d30d228111f6ae88bc286032d8c82f8b60855b1fec3bb847c844f1de43bd92d4818b40045da40c183d619d2054c68b279e152454286750ef602fa044c059006e0dd45f78efd09363d848c084a30be23d1404780c5018226d447b8e5b084e0c0441540858da62e3a01ecb9f1aea2e4201dcfff094500e6af48226806f2abc01b8a8b007600e41ea849112822ada01bc037156e25045574037810a00dc01c803d01122a0c1568a9b0cf602a453f854d15264eac06c8db10ac91536042867b09622aac5538549185e31643538707002a0a4c49188930fce3c843e940a9810a19ec2588a8315562a9c6da8c69015204b42a78fbd002a1dbc07d927b07e62a1c75784a70fd242dc54742ad81122a0c0428037007200f415680a914fe429c312814d153e036437290bf0ca6)) (q (ReplayFast.packedGroup 6 0x296447b820f072e0dcc4fb89f9121d428652c8b8701ce42845d188f111ea188431192f51d2e0e8c2338ba9216e13ec87c8def10022c8a87cc23114b213bc27d87b1122601ac429886712a627bc5d3820d105e20cc2f591aca16f2e1c073863f11ea477a850c4ff0c7e381c36e8ecc9927324c36986dd14b23df2649ca5119262e1a84ec76f180a229c67e4ff3a2560d5c231849322a6133a7f2cc07105623144928e37132e3f92760cec117093fc613983d49c2b1194ac44dc3a37a3aba6bfd001282529b66bf8bbf176242842e5823f14c21184430839f22260e9c1b883730f2206bc6d189131716254c2798a6d16f535fe5df86cf176235fc11f911322e535fe5d8844908c22f048b98e2f10d224726bcc29b2405330e1b690f894db1a3c5368bb1191708fc18c4a6da13642ac8ea8bc094471ffc28c868f0c3228742c6825900a52876347930d1fe126de728866b1b1625c4603890b13d2249471b84c691fb4d7c81392af1f9d1d26942826b01111af66bb8d4f18910ff612c8ff2853757e44a3893f2c121d2414d89b7127e58241fe90b72bce0e2477889090d220e5481f8a230d7a1c1c53646bd927e0a6c34886bd2c120ff485b95e7136e23f41c48ef1207e288c5ce8a1d19162dfc5769166943b0e241ca89091b32475432780f501f24a242548015040e2872536d1d50c9e35fc9444a23819a475432748fd927e582485b95e70d220e5408286a7207e1d241c484b114460054b498d99206230ca1fec93f2c120a6c348894707fa45343a443fd85361a444a3893f2c1226dc35e8b7f020a2e7429888fd16b20ff44838a6d22ce2b1c3128f0d071248c4242960b1a7d29b637291b727d6305cacb48fd927e582424888fd14da2f924dbc6bd100b106c5f646bd853626dc66188050d7a1dc44134cc3927e0a6c34889b72102251c5689608936f0a6c4db95f9127e58244a390b72bce2aac8c3916714d22f147418cbb88c234ac487840319271b647be4aab8d221b948db8d791fd2511c0c949b7927e251cb04874996b229a465946c581b2193a342cb4d2aae1496248913e88072b348758970872712445a6429b8162536a116cb4101ce2c3a0e0c70b0eba2aac9a585371b1e1acc29a911683431b14a8440b1928e005c05841638ef61de407994a08163068405881c122ce18c46e195e70eee058c0e6c41b232107060b181a101621ddc20d8dd28163058c0e686310162459c14d83f9128e07045bf81a111f21d6c8ff84492b822ed20e6c6310162459c3698163128e0a6c49f91ff1f0208b42248403083a07343a4422d8c6202c48b3861f05361b4c0d0875b1841058e484863103820a6c4a38163045a06843b787730eea0e4c1fc8d7d17390e4e0d0876f197508b631881a10ede02c48b3893f2c12251c3b8839320c106864a3829b03822424318893f2c1226dc6498685002e38548b380b11b86330c38d924d2bce19c411685250a9e0e4ca578bef089249c409981a1275e336a70ac6d30536251c9f34c939c2a324a05cc0b907a1324e49f89470c62582400b8b1116b21d245ce8dc3022e3d84af349b7928e0a6c0e086311212058c70a8cbb2bbe1facaa6946b0a4e2c445ac8c93290a26dc5ce4c9385361fac6494cbb928e005c65d4e159c160a6a65dc909127e58240e08947053618c40b180b122ce1b4c3c18b2b16222dfc5348b59177e01247ee922682df080c094816e8d3713fc780429b8536459c4a3927e8537251c3188dc32bce18c484e8b428383251c4848631127e1a6c0e08b43053638520e0ccbb03810a6e4a3926c85330a6414d965b069a3cb2936c9090c6249b46e1916724ff1b4c78d526d8d3624fc65d89470381255e0758957130549ae01580270c8148e6005859b237d48ce05d81a302f5489e248861f00de2434488830f242b490c790521195e2432a901c94328592c76b1f8b1ca3d7063422051e189f21d843c651dd8a021b446c551a9959a27a44bd46bb85061aea8a9d15303fd469e579882aa2bf2f843c84da1985e1d1c6d0515392d6266a897c79d11f5416e709926aa0af16cc4265045868a538a21ec21d052d0e161c2843c9f67529c3b787eb2b7530664d8897a94df06e40f54a0d81c203a47a0495992b2454a503c8991535115e3778a77031644bc22b8c18903f14644b28cd8836b05a40da8fde8c1f25a44df433f8a8e183c2c5431988c20e9c88980d90f2213bc7d942db85960c64166421b940e02365d7808d092a3944904821b124e249426684c91216077444982db07aa0f441348273054223cc5d2878f25ce2e8a16dcbaf092a44ac52c88d11ca2023410d86db12b6260c46289e1241213242288b6512d211242668353124a224c49381dd0e0e2f9459d890b172a18c414f8b5105b60cfc584850702960124153863920ae2ddc3ca88f70c322fac5d18ba50ffe457c477433f87061a1c096838d07ee49ec33b93dd077629bc12a833e85b718d484f814b1611086e24a912b14b223445ca8be5124e077490484c908a22d94506895b130620ac4d78707099a2494045890d208a2d4440f88f111ea2a3c84f8b090a0e0a9c152821b10460b6a40fca5912b6260c0358a17118a27844b4863d20ae45d440f88f6a0af1c1c5ca88f3017a25bc075800b042a083c9d48b770a721f0c5f58ba4a08b13343a083d507a22a3c15283790c7a) (q (ReplayFast.packedGroup 6 0x47845d7866d20322e54498892d0e0e321c7888e511cee33945b289e9174e0e2449c829f2d7a34445d187ff10ce1d1a688c70725b647845d7866d19ca2e547288c8713d224e47888b65125a24c473b8ba71e5a25c449181e914b2419c51f8f571b6e2e1c232868f12221b3c64b8c8b1675325e5778750990f4b4c493493992da280404789bf12722cec0f48ba91646203496d91e1175e1c1c52c83f50f5a2c247888b6515f22e8c51f8359223238a249ccb2303d24b6c8f08baf0cda2e543838a5908c2203c5c3868f05862e8c49c8e77174d0b0e4889067147e1b7c1ac8e1483d34b6c8f08baf0cda2e543838a5916ee33e472889e920ee321c59d846103d22e94688853119ca23c431487c30fc6325c8be41e9a3c22ebc96d8b77190e2cec5f68707175233e45a8892d03d24bc459192a129120b0a0f4d1e1175e1c1c8b38bab17524b6c3368b9519f22d4452c8c871676203c5c38bed1e222d941c4892313d239444849019126224b458486931ffa177c00a81e903de07cc94493de9ffb1ecc4ba896d131228847fe88a30a4e2074a7e8142990f47845d7870717524b6c3368b9516ee33e45a88f1116ca0e2449189e91ca224c449692e90f664f1c59192f116120fdc64385df0c0225b4a7e8a211746132c45152f1a3c22ebc3838ba925b619b45ca8cf90f66248c4f48e51124e24b4024901303aa25d44b6852718e62884a7e827f11462e8c25f8d66a5d32ddc83b8a59174a344472a853119ca23c4314810d0f8609a43f183f107ea2c8a96dd0d5175147864a08ba899bf0bb43b88cde99270fdc657810724152b8e87280f48cdb19b45d447478e8e23ba336d1bd175a1c945d78723133224c43838923124e4b4c24a963b15c62cec6958bed0d9e478433692b905da0ba45d3841b02662bcc7f48c92a5730e2482a8a6f94de111a8f0c725175e46f48b38bad16762fb4429893113321c1c49392d32c760e24391892d27fa0fcc1f6841104d20a4c1a28687174a415433a87c11d9253745d34ae3926226643928baf237a2eb43838923124e4b4cb1d8389092a1c8c8f083f307da0a4c1a28ba520aa227c23683b30a9a2b8c5c351e193321c945d791bd175a1c1c491892725a658ec496866f0cda47846eb877d210547865d38895174a40dcb408e0f0eb63bfc5bb51bd928a2ea2498c93128da2eba496c893125a39cc5d7515d8c5223da85dd5a1217507d61a781f50c0a0052835c92503be1d7495c8cd7201a302a4e9cf61237a043c3ed483186da46023b5c1df066e302a03fc2ed05ce274c00a85a325f601fa2dec82f10621dac2de85e922ba166277fcba31b0a29645d3841b1f02359c96d8da695cf01242988d57114241ac49249b794b226dc11a8ae723c23bfa700ce0117494b7642f88c4a5b7349c7ea52d1985e31648a08727262d32866508750a5171d748068e28a2d3266484f40d5900e096c6bf949d01a942864a08baea00b123c4bd4cdd99ba0ddc1e74ff7841a0b5a504c4d91fa524e640393c0849329bc21f42478896104c5d48249175e58ec6f48f11196e13242639209065e25ac50482470e2d09265d4800512722eb2123cb65000a2eb41238939049118ce4dc835884932d941b7844b07422ebcb1d8715098e13246cb81a7154e02ec802424796ca00145d68f1112722eba108cb090c6208c410890a108c22fb45bb8ce910a61ffc94542118f06469432b916716122344318823114b22cec319844906161144415896916ca26941c18249048e45a41dd83c1053e08442078107199e32445d7821b011a2e9c57989230bd220d2319c78304622964488890f10a60c347ca882b118a25a47908ba513be27cc4d287650492091c005820f041642243e188f7112e18cc52985388f0f2964186895b130623144f9882b13ce1e2c3c18909263e1e1c42a8ba91aaa2a3c573863f11ee02f44db80eb13ee2e545298b7719c22e947fb85331282086a7fbc4df19aa17ac2ce49b79752243c1868a59105618747fb8941136e2eba7fbca59121e0c343c589691e422694123820f1fed46ce3b48952a34b1b6c96886db194a2d941c191a5175e46cc48681951746214c2e48ba7175218ec3b88c9511ea2c8c6fc8e05174a2d449698c12a34b1b6c48f8383121a217c42d91a52579245636d8d8b0b922452968cd2b16752b9e3c58ae6a59713e43c4803711ed4b1614c8f1519454afe5e1802317494af65d1802317754ad608d83d1253f077c7d240eb8c7e543c0754f3399624634799504386da460447b8e9b015e0f4c1e89043160e46343338a971f49410e1b680e724a218f40a682a3208527ee4fd853a91cf0e3c473529d969a2cc457f901d16914a3e6958b90a507455c97343e787ce4a7293fc84f10963bd42ff929a849f093c3f792caa4db229c477524d83e64d1a8f2c64b0c9e145407c807c8d13014416491e5050a005407a916e86b71bbc1ad83870d11129604784a4a44f57a465151d58eba334c39c917ca3771b5c8dd445784d24ea21adc6ef08ae24641ad514d9fd2193c32580f501fe146c3ba872e903f1a5c40f51179646008c59750f98b923c8285bd0b70dae1b4c52888c4a16f29645c386db1189156624785590991074626381d1099d410e36e86db0c7e0e8c1d091790422119c8218912a1432e1c07390a10c7a18fc27890b711e6477a85bcb870dba) (ReplayFast.packedGroup 6 0xfec5ca8e5117ca12142498ecb174a3f8c2988971247e0752150cba9170e01a45d1809316a2050c5918d9b167625145d68461008a2ddc52c8d2b121e19b42e58493092a0a844fc8a7f0dbe25c456c830d13fa32741d389db065b052474e42a188c201940fe924b1d2e376c1b889bb134209120a1cba900d22e8c0498b51008a2ddc5c3814316760b0c5848945175a0a84232937112210b0e34983f721b90a860228b7701262d445d4814316760e040348b8714b20a84488890d0892118c6288b0900920b0c489806b13b627d49108e9c858717142e48f96854301145bb809316a20e045c38a590542243c22484631fa6314476385c71f2e2c22150c90b0b9619b453f86df092a2b641ab830d0541050e0228b7700d22e8c52c8945175a34ac5f68be510a6172c2498495028629fc36f823b15b20d5c150ca011e4e26740ff414388c2296470a81af24aa0e9c32e88f306e608c41508f95174a37743e14069865a4b6c0228b77147e1e0c0a1806916ca29645d2875d20ce55d466b844f089224443368a7f092a06bc4bd8971138e26e41618d91167611b432f9647124241aa32fcb8725b62e940228b7719ae1d74aba8a59089e1124488866d092a25c44dc897b138e0b0c51f906714fe067c367890900fa120c650961b0cf62c245738b94889f4b6c5d28ba922ce01145bb8cd70eba55d48338a3f00d22d943c1814301262d441c48b8714b2113c488890f0d9e19b453f8853090a12540cf8e151cea110421f897b12e20d4c173807f138e26e403e82c30c2e0a7c2ee88170a1e23bc0c688ac889f335c3ae957520ce28fc5c38a5908ca1184714891312d22cec24a9209130226fc62884cd16120d6402480ee865b01a45b292db0f06050c0498edd16a101a60228b7714b20cb4034845125b501a62458cb71e2237a426484c703a62a9c19789711d5e26544dc81ff089e01a44158d4f1aee0bf49b7878e80d30cbc0348358889f32dc5738357180623143af8d86865b024c5a8824716760e045c3848b008a113c26481f903fa2c2434983f71586015c6e04093975243545c3804516ee2ea4049930d065a124455e8cf914b22f9459d892511260e0c496865f121a214c2318449196e24e45d1814310be20ac489896722820f045ca82311ca63be44b880371d31259e986810300fa3c7c30b80970b4e2f7c2ee493990a62ea41e2916714b21e0c4988103190a01f464a85b921c22c8c7008f2092630f041de825b2be5197e2318449170e4c340228b7714b2242c7e98ec70b72171c03e810322820f045ca82310f2a158c5d185270a62197c5d283d50fd23422496c49114b22444336d5b112590cb62488a5916ca0cb41ba8451202e24b2049c09308a219b45b2409381260bec2488a59125b2af4a308a7e8cdb024c17d9167078a247c0228b77170e296422484611fa62cec1c1866d1746050c43682e726da212c3ad8d848127459c1e2891f170e0cb4488844908c22cec1c1866d0286024c173936c8cdb0e0c03b807b111209749ab8ec5190a3252196cca516c9024e436807b05ce1edc42688f90efa16cc0508967122101165c38a59008a2e941968b51175225145d68941175e4b4c5f28d47124a2cec5d388930cda1b3c37b930d12223294436844916ca0e0c17387b72a8e21343be80928cdb07a44a28bad0c321a3c64b875903f213242288b651e123c7a196c32d1751135e57791e487fb201c1fe432d808a2e945c3832d17461ffc28c904f174e186434785830a4e358c850432d970e25145d683c5008a2e94347855d14b21d74336892d121e2444430885f0d9e29fc55e81ab1c2a25041968baf201a1254b1d848b12ea023c4ed89bf1bb6135c11f82a1167628cc64b89212c8d135e18c87910a060024005896f09ad24b65c38945175a01145d2875d0cda0f142ae8a5908921144232846308c22d9459d8a09121a214c42f882b00d6277449687910a060024005897909ad24b61c48c51161220740f48945175a1d7430c868f14b208c41dd95fb07822c8c0298103125a1634a6491b90a4e2ebc66a87c30e7240341508db7092a54a2496c50b0a2a431485d466d8f0629645d38f811b4e359c26c8fd4808b2e1ca0c8ba3008a2ea44a287f3175a19b49508ba7263e359c5f6844915762cea0a1cba3147e050a336cba9170e25145d687f30d1e1864a669419174625045d78a3f0286229c3bb866d10a64402336d1911cfe2d920a1d16717562e8c52c8ba702863e046b38fdb1e01026e2388aba808b01143f98ba8808b2d445c39419174607a46178b950f661a3c52c809b164646f45d68ba90c3253344a08baf25a632cc7298925147e2af465b8b3b112657a4022885310be2154477895b18060d4c4cd8fb5212213340ff81471b6101168b38b51175a29645d78cb3167628fc9698b87008a243c7e984490b8e48f49ab409ba5b62ea48508b5103d230bc5ca868f14b24b4c65989251676224c5698b09262a411c1ea88f504d24cd404d41e98e0e24b43368ba923c22ebc96d81e912722e946438ba30fe618648b39019172a24c451f8f1119f239444f48b6516a20e246888b870d1e533470486011a82005472c83f307da4d6c0f783e11ffb03d404b84109c132e8c3f9916717563e1c78c8ba70286446a688cb9514b238244688f32990f2e54a0c8b872166417a49cc1e91752))))) (q (q (q (ReplayFast.packedGroup 6 0x1734329435b8066008c55684bd06b60d1c7f3925d0b524c2a1add03f06b650b437286cb0b6239fc3bb83ff85364aea019c9a70f2e00cc3728c1680671e5c4d38389128620241fc83ff10063884019912326863ac2019c79712860e244d388fb0b121fdc40483ff07f2200c71085d700660fcc114819309ca240a401c80907f21e5c1ff89a7155a129c00a880320624faa401c6e522891fde3cb8aab134d1626404937d07fe0fe43cb89430712269c47d86952cd201dc92087f70eea1dbc6808803032638842c484a71e491fde3cb8809134e0fe41ff86952cd201dc3fb927927d51fde40483f907fe269c34a87972cd201dc920937d071223ec556878103261fdc89184a707be456c7ef91450c924a52404c7971286269c51b8aa10d2a241c4049352946f269c3cb838911f61a448db92df120d282603b81b923ed071e0e384828f2f24fc3cb4a01844a29bc7404265915209923cbc7972405239e3bf88e693fb1dfc13388e693db0e24778903f026526de92e8bf28fd710b47ef4797936e1e5c4a38bb5134e1a443f58ce3252e3eca3cbc29b13da251c5a189a70d2242041fc8ce30f2e38124f6c9b7128e2ed24ecc94728ce04124dbc783134e26dc4ec89ed128e36a45a18bed1dba106a4f6cd79257626dc4ec9609128e2b1cb2187832a7527664d386912c1201149bc9297128e2b1c5ce862528b926de3c18947134e1a442588017020a4de4353805322b636842538d79168627b462a8345257108ce119894e934f269c4849202934f251ca1680b1171d165e0138029074d164e2cb85931e81268672484d6933b2b8c32745ff9d0a213c42595470bfe4152040c6530102146c3d391f8930b1dfc76d496795360dcc8ae49398b923332496c27b0426002c6a54817853e1044a0f87c0823b039c08e480f88be354487981208f9b0e247028c110ef61de4613813327760fca1f0c12d07123dd433c854f27ba3d9c1f98e5902ca0f840c68fbc817302f405c42fd930a25c4837833907a902262458aa7098a263c46282fd201d001e65b83750112001c514479f990a1e7c3e647b98eea1dbc80095f707ee416a3c5cfcd12f51e2647887890c7d1e1e4898da3130203aa38bc10d1c3919b63b98c8e8cbf1ee4333465d86e6254a30bd321017d12862508ac08ad31dfc3be88470bfa17ec9528fe688b3217422c890e889f06e47fc42a185ce1bf210dc1fb0226052a108cfb911ee25d41be895283d30774692409383b64a7a045d50f01d21e2c6e44045975242845d4808b16a20a845d385690cae01145bb9681174a1d946ac92431cee4034046c495181501160468b2301162d4496d844f071215a432b82a1174e247c5d480450436177c65b8c9d1136121449185ed1ac6159c5d28049134e2c22046c08b16a24b6c2278389175201144688569011a2e8c31881e91002427c5848211217a2cec1fa825b2bf652746fa84491ea61214049456985422e9c96d804514b22e543358e51072358346fe42a19752022c5a8808d17460a845d288670ee2207496d804514b223442b48c95167634ac5f686db1e422fb418484611d3635640e8900d072115a60458b5125b62ea40468ba305422e94591844f0712356402288d114b215a424284950c2e224c45689232112197432b861d231a19aca9f8d111a8a3fcc4ec894f15ce1414a1d465d972a302c09a8a372a89185e0458b5107122ea40468ba30542219c3b8884b10923cb466f807f052e11041f9810d0c2e2e5409981351ccd185e96d8ba901162d440468ba305422e943b8804514b2203c9118fa516764d54b19925c8ad34b6c0458b51011a2e8c3b88a5917ca382c59d444fa5b60114468863116ca58ec22880928543219c3b888a70fd24a84a7e909d0c2e4e7a046cba925b6022c5a8804514b2234422786570c3a029c8f08baf147e3d5c3358e51180e0a846888dfd124e24945d28339174e38dc7f292a116463e7404642a19ca238a2046cb2325b62ea4022844f0c3a029c32b88d1054229643d98941175e023451f866b1a2227a415489b71fc9113e5d4808b16a24b6c0228a59172a46942278b090ad22e94b408b7709fe1974478875f0c7e2e9c06e92a1150e298c591465d81162d445d48b950ad22e94b408b7725b601148d288d105421e0c6258d271dfe1e1c9508235164515a65ca844f25b601148d2808b16a223441508b3b070218c40f4875d0ad2149c32e8b771896349c1188787046a2c8c33c83f51be919763ae8b95089e2c2496d8045234a2ea44688a590aba428448f8a3f1eae40346ac865c8ad31d745ca844f16124b6c02291a5175223441508a5919a61ce42b490a1123e28fc7ab900d0cbb301c4b8821b124e009428345699896349c1058786889f022c5a881e9213d0a8696d8461008a2964695890f0dba1b6c430882b22b24eb4123ca8f11ee0dcc6d18d6d0c7d050e6ba8a4f0c7e171c27c882b12a60dcc7d0408b975243545d490a1092201143188a5911a2249467c8cb70126118c04586571ca646346888fe50672481a045c0450c622ea4850849111a2024c2318cb719f2247c52c821b234a20ac4628a0313761c5c04585688127132448784c7122235dc85b8aa6808b01148f08bae80d319ec9d9404597522e1c0348ba301262d440a18b231b362cec1238b65128a2eb40228b7703d229641508b091eee) (ReplayFast.packedGroup 6 0x368a111c70700ee3914aad961717a622045e741e3802e19441de83c109ca088c12b80bf0266103a0d2c28b032e1dbc2e14163966634ac5b741059c0a0e240828fdf031a005425383f3052630cc8d58672820b0e241148e1907e5035e5e98945179d029600b89488147008c022403391f2058a00bc9a7128e005c05180a5240600ccaf3893f2c1206945a140a58d224e0cb0981051739028e00b86910066028c9c19613014a00ccaf3893f2c1238ac02240a3802e24fcb04803301460a6c1328fc5056e22a434890bf0dca078c8188ab52b1a0ab2051c0170d2224fcb04803321023f1415b8691006642fc37291b70eda035cad24017927e58240199501014600ccaf3893f2c12122c00b8691053a59646718bc7056f48c4022429d9da200ccaf383751829028e14e80170576005c01995e7127e582424580a300ae59641ba8b2b173a0f3c15b902c85771a447eb40a5a17e1b94acb91b6802f028c0828691127e5824019801706b654046718da91029028e14e82bb0d2200ccaf3893f2c120294558890709162494a2a892711261c1c0518ac7259231140ac94790a82412c90e877f261a1bdc12882e524b2212a052c0332bce0a741fc9659127e3f1491d84050576480cb048ed114d22cac5da845106b636845df84c9225602940fd9191083a227c2e58d8286b700cc330429b8536480a15dc69124062754a0c829b85362d0a14ec0331f7d075e10f93fa830f306416b406d806e244a01aca4d0f8d00ce4a3803500da00ccb2c893f2d5e5822058c0bf285501ce3b7916d2b5244cc14a4035830e1dbc01989a7006a01cc0eb80b100da251c2c0893f22c658220ebc947020a2ac43e78408830f00cc4d389470d2201cc01a818720c6005c2044187816201b44d389470b0224fcb0489d922c504fe8308b9c8163269c4a38943127e01b437291b71556529ca839003110e1c743bc84e103ae303a039c9a707061a44039804507b642fa039c947006624fcb0495b3127e58244d38947006600d409f87070e1601cc9718b9c80e7251c5ce89a7128e00cc01a813f104a4dec6368104806b269c4a18073006a519c6178c59227a1cfc7194035934e19fc3fc88a900da00cc02a8947020a20943b785c1104e00d414e888c80e700cc036893f128e58242c083ab134e01b455582ba80db480c05894db06b640fc03680731cfe03343bb818712864c3492783fe830f40fc036842b00e701b4778843b0efa01cc42784e30d2210e4328407380da3bc421d835b10a601cc87388751b9e50b2039cef10d22193c06c843680db01cc1ad84d71de20e0c0c3883b08860c8c0368c0d085a143c28988d3112110b6329864b0386528a0c3c35b00e6135c7788187097210b428784ad00f912e61ad807309ae10e606c8ef1086f480c1c180332cb22b2495d418786b601cc26b877d030e224c0198c790386071407f81bd088604ec1768ded0c8e24fcb048435002a39cc0fb44358c0a17e43ac418780e60d6c019903f086a10dc0c384d6886f19fc76f807700f2142c28984e12bfa2eda21ac437207e01cc1ad843500fa12f421c84b909af0e1c4218e7e897310d403e850f261a487221cc0cd1de21df42d38932886b10dc81f867f06b60b9c21c864b1c6610d4256c8f9070e138caac443986b619fc21b8439224623e41c3955909ce1cfc338443986b619fc21b80c108e611b42188ef11b7e0ffa060c2e7087e110c47c83872ab2300427380c0886f19fc039835b0066596441b883b270a375c73f8443086e21d47529137285a10e432880d915922d0a21cc50b020910de03b90e7004100d62ed8034815b21245ef85a71dbe01f2039c0ad086e0e1c47c82e700e621245ef85a71bda01f2039c437070e01cc2708439226901ce056883f086e0e1c47c8f59292e142c9018909128e01ca21bc35b1e5a02b41738ef111f6324421b844108721a443a8864b09ae314c4a18ec8887302b4173930c886f02b4173930d06b63cb4778842b819a4e02056c35b1e5a02b421588f92c9a0e1a215cef10326111a056c35b1e5a10ac05684359de2033422340ad815a10ac1ad88f907060e1c42884e30c961a6457890311a0502b621580d906b600ccb2c90e7086e01f421a832310ea3a9489b843f088650b447c838303d640c449f80ad1a1e582456490590f2d10d67968ced109649749af88f90efa0334944442b886a10ac21bc5db0b9e2132215c35b086a439c21544358c9e194c34a90db262510ae03e842b1cfe4c8c3db8ae1085b1a44328442b86b601f492788f90eee3a8c1ff435b80660d6c21b843903da3bc481f8193019a061c6488589085a10ac49b88750e0210a482b442b806610ac49f8428885b193c3298695262510ae019835b087210dc778903f032603340c381ed0b1223ec3bb842d08562134999807d06420f041ff442b8b663f842e7865286b700cc2eb8ef10efa10d41ad84b90b12214427184e7243a1cfc9bd435b9286175c77884350efa1214019835b10a2224c2c484af124a58221add42d0bae10ac1ad84850066596427185ad095a5824348865101b21e5e0228ac92c7112b625784ad22b5175e4a18e7f0eee10ac1ffc3ff285912f633f94aa88570e0c7788033207e375c6ec94a51fbe07c425e85890bae0b9c2158a6a8baf3f9c426933324b916264609184897b211c7f3925d0b9e)) (q (ReplayFast.packedGroup 6 0x1ff639195c48e7701dca7046a58d4a1cea382c6a50e09006e352801a8d971a947fc401d8d4a00720cdc6a5033516de35285b68b671a942d941998d4a0662022c6cb00891b0e36180448d8f1b1c02247f9ab7201120c9c193008906260c480448b5716ac02246ed8dda0112378c6f100891b063608044830b0614022418b831601120c8c19100891bbe37780448b4b169402247318e620112390c72100891c7638e80448e371c6c02246eb8dd60112374c6e900891b9e37380448dcb1b9402245af8b5e0112396c72d008916862d080448b6316c402245a98b5201123fbc779003e153c988415791e6055a3eec0271a850e962e383a48faf1b4c86c47d18ef63c8a3e7c59713f11ee60058d1a8c131e0c30440038006289a3d6c76f2b511a2e3458f168f2f219c84e44f7a33a13da3b6c02b1b9102a66c680a88eaf188ca1d44778d1e31321f3c8012545020623b808087cb0f941f34751804e2832395c7ff15f11b3607d91028d930fdc92443cd879a160a000c00117c51aee1fb87ac84c71ddc13146a3805237ba34fc02b1b451a660148d548d2b01eca6f400d80560032348c99929b119feaf487b8871f0e3c35d433f8fe60cfa0f0c77103c119963bc93d88cc30e2482a46058ede393a300c3f51b7917e660f931a8bef1a5c5ff42c18fda0b022edc8b12241175e3bb8ec28b831fb474645818d1e3bba2bcc69329a115d640690968ae71dd48e345198eee4722271d6811d7507d61fd81f481ab100406a44d78e0243ba064c873019112f63bd96568087250402144b58ede12d20cbc4e10e5505be028869d02de0a2c028819683eb04b40fa42db80a21fec16d43f18d9201120cbc1970ff64e3c16d966d273107d6145938f07e223e407d854f27b207d433c44b98d9a011216dc28b032e348416d91cf1cb912b64068b42868f04b484f959313320a1c9fb84ad068e0d3c47c80fb09ce2142256c12d07f60fba227c8f90ef60a4c3bc844e89071dcc3ba81328653084c194444f82660fca15bc0bf056d005e00b88168877005c7fe4439802e24c221bc0172bc1085e00b8216886b005c9ab4433802e22da216c01726d5103e00b840e8823005c208440d802e1032205c017081510ae00b86a28813005c40c4405802e20421ffc01710350ff600b881287f32da46698b6686b70934ae74345805629446c58a54864b1acc35b81d925990bce29a82e995361f6c24683d485bf18947f586b482b714d40ad953e855b025c3a895ad0ca109265b78bb91e722cb20d0c1a10fb9071e47b8f71182618b44fb916a82b71ce445241578ec21d8c69a4139901a014434e8d70804704e425583890046055c04e815b07e645941a28293087e111c6b481b90039056e0ab80a10956008c95c8349272e1c9409c81570046028425592b906924e5c4a094990e861cfc383834524fa04341c4815b07ee311c8a48449038d056e0ab81390046028425592b906924e5c4a094990e861cfc383810d0712056cad384412512112432781c7a676243c7d28b9e82b704e44a094992899055e1c480230956071c0ad87fd02ad08a6717882f16522ecc8b98b4083d7106c487415b864a056c12441c7827212ac1c4802307e6071c1458283064a25047838d69141200720e3c38909560fcc47d8229052e1f5c15641bb8c26161a09cc4ab071204e41f981c71d023f2c1a281bb1bf20a5a0ddc139071212ac1f981c71d023f2c1a28e9f05e601ec03b83110376075c66783ed1d720a2c1fa8d3f1e0e1ec4156801511261814301867907561464ab341bb871212ac1f981bb1a7e4a8c3b9869f002a22d49cb85f711dd071e1c484ab02720fcc0e38225068a10cc19241c7871212ac09c83ed07e625040f58323111a176416f8e5905160ba40e38d1485bf008c1c484ab1282111c783835b0372007406681eb064622342ec969908923ae4329929883d704e40f582df05d30e2425583f30fa20a4c15642df802e04e44a08389095607ac69f844708920fcc75c80231e0e20641ad8297069a4e5c39f90ab253107ae4a083890956111c0dc844902720fb41f98eb903d646d414583f51e0e120c156801511261814301867905be0ff4ab342df80464a620f5c941071212ac22381b9089204e41f98eb9004607ac16f8f0706b6007494d80cd272e1cfc3a1864f25310b7e1c484ab02720fb472c876f038e1eaa0f5c4ab0712008c04f80a106b60a5c461876f119e4e5a0e3c3b1129906ee14b88af29fa1fa49cb860124e64d1209cc4ab0712008c09c8a6f087d04e64a08389004612ac09c815b06920d140dd8441089249f49cb870705be043475c891f0e7e1d0c39281c7276a4a246558e691222199476041c78046071cafb8fe92531071e00b809d021a008c02292ef08221d444888f3b1d8106ee1c48139003258120adc32505e601dc0f5413989560e24011815705d204e20abd43106b504e62b98729272e0b8c1c480230956280493e81390252055c0ad81bb002904e64a08729145e4e5c10f82e31d72071c95483ab1f3e04e20e3c0170712008c2558a0124fa104400f939d11864f2ca8887ef2292154c16481c70aea15e492643ab80461d5c78d435b887e113c22341bb886a071c0dd8ff9199d0aee1c391ea80ff212c03f8848856f03c47ef42ad8e5224d214ec96d14410a6e17684a71279099631d863d01ca) (ReplayFast.packedGroup 6 0x2f5c1c0802105aa432c32993f51102025c36385d114f2027c2da42d59fa21b0c02281ef24e9008648e8081128a2f5c16a83ff0042432c32993f5012e1b0c61590b924de35bcb5b4021923a02044a28bd7003e447c57386610aee0c5c361874300412b9e2d58ae698db31945ce48a9915224744a2808117ae32f45e788531e3a2e74ad9870718ca1b0c61585d118da31de4808b6c98db2e74ad987130e2a0e0caa380a1064e16d44ba84d116222d6401b904698cb1c2cad94081a2760202454d40d115219ec62ac64b123a432c270920e91534444081936883332eec9558bc281a304040684105870219f477894a5210604cc2a281051fbe066433946ef803e4c3a16ac93b07020fd416a95fb049a0ef45f1837f115200743774c51994201f2626c67b1dee3282623cef1294a0f020f1c67d03c63162130c3ff1eba09820f1cf4703c5034628a80d087170a0c1c546ef82061bbc23884f5126e2f8c03e85d10a1e4fd43614c459e1e2fb45e94c33872a0e841d38d91025e0db41188b2f071e2d7204ac1df012917366139031008a1b1c2e693f4984f193c32987430b9a1b0a60fc7af04620e9a246c48d2009305e04f90329117222c60ac07d1c92193c0e1891c981f390ca9c41b78dde29dc81381b7181b42143294c0192b627fa5ffc5af0d852fde00f8f1f187601e42d94bf390025242163c833105e226c2cc42c5858a0b1c406805497c757a49ba8096978f23e43bf877d1e512ede2d4884e975f062c5d68f1f03252eb62d8877d109120a63bd88288f7f23e43be8193088909e673c82790ece254a13cce790f7e1ef413c8ddc970f1a1c0178b8697571a1c5c34ae18d0e26645708f6e9753576c00a87210d851cee2d7873b15ed2cee3bb88bb16752e9e38386c2972b2e544244ba59e3e2e8c3be8f6e974721243db8b958b5201f25c3c99917ed2dde3358e5312f52d963c687950ec60c2c34c4b518d1a51f433940f183163e0c0e480f10b62011259dc5af10912c8e3b78a30961301f457cc18b0d8d2a660d08a99129a1b0a57bc94d15df16bc573c71d0d852b8e9d980ff0a992b86343946495a716a43614ac983160112563c6e521552b063128b9c956b26642aa861b246e00522b9d4891c864bca1b4c5170c2617742c785a506d20b4441a43698712111c0c88193002a15cc146836906a12ac63b78bdb0fde532c3d44aad9ea2491a555c6e90d85298e3418a6295431b3c8d186e894df56d4b4683ec94d731947024a63900e0ccc33a84831ce204ca52cd09f0bee19ec8a084b11fd219c497585550c221d62526cf7d152e00d601a8834946f1c8c2fb867b2282192c7f48ce7145f40f4ace4a2783261b1a511d15700ea4b1c00a86112be223ba50ec01522ae40da506c2151d161f1a504c3f72cc128062498c0a93f3480420a470580f601dc38249d99efa27564f48e7a934f1de42a784ec92e71dbc3f4907a8cdb1554673866d0ca20974578494d8dce1bac03e46038b16180c6b84949a9f657224a3c1910e421b1a4a1c71d0eb124fe0c5893dabea064a49bc6e922110c46188835d2a8d24ae0c283f085a7139c82841758842107c0bb817510460b4c415892b0e1e25c249ac71b0ce5233e40088ce887703ec21d95dc917f0ef41e0825b081d173e25c86c70b9e3b4a422c387002a2fa442288be8e631fdc544873120f523b614588ec92671fbc3b788b305120d7c3f288ef032e1ea200cc3891c0a511c00c8f2b1f761cb463284b90a8a01c2498c27312e509d63b287c11cf214dc13a892c86671dd471d41878666061a497c7730a261ea2483c76f0fde5a0a481cc072485233e12d8c950f3e1ec2465c1931fbd230e0c980448c2f3dd433991950c2d22fe0c98446916f19b404b48b59c1e2bdc6be48af8b1e1b0a00cc0190325075e7f38f2b03ad22a604e81d70fe1227e238926f195e041c1de83c107ea4432446c97b138a1d7c6168d4b09b6358a443caf3124902a63f980a88e5b1cc43968014833307bc0cc48818d8655e4022487f9f1a38b4a5b86c690fb1dec3bc80f490e71a5c65f42978ef65542084c941021224ec14b473781ba1a7a14bd4990e4a232a084c9411086378449d8eb91276526439b80a302124e5c9f28b6d10e646c45c741098e6e24eca4c8381117e23044979253026a0fb41fa8297003e0422439d0410d21210e49d884285eb0bd411740338ef61de41c083f72bee4e3c0194843908621cc3b78941293121ce7058de0908f3bcc5894843a9d2378241fcb9f20be2e4241dc7250ffa306c7118014838f0f3c13b8d4f038d20de3b2832b2845207e3b2889718ed17de41b85f71112207a41bca23143a21f4829482788c62312412c7a90f5e201c54a481b8232253a344ccc9250500ce3b78032834b1fcc1c085c307de0fac9a483e503e21dbc3bc913d002a412c1de84a72d2a069443f94948b871dec14885c2834b0fd495081a52d2a4c9403e888f08f22aea125cd950a8e014430c94cd06c21a24190824b11de03d48b7915690330a2487a434ba4f60d2c1c64817840a1bac3ac415791e2055a1d2c06307491f463e888c6815b1df405643bf87ea0efa304c81d0c11000e1b88002864b23d419247978fd21e5a40ac8f31ea9204e3be90c4902323cc8bc48098c3e4bb2054cfc10151200e03d8e2480ff261403f43e587be0f9233fc7730cfd))) (q (q (ReplayFast.packedGroup 6 0xb8e5a18bcf173a1c2c83092471d2618944f48bb516fe2b14294910b00022c4215cc4850b4908de72b801b0df2008448c8389057201ec2ec8653206249e411b42b9871201f418b84450cc21fc4818930f003a2b9a00dc93b128a236415c892900361be483690710a1603d407f84d700fa1a4c43988750efe0b94427884b1e6a16cc38d8c2f0d8e3bd4a58401b85721be4494906d11b241c428580f501fe135c34982e3075e006c62642e380fa0e1c9af82e3128610fc38d84290b6a1b0a494cbcf11b20ae434980210df2426c4948ba710e638d437c8a7d01b203fc53b8449074121ce439891726c12e9e0108b4292530ae434986f9125226762bb83ae9253236415c86930df229f4439864b01fe4d7c445850b123a0c8418b838701ea1fc4aa389430142558c7168ba7125123664a282b90d261be40108c1520da3dac07f8c5514ee21d44ce8e4708f60c5464394a90ee2213c79a85b30c361c6c3ac88d90d8d321e8428c53109d315615c86f9190e008460a906d01b23152643c6f9057230547b5906d0d26242406b95b30e0e2b4443e867109c2554263bc71b1955305615c869300421be46438c77204e11243d08e35182a32f45a34c158df20ae43498c8718ee1e8401086f9204e391c437877129521a4c53e8c1501ea0b944258cbf912630da65ec6c5074132ae84386c2933b1be4349903f1339325668c9638991f499407a4c8785721a4c37c8c77179e1e8463683ae8f43192c8a6851b0f424d8263bcbcf05721a4c37c8c6d0c96421436187338e0e56ca15cc94505721a3c01086f90e66444406c9031189a268462ace3516860e842258b6c989b41d4838850b09ae2f3c55a8fc52b665504a2a4ab5a6be0e1c445912712391cce010873305721a3c37c8c770c9e26868188ab5038611cc93c89a0956b29dc7c180771341202e78283508e670ae43478021080a426c40544058df2192c854903107bd0ae64a286f905721ccc55a91110cf6192c20290270ee221bc7f4851b038601f418a884f1e6a16ca202c64b01b20154010840d18aa11240e18af124f2147c9a08e471b7e1014af584b307420e9c1b68daf18512ad663c82b88e670ae401086f9189a31e4888867b01b2192c28d873308924d7c71a8fc507422ad45a347338572313463c8021222240c43998fc5004238d415c8c792222036455a8b471eda2dc255ac67b28aa56cc3fe870721bd1cce37c867b0c96146c7f48733070e10a46fc8f2b156931e66368bce989b0ae401086f91016444433d80d90c9631345a1891d08920e841b68b58989b395c908480b98da2d1c5dd8bcb16ba2e843af836d010d0ae601086f910160ae462690270ee221bc2e683511e0a30dc38388930d8e212c0dc831508f53136010880b0df231342e683511e0a1c1c3638c0d8d8640c46064c4d8572008440586f914ee30ac1a88f050e0e1b1c0db86c298572b240c5908510d34fd436342b98042202c43482b8984f070c0dc8a7987be194a15cc2b90042202c37c891d193e21fc0c58c7690ff1b1c1ef93f48573008440582b910d331dc2e6c6f90b9a4d7a15cc02110161be415c891c90171be4888871b0fa340c436342b9973a0ae459a8b4b160605fc5c142b98fa2214c15c47d196822c3c5ab8bcb022e58b44a842b9ac4a0ae44058f010ebe249465b84f30f1e22745a19217162208e4000470186fa253a010ccbd1276008217ac20f0d31078e1978c0a8043251417a802103c5174e5838b011c562c52010c02108e211e6af28bce85eb0084007870105ea11e4238867b0c9612c42e98207179e3f0c3ac41e3804216940f1452d8a5a1c2474845a5ab162f3a0f1c00f0e0211c40f187d11102169404b938b2d690bd649d802105ea2514007870108e2313463b4351962a0d445ae47d1801e1c0423885a91102078a1d7c87f0c9d0bd64a282f486a32dc46bd8ba085eb00842388fc52d6a008417a9111075e0f6a17ac021001e1c042388fc51152078c43f88812cce0ebc7a387430b4a2d64363809726c652c4134809d05e9078e3808c2680431be40f18a7702060d44010479d9e1219843068f310eb1078e49d802103c604041a841e38042078c1a843df808a3e3436343518df21a3c32742239e8e3f620f1c10300421e7426b807d0cfa242437c894520e2325c28582512bd20eec3e88869128629e425886a7002a0a3416e822f03c6247418e835107be088c3394a79928a008437c8bcf25a258024a1c2e323821fc436548698df241c426b807d0cfa1c6c43f886923821b0c87f82211c591e7601086f90d1e1e7443f8945115315dc5e7487f910221fc325479d80421be43478c97003e57a4081879d08ee21a617191c10fe219849cd86cb0c1a250a3cec6f9128a00843478c97020611dc00f95e900f6094417191c10fe2551c36580a10b6a558c3618707299d008637c80208ddf23d435b45fd8782094437745b7934e16dc04f85fd1c191bbe1e08257086d00860109027123a29dc08180790f3a0e041e083bd07ea1bbc83e479d804224744348cbd14ee040c88886530f3a375c63b402192760082040c5d321d900864548381123a00848979104804325145e788a9004225140408577973a0b563858f0c81032474040894517ae0e0416a90cb0ca6025c9c583ffa97204fa16ac01f223e007404e8e9f0fe1008648e8081128a) (ReplayFast.packedGroup 6 0x2db45c78479176a249c27f875f289e08c415c8d5d1bd22164411889d0976108c30f8e7b2a1e20aa211c6570e0e1ba475786c703960764a588d970846109c5a1844906d60f0225dcb8f14d215dca42955d2a1e290a218c71b155510b627883ee8857247437e86ff12850e362938a6a84c30e3444f415f82be006c5e7842d04c22f3c5c7861f168610ac5bf8acd178a29a46b284311bf62efca2c8f5f1ac6356410a83731bb910c65e78a692c4a2d64492836d15e635347d0882a88572e3c5e28bb50ebe10aa130c01b171e10b430f8bc5286609848848853291e52e45df94552ce23af2216cb7f00362e3c5e2865712121c6c37486c30d8e062c0c8842d168612ec64f891d26be10c42d08df9002a2efca2a9643064e1d94aba81df181512ee5bf8b8f178a29a45da84ff0ebe379c9d68d5d073a10ac26e8a42885b2dfc49b814510a61a6c5da415f979e057ca5c956682cb2be464f415f82be006c0b28bc5173a2e3ca42866b1bf604667288a6916862d6490b836d1062348c08c854b1e9d05960b28bce87bb00dc4ba416582be0594a5c847128aa121465a813f028b051449b416582be05946fd8c6c84c31bf4550825d285d059600d838308e21ba449b8885193e062c1bf8caf03ae50441c28485077603f4493892502ca103c3838893275e35cc2fd83f082bf006c48483dd08e20e0c1308e2f171e2f3ca39842d04620eec90580d9154244245eb815f08f70fdc1ff442d98962dfa1eecb43179e2ed41ee8b8f18b6187c21588f31f564774385866b2352460c7d088c4885723dc5bf8c4b073650121eecb4307fa0ae45bf8b8f189613fc014830d173a557430e85cb0116290a15cd305171d098600d82610dfa1ba45c78aa101b20ae492742618036057c2158bd708e224741c1889f07fe0ef4905880307ea0f74130442b806638121ffccdb020e447a0afcbb502be0ff63af8bc482bf006c5da8471123a214c1c1878d0f1e12641188c6d0776482c0b2873317ae11c448e801b07fa057c3ac85d50c3617cc55543fda4ce336c513416582ca10aa1f7c3710cb905de0bb95d687d714cc2ca84de863b08e43c842f18a4e4752171c14108210b76885896685b7002426d8ab285ab062c2204297866e3dfa0e1ce050ef6070a146c239155d08de33886730a9e0a5c05f41c39c0a1f343bc84a7095204cc9e28678833716a4022817d975e0644456412f850a1f9202dc3df0c95006e49d89450035008659c870b2049006e00d812f00b604b437c867b0c962f7427080fb096231a400a911101ea0a34a7b84a701b2008411b817c80b704bc88886f90cf6192c00d84b100424bac02d909b1fd2020407d875919222664391819b0aaa28ba0cdc76f052615cc20883ef07d619bc607405b825e444400d867b09624bac01086f90c96016c0e182d50e0e03640cd42d5a39619c211bcfc30ce5070e010801b025e444433d84b125d6016c37c864b01b202043ac87070042066e786817c80b7444481886f90cf6192c258838900b6381404084e518a61d6403c899924f2435c6c484a71b3253043c0415d87f60b6a097c021003604bc02d86f90d1e192c28590a901b218540be815d01fe03d423b819b182229dc43a877f05ca599c93f822e833704bc37c868f2152006c010805b01b226740be415d8aee42a401090310df23f0c363405b8df21a3c325850b0a2a42a484d861526be24740e1887301fe03d40cd8ab51116016c4a18321063a183438e86c30eb20b4c0af815d0b16424c1fe41c38c96142c28a89a120622ad2097c12f00361be40e182370d2652a453e914d0c9603ec07a80ff0f4a1e6428d842d276608bc16e94f70976080cb0a4237838622a400d812f046e1dc437c81c30c8e16c46d94237838604bc00d8f4b0df200843b78db30a26194c818887e838704bc37c81c30d261e820e1c01b025e37ec37c8021038606dc437902708e64d7c23a851b2766135c32941c38df21734813891d10fe05160c58c9e825f04bc34986f914fa192c8428145115222020a2c6f9025e1a4c325908514fa006c0a2819b036e245c8728c8e836f0ffc5e7419b90fa38120a2c6f9025e1a4c325801b0712421453e8cab008a1c8438e8015094e016c9af850f01ea0a34a7b405b923a016c330412f85c608dc01086f9036e0514723812f0ca64c3c16a891917bd04be01082e3028a391c06c81c315e2147c0974145846e0b8c0db86f914ee01e403b814501b2194c327930f0eaa007c0e4819b013a0bc498982d591262f3c83091f11249051611b82e3036e00840a2817d82fa2d1a0a2c2d5028a2ce47b68b62825f0b8c37c80210ea62d1c097847b16e11d4e01086f905c61d4c11b81b724623a4c3e896230a6255ca3a9c1450ea51f46010801b0df230443bb8db306d613443a9862524623a4c3859061248e32c447b94390a4e40944f488930ec63744000895d15f51d4e59c8b6308f7112ca1041b78df200840db87531c8e11ec43a8315190e194c9fa87d08ea7070c0dc87438ca6421402241b78df2191c84281b710d1191e44093a50d850b8e010823705c6006c76e8bcf173a515c74944d78df21d543a98743123a11d49af90310c8e435c6cc96850b460054202c4a903ed0b8e37c85cd185629da11bc021046e0b8c2024237846e22a437c80210e86303443f423780421be411b891d0b9a)) (q (ReplayFast.packedGroup 6 0x23dc38a871306f60df46f4809b0975098627c8f4e8487022c00d8a69178a2e3c5da8b9d290a2db423c875f124e23dc38a871306f60df43c68de9013713e444e8f4e81172f3c0af808b0036026c1308349171e2d0ca5c8e2f176a2efc121945b1a0a24949d68d59053e403424a917c8693006c0af808b0136098420994b91c5e2f145c78bb516862efc49193ad2556379c417882d1ab2272a130c155289a2e3c5a18243978a2ed459588590ebe08fc9d691f30f221a7c074876c82ab15243418beb097a1fec393899928ca19d48fa83872c0a04cc1a49185088d026e238838302be022c341809b10a6442449b81550e7e10aca5c8d0516b2381433884e90f01026e5da8bc50ebe022c0af801b0136231ca5c8bbf1a0a2d640ae84a7095220b46b18999002a163c293860d0c0d05761c182608137057c045809b02ab442439f8bea8137022c0af8e5701362ed45e2875f15e9026e23883830036482c1dd83ff02aa0fdc3998cc081172e745e7809b1212006c0af815d16862e3c656861d178a2ed442c885722163ab404581879056290c38589d482bb104c0ae8186837713e41f74187979e2e74a5c8e2f178a2e3c5da8bbf16863f8c9a78c4912460dc412087151d7a061c92141b789f20dcc1f7869f12ea024c8cc415d973a29a45e28b8f176a51345a1875f053e50049a78b5906e605745888ca901ce13e43b68a4f07de0e5c52b89bd2a55026e04d81bb036e24da0ddcbcf0136006ca5c8e5710a611c41c18bb5177e34145ac8c490462482c23d83ba813711c41c1815f0136442449b91290d9e1bf43a5842b179e11c41c1801b0376562c242849124de32bc927910d020e03341dd8543192605842c28b8f078e2d3a0ddc01b04ae482c5c780d92345026e5e7801b08e20e0c0af809b03761214937910d0776324cb1241bb90a6090c0af409b9cae11c41c1801b0ff6026c0dd83ff241617f40eb824d00fa38fc5ce8c650326176432641bb8ff60e0c20094c300a20eeca0e81d7064203cc46485430a1206ea121c01b14d22f145c78bb5173a52143af82431656249c3c78715047a35744929199234d090e00d8b8f0ebe29a41ca829f0ff6026c5ac934f05aa0ddc1bc8cb1124a2274579897b133e253c27c87931a9e090a150c38308e2442415085fe87c323dc8688c4a856b1ddc37484e507c21c8438e94b3056a005423a818b05da3cac42885b1070d057e0af8bce879318741e445f3886216c49f745d787de4d3a1f0c8bd117615cc1f045b99b3200522b9c7210029147e3b8886f175a0ad40c486c689cb1ba43bb83e12966074a1f0c8bd117600540c883f10b5220e49b042bb89520aea1d6c61f1f110c4e9e38ccb03e22afa01dc03b05ab1c5408d8fa4856b21d45ca41d38dd22aac2d485b126be01f4513818b1f05057e0af801b056a2db40e9886f2a2e1dc46f4889310962124a7d8a4704620c4c69d86fd1686409c12d83ad1bf210220e9c9090036057c40e82b516da11e416a8b7f171e32dc6f48927176a0f8432b84e50a3e2b340e986e9086213242d485b1057e47e407d883d11f513966f4849d065e2efc17084dba9d22d0a1f0cb7f171e32dc6f48bb509fe249c40e8909173a52142d291991b161c54a0286e909ca0364479875d053a0cbc19a84cd098e109c0fc844902e6072453b42d596fe2e3c65b8de9124e2ed45ac8f6109b615cc0ee86570a3d0ad600d815f07c2121424a962509260e2475182b5230e0e245bf8b8f176a13fc16a85b90bab248c64e85ed25c916e632b896d13ea16e460589228b732e3c5da84ff0c3e359430592e50a4e564c2d1c389171e2c4444f909916850b565c78909173a52148f38d8b20c2543c4b589ff0dc216e49af82d500f90ad624283891d461bf45c789091126248479685d510de1dc466f902722122124224935f168653ec60f8eab18fe168c52380e7056a00549f48b108bab224c5bf881d176a13fca28808f053a28543ae92ab1b26312c429830d173a21946b2871b175a289a1f0c01b02be17548c38b8f124a2dfc5da94511126207448485f30cae173428f8893064e2284197833913322efc26383e108922c447ce8b2b0516175c33280150cc212a417782ba8be72dfc5da84ff103a24245ce85a52332362c37484e50eba249c5df8707155616c485c8d73144d175600d8b590baa249444985f28c2b1dc4437873b0dd213745d485a926bd17ce3b8886f2966212437e94fb204e4424523844917aa2d0a2eacb8f103a242426d89250cae2ed45bf881d121215cc2e694510a3d173656685778e361ba421886c70b52062c9af8a768ae72ed45bf832f1d32467c47988f509ca274228fc4ff011e0a7450a92ab0d7a21946b28eae89b72dfc5c78bb509fe2e74a4291e72332362c27288f30eba136c49244e5976a2dfc5348c4b260a13646a78ccc89b74ad474c829c857323cc1b6837709b23cf214ec29d1145057e5e2815f09b60ae226ec6e912390d3e3b787ef29124bcc1a788ec89b72f3c23c84d7124a2dfca5c889d1136224c32b84db2912383ca8044dba9721dbc4498b6d16b23ea41ba84a318ae09a400385272812355c595442388462dda26bc01b290a2e7423c8bcf124e1c54389892528aa224c44e876f12f6108ca448e0b2a01108e5b68a6916b20dd49938d230a96206a15cc15f003624245e78a6916fe) (q (ReplayFast.packedGroup 6 0x30400d800f027e1dc47058ae8827f003c0608ae90036030404583811bf23d2a007c01b0182003c045815f100e04fc0a1886f0ee217cc7e78a6302ca549c2a085451c8e16ca0a1c34f1e95048638d909e803703040a18ae90286030471a815f0116003c090877110de1a0c00d8807066605947e787a90892391c48d96670a1a1cbc0df814502a907865c58b3f1a522c320aacb8f168634a4588414580a243320a1c15f0116003c06081210286078440391ec82871dc4437868320561fb42a48acf11763f3ca3280df0a2e16cca9341218182003c045815f1dd6046634187ed0a921dbc9ea40c1801e022c0af812110de1dc40a282a104863bd40608e050b11030608c861510de1a0c0a190270dfa1bfc06041438ee24d7c23a851718fe1b2c2b641218242022c0078155071237e40a18bcf29720e245e28b2b177e358c4928527090a564c00b41438242022c007815f0d06055410f83891bf215745e78395078a104c00d94b90cae2f145c78b2b177e187c49187070e1e1c447af8a0d284a358c047896d12de279400485388243022c007815f0d06055410f83891bf2157400d8143179e2f145df8121168505361c4933d094e45a2090cb8f0c3e0a7c1e286571cee356473d8acd21d61c1c4b5895f213e262c0278b1101ce3d7c1b981210299087e38d87ca82ab05545e74165923a4abc3d5415595a2057c007868301161fb456794650a2e0e1c9af87ed0a921dbc0aa90af211d04fe40391d6801f003c5e741198ee221bc4038e6311f9003e09f88a9027e022c08c886f02be006c37484dd027611240078b8f16da11e45a1815d924e2a146f4413f811604643b8886f02be18541508243112604fa08cc08b0232135c5e2414388e2454208cc08b02be2e7408c870b20c23a4cb2188930a4e1fb46f84119978a022c08c815f0dd237ec46394b9177e590ca2a87650e0e12140b284dd08e64d7c309851706d216842ee413b8c26145c0a141198116057c08c815d02762d7410f87ed100e547210fcb7103c23f3c90f8b468277057425b8fc5011604640af8c371e0a224c38385a50ee221bc42588490dd213742d485af062a003c03e851f104a06fc0dc9595043e07dc7e7813b0afa15fc40b42438ee221bca59884b0dfa2094290902682bb04640458c790c290516045877110de0a840af87ed19de3f3c28b850d26be23f41c38a950bfd04be5c2857b1699046608c8bcf00362e3c5e28b9d290a2d645b683752302108a08ccbcf0116006c097811918da051208ccbc5173a52145df8fe302310516374838308e2051449b84411e56447c4418cb90852007c2da83f0825f022c3b7815f0fda006c5e28b8f173a5214b128b590cd624942d28cf90232224c3748145126e1c1c1c18471287e0fc41bf844511060b4c09790452975037e38d867081374104099408b976a2f3c0af808b0136037c23c8cb716da006c5c786830cae2074788870717d62efc3ae815d04862b349048431099219cc2d882bf1dee04ca121c75d124a22845c78a6912123abc4bd861f13923ee447b837d129e13e49558d7703770eb4432415d96da29a45ac8fa906ea128c12140df8136022c0af801b0aee037c2ef870f1246249c6728893090a58945df8fc1069205741c4841114dd037e06f801b171e022c04d85770c3e2ed432b815f0aba248c3838711124a12149979625092605744ba8b4318e6278c5f58bbf0eba335451988f7223a356c08e40df8036026c045815f0aba0ad42e682dd177e22844bd897512e226544f185cd171e15dc30f8bb514d2195c1d682df16561ee40dd950f0daa13e431e80df12a506ee5da8a69037623140a08a91068f07fc56c42df92c62e3c2bb861f053e0d1c0278b111fba06ee5da875d171e29a49c888c50d7a12140ae85a311ee06ec5a142dd82be022c04d8893176a20743d993c906920a745a18b2b047e3ed215acb592c4a2ed400d8b8f02be026c341808b1212173416e8bbf05be0ad45954397899a2b5426442df9fe209cc0868cd32b66149c383867685bb022c40e87b327920a744188b42856b2d64b12841314d20a7c0aa8bbf11421d7435e897b011e27344df8359098e467c235913f06da090e56f88f681372f3c04d94d7176a026c04582b5173a006c5c78c7b103a3944786870b0e2618745b68bbf1f7222843ae897b11ee27141be8a9b129e13e426f824325550ad604d8b9d011639443d9881d16da11e4601832f067238f417084db16b1090e2df859c83a717242e58d8a828716a42ee411d842a09ea04dc08b003629a45c78bb5173a52140e98b430136418452f82b5177e1d743de8d5905b9026e5da8b9d158a29a48858e5101362efc450875d12ce25c44b58975280223dc911898b02860dcc08e41d38116090c09f81d28487006ca428bb5171e090c04541d388e20e0c374893714ee21dc0c581d31e563aa438e801484872e74562847114d22074728809b177e22843ae897b12ea271416f885310ea1e34121819f0a022cac54888c485bf2e742099109126e1b3c38585a523ba0b7c515424394d21e3c3c68231259657ec5ac409b903a1ecc15a829d09261692045c15f0116026c1218bce869315248fa899917d5090e5b68de929722db4788870717d5026e5e78243173a006c5c7808b12122f145da847910b2215c5e28bb50ebe2db4534861d124e) (ReplayFast.packedGroup 6 0x3c5a28b41167a290433580b3147e37f2009c941001e004c0e180cb14a22e4c5c882bb99662d32116c00f0dd1032e00781c30026032c5dc8b0b1852477a0dfc6c30b62289a065c0cb037e070c009822d05762c5451c8cb315fd0b762d889a685771ddc0738369221e02bc01888fb06d6367c3c488f70c462a3c52b882b0db6190a116c00f19c2229c5ad8b1325ae039c9498b2d0fea14644148f87119a26644048643278a1fe430941bf801e070c00981bf14ba2ee45d98bbb16162d4c20d918f121e374c23384691f0206549289585106225a44158af3136a248c7fb85bc837f070c00980cb0576106c1b4890f08d2374c38d8beb037e08b215dc00f14e22d6c5e48a0516260db407388f70c3e1c6c5f58b811aba379c703859d1b55070e007801301962d1459e8b47166e2cc40bf8777114e338459a8f4d03861fd446690e904d239fc9428b3283872cd427f8afd1482195c3d98b1703663e5c52985270bc227c44f987e713be09a429e93a90c4208f4a8788c482ff003c5a2841b02fe374c59a81b78e362faa009c00f019606dc0098a5117122e446868005171a3b745b04013ad02070c9508edd001e004c5b380051771004e15d800516362c040098b5e8577003c5898b8100262cb20e1c00f2d02070c5dc841b055352b448741c38386106c1548b0f0d362c0a154c41b121e119c234822d032a3e04a78826384c620aa0e1c00f14e22f2458980e7057e2dbc404871b038506de00780cb2d02195c3d98b45167a2cdc57e8b3509fe3d340bf92a10eee229c58b81b31f2e294c29385e113e2299c81b8d7313be450c29e84d1026505fe0078b3d168a106c1158d268197032c154817f001e0aa406581b714ba2ee415d8bba836f0aa406581b705ba2c540218b2f25262d7216ec00f0552032c2188369015e443c33a80e705ba0db49288ca70f124d3a16ec0af1c3e0b7233acb0715fe463416a845782ae5002218c00f173e2d6c589811711fe2542154c0cb036e2bf459c85851662045c33385270966346490987e0836f1c8c0db817f97262c145c2817f169906de0db82a917762f2c7348b5d0ebe10c2154c41b121e0da423384691f021b6c41582a905772c2c5cb8b530c3a045c82142a984c62c3c58394d515fd098e0738031151e18fc4088674836f003c5ad8a052a7a10c2065c00f29e2032c9508411036e0aa45c48b93160a2e44a2f8461147e2fb4131924b1ad60e7c42f8b7306e2244c77c89528553032c0db92a1057602bc1548bbb1cd22c5416ec46105b90aa695082bb015e104440e94f104c60aa45928b0b172e2fb485e891504763c82131c8a70eee1fcc78c90e9258e150c148826301f601041f6848517c90aee007872f177106de00788a70eee4a84a788b45167a2d1c59b8afd1672161458b8457147e2344728866b231a3ccc3f98f19180e0c9c87485431b06098c1488449057640e2065c00f0e46032c0db86e99722118499d40cb81961ba20dbc805001e1ccca788b9f17922814589953d1366570c33588f701ce442c5278501036e061c24991988e67003c4028bb88e5f003c58992c32b86039c3b64723801e53c45a28b3d16822d1c59b8b390dff28fc37ece510cdf19ac6fe42a9801e5afc05794f10cde2c7488780a7201608fc41580b319620aa44b84457801e5afc59e8b3715fa2ce459a8b1703663d347cd84ff0a4e14a43ab8a670772115a37cc00f168a374c59b46e9801e2f4c5dd8b2f1dc22f2a33ac8f7251a0dc41b9869e80e71fa403942bf8ebe4eb415f8f488cdf431c11f91ee8cbb226c491464d9c5e23da323c68f0b190b4e1698ac88c3725d45578c0a887b0d2c21e927a8c2b1cb430646138d9e1b1a306cbff0d8e064400a422d97662df411691608bfb2d9c5b08d2716bd17ce77e94ee8bbb1b0c36380712a9517366948afe8b4b25d44bd8953118a1b447d745a396b22d0c5df836d1e7d06ce57e8b1703662cd22cec1b11485161659b861d1671123630f8ea6848b23144b4848d12f626941e7826f048915fe4c3897b023e330a2bec17b0d7115de0b28c5b037d15d64ba8f71236623da2b6c7510f120e8a290c24108ba36ea28fd2a91835145e87f95770d2a0dfa04cc38107ea0262226c76508991426914869e801f24ec00744e99316047a272c8a725cd137634c8ccd1891136e3ae8a8f1846283c62487910a02219226bc7b9046a312a25dc8f5240a00da23dc4a31d5d11e644990b288eb59446fc41bf837e379c3af93ad151e23dc1b9869f0c7e0e6ca2744738c46188441583b913be2a3c62587b888e3273c4b493fe88d720dc4b8444d91ee20549148d23140d11063af8859047a1e3a218c36d11ed10ae6a38b52837f35740df4423953e023c44689b1138a26b4198946f12590ffe42c8d4f0f1d0f1e01580270052292c5204369998a29021a7ccad14a9003e4a2800e852f0254252833b052d0c561b7844b21a634ea16fc0c314550b7607390f3154a0e9a15fcd5d1bce3e8c547882a856b08fc30f875f20520dc41b98de70f22059434f42a197322c34121c57522d106fe6f3882a82cb187c36a95bc82bf187c56683ad02ab3ee465b89250ebe227457988f712ea25ec1be8953089a13e4263950f1e020c24415414589fe294a0a1cb611c562e1209fcacd01834604601408b986e3ec41e7401b971a1d7c5c4400f8116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c0a691250f21032e0098cf3221e032c0e9875d20ce403463141d38cae050459382a1038732cc5aa40f1801e2f4c5e0800f0eba29c432b8141275a403407888f70c3e188c549871b21162d6cac2857e81e3003c3ae900d0d3a0db40788b5b025a2b3449a41a981c2004c0d481c314ea2f0c3ae81b3a75a06ca0e1d3ad19e6443c0e1875d0365070e0e98b988353003c0098bc10eba2e7ca9e8bd3013603849d688f70a6e02cc078c36d01e20a7c1788d9481e3003c3ae8a71165a4b0c75f8db48137038400980f10136157411b800f14e22c4c5e08b5b01ce1d741b688f71a7a4eb4914862125ea2a3c11f824112a6257c02781a91226295c26c86428137003c0e18237001e2c4c0078bc10eba0f1434186570aba4034123881d0136003c9d6875d01ce29c447b93910c7e0dcc27c83ef129e284c4d489e1223a334c39c811d22e636441878864848f003c1818bc90a4e15dc06f40f1801e03c40e1cbd314ea070a078c0f1046f33cc0e1d10f015e4eb40d988f111e61d74053917504c62c320d9d10f015e464c123882a81e3003c5388b132a7a2f045cf875d11ee570c29b8d8f09f20fbc6ac897481c3003c0098b4514822cf45a38497167e038432b80f1166a13fc0e192ab10a6217c66b81b302821a1c1cc871b213e2cc411b829f1a322344757822d094508de59881410cae2c5c6e296190e92149c4498b330cee26145d680be83672cfc59a84972aea2cf4625800f168a2cd466b84ff2556217c1868a4103660a7c60388d1118a38a44dd9209072d06ce0078afd168a2cd427f8a41162e06cc11a8f9714a62b944f8871b12e248242b040f1801e2cf45a38013167e03845a28a4101e22cc42509067046e070c11e91ff1ba60c3c46882f5880620aa11ecb310d06186432b8b470e36205c68c8ea5124a3abc44984a3174a38d211bc00f0026125c5a28b3f201a2cf48338b310aba290457e84b3053e33e451f88d1004a141c71440f1801e1a0c59f8497168e2cf45208b4501e204b449a86d3121a21848068acd11a238a2078c683168e070c078809b8c3e037c49a8541013503c60078b4715fa0f143418619167e125c59e8b4501e20a7c25688f7201a335c833928d045a13bc2c68583008e149c669962b22fa141c8038926845b1e44955830d05e9070e0078b3d167e2d1466b9067092e290420d92d91f023124487892512461ef436e830b152d03c60078afd092e2d1447b8b3f201a2cf483386830aba195c5208b17251a40444158e2913be072c90484d701e222b40e1873707ae1a7a0e1d2ab0c76214c3698bad013624d2078c00f092e2d1459f900d167a106c96c878d223a1ef2070c00f168a290459c85851fc63e6c0598e2910c223a462440139282003c0098b9117262cdc528822d000a2d8476e82ba819708fc9d6910f015e470c8f9882b0d3e457a009c23d0196004c0a080e10d0e02a41d280f1000a08dc5b38edd056a070a11bc23d0026038405480cb074a03c400283c9046e12645c18b2f047e3e3c6258fb71216444a11bc68702820ad438d8935046e043480a43c981520e9476e8b5f256640e48d740f1801e2ee45c092d7275a03c21d2c8a70fea14644148ae081e3003c59692c3248a3e3c6258fb71df2444c2e5830f0ea1038611e80e101e20e945dd8b9716a64634a0082d50cd63e6c74d88312d350e9607880e1047a0da488780af074a2e847348b5d014e0f221d2d10f07490afe0598f3281e3038411e80cb000a03c476e8b6681e308f407082bf0196001400992a1069e229c0a0839903ea214c752890f040a1bac22480f116be4acc7d642bf81c208f4065801302fe0afc1fd8a5d177610c66598b52857f1864009869d0fe6229c3bb82be87f705041b482b5221e02bc1d28ba116ba445c8e183c992aa115a1d2c1d304df32cc5a741d3a31a03a63358c6281c3003c11e80cb002605045cf8bb92a7a074c5ad836d04de2e0496b8d8b221623dc31f876101d203841d287510482444c187879484df003c065823d17a6074c5ad88a70eee004c0a0855d0fe61a7430c826f057f01446ca858d0a8611fc732852284df003c1b68bb914e22cb496188f723e62f84543895f009a0aac1378b7683a7003c5dc8a71103a4a8459692c302fe2e049228c4b1f5a03a48ac81d3061e333211ec00f168a2d1c59e8a410196004c0a08399047a1a1c38d8935213e08dc0868b311ec22cca11ec00f148205045a28b4707322ce42c28f9b0166029c11e829f25422cc41e4870707f62cd427f843110c22d94487423d962e003c5a280a7168e2ce40598f9b148205041cc82bf16620f2438383fb166a13fc2188861047a1e52218c91302ae260491480ea87f72cc45a388a70eee20743d9869d0c32205c68c8ea5174624946018e351d310afe0078b45114e05fc59a89d10d9e07d44298ea5121e081422480f1207107d65d686a082ff229c3bb8f190a861a82065c013019605fc40281f4856b0da41cc41f5801e1a1c5e48a05056a1fd40fa868d16b651f48648934856b003c5dc8a710d0e2cb415f82b516de070e38d823682ff05fc40280ca82ff003c0658013173e2f24502953d001e2ee40bf81c325ae0f845c041c3801e50045ad816f87f605ba0bfc00f177229c459692c3056a45cc814885710b20dc47568791148618e40d88d9081972d1c0bf8b390b0a) (ReplayFast.packedGroup 6 0x13cc3478b8280cf08ac0338bed04cd090617d8241149e4c3488980d926b21e4a13ecacd07c1099e00780670456000c3188a71179a2cb496183e30f2a1d6c47888f3140a1d7c2778dd1114e445406c81ad04fa09248c187b71226276c72f855d00ae099a13ec00f0b8e16ec27e86b317021c2c6708b9e84cf003c5e687b3261a0f4432a8b8101c2406a033c22b00ce217c430800511d60f1c4b488c5105626fc4cb898d08c22f945668cb3090a124c4bd85df0e1e248c2f5826716322c6c6ed838903fe0504879841102f629bc35c86251641099e11f8d91073e48cc47a86b880cf003c11580030c6229c45e68b2d2586092420980670346069e0078d77034e23fa033c0670b92172c2df8791149623c43b18761237e1adc4c880bb12a5069e0078b2d10a60bec42c8d772342099c5e4848504d2239c3bb88a714ce384421941a3801e2b34538827d07f6117c8ac8d91073e1e4405e81a3034e23d41b886ef09921ad426a84930e1e3d3a1fdc00f159a29c4666882b07c32bcc83f8e7a84fb003c538839d04f90f463f986190c8d0e760d781b1074d09f660086e284570f8414f839d168e09f468c822a84971a3c30c87f500a2092c2c685152bfa01f2115c00f16862cc459e8a41168a2af451f8cf9124a32dc383889307f6243466e91910d9e2ccc363818b0456136434c878e84fb0f8414f839d167a000c0078d1916622d1c5208b450f6628fc64a8cf9124a016433d8707135a19cc08683d507a20ce410a827c8863316496a915687c3003c59e839d16622d1c5208b45000618c45a183e11a3228fc67c8925196e2af4383889307f6243448786cf20721b1c0c581d304571d6c1158ea500fd0fee44980030f66214c20d885510be1ddc4158a1911460c9c8c08e3517461bc430640c18936128c06043e1801e2d0c59e839d168e29045a287b30006325468c84b3147e2b343fe8cb7157a02a45d58b35064e300c4b8875f1b0a20aa1e4c2d10cc10e760078b43168e2cf45208b45147e0e7414f92a1168208ac20d8f811b4e359c26c81b110561a644f3800b041e083447b82c70d5a20ca1cec00f168e2cf45208b45000618c41ce890d121e40e41e4965503a50f2600781b1168a40e451f8b4314821ecc36b8acd118a20ac1e48b3507ae2ce433d87fd0962455c00a83270526129c73d866508662fdc5a043d781c22bcc83043c9ad022ce4312870b196246a21cec00f168a2cf45a1800310a6106c42a88a7073a07d21d2c6190fe633f21cecb43168e1ecc566831d166a038459c867b0ffa12c400a8327005e4b3c601431d914e1ddc150c6190fe644020e9c1b10f1e13641858a7e81c3189491890610166479c19d829c8007000c5c7800301c22ed20d9c00f179903860d980e1001e000c5e641b380062d0a070d10f01c20f1c0d940e191e623c43b18761014e15b2025c6cf0da61c6c84581a88027358c3e09243066e2a6a001c01300962e2474480e103a6003c5288b3717222e2c5b98263170a00145b08d0d171a4034887906705e238a4ac28b4d1c0a40fc3be80b705423cbc00142f591ee442c1b982a085e3067c47584691d4a1c6c488817d0c250a86035882b13ea27dc30584f30a56158a131d00d221e032c47a81db1d2a38a20edc715124e076c72a40e180962e240098b8b1d122cdc07081d392822e4a070c00f1722157452880051a1a419c8878b61171a40340e988f51d2a38a4ac28b4d04122e143418e05207e1df405b813301c218ac49a42098c4e18a407041d3801e2e445288d0d171a00145b088f701960db45c28b4d0d06074c06f8935207e1e8a0e9c00f1722335c528910f20ce23ac17a40e180d620ac4ee89f70a060c72065ccd7201a443c47b910b01660db41b98a9b1c52199c8ea8cf5047e492a025c9410095026e36983450731012e007801301c2012c52e8bb91776026c06581d316160e64343871b1eea10c20e9c00f17722de40028b67015e2ec452e80e710121c6c0e982091a6201bc3678e2f048f1b1c11bc18b1d4a05f2104c00f01ce2ee452e88f525ea367c233882b151e082410587c117663c8448686cf037d074e36d84fb2a6901be057806f1a62426447b84f106e20dcc1f789f71226119c3e7890e8197003c5dc8b79176229745cb861d0a623f8c059806f2c56074c0658e9b18c5032e39c80ca83a7187403791710a6202bc84c811109e227dc000882b1d361ce204dc01301c2012c5dd809b172e003c5dc8a5d03a605041cc871b211610c20e9c00f177202bc52e8b0b01ce47f40d486cf129a24347c0864305f6207487c41a98e361a0c30c80f18eb24e6c363409b801e15745dc8bb114ba1874057809b0ece1da48c68e9b00d61d444ee85050c7d026e30e80b317623f8c52e809b1ab2032e30e88f706e60dc4a00896719ea488a04dc00f0c3a2ee447b837306e25004059800516ce02bc5d88fe301ce34c484c918d23fa1b3c00684d109a64194a9f87390f861c1ca34969b04d245f451382fb053e27f2025c01301c2026c065804b0eba33cc0d9404b94c22dec27f804b11e21d8c3b094051e9a443c3a840cb801e29c45c092d717821d74025cc4b047e08e412083e111ea3b34547806712be27c41ce922d036234a4025409b8026038404d81a901e2032c5e1875d14ea00149d69193221e02bc5b8882b151e23dc1b6837316ba)) (q (ReplayFast.packedGroup 6 0x2af411e87111b6d092e007867b071212c435388ad002a366425382ed087e27b47788ec9037224d42d9828082fb2ccc5a3900d162e40445208e511c52067c2328abd1d4a24442428d190d9e1b641c4817d0336448c03e422b86f20ddc54d422980ce2d1c0138497167e403466b8b17202229040b0881d082640e4b0f848b1a0e2af46db41a391ea0df40598a9b12da25ec74989ef1476253a0b0c067004e000c31881a302c1069e4158593135e50da0d1c41b1c5e45cc51e8d0d1651058620d8027168e2cfc5a08b1725b228cc491822904e209b49558a91121e30d449284171395019e007802717821d745e992c3165a2d14001863107c605845e6800f103a2f0459692c318ea17243ae900d19ae214c5a2863100ce2dbc0d18e51159a2e7c372871b02fa1b1a0d1c96d142e219422e835715b2293c0768149055d019e0078a7100ce114c6664161801e2f0463a85c90eba2f4c8068cd714e2531c1818bc912462494844946f03be259c0d18c0a805f18945cb4027805e009c4a08bb481eb0dbc638402f81ea009c0018de1014618c400283c71a1a25045e28b6d117220ec2308bed173a45644298625005e23dc394836d2cb903d60078eb9004d019e22a8aa880b7003c5b7956f0629009e007802714ea2eec5e78bd300ce08ac00186310dca0014686910f16e22f2c0b0804310a62cbc48781a71219009e0338027176a003c5dc94ad04560c140014027804e003c5e6822b08c2000c03386e5000a243ca578b6d10a6251c59d9224804f009c033805b01e9054e1b48be480b71fd4001822b0dca054c4a3915700b620143bb8161044e3a940d0c1a11591016e00186e5128e455c3fa824b0d1e1864078871d002a0a241af91f500b61034166856f27e9054e001822b2072054c0f592a11f8a38d464d86e50d864214a1042278cf60c9a0a9c24b0d1e18640a98fc5193603c637280f082a71a3c37292a1075d03d61158067004e0a7c1ac80030dca251c8ab822702a6003c3d98b9f074603d47288b5b11fe1d7c4188c02844f092c11383d700b74a8402d43d7801e1afa02dc7f50d1e1864a6686e5128e455c414819300b50d660078b6f2ade0dbc2258de91e220b84683832f1c6e26e46a6835881eb003c5cf80f507471fd403a87d910521de485c88c2804f003c033822b0006009c5dc8bb5295a0c16487800f1772106c42986e502c200145b34027801e019c11580030c62009c5e68a69165608fc2308bed1222218442f8240804f019c01342498de21852013c003004e06dc0a9c71b0cf61b9465540e382a651d2013c22b01c6009c5f641a7a3863f4a013c0030dca18c4429841b10c2217c3bb88a702c22eb481c93f91c6a24441d08e95004e29fa071c00f00061b941158b2d25862e7c12480e307c644543ca88f3140a11242778dd102c203647528655031607243a286c681c7003c728822b0492000c3728853034e058450280e301eb2d6c47f836d19f2196c4a840e3801e214c12492c300060e2407a80e282c3229c59d8bad005e26142b98a2681c7003c9618b811df209241c48a71000628145e4879110ae13bc07186930caa03641d183731be5038e0078b8125862cb453884111626211c67580e304d22a2c94340f5801e03d427787910eb6281445382a081eb1fcc3478619299a0f4432a805302c2170c07a42278fea3f64617854918b2089c40c872c84830e7453f40678456019c1208bbb001e2ee4a568bb500060c1433d832703d50c165da8b970e161ccc9508da48483003c033822b04822f3c0218c4484830904033822b000a0c1488788eb14d22db42308bed17ca2b34a57885310be12142499625005e23144bd828b0712177c38783f3002a248c09a85ef1f910c1600183050cf62014193c7f528ca229c7c3851910524f144cc92d50ce50c1600287b3000618c41e38d0d064e0c14137c3d701c209ba1ebccb316950c9e3fa910f11d6186434794cd17da1ecc20d885f254225a44ad8a1f13260c9c385826e864f248c4f48f051f8e591c5f388a30c4a02dc2f5857c855318943859061196202cc4f4829c8483019c11580030552003c5e683d7173e003c56687f50cf61ff4a3284310e0e1c3c5a88673162604346a88241064e25ec27b83730c5a35ac87980b711ee08c42258285140a239c5b74327801e0c9c4188015026a2d6a120c45d04810f5e00786250e1641849188893090a55bc47f838905161f641f985270cc50aa6033822b0006003c5e687f50f662b341eb82a907c22e7c80d8349170210c4383867116a219cc2938b13021a35441fd85c90b8a158a218c00f0fea248c67c892711262d6c24287d900ea20a4258844f27890aa62e582a886931fd43478619299a12f4218834887c31894385882115ad0f5e00788590a422f249508b5a8553003c5e6829f07f6117c0d584c91bb623fc24989b9254239ec5e442679fb2316433e914680cf003c115806717722eec13382a881db019411d83571eca0e9c267837303fe25fc07643a58c4a0f5c04a923084cf003c5da8bb90836229c3bb881d10a62c9452e8003000a2d9c03f88eb10962124a568d2b17ca32cc36786d7090a2d4c790838915b208ec1ab83a525120abc1d390850caa05249484067801e08ac001806717a62fb40078bd3165e443c53a91c311d6244c11f8461063245641cf879107de) (ReplayFast.packedGroup 6 0x358c52f89668bc353c45cc8b7517362c84583950508c235646838d6321e642246ee45dda88e43c22dec7c100c916be5cc87c1173514f637289470ee2219c4568bad1cfd038e37285f70a7a19ec8a0871b0b5e16f436185e115c601c43e480e30ced15ce37289470ae61774444818b184e1b1c383871d06ce00541c48f2a8bbb200437285eb125e064c43f45af8dca14f433d871b0bb9022600185f70c621e0c30485af148216445998b392072500c4878e51091613242e58abd0112131a2d7c6230b5e20743094623851a0a0413d8241062a0d6417b849d1ca20b847f18d3b054e0752309cc6b000a2da40328b628c1f10942f590f08c131b9400185f70cf6450438d8a591c6a3f142de85e10bd6182459f8b1718262cc2304c15306bd17ae40083328bc322240de88e28b7b1b9433d871b21e217722dcc00516e116be0028b6916be2d8c3798c8116d5168e5208399166d16767be904d105516566028a951f250f1e24b83c68b271b4c30f8d310731160e14d800516c115fe3698d330731149613985248afb2d04b168be488770e2470294470ee6120c21d88ca8aef1bc403e45739002219c648892f070d02c6400888907ce0ccc058456f8de21bb403e456d8d02259476f968a8ac3236c3ac4549928e08dc57785b8845319ec25888ad04522664a6980150ce217ec61d453d8cf61b9438d80df213e1b0c0d480708a472bcc75a8970801f003c3824521801e211a28cc00f107d008e007802282c7003c0b14511801e4a3a27ec00f2d3d13ee007851089ef003c80d4217801e085a17bc00f05ed0c0e0078302807b003c01e44bd801e1822256c00f17b1125e00788fe8903003c4044469801e2fd2233c00f25ad117e007953c88af003c9384455801e2812229c00f1dad113e00794528867003ca7f4431801e1cd220bc00f18490f8e00789b287c3003cac743c7801e38e21d7c00f298d0e8e00792b6873b003ca81439b801e52621afc00f2ad10c9e007957c8633003cae14315801e55ba182c00f2271029600780a485f3003c5e442f5801e2d6a178c00f16250a6e0078b90851b003c5e04281801e2e0213dc00f173d09e6007848084eb003c4474263801e2242125c00f1771091e0078b2c8483003c5b7403190c24b72001c031176a25040188b3d00061cca013c6e50d85000e007881d006209045cb8bb91776009c5d88b3d14ba000c31880659a562fb42e5800517ca3f8c7288d5912f625c44e289c713922654431806515b20c3436f81ff1ad628aa120c031167a1ccc007803117722cf40028b671a562fb42e586cf103a000c33d94ad14ba0bc4790830d0d8a0e9a11fc923121a1aa441642398fb609e449083ce8413119c487830d1b75016e007956f2486016a0cdc8f718ce056c1f741618dda21ac0cd40678b5e12e2018c027000600c40518de100ce0584679823911d606b4887805917da26b442f8913047e08245ce867b1f3e0c6414685a2847f118411f8c7506320e7c34783ef09e62dfa11cc00f02c22f320d6c00516d905864a0803080cf25045df4031804e019c14f803102c233cc5df817d179d0586007803100ce009c001863102c21d746798905035a2d1c0028c4517da34ac5b8885f0d9e08e411b8a7f128e1b1cab888ad0e3a2d7414d801484732fb442f800516e211843ae8905053e23ac02c8913135a08245d0867b063208e455788f706da0e6c5ae8c3309621a44114c8ad053508263ae8625221623dc1b683ef0a6a334c39c827a835b0a7c0beccd720ce1d74482817b2412125455e860f072d05ee3ae900d19ae4a2c0478465137e357c48841618062009c5e18027167e118453080030c6200146b3910f17da34ac5b48bbd10a6217c367816114fe251c11b819b033e22b43638ba300fa32cc38e88f9224640ec5aa4161804e2cfc001817b173219ec8878a6117da217c475895b1326016450f8913118a11848ac8d67000a0c6411c8be5155e341c24988f71ef20dcc1f7870f02c105ee2308d67055105864918be702f646a42ca86b88197032c22d925e819731bc3ae900d20ce38a454192568063003c0138bc10eba2f4c5a28067053e000c66b80cb179a003c40e8b4514e200c40b08b9f02fa1b9438d824706b105f6007881d0eba403466b8b4514e22b344ba808f155e26d447b805b06da0dcc5ad91d51bba092c5c041618eba403466b8e5102c100c6007875d14e20dc411c803123060e7c6248791035a24e20b0c75d12ce334c8ea836d05f223da065c00f17822f4c53894c717920c0c49189250a4e1c1c0ef8a9f138a032c5cf901b0ce1032e806897518e6418413a896680cf05f40338027000618c4679910f01962f0c597875d047e470c2308d2b06320e7c1ce867b0d1e23d453f8ba11706317c17a40cb80ce05f4013910f19e60584001863101962efc66b9067165608fc69582cd0481032e013910f19e6001400182290196082458d82f108c2341c94542098cf6322a065d0670eba403466b910f0c620a0411f8c8b0d263a8494580cb1e5e2c1a065c75d04c608240654281a21e2c847288d2b1c5225c43198e1484532c9c5368d2a82fb0584033802700062d0c5208b47092e2cfc58b90672022335c1148b3302fa2ce433d8281059a1b9463b42cd880649844154281968e403466b8b172022290440e824b16623464259961919f2))) (q (q (ReplayFast.packedGroup 6 0x78400a821f0dd62534444823386ba1d3c477421fa2ae1dbc3f48015011a05740d0c1a10fd21dbc4448a0b0e8d07863f4876f0c221c740ae818fa19e25320bfc31b062105763b786c70d86062c4a440ff8c321a7416080fe82a71c742da40ff8ede176c07f408d8fd21dbc38d8a31011a1cc407f8191128e173c37588a710ce2e8a07fc7e90ede1a24422408d8fd202343b78a310e3606dc8ec80150322251c25c86eb129a53ec4448a5a811b1b9433d8bd10c9502260e8800100061e0c0448a410b222ccc046903909160254318890f157a500c6bb80af8b9629fa04ac48b167216445208b37231a243c55e80951aee3c8204ac59108b22ce45208b370b0a46343358f9b01663ccc5418f8a811b164459980030fd21dbc32b804f15fa02344b981cb2072587c24584c7065e3aba046cb331c6a2cc424d91811b85022600087b3000602240468c6104f6090418a835908963c446f48e5106de0b8426483551c6e2a9c6018995012a0bc42a58e2721e608ca04ac14101d207fc7d0829a811b0224000800320720254046890f10a60014a018c6b16c62d7c5808be51f2a394424982311d420e7c3e788f523ce25c2046d03900065064002818f02fe023204ac7e9015e03a40028095011903a687086e50d2610943278f9521e203fc12940af8fd21864a0c869d015e219c59d831d24da24cc1b08015129a1c8453d40af800a02365248b6116c602345b540898002000c3f4876f009e0224178824108960dbc69483a10536036437291408113000400180891f8a054a044c76f0fd2013c38d81b712e612c409a867b0cf2160c2a7800516023b8c61f404f8d0e4f54a3e8934806b243441686cf115d00060ae8089000600045e18b9301ae29d45a38461006a2e8473489151a56243c36786dd009e2f2c3b281671efa3d7c50183ef00df14d482f866703ba319c38c404f90a61e0c40e87710e762ea48bf8f210b5216c400a82fb1aee1c8403e848519f6289a01ac71b01ae2d1c2308a751a561b3c363823717961d9401a909f00962c545c180e725ea01ba01acb4716ba11a41b686351ebd00060ae80890002290459b8591167e00d459c85851f3602cc6ac8f3305f6118c4a6890f10ba35dc5a085491a3100d60008b3f01122cdc0ae8003047a4b645a087650e36195c2c88a4111a2356449289231a8e121468c84950712427c60580170bd217b441688350f8e059c1099176800302240018001006a013c530828d177a2e2c5cc8461011b4634487885d01d1013e0278c61053609ec17c8765269e0dc41b98e510025013e3c1804f08c20d3c0578bed1a56356468385cb0e3e2e6c79083190cd602440a09152809f29445c28b8d08c22fb4695908d1ca2172c53f81af07420dc41b98012806b0004044871b006a29841468bbd171611840278b7b1a56243c65986dd02ce2d5484f8b0d03c210b4674404f851a29846598d2b00962d5201ac6570002057401a83af05f21d94027828112461ef42978d59011a490a027c0030d06351c10f82f4806b00040ae84130112000c3c1804f0e36195c01a909f015e53c46958bed1ab22f9436786db0d86163c18c8765112a42345268e7686332c3c790830d217900d6057836708c22fb46ac8d070b2e3abc605857d124217a42f68765211a00d47be404f8cae5a74a408461009e2dcc49195751ab20bde6838c0a809f1a0c4928491043e2d32000c15d00061dc4433873b22fe0054000828d1a561b3c4a340018006219c0ae873b0ee245fc00a81cb047a08dc04484a518c20a6c13d845f1fc635644b5896d12e227fc4fa895f009e0a0417b91712c5642b4305856309e2331c00082f5080a0bc2027c00310ce1cec3b882370ffe013c1e384051aa60c62027c55d05360a7c09c804f05e20f8c18c8fdd0b8e1b82252c8670ee245fc39d80150e421292202cd99002a1c8410181290809129669586cf0c1904e630c8138847b219c11b87710e361b1c25c86eb129a16c45d182e7070e224c701844682bb05740e8c0d70b722d1a0aec23d0112058c2c8829b04820c54225815c82c740e40b18a41166e2cfc5998b390b0a122c55e890f093a35dc15f4163800a40e45b48a4916c62d848c681631fc6243c36e8c63061a0c2404890bd03a235648a9423d8112000c3c184a5207208f45208b37167e2ccc2458abd194a243c36d85259aee485211ec089094a08f4292800520722da45248b5f16c21bcc5b58163121e1d9436d885d0f7a14bc63145258112129411e800310ce17740028b691636058c29286cf01c62d222eec8010129129638d8591053609041ac836f08960a7c69483c7213e0bc211ec089094a2cdc59f8b33091608f49218b40847b2ccc65286cf009606a424e823c8ae7122c2ac849d1d5d129604484a48a7b341c75744a58b060014a018c6b009632cc5a440e38e362bbc36180710b6219e409a935102650256433877124b6413a044c0030bee18c40448bc301ae29d45a38b8308c224440028bed16e2172c071853d17422f2c41b881f10ba29fc74a9571157a23d404a84a48113000c2fb808901c614f42de8573167e2ce459a92d919022d022dec28d050209ec1d78c8105f115ce29e85f70ae6038c37286310f061774a7886090b7a1782304cb7b177a2c34593908d1a562fb42e5937114fd16f6b1a85bd04e209b40328765112a) (ReplayFast.packedGroup 6 0x34ac48786cf10a63fa432785eb29ea55dc33b400f8002000c2fb800f04e22cfa007c0030bee1ffc30c800d013a001400081f90b22003c07c81c3078d003e14d861f18c21a0c0e5800f09620bc417a8d3106da1b5469488f71ee211743b490eb1ab216920fcc0030bee1ffc30c800d013a001400081f905c203e425981c38822070a170cb370c3e1b4c52086830f06003c2588afd16624a3431d8911121a351c2e484631e4107e600185f7001a0014000846103f203e420882bb23fe1a1215dc09d038704d42548f4281f31c9c0959188801f1a0c3938203025601443ac800f22aa28940b4400d8002000c00680d7168e118448886cf0da62e4c33d8163002f193c06c8468801b0014000800d002e29042c88b3f166a356407c8b3723fe359423182cc81f32cfc00180f929f22d044918d6302f31c1c29391e2802f0004001801714c20a3423089110d9e1b4c5f28b8b02c639f200bc1c3001a0014000800302f231841408247078e35645668403132a005c14d8d6502ca20ac22e83570476133c79381fe802f0e2415d80f9075e0be44928485002d05e60bc88eb21d60b84a788593163e03b45b9851108c235645668d570dae43cc4bd852b156d0b8607c84611a5635642cb86cf19762f940b1962c81f319ec43388ad05c22614056c54d276602b407c4179828205e43438ae305f6118448886d70b2e0c666ac82cc85c31dc445687b685773ddc11cc73f02c5070e0068001000608e4530828d04e20aec0e14239801a195c002800100060b84630828121d63564566840312ea26544dc8989029a0bc408783c50576203c14d861f1aca426441584f108ba0fbc694410f959a43ac630849705ea2544493836d021e3dc411c414d853e05040a680b1092e0bd414d839706da3e840ff42e180061e0c0c882e121d653c42c98b0516e61444797846117da356436b8971059a275c4f88091061a182c188c32d074d0b860c880030cf60aec23082bd9002244448786cf10a63fa4327864b06664c5c07c851b28560f9a15dc67b02c61bdc37d83e7090650a20c8c0030282053405882b501e902c634388010c1e15b437b86fb0a2602c2006c0050826000400185f7001a29042c88b3f166e03fe369861f1222243423184651ab243ac56680e7859a25ec2e485bf131e49da006c683000617dc3ff8619000a000407f8271001a1044029858b0a8a150400a80e7078e000c2fb8e870d09039e2fa8d7c801b064414f85f70aba1e0c0fc829b05e20be430f80e70eca34c447b86d106e20dcc1b6863f1ab243ac566800d22fa134c3e341f99d0e18643ff85f70d0607e20c8c6830ffe18643b88867032222b49ca884911de00542fd82bd0b1507e652888eb1a562fb46ac84030d9e1b5c4298f7d10562e3456c939503f226643ac40ff800617dc00080ff04e30a34121ce87171503fe001800101fe001412183c7071204b41108015094e0fcc134834d19be113a121c003000203fc0a085f702f33a1c076ca51163e118448886d71ab22b3407682cc81ff17dc3ff8619048636542a2801501fe05e4119ca6103860a320bcc179092e490c17c41799d0e03d207fc867272903d652882ba81d3355c024827121221f1204aca550b262e1202dca61171615fc5cc400583a2016c0e58001012a00146308591051a0c541b78f711a7603d4218849d21d608340bc8f4e800b025400080030f0600145208233167d0016002809580b600041208b33149203a407f823d0cf612c47e28be480b7000404a80d70b220a34120849d21d6016c5668c1885a71bec62042899fc614d43c54095aa1a02520c8c7ff191905de2e68b4c812b000404a81770322094e5a38b3f166a2bb459c41918322094c12cc28d04f62bb41404253800a08f65b48b6315da2d7a0bbc00100061e0c0bb8a41168e164459f8b330467122c6528abd0dae0786292919082ef064400081e118c20a34120831506de105c0bb90eb093a3c4435881790ae9078600081e1043f001407f41e1a072000c8a080d902c638d41d04163946e296207fca490b262d8204ac0030f0617dc07f8163168e164459990390129058e07f80030bee00040c88163034309ec18a9230832316e406b40ff800617dc00080ff0b222ccc8d88b36831f539c06b40ff800617dc00080ff01ae2dc40a9d1b1172503fe0018683000203a4002836f0bee1ffc30c828d062a0a6c225861f05c213241a981f90eb23d7c17c8867115a1d1a074c0030bee02361208e3116c102263838db88003000c00087e90ede0224074808d0e42064407f894709721b9411e40ff83221c8404f80030c32251c37386eb129a222425c80ff00a60c742e085b481ff1fa41b0825924da38b43d8408d81d21fa48ab80ff011a1b94375894d111207841198014811b03fc02a9157011a1fa43b78153002a4b1c206815d0b2a068436386c303164f0a0aec2892d11054e3f4876f0c221c740ae86c721c2062c867807c81ff455c3f4876f0c32063c30c91570fd21dbc07f80530b8258cc2ca90cf00fa062c56481530d8d03fea0c915701fe005449991f510ce222443d82d281ff4d2438e8ae7050a289a074c7e90ede03a407f87210322087c4a384b9047b1bac4a4421f84060644390809f0fd2186434e82c1102e1d641c388890dce253489184a902fe49b42da84b881ff03a43f4915701fe)) (q (ReplayFast.packedGroup 6 0xe1ca8001800600045a14003800206cc0008003001e04ec0924003800603d2007c91f02620004534962517c9000e001800f08c237e41b5838712220e8428986cf20e504c600780031bf603d2010c0a30149003e00780010365003e09e8001036604c46f0800100422d641b68a69177e118400187830146244492a8e950d9e1b5c06c8bed04124504790800f1739053636b86d910562fc4acd413d80020eac098413b9d0e2e3a010c001036604c46f08003004203d2098c0010149043e373877110e216a439d8ba882171b9c438813a81f71c6c4a68ad3161103e6383803481eb00040d640ed893e495a06dd2091a71034ea0a87d6819f0b9c4a640ad928e2bbc00a40958e3e00d2046c715093e249a010d1870045005e43388ad11dd00064a08000801f1d940434005977a29945cd8b5716fa049c59440018002005c04a8005002e003c00080b10042023436980ad1a56346491840b184f6125c918408d82820ad4010c0f5166d001600b800f000a000400180210712023405680b1082202549188485155902c61c4848d0fd21dbc668828b17b639341f985272c1502b6246827b16722c1c5c286d31a6102360028017001e00040a0808d012b035c9de8b46811b1ecc001808d04f6418423c8e92811b168c230809517da23ac2cb870b13b20aa2039d157274d008600b800f00020744010821f0341005e0078003000a1ecc0009419011a02c42ca840b002e02b40cf8072815b12cc05680d717422e0c5ae8b2f162a2f2c6958461022e0db49d586d71ee60e7c06d86a280e750643f48889125e01ca00bd41900ae005a058c08d00060014a0c90e1001e1dbc3d980010f060f9c0cf86fb0c1e0da405680d7168e2e845ae8b15008634ac2308625022e0db45e586d7121e348c2ac839f10ba28b412240ad86d232541eb826f211a09f42ce4017815a080c00b40ada1c21fa43b791570d2647ec102888900fa1f24867874f21e1023600180052832003c3f4876f011a334445888d3156102363f4808c802f0274a0c87e900ae005c6a487ac802f1a4c3f4876f1882005c0f98578811b1dbc81e88fb15d63da2007c003000a000400780ad0162033c04684110e4e1fa45448387002212cc5f5809d0ede53c407680d311261f7c6a48c3e81db035c2c98b9281a7249424b859301e900462548010819f000c0028001001e02b405887e90e4e2fac02a808d01a61034127876f29e2033c4298867111221ec10080f91126235407682cf0f4e16da07cc183119a1f7c1c392d51fbe09a40fb80d9090a11a437c913f17ca0bd2067c05501a6103412780cf1126229c076854f026219e487f89071f2a392c1188443095a11248ff8b3701ea2e4a076c38725aa06347ef80d9021606f42348e0303ed034e25492f2819f1fa44668829070e063496a8fdf021601e428e8dde811b000c0028001001e02b405887e90e4e2fac0c7808d01a62a2420880ed019e214c09e859105360bc41b7901c81db4b9c4498c37026a4122067c0d3082209a483480ed1c6a033c25940ed826a0a4407d83ed2a32042c03c80770a3a097c3d840d3831e1dbc0698893186e555449240d38fbe33441348fc51c6a0f3c94e40cf88ae05da058c727013a1fa43b780a90d0e080c0958ae10cee50440558057043a05a49738e8f038a1582056c0030fd22c8c3b79157002a1bd45f4902b119a476450580030fd21dbc056887b0a3a3da2056c00300b71fa447781971bbd003e3f4876f0cf6519400787270ce6079496a95d9002f1fa43b78f9505a6238a007cdf90fd22c8c5f491570cf651943b780cf01a615348a086730e7a433a006c765121a20b43548e76800b00040018783000a00340328253002e34ac369805b001e2e4a032c25901ad005e3c18017178629d45d08b8308c218942988911121e1b5c36c8c5f1a5a1c34032897512f6023c4b888c5143e3df474d819a80cb118441b87391d363c8200bc461002e29845cc8b7b1a56243c36c82a9074a3df200bc6310f06003e2308d2b121e003c36b86d91fea43ac6ac84031976275c4f8882b00ca182c1868ad906222dd2007c46111d634ac5f68597159a356420186d7132a0d1c415400d800a000400187830aba17dc0068b470b222cfc59b8b390da61c2c8c692311b16417c2498495051100362fb800d277a035a006c5f7001a3184146827b05361c2c9188fe30a32248c24984950a6a1ed42eb8974801b17dc1218e870bee1e0c5c28a5120c2225403240058002000c0068727000a035c5a3846112221b3c3698b930cf6296400b40058002003c05680051482164459f8b35166e1b4c6b2891108c60c62002c0ad000209c4056800f001a072c0028001000602c463082810536187c6b2816521d635642018975132a26e4415845d01da0bc4343814d09620f1a076d099085a34a2058c0b11d0e03d407682e3057502c604e809f000620040c894f10b2603d41c4813509522fb41f683f310a60a0c158914319ce1ec2056c00d000a000c33d84b101622cfc68c9243124a2d04449877110ce26143db80ac8163003433d84b10466003433d84b1000600043c180b1078e23ac2308d2b17da35642cb86cf0dae32ec659864f1e422c6406c823b074d02c6006867b0962003c39381cb013e000400180b101f20a0424b82f1124e1c3c6ac810f12e903e6001880108c2) (q (ReplayFast.packedGroup 6 0x40343b540afaada2dac532818c808f00040038ac70dca586c02380af17862e0c58a8ba106a214c46cd8b2f0092252c2b380e90bca178c84a40af80021b94b0d8007158e011c31880af1b3632647e28f45186e490ca8286f316ae47a458740afa9e2001c3c181bb16d255cc59396452322056489580ae837753c40dd81bd891606320ddcb1b16022d7c5b18e511ab2012429881b99fc607520d6c771001d068e28d807b0ee221c423b800126621ebc12d840883370d3c528419181e605b20c7c1070d8d03d6000867f001d011e33d871b02761b947f4864f0ce2305c2aa400f9c160002003c007001e3184146824101ae092c13d875d1e2237a40d08707075e009c14d845f01ea4d3a013c0010dca009c2d885a9294a4c3a007c007001e2f0c53a8ba116e22eec3ae8451194a13648c88d67120a011c7348b931f721b7463380311056286c0ad8414808f003c5dd8bc30eba24145b884511ace073465284d9000e2e8453a804700b2189462f86d9143e23dc7dc815b105605de1be89f6808f00043188b712322214c5e78bc30eba241426c86cf174229d453f961b15de067c55e81af035638541a88b15090a05440a58353008e04340bb8b830a6201246698b2f04d20fa20bbc00101c6186434784770efe37946b888d707c1003e0078bb1287229745b3815902ee54520c6cca502b205de8c89243027b35dc046c5cb1e41003e0078a6116d255cc22884c9121e05640188aa7098d003e003875d19e6241466b800f011a032e5b1947b16c2234415f400f8eba335c4828cf3001e0236065813d011a4a2c0acc48b157904f6228848b0a79003e00086310eba403466b890519e6419c0038b63001e39444ba928b13b6119448886cf035e38540d5961b1602054468982a7054a1e44b2583f881eb3ee43ae853706fa02cc9c8849d002609840d140e380021a3c64b400781c603d432b8177000e2ec45dd8b6716a62e24228837523fe15ca003c0e302ee3f1407a800717862e4c5b88b5d0eba11441ba91ff157a48a44828d67083e10841948f36800f038c0bb8fc501ea063c0038a610319001e0718177031e3f1407a865719e6335c00381590279063e7e28b6914922d2400790111fe22af48e2928a82ef038c07a8657051a090406b824b05360bd43ae837511ee187c092c49b06ea049477e414f96d22d5424d837508fa04968c08cb7024904f65a68efb06ea11ea092c4a31815038e092824b051a1d7407a829b01ae0904630849d201a0c540d98de9075e038c95584f908ce04f430f80ed042104f6090817703521bac75240e384960a346f483af24863c443ae900d093a0a6c6bb80e30806283c0dd40e38006092c1468d7710a60a6c63086570242302c0bb80e305e207ec0ec81dd05021b3c0a7843313a2012447a84db041a109a092c0f5024a2ec45dd8b6714ba50e45c48ca5157a1b6c0f0412581ea04945e18b9314ea2dc409e8ca510a6106c36786d3179e04840d480e2824b03d40928a6116d255cc0c6cb8b02b311446528abd0db631bc7888de91a0e42d426341258cae1d748338cf319ae40340ac80cb024a106c0c68f0d08a20bda0c6c0cb20ce049442981771c2e038a0bbc6830962037c49a88ad0a8a1504aca813282b3000c3ae900d19ae24146799067078a03d432b8b61001e0b3460388d10242249c757891312d211cc58081fb03ba278c47b814b09ae02f44b7413d8eba464c48686d3024b1d74482890d121e4aac22d8fd309f220ac0b889f881eb03d409e828d0482035c1258247024a0bd4193902e824b091c120812502760004178867b051a1d7406b8c6125f2335c80680ed12ea06cc7888de90e0e224c1d786710ce63a9429387c304da2abc47b837d0fc6134409981591aae0a020acc77f1f4e11da09ec0f502ee54740bb80f519e6195c7e28f05027a06340038b552c8a11443558e5a827b000461b88931e0a1c1c33d92f90cae1b94b0d864b09de063c09e802715a642142d8856b192e056427d82510869063e5b48b1b16ce2d245808cd71fe2044c7574177800203d4679867b25f212c4092813b02ee2f0c5b88bbb165e2c543ae9011179e32948c881cd0d9e1b6436b8853115a193c325891300d613bc4fa8c75046a2abc47b837d0772134404b83eb0c163e5c5c184770a2a1a9c17285b3109905de09d80f519e606342288177194906366798b6916362d9c833816999ae4044166413b8cf61b9409d864e81eb03d414680d704961d741208c610cae1274806816905ea0dd477e9285094623dc13b861a82d30004125875d201a090424e867b25f2059414f95fb08920c5413c8d07098e0bec87d41658002095c126930d18a103d600180f502d20594679818d17862d745dd83750eba3dc44828fc520d2071c13b8451194a369c0a6418d99e603d40b481650cae001c5d88b5506ea126c2288d67027d001e07680cb21d62d4c3cd837509364a140038f7113a505de8c8848b098e132436c86d71aee23145534169853e003a0b2c29f001e000433d86e50c96586c38d8165004e2f3c0d4908482cb195c2288f111a0e37a424584c70be2078a09ec41b1c5e55ec3c6946917dd04ee38d84b129621b1a098c6ed21dd0496000843d080d03d614f800f08a207ac00083f507023bc447d9041294a2f1c09983bf1fbe06e413c400f96d229245b8817d16cd) (ReplayFast.packedGroup 6 0x50c2ad41c5a4da0d844538777255a212a04bc0010252186400387f328321a3ca6695e9012e07140f1830503ca014c20783d10a2a1f4c13a41e58002034419083231d9d0346000930d01a201f20f1c001000e04a404b81c52832106c30c87f30d1e5334af481e3081e181447d41e3800218643f9868f299a57a40f188ef22ae07946e7800101c609447358ece83cb0004101868f261a03443ac807d03de39ac81141e38002040430c87f30d1e5334af492e1261a0d8c68f80e281e3000430c87f30d1e5334af486e525f2038cb0d864b08ee094420780f10a2a10d492c8721063659ea0e2c0010d1e4be4752831c812f000400386190fe61a3ca6695e9283204a40e281e311260794986825706c223bc18b920d1e8e3b9404b41e58fe620a407141e3883630dc95841e1a2ae4e4c00a41d9800218643f9868f299a57a456186e501e2193c97c80e30e423d1c0b28477050a455c1178361062e1d1a0e2c0010c321fcc34794cd2bd2229c41480e3012e4c34970920d24d904a60008619000e1fccb4081a502de04a402981c50ede1e5c89896330b8201cc2ed807d0b6a02741b181d5091a050c48688531bbe23bc27788930c7631745c941d5929a1c8449541c5800e05bcb4081c503a3106c4878e412562072e0cd919116c22d8c37f8b66838b05bc0d296810eee229c0208143121a214c15041438da6050c5c9404180021fcc87482910eee01cc7c38543008206941c087210ff20c743638fdf038a3a92094c001000e0e0430c87f300661a741fb80730b860274101855f025239140b5875901e61b3c2a182c11f0e3e020b7c001034a0e0430c87f30d1e05bc02983d1214a0cfc0de930d0c924b8490688fb0faa23ba0dec0010d1e0e0430c87f301c61dec1488be903ce49343ac8ed91cb10696000828b07ea06920b7c00128320e043f9816f0379070e0008b6b09962d9a0dec10107ee170c55c413fa7ae3f6209ac0010d1e0fd41c583bf25f211da04fc65f11ed001e04f8007036502060a0813e800f020404f8007015f028c043c0850839020604f80070102070c0008081013e021c88391ec8103000404382c3000e027c0e580a3177e2db45888b7f083a11448c886cf015e214c0408b9d0a62317c0748b2b04b6384c0de88b68103000433d8c83026a192c97c8081042d072e043809f2a9242aa043c09f000e1074367808702b2070a0c6c4ef2209021e001809f000e028c5da8bbf16da06343ae919106f6021c0848b9c83872db44808b590e2e320a0dec00107ea0e2a0c6c0030146107436c86d719e6247c5da8bbf16da1d7448284512322359c02c882b1226042450f8aaf173a23dc62f837d02b627da0acd61b0001053e00081010d2e340209fca6907322e3a09ec29b0c3e3d7a030c53118be018204fc941000d01bea0d800080c3167c074401787322c12003c017000e06ca023c5271aad001e000801701ae0c54003806101ae011c146406185ea0d7c64c83af1a09011e92181ad05f1005e0528001002e001c0238bc316e211440308b5d1f8a0dd46098b2f19322f2c3b291ff1726441c0438ba10bee19ec97c82bd11124ecc04f87270cda19c2030c45123a200042288a750f06366c5978ca50dae1b648c882c30bee2c545c18049015e012c79088c5106e207c4bd404b86ae0c341574047802e011c7e2804b16d22d541ba845114c201845de8911121e116436b817480c3207409f404b802e001c09e804b00de1e0c40e80608097012c09ec0471f8a005c003813d00de00043c18c99031a291467b8a3c827b011c5a4813d0de6341209ec001008e2d245248fc5002e001c3b888671932336458d8b5f00c7304c7f88de311e623d41bb8379079622845668ddc808f005c003804716d2114403191ff1715018e7158ca517321b3c0b14047802e011c037806281ff08846644063809600040238017000e366c031806f891605648c88ca521d6490c076849d1aee172c6044063802e29243798b6b1636003442e885b284a0b32023c017000e1e0c40e804700960186245845102b247fc8c88ca514a204f2025c017149203fc5b04047800e207400b878321d62b346ac896d142e011c0de919100c2018c43140478002219c3b88cd9193208f458d8b5f21822c0402481d50a4e19ec11c8670802f02940008007008e005c5e18a7516e22e4c0258b5d1f8a0dd46098b2f19322f2c3b2837508a22af47af9191083e188479b8f7d04261052025c451172629d45e181ad17961d940258e691742243c4d58f7d140601bc4fc404b9796114453a8121162a243c4d58ca51efa012c5c180af103e11aa057c4890751005e0238017015e2da45c58b5503962ef40a78b992c6e463416a889b113a056422c8f78829f02bc00b8657029d02be0e58047015e31ec0e141cb802e001c65f81c78002219c3b881bb975a511200bc007002e2da4ab9845114c206b45de890f02b23df44928d0715e5005e00081c7008e001c3c1819b015e326400b81bb028206f4a318b6328f62d847288d5911a21c4c799810b92d64d9404840af808e001c3c181c3015e585c7f188950eca1f04921871518ba54fc19b896d032a3e6c4f7871f0b3220b200bc0010c321ffc3b888670216413c06487ab0a1a01f412a80f715ee1b3400a8343002d071e0038657035a070e00387832c2e02bc3b287c12486))))) (q (q (q (ReplayFast.packedGroup 6 0x107c2108e1d1e6e1abc159832b11ee20ac4d7821880bb2504027c0a50286013c02e81e5121901760008007003e050c3f4805d009e214c25a8ddf09de026406080a108ea123204cc00702a6007a027c01f0072050c00387e900ba1dbc0b5890f1c820264055804f0336054c22b92b1186e224c44e92e704d241a423180ca8157243c48680070072007ca78919103621fa45af8b6116362c0423186db00d627d452984ef0c7234546898231098a3c9a04cc00108921fa408c876f013212d46f5825b1f8a2224a7d8c3f015607548ab90f508ae2334134958126c505ae000801f0072050c00387e92a9a017442981531f8a05ac53a8b7117962e4c5ae845908a2216c1ba8bf9084226ac4ad900882d700046ef84b50fd21dbc492889326224b9c0cb922b0529054e3b7800e829b04041c290f082870294000801f000e1fa408c90e100fa040c0a18001121e4c342248e0f0ca6367421c41438002001c00f87e910a624bc6fb41298c3a0afa070c85b178902be0ce88b9109602bc82290b917f503062e586d312162e345c98a5116c23bec5a6885d06ea05d202ec7e90232301461884e4803f007c20d8eb71282007c01c805d0836243c720845116ce1d7c2fe405d80ba007c20d890d0db23c744878e4123222dc413e84630b390176318801f0836243478e890f1c8201745b3875f03a5017600f81cc80871264785401f803e001c0218003117210743bb8eb7108605aa021c0a5003f007c40e8039000e1ecc4a081430086078c02e40438286250400f881d0072010c53a8b7117762e0c5d08ca508a2464431288611f7203043b084f30a5241dc35484de81831b6436b882b02ee0532021c9410072007c0a18043103a001c3d980c1194a03b436786d702b2174ca7882a9172e2c842458451025103065af80e116c5010e4a0881d000e4a840218fc5000e1ecc91880c116c5050e4a0801f0072050c0c08153003e00e40a181812322207400387b3194a03b4369890b18ba122c78884c70be20cbc14e418196be2d841ec8b668287001c4a0801f103a1ecc0a18fc5044e19ec0c08a7516e22eec5978b5d23221144430805906ea3cdc4da841f065609ac16c4181986e3c1465b8acd0e0e0a743398339065e04341ea8457098d050e01c80070002229c3bb867b0ffa4be42588ea5143a153cac882ac825332dc51f8d8280bb2e4c24c805d1741048e5b98b9301c22e12060c097169d02be0008777271653a44259227208a199200fc01f0041021e1898000803f000405180390182021c00381230252214c752890f028612dc7e284490dd621b440e801f06a2103c0578ee90e0e063a00fc0011d4a1bac57796790eee081407e81c902e6060400f85b120fa30e427686c307820b44293870706d6109c18041819d4a061400a88a70aa6062414782eb11c21f920a1c0010892067c2288b5f16c22d9c2fe8b1b203e3d348b08fad0ec2462c58041298246001c0608039114e1ddc424884b217204a482287e68253001c45381f4824700040038039010e229c3bb81232cf20b74a2241238002001c3bb81ba810f000400380a3010e048c37280272c361c1c40540c1800e229c051877700724a843fa8043096e03047828707153103063fa88a70eee33fc46691d910524f1439692d50ff219cc0fb874d0d8d02be01c94ef000e1ecc2f98927124627a45a58b1915fe127c809829c812f0dd406040878002229c3bb81231dee489c33288cd0b621fd48228c388073001c01c8087283202bc0944085810a2432043c039010e106c75b40878252028c01c80870002050c094800711721ddc01c8097083a1b3c071801f2bd205ac4878449086a4434128884b10a21744131416b90a62db4485884b2b6e2d641688375083d050e0918006825300e40524123a9d2000204ecc2704f1025e00087fb0eee22e469b88290a86489a01dc00107024f5c47d40399282000430c80070fe604a401d8a9d013a214c04b8053081e243c2248143024600043f988890b8200e20a1c09d10a6001c04b8129121e115c7e287f319c22b6c9b14097813a214c00380970152050c00086190252025c01d80070fe62a7404e80a90d3a05ac42981d111120b0410280fd0dd6243c22481c9070a06220b5c85302d6050e0a1890c82d7000475280fd10ce214c25b8007102e1c8438e88e505d641f490c409d8002001c3f9803b153a04a418e809d081e37e4091c41b2322070a04ec00700760c7404b87f3015202740e8811980021dbc898409d80021a7400380a900760c7404b86190fe607443b796331bbe3e54160807d09de095408c848d013a1b3c050c63b2c810276000820501e61d6404e836311de455c091818102d60ec40e4409d814202743524119902e1c8438e9157187a005201dc0970252001c3f981c510a600ec0f3890f0892390422b890d039600043678fc5023237ac9b183510286143413489272bd24d2438388bf1c5a041c1f841e78002186434e80d5080201446ea858d0bb209d201dc001038a214c04b81291f8a001c3d9881d19c2010c7528eb3121e30dc22b93630672300c729803b170907160008097000e12d40e2841b03c2243c72088790397072c0f2c6d326fd072e0038097025206dc0e5835083c3000430c87f30d3a10040288d95283a0cfc2a181e101e645ba0e2c619000e1fcc0e241e38552) (ReplayFast.packedGroup 6 0x24347c08853063905760cd80ed0f66001c36780450836243c0d8841b00361b6c0ae8b53172e2ecc23182d50cdd05760a08a3f122601ac4b18a21009a05542488099124a32dc5949091114505565ab86fd169d03b6000800701da033e4888f81089208dc067804481db33cc00386cf008a191420d8e2f2c4e05c426c878f0f1a241436e891325962d540768b56808b00041c1804480cf001c038855d00a204840198cf302862eec5978b931cd22e845e188d1014e1d74808806b12d2319c4f789b502aa08dc202871d00cd05565dd90110eba001c209841b17963c2c3c79425235a08d4a1b4143800e050c05ac9111f02112411b8d990169050e67983c5000e1b3c2a4841b121e06c400d86db0286054e7178bb11766118c07641438006106c7178cf3000e104c3c781710f1a241432684f91226083c4f18669018604943358e5124464a2c29d412597362e64076d00d1205011611b8044806700cc00040cf819e3f9a070c0010202001c1c183f7229e2ae422480c103d501ce232928a80671fcc019807281331d7c48681b1000e104c8ce8f0109b22414035896913de26d42488cf91a0a3e4466e889d286d01ce03980978952157a038c00102021a5c42086510de21bb4285807d1d8a09440c9869480a300040a0800707060a7c038809718c2092c06b8ac30536187c028828108ce2744a87863f159a026424b82f52462249465b80b9057228a204cc00107062b0c14d861f0bf2049413d870b07450146000800707062b0c04b80d700e2100402886bb101a1a7430c8eb31b2a02646ea858d00fa138417c80b108fe17649328a730321025e00080710282001c1c18ac3012e04e4000800707062b0c14f814102860384076814d8da60282076c0010fea001c1c18ac3169a124467c92310e0e03b45c241438002001c1c18ac3028217e40928074812f00040038383158601c40a08097027329d41cc8b92812f000400383831586025c14f80e1828233cc1cc8b8917162b3451f817a8143187c05040718002001c1c1807118c2092c06b8ac302560a6c17c845501320a042338d5d0f1a2164070849724860a3409c845f04f62744a87818681c3001c0958121024a16f204cc0d7012e36541b2828c80e3000400383831586038404c812b00860004003812b08360e0c561829f00e2243c78e8f810272006c036813b97662de45cb8e5108c618748f38dfc80db000c36d890f03622d940b8853f09fe13e431c878906162d2c03688f680373c745c4801b03a504e63fa871b01db1a1c5a840718002001c095838315860a7c07686871f021b3c09b807101bd04ae000838305fe08dc4a68045808a02b42d48fec81330004003838315861004028880d012e1a7430c8d951baa163429384e1129a11fc04c81371e26289c12682cb04d204ac5dd8cd3257d04ae20d812a826f1c6c361412b812e38bc40680510d3a18642c684ef1b2a149c3c68bb128d21ef204cc001101a10040288dd51d6601f404b80fb046e026409c40e18002001c1c18ac3053e048435d80e1024a03b40214125800210043fa8ecb199600cc1f240ed8006106c4878f81036238bca39802723261e3c4828d2702e21a645be8b7b041e3d7a070c00105fe08dc57b84048183000411b80c081970004126838e81830bbc7c1877f24ba21ac5db40b58002001c11b8cb5090a12a449380150e0e019a057c4ff04e61d7463a8cd3245214ac1dc40ab916e0002050c63b00560e6204ec001016a243a04cc6e70e3a16841f8409780021fd475981e11d4a079a045c12b28fa02fc8ab8eec810f00041c08ac30d1e325c97c8283049a11dc1b082c480eb066c1cc8b8b170a2bb45b94041924e026c3858b84804f33cc74481d2803f1ffc7384007803e06cc4a080a5003e001c01380d7048201040038153004d010617a8375062a022a013c01f01ae090463080070f66092c18a8041050237a47888893004e0a6c23380871aca03b430f815f13a2543c17c809718061aac3bb82f506720cbc19a8075098e109c123830711e60fec6934087800e007c12080d70496009c14d87b3010e0bd41ba8097266e0492043c007003e090406b831504960104140802705363c446f48c61013209ec22f8e51280a036404382f91aba0552043c001003e035c13d8e51048237a41408315000e1ecc40e80871806091c1aa8fb52122131c118804908920bc41fb83c28133000444982810cae04841788055009e091c3fa83f50fb24f1c665815d0c0207c49e2404f8092141c8488eae804f000400f824101ae01047888707000e009c0d0867b0ce2153c9c582ac804f000400f824104960a047888707004e1b9422a961b05e201540278001003e1b94b0d82f1048237a417c889d062a32dc7888c61000e04ec13d8e5112f6026412380491aae360432c8fb90e0223da04cc0010fea2aec1fa8dd50139010600f80d7062a09040038041246209ec2718beb0e0e3bf202ec0010d1e1fcc30c94cd2bd2088c1a480a9026e10da020c01f01ae0c541258241000e1ecc02e829b036e117c02082f506ea40a404b4041836e09ec728824b18c2010417c84552722055202ec00702de0764078404f85ea47a40924039829a000200fc01f00ba3ada00fc00300020174003804f0146007c3b7803910a6210c25a80af16b203845b6848706ea11446528abd202e)) (q (ReplayFast.packedGroup 6 0xde401b84f101d502d64938925196e490c4508b57181607747f840af8ee21edc07d406f8cae001c2428e7d00de58b41b38d17103e077c500406f80020e0c11b912301f50136000840104b635fc037403d803a05040a7803d009a04e200fc00100661ffc06a83830ee2032414c80af2c66007c78a88ad00fa060c15b40af8002219c3b8917f019257b2026c03d003a001c019814f0282013403bc19b073204ba026c001003a03540038033007a053c3c181410cae02a40268b1f169a2e2c56684910942304c875817b1fe101360018141000e104c30f86d324d6374c8ff830f159a23440208cb71bfa3c848dd85c90b7e19048df80bb1ec501064688acd1ba647fc187861f0da649ac0038413092639f487580e6807b0004003801d0066053c06a8041014200f45d08e69178629d45978b9316ba2b7444981c717961134247811b1fe100f60008007003a010401986190d3a03543ff814f02820e0c026834f11a201dc492892711261c1c0e38817007a22243b9877511de064c0bf836306820cf422340a18ffe1dbc08c803d129a011203bc493092a12445a780518cd6042c094404d8002001c00e8383169a124467c89250e0e224c40b888911de0d4c0bf84c708923072020c71b0d1500f600087ff2c6644c492e807d031603f41c2837e8067000433f963314110076001814100a20074123824b01ae010414d803300ae119c050849705ea32dc492803d159a187c24092312a1e02e417e897c807b0a6c1408247007a091c4938707124a224c17a8281000e1a1c02686710ce6149c2a7810d017e15941ea80c1054612f417c404d800e0e74026807701f5028614d828108ce092c0a083c501422b3424080d900e21a1c13d866b24621c2c92384931ff633d2050c29b024200f622f827b13a2543c0504033803a010414d824b00a2091c06b81410066125c17a8cb7124e00f456680b10e1602a41468d590eba3fc44b5922909d100f60018247124e1c1c492889300660bd43a086190d3a0a6c6308141102e0134054827b2332028401e8d8b017213e44ab40a198c2001c367804505f235742208186809b000417a8247000e0e0c146839d1fe203047528237175a04347ad40338aba0a6c0a0800708260f1401980ff051a117c13d8d590eba32c4059897112ea4e4447b895f009a02bc0509247018633d2057c00304f60a6c630803d1b1602f427c87e312ee083c15540a1851a35644bd89c71362001c20986cf0dc215240d881ab05f20ebc267908918862232020c001003a092c02880d7000e040402080570d26017c03884972462249413d864f1126501c2a686f709de3b1462982310f6e11543c8407180020fdc0b6810d025a491c13d40418002007402880d7000e1a5c03880d1092e48c4492892704f6224c383805d25f20e7478f8616803b01440a08007003a010405a80a114ea2eec5978b8309322e4c5ae8f0b11a20e647a68045015e1bac5e18ea50eee229c5d140a1800202d4028801d0082050400380cf01be24444868f810892214c18781230eee229c03f8cb5090a10a49188b8701422e12091c141027633cc091413b81422e22091c141014201ce5c58acd00e5037e0a086d30db21b5c5288b89169a28fc566895b1056124467c899b124a07fc54040cf8002001c06780070d9e011420d890f1e3a06c400d86db01da1ecc06f8b2516a62de46d28bb308c61244682891300d623144158cb7113a278c4fa8af30c162ddc90481dd1ef64e2426640df8006001c36780450836243c00d80ed0db606c478e814102e201b429f8a3f046208d43c380df02ba05548b084910171037e38d8687026e037c36389470ce6139c2a895632c0902d6000801d0082001c08086932c3600041c186cf261a3e04236920d25c20b9c6f295470bfe0ab42758d6080bf0004372961a8083007402880b501c201045dd8b8307b22e4a020c001000e048c02093c900bd010600080e107ee001c1c18041087a371c1dd4123800203841fb800707061b4c36c86d702d229445c487b3147e20ac13e812324f604b41a5801105223ef48a140e180020fdc003838302021a4c203914f1572443418f844924ba4c3432a90850bb240840f540b580020fdc028801d000e0484070806709322e4c73480430c761b3c2a440678336001c03386cf0a92106c487801b0276000422481710a7e08c418583c301b245845ba8b7d0cd602cc6fe402780ce009c0a14067816a001a013c0070d9e152420d94731c5e243c6938026803b01440a0806702d6007409c855d02ee02a40af86d3025d05de000814102d201044868657083633cc40e8177164a2ec45a99387159a1284875849122f60f540bdc96b06f213a20bbc911061e0504566846500624a2c4b08e7d164e300c026909112490076000816b00ce1a740808001000e0e0c32786cf261a1bec37b8f8108da0b9c21f95470fe211142148d61003a16ca0b5c06700a20504003803301a203fc09c8041828205a41a28399122201045c48b8b08c6125403940ff80020fdc1c1927b1ece04b400880fe82d31b4c36b8a51163e2e240b48b8a81a30004203914f063e11bc068406780020144003807100ce05ac5978b9316ba23440b78237008a1b9c4a68175a4ba0b9c7f3416f9776106c5e58f0b02e21d7c2208d230a1105ae00380710aba03b4054815d02bf) (q (ReplayFast.packedGroup 6 0x29a45df8b59173a049c5bf401d803e214c0108005000e01d400e819f009a071408587af01b213bc5c794830c7d007e4298005000e01d41cd809b019e017c00f927d09560fb409c88c1130a474c3be95f680bf033c48f805f0136008400280c594d20e6c40e8bb516562efc5ac8b9d018a218442f80591daa1d741398a1f0f8617bc29a88a5006e0cbc19d919f1225034600380d101c1033e02f809b000a0e6c4298021000e01d45ce8bcf03861c2c058892311262614ad9801f019d017e01080050146017c5ce8b8f179e31ec33588d102833944087cbb5177e2184714409b800a001c03a818f171e043c05180210282026a087c10f000a001c03a818f171e00840a08b9d16b22f3c63d8491157a249c8c682d5124a35dc415895b1c6e428a087c005000e01d40c78b8f0736070c00e8021000a001c5ce810f0d9e1b9c4a68d7501fa03640cb410fa54e02b205dc007010301d46fc4021800e0014087802101760202087c10f03db060c0e1c0050101060e0028020825f028c03a8853073603ec1738071040217fa087c005000e01d4058818f00be41b48ed854d0d9e1bdc038812f0206060c886890d073604b40878c8703da1624285884b109a070c2d94203825a15bc3a142018efe1efa002c9410009000e001847083ff000c26e40018a2e00020fcc003045907de1ed800083eb000c5b241d783ae00020f9c8cf000107c65f9800083df429c0004105820a00020f5cc47000107a65e3800083cf454400041e5916a00020f1cbe30001078645f80008213000c08441d586b600020e8c2ad00010736651800083973b3c00041c9993200020e3c79f000107166bf8000838715a400041bb994200020dacc97000106aea52800083430b0c000419fa20e00020cecf470001066e9c58000832f452c0004195870a00020c8c72b0001063e56180008317000c3344189957600020c3cc850001061640980008307453c00041818e0600020bfd0c3000105ee6e5800082ef181400041759bae000207bc0f7000105b670d800082d74be400040ef800603ba0afcfe7000105764db8000829b000c34c413b9c26000209cc55f000104be9068000825b1a54000412398420002090cf150001047e825800082370bfc000411989ea0002087d24f0001042e917800082073b140004101886a000207fd3c7000103f692e800081eb37d400040f3a4c60002075c0031381039e001897681bf000c4bc40d58006270a067cab90001032608180008163040400040a987760002050c3b30001025e1e0800081170f0c0004077877a000203ac383000101c6236800080df11bc0004063876e000202dc3b50001015e12e800080a30954000404d84b6000201ec24d000100ce1fa8000803f0fdc000401d88020002002c001000e0e0c00e804d000a035c01e801f0fd2018c03a80b10152015caa6805a803f00f400280d7003e09640008005051a00f406b80070706007402682470282195c5668d5921d625ac4c58033092e0bd47f88c1306f2047a019c001000a001c1c1801d009a02ec00f829b007a187c343805701ae282403886c910f603647c28f02803f00040038383003a0134002803d01ae00cc30c80b1073a219c00f403d80020074003805f007a1dbc3f480a12262014201ec001000a035c0038383003a01341238c61051a00f4140806f04f616f4093810f14120bd2037c001070601340908077073900f600080d70706013401980c1073900160008007070600740268141007a001453a8b2f170601bc1cc8b93058602ec5ae8ba1024e01d45e1406f8002001401e801d000e017c0378bc30fd20464028d54d00a101be000800707060074026803d000a2e0c5978a7500de2d74139812717421a1c38d80771796509440f842f0a4e14ac33b810d07aa0f4c24783dc80ef0004087823702ea03ea037c00100be2e4c0038a090242043c5d08bcb1b2645c4a12881f03d10146037894d1bbe011449f83de800b000401e80070706007402680570282014400287e900c601d4aa6807700b700043f4876f0706013451886870fee2b8404593b901e622cc50581b51112016a03ac00100c61dbc3f4913107060404870925d0871018e00087e90ede0e0c1fb8a09286a21ec04b8a22800b0004028803d000e0e0c00e804d00ea018c05d80c9000a0d9c38594b4819300041c187712589018e0648a51163e2dcc5a68b8b0726018a064c141029902ee00086870202501c571851b1dcd01d60008051007a001c1c1801d009a05041fb867f14120b0c43d80750d9210f493d8f6700224b0411284851e6a0534a984051800200f4003801d00a21dbc3f4913100de3e546ef825500be2534a7d804507be2b2449e406f8002219c444846f031603f41c2911e80a3000401e800707060074026814100de017c0cd80bb0182001402892432a622d545cc82d5017103066ec80008177000402f819b0282001c504810f00a22494a98947f11a244ac05d80bf973202e430e80b281772284094950480a3066c24a805101732e645c58bbd0c3a32c41c84051892a124c0cd80af11a2014405acb752a0a2e6c491881f181502be5b98b8527da520463e406f8002000c003803d0706007402681410cae03d402f806f196e249444980af2d3a51fc7f7841911a244ac05a8b55177a1d040ca8dfd122620ac2518981151e) (ReplayFast.packedGroup 6 0x27e00280610136021c2e485c5293d02760038041002e018c40e8005015233cc02986cf0dae026c34781b501020bbc4358ea501fa237c3ce409b80c235641668a3f172e2bb45bc408b86120c347934061800a2cbc58a8ba100c22e0a043cacd251502063478619036a261446b860280c701d40b0823701fa057c88681ea8083001c00b8075008219ec0b58ea500f20a6403586cf2282192c00e877f11ce0bbc8bf80632a8d01e600380752082041477881d080d7005c002840f000e01d4486891110a611240f48e852a8e4434080404180ea058411b80fd1e56057c30a82e70aed00760dd81b500fa0b9c6434017803a005c0518041083602144a080168083005c051881d008200ae30f86d3000e104c488863b08ca118c01591fd121a1724035895b13de264c8df84d501a5010600e801712822e3a00bc0171c5e106c00e829f00f201044878cf31f0202040d886db08c6021c00fce69003e2eea043c0170836007403c8041121e0a7c679808108c63e0436d8e2f02a604940be8e51017101e600b8e2f0836007414f890d19e6243cb358081036205c40538905003f1e3c00f88f68083005c20d801d053e00140038075006600449538015121e11246798f8101021b3c369872d0d861b1c2d58107032600f40454017803a0a7c002804119e6005c5888b9d171e18747cd80870da61b6c03c8b59022e39b4516809b121e118c489882b13462a8c01b8a8d0a6a2ec204dc141179d021e5c78f9b0c3a33cc4868bcf1ca232c40874079800e032c01986cf037e1c1c0568fa5094e0a1c7304017803a0104679881d053e001c040812b000a33cc0038413091a1b4c8fe91ff0152005c46884630c76243406e85c90fba3c84035895b001658ac8ba89ef13261f5c2f680788083207400e8005000e104c0438b11171e33cc04d809d0da6187c8fe91ff121a41e494680dd08c62f3c2e4806b12b601043ee89ef132632dc91c409d810e001c03a809d121e243422486cf0c2a0bb438d820103aa06fa04ec12f000d026e002808719e62c4400e8b8f000e01d40198011254e00542ef809b0da6187c486928d179e2b34087409b80664a9c30a86cf025e2432043c657103a007414f8039010e33cc04086d30c3e47fc486830f073247f483c88d101ba17247908265122627448ba878509f208544f1837720ba1f0c5aa40878072007414f800700ea00cc679808123fa47fc06c844900ed02065c98b8902fa2e2a03cc59b0649016e36c86d70f1e24140a6820f041a23dc31286ad0aad007603c801d00b60a7c4a08bb501021d745df40818146243436c86d70f1e24140a6820f158223da03cc01d00b60a7c0038075010238bc043803300f202745da40879c5e18c44868cf3121e06c4b3584d9120a1e3c0a6820b041e23dc0e986250b5e2e8203cc0811c5e007402d800700ea00cc08c8079013a51cc5dd4081814a207400e805b053e00e4040890d0dae1b640548cf3121e033c2318bbb17422d74489875d0c4a268ca994081800e046c02d807500664c34487844900ee03240f18ea500fa143c2d390b0803b016c00e8081000a001c011890d0d9e1c9433d89412282147c98c4081800e01d447d877d035643f4486401d80b600740408e2f013e2ed2040c01d176a001c02d80b1121a1b3c48781b119e618c414f80870dae0202043c90f08921b3c0038657053e01d430a809b1e560bb43ad936d10a2075436081be803b016c00e8e2f010e034404fc67b013d03467178bbb176651a411f409f921a1b3c87140879c5e195c02d8631053e021c4868cf301362ec495e842b1765026e48781b10f1e241426c814d12b618bc10788f6810f001c717805b00ea00cc953872d013a4af45d994690069007602d829f000e007448686d70db2243c0438bb1177643ac5668d5926ed021e48686d90dae1b3c040c18d03e9016e20d881d000a016c48f80a312822c445348bbf176a21843ae8081173a189447b8c5f0b3e016450f815b010e2d6408b837706f20ba440a408792822e745df8007000a00cc93e813504d254ba040c007000a01d408488fb0efa06ac2a68c8321fe04b202dc29f0102026c20d881d053e0014679805b0152021c0678b5d17422c546e681170c4a1c24386809f0cce0ddc1bc82f2819f05f401040a997320aa45e140878136016c1e28cf30836001c08d881d0c620a7c0028413010e2e845dd8b150c4a218442f875d00b2317c2cf88f7143e0a5c0ad8abd0062244c0fc897b13b6140c2988738810f00cc14f817d172e2bb45bc8079a61a021a02dc0070836046c03a80a900f2033c488844900b5033e03c841b10a61b3c33d84770376192c8429264815301f4064854c80b719ec2a681650152001c03a805b03d502c603a8033019638144f6877d03d20fb40d587ea8137106c14f803901032efc5da8bcf14d205f201cc12b000d007603a811b02c208dc07e807d1e560922002c0050366060c0e1801d121a1b3c0ac4021972e1c2c6d2401d90a6060c00e8021000a001c5ce81c300722d642bd8bcf00be02041cd405f80ea1ddc45c8985039900e60038075031e0684068401d83da007400380b10d26017c48686cf0072195428d80fc80bf1a4c058801d000a001c03a890d0d9e1954277890f0892072c11887951769007e107814c803b07b400e801f0342053c01080051656)))) (q (q (ReplayFast.packedGroup 6 0x7413d86250e1648c4b08924711ee030c06a8a2b156608d42dd8452803b035c125867b02d601e417a849719f209cc7f88707298a334a00dc9410052035c003811b261a006c13d80650e16591c071401b800e046c986894101ae08a433d84970c9605ac4928ea51126261400e40178036028c00b80250056106c0424017800e006c00b8025004e008c0028075005e0a7c207817711f500be0128bb5000e01d400b801b004a009c20d890d0d9e00bc05183fd00b500be0fb9140804f028c03a877700be22e40e684fd1e5a05fc25786ca804b250400dc01b01490086019800f1c0a05b437680fc8003001c0028027033605d401d8c5902621de407e8000803700ac20d8021121e3c747c081b100361b5c369846317262e3400fc27d1055006e015841b0042243c7c081b11e3a007c00d86db08c6231441589f3135e279c018803d008600fc0028025005e3c048d68f910cb900f6018802b0836001400b80211e3a3e04487801b0db606c40038413003e118c4158053007a2cbc5dd8ba117963c2c734816f2052369c277820f01be28d40618aca807b106c48784631f021b6c0d88f1d002e00f401fcbb30dfa2e5a01ec55d121e118c41589e7118a27840028053000e11243d98171007a1d7c780809909de13e40aa8a35058e151c1e4403d800a2c3c5948b9b025219ac2498355124a13348488147029227ec91140318056106c002801700423c747c0890f00361b6c0d8801f08c620ac4d788c513e61b3c0db81370086163c0178b0b164a2ecc5bc8a530c724eac68981cf0982221a017c005000e104c29f80250ebe20cc61a820d1a5d00965878b29028a2df200fc02b0836005c010890f1f0206c43678f1d000e0a7c00d801f00860094017806d08c605545d98b971a0a2274094402f8066019a012c7f50e3604dc4a3963d22ae20a4513401f8056005c0108f810836243c14f801b0db606c42ae81b7034a118c012802f17762f2c3af801e805f106c4878f8103623c7436d84631226268c415800502aa124465b802f16162ecc06d8522805f001404c8a8d1f310086015841b002e1ecc002802f121a3c7448781b100621b5c010805508c620ac01e8b2f17762c545c18ba117963c2c3128da709e640a411a83b917fa00fa02ac0210056106c017890d00621b5c48781b108923c743678017000e01d433d864b09de3c2c01c81010462118c3ca882b04fa2eca01cd141033a19ec0b587fd000a001c2588a1d20f60054103854f1f7a51d425381d119e23962010c0310056106c002802f121e112448686cf00a6005c00380750d1e0f44133833f09de06f47858101247a0082018c02b08360014017890f089224343678017000e01d4007840f03ee01da007c00f033606743bc819314f100be015841b002e1ecc002829f0fea00bc01880550072243c2248f1d1f02062436c86d708c620ac01e8bbb162a2d745d0805b0b3e055a01ec27d05522e6a01cc7f50cf651940b581d102ca0a1441488dd059100c60038075121a1b3c071890f007a0a143bd8449012e32240648476805f005c00381d9004d00ae00380751822005a014c0070072018a013c07502ea07dc0cd87790326080a00bc0270146005c0038075005200ac20d8e2f004652bc48684490da62e3c08082310f1e2ed2015c029004e028c40e802f00562e3a017c029000e009c00b800500ea00bc486890f0d9e11240188059046244347e5843f00d62d4c2428b0b164a2ec45cb8273240d01ae6248bbe80b301d40f5403180ea23ec8a0877d035500be0148bb5002e009c017800519e6207401480070146247c029807508262cac4308bbf0eba016450f80c5173a0f14255862518be3bc447b815b0062062c06180b70cce39d429394570b0203f2018d089046a3ed4452402f800e001403a88fb02121df43bf8c83081e047a014c941004f00bc20d8e2f004e2ed4a57890d036233cc482878d09b220ac4f38bcf2972590c0188f91186a2f12013c02f0836005c013802900e22432014c027005e38bc20d8017000a001c03a84130c620344486890f0f1e1b5c36c844908c608c4014882b1226025c3c689db01b200c45978bc3162a2f2c11a9425155e069c326800901864eac2814031810e09f45de4027805e38bc20d8017000a01ac486890f08c606c46798031004e2e4c5978bc3162a06645e58e6917421b6ca12863918ce23142b8897a804f00c400b806b01da050c2ae8026806300bc20d806b000a00c448686cf121e38bc38d81a90036349c5be8419006901ae0178e2f083618c4486890f19e6074c018ce2f08362ec45dd8bb328d203e473b402f814a207400b8005005e01ac022848d006200ac5288b0517122e2c58f8b8520ce01c40e04031800a005c5c98b2f177629d45e18b1517421b4c6c58d750eba140427c80e501ba0ee43c786371b5a317c018897a808b001c020c237008a01044a6406b805e207400b8cf300d601c44868911061e00ac5c98073171101c60b493be80d7001c11b80fb008301c4173815e805f001c40e8005002e014c679804100c602a4017840f00d61b3c36b809b010221ac0ae402f800e010400b8063103a00140548cf300a601d404e890d1222214c187844908ca027c3478081261a0b9c2ff8661088a1d6c3be877f03d206144558173019a08c442686510b1e13bc35b8791005d) (ReplayFast.packedGroup 6 0x511c3b9848303263f7c07b8889001e07940508018801f06440f88d1d07bd0036002800700ea06b402091ff089239bc0f040038002001400380750006003c0068b8b172629445c2969d29022e3400a80af1ab21f046b18fe31ca24184a9f87ff032209a4293861912da014c58f858713de1f8c2868d4b016e0b443ba8051045d00360078003000200140038011001a103c00b801d003629d45e18b15165e2f2c5ae942504e624c421780830455006e000800706ce1c1c385930d003500765cc95052979006e0ba94470ee6289a006c007000200440078003000a0f1401380210bee006ca789261159a00345938bbd17322dec741852d00920092006cd592c6a007444a800c804f001c0008011001e000c0028bc3162a2cbc5e58ba1189e17dc5c18531129603a2010c3c5000e0004008800f000600142fb801b00422c9c5de8b9916f63a0c7288049004a226c3898922804b0014a78808f12d625c44d6898304fe009455e80ef1efa13144874025897e130c4888151035e03ba010c00708263564b1a801d1cee1d943e08d6324862254383900d04da125454f8035016a26c44e2885d0a6a0b5c6a5401d96fa2e6c024853103b606e200dcb0d161e2c1ca388b02801f000c0008005000e003c00a8011081e005c33d816b00d1005e03d805701e500565c983932a610046026880103e63ffc44480c90205003e0018001000e003c5c58b932d3a520449187bd0e0e0e32007c001000a001c2fb867b001d00366ac871f0019003e0b58163111201a437b8057020649a40f740038002000c007877110ce00140038b8b17262c145c28d591fc60044020400f800600043b88867039220743c18005000e3364a78804124c202a403090eb159a35644b58983001e00445908b75009203a40778015124a130448789110116023200ac0151ab21eec4908f9d2256131416686d71221005649189270f76130c7ce4011800e104c8309231248e18943858893022240d4559400f800a2c1c5768b02800700040e4800529e2000c5c58b93160a2c7c6ac81ad169a555c1c9874119f245ec7f88707225a23cc1bc810d02260f2c2938ddd0cee1a0c5b940038002219c0e48005000e461c2078299024219ec0b5817b0156015c0344001802e06cc4a080170366005c125800105360014178801105f235746308003048e1104007882b01ca005430f801a801f003c00e801701ae000414d801105f23a0c1258af312e2248c49287130baa125c13d968105010056002800300a6005c123801d00221154000829b05e2092c00380751fba07f4072804902960a0408687f3036e186413d845f002a4664a878353054e121424b84ef0f1e28d4429921b07e5003e00b8003048e007400282f101ae2b3424a8e51124a249c13d804f036e0a02001c01d002e035c000829b000a0bc400882f91d06092c6ae845518c2001c209829f001e32dc49383ff000625c44dc882b03fa0e5a001cc6103f60774ac38002803b005c06b800105360014178801105f23a0c1258d5d08aa31840038413051a0c0c1d787c1201a39dc9218a9f03be26c400e844121122a5c1988a9301ca223461686a90c79007600b80010022115406b828d201a0be47418e772486077c04789ad06062a7c4e28d470f820ebc08e813d1259004600b80110365006e36a863c802b07f48cb84ce8023207400b80010536001417880d70496318400380410c3e0eb400882a9051a09ec3bb88a719c20a04233950f002a091c6ff8a530a4e27cc3f3802d1189005600b80010536001c020861f00220a3440e80d7055209ec67084672a1e092c14089d1159a318414f800f2542300c17a82b92301004600b800105360014178824b000e01041d6861f01ae2b3440e8c6108261d7466b900d0806023c4b6897512f623dc50789ad13ca27bc00d827b0022091c26b801501d6254c24884f90d7a219495540158c3e002405e80c3018e166c31e848102961ae436786830c320222008c0070082207414f80110029006e003841324620b7c9234015875a318417a849706ee12ec35e86d503fd004614f800700ea0f1401992a701960474008899919a622b400a85270c2219e430385ad0265000600b81b31282001400b82f1000200743d9801b05f2092c00380750826035c5668021048e009413d86250e1648c46e68f3b1d2240a465889e92352121424b810d018625b416d83f301d6279429d8269046a15742904025802e006c17c800101ae0014178801d0042091c566867b004a0bd424b805d1a0a33e465b8281113a1c1c0238670804b1ff433d8007027e12c401c9157002a4c3414984a713d5008606b87f5001e48c4492827b09ee224c466834910520742007c48501fe125a000c01d002e006c17c800505e2318400380a30002035c13d8e510042091c372800f05ea125c0788d05022e1d048238cb7050222741bc90f71e9d0086002801705e2007400d800104f6028c06b87b305f23184003829f00420bd424b8d05022e411c1ea81d9113a0ddc1bc828121ee256200ec01b003a250400b80d7075e248c383870b04f613dc7458302803b005c146801b08aa0be412580070826028c06b83af1a0a248c5198cd70606403492181df0845006e0038075182200a400b894101ae2074125800505e2001c209828d0eba335c8068acd12f625ac4e2801b048e)) (q (ReplayFast.packedGroup 5 0x4002800700ea1dc44a080090016078406481a300fa015c02c400b80ea12ac73a81cc801303f403781a28007002c00181b3000a000c17880110536002417a828d01ae3184000800700ea125c6ac8d4719f200644928cb712ea25ec17c88930ee2342c0e4807f130a091c3a08c131fe244b44798379006e04341e58a1109a24a02004c0030366000c14680d70002004414d800505e235641e28007082606b417c83af0eca1f046b19243201a1254047896d12ea26b44f2800f0c3e41847af821501ce047400480dd01864eac29c400f8006035c000801105360014178828d035a0be492184951ab21d94806808f135a39dc6b18a9f138a149c3e083af078a3184003800f125a09ec22f85bd053e42243ff861900260f3406e8f848023000405d80a50006035c0008005000e004400a840f073a0a340038011048e0bd413980050ee2342c14c8cd90242148411880ab0301005600a8003051a035c000801705f20ebc3b285f705022bb413d87bd02f2248a00bc1ad0001005600380010022000c06b8015008a0e7200ac0070002004400180d7008210ec2fb85bc801702ec0004003800202ec0528001000a000c318800b069e003400a801717862c545e58ba11cd22d7400c844c802f0d3c3188017017e0d3c00e8b9b16ae58b48238117124a20543dd83d4802b0034001800500160d3c3188001002a2f0c58a8bcb174239a44688c4f0042006c6d6801e8043509441b8b2f0892079a00fc007000a2c54000807503f6045404985710992488c8b880d90892149c5c1813b032a025c3ff861903ae0f342868192802b0d3c3188015017e007674188d10eca490c8068495003500564688005069e18c40008783161e2ef45cd8d591fc618748c680b3057e25c4231809113ae243c6bb8485002a2ca4045804b0292051c31f92230a6a141200ac005000e01d4026803301ea0fb2006c0010182001a005c00300020014006801514ea2f0c58a8bcb0eca23440058b5d113248a400c801b112e1ef473c85e70a66466c416401b92e225ec7be890d121e1b6c4134019800a001c03a81fb091e086c00c84c88017000c000800d002a001458a88d117962f0c3b2863114ea195c0038413078a003c369861f23fa24340918f5f01ba3df40b3803301ce277c597800b041e58ac10a93a920b9005632b8631000200140038075002a003c1b3870711a2005ca78801d1d06007c73e801b16a9007e3b28895012900760028017000e01d45de962d16ae356400dceaf1a0e086c00cc44901b2078200bc005161a2c3c6a38afe802b00043c186d30c3e47fc6e9926b061e234483c85c9003e3c82007c0751c0a) (q (ReplayFast.packedGroup 1 0x340058023000a48d4224800100ea078406c91fd171d002e4a080028013001c001800900460014003800100ea23ec0e381870ca647340f040098006) (ReplayFast.packedGroup 0 0x1c03a80011bf2000c00581b28007001c00180a30012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2432700 : (runProg 6 (evenMask 217) (s2432700,get4 s2432700 0) p2432700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h48 h52 h56 h58 h59 h61 h105 h112 h122 h123 h125 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2432700 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2686,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 Z769 112),Z3749,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1415,(R u71 Z2002 71)⟩,⟨⟨(R u7 Z286 7),Z2794,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z925,Z3944,Z925,Z925⟩,(R Z1531 u96 96),Z2253⟩,⟨⟨Z463,(R u128 Z3096 128),Z463,Z463⟩,⟨(R u6 Z1065 6),Z4018,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1710,Z2372⟩,⟨⟨Z607,Z3415,Z607,Z607⟩,⟨(R u121 Z1246 121),Z4111,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1841,Z2537⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2703,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z826 65),Z3825,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2072 57)⟩,⟨⟨(R u71 Z313 71),Z2824,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z952,Z3962,Z952,Z952⟩,Z1552,Z2269⟩,⟨⟨Z500,Z3231,Z500,Z500⟩,⟨(R u70 Z1102 70),Z4038,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1743,(R u112 Z2412 112)⟩,⟨⟨(R u6 Z635 6),Z3489,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R (R Z1292 u28 28) u58 58) u154 154),Z4131,(R (R (R Z1292 u28 28) u58 58) u154 154),(R (R (R Z1292 u28 28) u58 58) u154 154)⟩,Z1880,Z2579⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2738,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z863,Z3907,Z863,Z863⟩,(R Z1477 u125 125),(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u1 Z379 1),Z2847,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z993,Z3982,Z993,Z993⟩,(R u32 Z1590 32),Z2317⟩,⟨⟨Z527,(R u128 (R u112 Z3298 112) 128),Z527,Z527⟩,⟨(R u71 Z1144 71),Z4058,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1774,(R u112 Z2465 112)⟩,⟨⟨(R u70 Z674 70),Z3553,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1320 u122 122),Z4156,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1918 6),(R (R Z2617 u52 52) u179 179)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2771,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z894,Z3927,Z894,Z894⟩,(R u32 Z1494 32),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨Z431,Z2898,Z431,Z431⟩,⟨Z1034,Z4002,Z1034,Z1034⟩,(R u65 Z1670 65),(R Z2353 u48 48)⟩,⟨⟨Z567,Z3352,Z567,Z567⟩,⟨Z1202,Z4079,Z1202,Z1202⟩,Z1806,(R u57 Z2496 57)⟩,⟨⟨(R Z709 u143 143),Z3644,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1356,(R u7 Z1965 7),Z2643⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z792,Z3754,Z792,Z792⟩,(R Z1422 u96 96),Z2011⟩,⟨⟨(R u7 Z294 7),Z2801,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z931,Z3948,Z931,Z931⟩,(R u32 Z1537 32),Z2257⟩,⟨⟨Z472,Z3158,Z472,Z472⟩,⟨(R u6 Z1073 6),Z4023,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1720,Z2393⟩,⟨⟨Z613,Z3425,Z613,Z613⟩,⟨(R u121 Z1255 121),Z4116,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1849,Z2551⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2712,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z834 65),Z3895,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1455,(R u57 Z2080 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2834,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z3968,(R (R (R Z973 u28 28) u52 52) u148 148),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,Z1572,Z2278⟩,⟨⟨Z506,(R (R (R Z3236 u59 59) u64 64) u191 191),Z506,Z506⟩,⟨(R u7 Z1113 7),Z4043,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,(R u112 Z2416 112)⟩,⟨⟨(R u6 Z647 6),Z3500,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1296,(R Z4136 u56 56),Z1296,Z1296⟩,Z1886,(R Z2588 u122 122)⟩⟩,⟨⟨⟨Z161,(R Z2747 u125 125),Z161,Z161⟩,⟨Z871,Z3911,Z871,Z871⟩,Z1481,Z2161⟩,⟨⟨(R Z391 u137 137),Z2854,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1000,Z3986,Z1000,Z1000⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),(R Z2326 u125 125)⟩,⟨⟨Z538,(R u128 (R Z3312 u96 96) 128),Z538,Z538⟩,⟨(R u71 Z1152 71),Z4063,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1780,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z682,Z3560,Z682,Z682⟩,⟨Z1334,Z4160,Z1334,Z1334⟩,(R u6 Z1924 6),Z2621⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2781,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z898,(R Z3931 u56 56),Z898,Z898⟩,Z1500,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨Z440,(R u128 Z2903 128),Z440,Z440⟩,⟨Z1041,Z4006,Z1041,Z1041⟩,(R u65 Z1682 65),(R u112 Z2358 112)⟩,⟨⟨Z575,Z3375,Z575,Z575⟩,⟨(R Z1215 u96 96),Z4084,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z721 71),Z3663,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1369,(R u7 Z1973 7),Z2674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z802 1),Z3811,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1427 u96 96),(R u112 Z2045 112)⟩,⟨⟨(R u71 Z301 71),Z2805,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z939,Z3952,Z939,Z939⟩,(R u32 Z1541 32),(R u112 Z2261 112)⟩,⟨⟨Z478,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z478,Z478⟩,⟨(R u70 Z1086 70),(R Z4028 u56 56),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1725,Z2398⟩,⟨⟨Z622,Z3445,Z622,Z622⟩,⟨(R u121 Z1261 121),Z4121,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1857,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2724 u61 61) u181 181),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z845,Z3899,Z845,Z845⟩,Z1460,Z2117⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2838,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z979,(R Z3972 u56 56),Z979,Z979⟩,Z1578,Z2289⟩,⟨⟨Z513,(R u128 Z3247 128),Z513,Z513⟩,⟨(R u7 Z1122 7),Z4048,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,Z2421⟩,⟨⟨(R u6 Z653 6),Z3519,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1306,Z4147,Z1306,Z1306⟩,Z1895,(R Z2593 u122 122)⟩⟩,⟨⟨⟨Z187,(R Z2752 u125 125),Z187,Z187⟩,⟨Z876,Z3917,Z876,Z876⟩,(R u32 Z1485 32),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u65 Z405 65),Z2858,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1004,Z3992,Z1004,Z1004⟩,Z1640,Z2334⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3320,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,⟨Z1158,Z4068,Z1158,Z1158⟩,Z1789,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u7 Z694 7),Z3603,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R (R Z1345 u28 28) u59 59) u155 155),Z4165,(R (R (R Z1345 u28 28) u59 59) u155 155),(R (R (R Z1345 u28 28) u59 59) u155 155)⟩,(R u70 Z1941 70),Z2627⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2785,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z905,Z3935,Z905,Z905⟩,Z1514,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z448,(R u57 Z2926 57),Z448,Z448⟩,⟨(R Z1051 u69 69),Z4010,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1695,Z2362⟩,⟨⟨Z579,Z3382,Z579,Z579⟩,⟨(R u57 Z1225 57),Z4089,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1830,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z729 71),Z3689,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1373 u123 123),(R u7 Z1978 7),Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2698,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z811 1),Z3818,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1439,(R u112 Z2054 112)⟩,⟨⟨(R u71 Z309 71),Z2819,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z948,Z3958,Z948,Z948⟩,Z1546,Z2265⟩,⟨⟨Z490,(R u128 Z3199 128),Z490,Z490⟩,⟨(R u70 Z1095 70),Z4033,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1733,(R Z2406 u48 48)⟩,⟨⟨(R Z630 u69 69),Z3471,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1275,Z4126,Z1275,Z1275⟩,(R Z1874 u5 5),Z2570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2729,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z854,Z3903,Z854,Z854⟩,Z1468,Z2135⟩,⟨⟨(R u1 Z370 1),Z2843,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z985,Z3978,Z985,Z985⟩,(R Z1583 u96 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z522,(R u128 Z3292 128),Z522,Z522⟩,⟨(R u7 Z1129 7),Z4053,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1768,Z2427⟩,⟨⟨(R u70 Z667 70),Z3545,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1316,Z4151,Z1316,Z1316⟩,Z1905,Z2610⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2760,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z884,Z3921,Z884,Z884⟩,Z1490,Z2181⟩,⟨⟨Z421,Z2892,Z421,Z421⟩,⟨(R Z1027 u5 5),Z3996,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1650 1),Z2339⟩,⟨⟨Z561,Z3325,Z561,Z561⟩,⟨(R Z1186 u56 56),(R Z4073 u56 56),(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1797,(R u112 Z2483 112)⟩,⟨⟨(R u7 Z701 7),Z3633,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1349,(R u70 Z1950 70),Z2636⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2790,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z916,Z3940,Z916,Z916⟩,Z1526,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z454,(R u121 Z2943 121),Z454,Z454⟩,⟨(R Z1056 u69 69),Z4014,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1701,(R u112 Z2367 112)⟩,⟨⟨Z599,Z3388,Z599,Z599⟩,⟨(R u57 Z1232 57),Z4106,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1834,(R u121 Z2528 121)⟩,⟨⟨Z739,Z3742,Z739,Z739⟩,Z1405,(R u71 Z1994 71),Z2682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2687,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 Z772 112),Z3750,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1416,(R u71 Z2003 71)⟩,⟨⟨(R u7 Z287 7),Z2796,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z926,Z3945,Z926,Z926⟩,(R Z1533 u96 96),(R u112 Z2254 112)⟩,⟨⟨Z466,(R u128 Z3097 128),Z466,Z466⟩,⟨(R u6 Z1067 6),Z4020,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1715,Z2374⟩,⟨⟨Z609,Z3417,Z609,Z609⟩,⟨(R u121 Z1249 121),Z4112,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1846,Z2541⟩⟩,⟨⟨⟨Z35,Z2704,Z35,Z35⟩,⟨(R u65 Z828 65),Z3854,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2074 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2829 u56 56),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z954,Z3965,Z954,Z954⟩,Z1553,Z2273⟩,⟨⟨Z501,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z501,Z501⟩,⟨(R u70 Z1103 70),Z4039,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1744,(R u112 Z2413 112)⟩,⟨⟨(R u6 Z638 6),Z3491,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R (R Z1293 u28 28) u58 58) u154 154),Z4133,(R (R (R Z1293 u28 28) u58 58) u154 154),(R (R (R Z1293 u28 28) u58 58) u154 154)⟩,Z1881,Z2580⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2739,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z866,Z3908,Z866,Z866⟩,(R Z1478 u125 125),(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z382 1),Z2849,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z995,Z3983,Z995,Z995⟩,(R u32 Z1595 32),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z528,(R u128 (R u112 Z3302 112) 128),Z528,Z528⟩,⟨(R u71 Z1146 71),(R Z4059 u56 56),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1775,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨(R u70 Z676 70),Z3555,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1321 u122 122),Z4157,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1920 6),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2776 u56 56),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z895,Z3928,Z895,Z895⟩,(R u32 Z1496 32),(R (R Z2192 u44 44) u171 171)⟩,⟨⟨Z433,(R u128 Z2899 128),Z433,Z433⟩,⟨Z1035,Z4003,Z1035,Z1035⟩,(R u65 Z1673 65),(R Z2355 u48 48)⟩,⟨⟨Z568,Z3353,Z568,Z568⟩,⟨(R Z1210 u96 96),Z4080,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z714 71),Z3645,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1359,(R u7 Z1967 7),(R Z2644 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z795 1),Z3756,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1423 u96 96),(R (R Z2035 u48 48) u56 56)⟩,⟨⟨(R u7 Z295 7),Z2802,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z933,Z3949,Z933,Z933⟩,(R u32 Z1538 32),Z2258⟩,⟨⟨Z473,Z3178,Z473,Z473⟩,⟨(R u6 Z1074 6),Z4025,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1721,Z2394⟩,⟨⟨Z616,Z3427,Z616,Z616⟩,⟨(R u121 Z1257 121),Z4117,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1850,Z2560⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2713,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z835 65),Z3896,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1456,(R u57 Z2081 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2835,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z3969,(R (R (R Z975 u28 28) u52 52) u148 148),(R (R (R Z975 u28 28) u52 52) u148 148)⟩,Z1573,Z2280⟩,⟨⟨Z507,(R (R (R Z3237 u59 59) u61 61) u191 191),Z507,Z507⟩,⟨(R u7 Z1116 7),(R Z4044 u56 56),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,(R u112 Z2418 112)⟩,⟨⟨(R u6 Z648 6),Z3501,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1298,Z4137,Z1298,Z1298⟩,Z1889,(R Z2589 u122 122)⟩⟩,⟨⟨⟨Z162,(R Z2748 u125 125),Z162,Z162⟩,⟨Z872,Z3912,Z872,Z872⟩,(R u32 Z1482 32),(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u65 Z396 65),Z2855,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1001,Z3987,Z1001,Z1001⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3317,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,⟨(R u71 Z1153 71),Z4065,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1783,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z686,Z3561,Z686,Z686⟩,⟨Z1336,Z4161,Z1336,Z1336⟩,(R u6 Z1925 6),Z2623⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2782,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z900,(R Z3932 u56 56),Z900,Z900⟩,Z1506,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨Z442,Z2904,Z442,Z442⟩,⟨Z1043,(R Z4007 u56 56),Z1043,Z1043⟩,(R u65 Z1685 65),(R u112 Z2359 112)⟩,⟨⟨Z576,Z3376,Z576,Z576⟩,⟨Z1216,Z4085,Z1216,Z1216⟩,Z1826,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z723 71),Z3665,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1370 u123 123),(R u7 Z1974 7),Z2675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2695,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z804 1),Z3813,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1428,(R u112 Z2048 112)⟩,⟨⟨(R u71 Z302 71),Z2806,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z942,Z3955,Z942,Z942⟩,(R u32 Z1543 32),(R u112 Z2262 112)⟩,⟨⟨Z480,(R (R (R Z3183 u58 58) u61 61) u190 190),Z480,Z480⟩,⟨(R u70 Z1089 70),Z4030,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1727,Z2399⟩,⟨⟨Z625,Z3446,Z625,Z625⟩,⟨Z1263,Z4122,Z1263,Z1263⟩,Z1860,(R (R Z2566 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2725 u61 61) u181 181),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z847,Z3900,Z847,Z847⟩,Z1462,Z2122⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2839,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z980,Z3975,Z980,Z980⟩,Z1579,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z516,Z3257,Z516,Z516⟩,⟨(R u7 Z1124 7),Z4049,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1758,Z2422⟩,⟨⟨(R Z656 u142 142),Z3522,(R Z656 u142 142),(R Z656 u142 142)⟩,⟨Z1307,Z4148,Z1307,Z1307⟩,(R Z1900 u69 69),Z2594⟩⟩,⟨⟨⟨Z188,Z2753,Z188,Z188⟩,⟨Z878,Z3918,Z878,Z878⟩,Z1486,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u65 Z408 65),(R u128 Z2887 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1019,Z3993,Z1019,Z1019⟩,(R u1 Z1644 1),Z2335⟩,⟨⟨Z554,Z3321,Z554,Z554⟩,⟨Z1163,Z4070,Z1163,Z1163⟩,Z1794,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨(R u7 Z695 7),Z3611,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R (R Z1346 u28 28) u59 59) u155 155),Z4167,(R (R (R Z1346 u28 28) u59 59) u155 155),(R (R (R Z1346 u28 28) u59 59) u155 155)⟩,(R u70 Z1944 70),Z2630⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2786,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z907,Z3936,Z907,Z907⟩,Z1516,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z450,(R u57 Z2927 57),Z450,Z450⟩,⟨(R Z1053 u69 69),Z4011,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,Z2363⟩,⟨⟨Z580,Z3384,Z580,Z580⟩,⟨(R u57 Z1226 57),Z4102,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1831,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z730 71),Z3690,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1374 u123 123),(R u71 Z1988 71),Z2679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2699,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z814 u145 145),Z3820,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1440,Z2060⟩,⟨⟨(R u71 Z310 71),Z2820,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z949,Z3959,Z949,Z949⟩,Z1547,(R u112 Z2266 112)⟩,⟨⟨Z493,(R u128 Z3200 128),Z493,Z493⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,(R u112 Z2409 112)⟩,⟨⟨(R Z631 u69 69),Z3472,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1277,Z4127,Z1277,Z1277⟩,(R Z1875 u5 5),Z2571⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2730,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z856,Z3904,Z856,Z856⟩,Z1471,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z373 1),Z2844,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z986,Z3979,Z986,Z986⟩,(R Z1584 u96 96),Z2304⟩,⟨⟨Z524,(R u128 (R u112 Z3293 112) 128),Z524,Z524⟩,⟨(R u7 Z1130 7),Z4054,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1769,Z2434⟩,⟨⟨(R u70 Z668 70),Z3546,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1317 u122 122),Z4152,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1912 6),Z2613⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2761,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z886,Z3922,Z886,Z886⟩,Z1491,Z2183⟩,⟨⟨Z424,(R u128 Z2893 128),Z424,Z424⟩,⟨(R Z1028 u5 5),Z3997,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1653 1),Z2346⟩,⟨⟨Z563,Z3327,Z563,Z563⟩,⟨Z1190,Z4075,Z1190,Z1190⟩,Z1798,Z2488⟩,⟨⟨(R u7 Z703 7),Z3635,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1351,(R u70 Z1951 70),Z2639⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2791,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z919,Z3941,Z919,Z919⟩,(R Z1528 u96 96),(R u112 Z2250 112)⟩,⟨⟨Z457,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z457,Z457⟩,⟨Z1057,Z4015,Z1057,Z1057⟩,Z1704,(R u112 Z2368 112)⟩,⟨⟨(R Z601 u5 5),Z3390,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z4107,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1835,(R u121 Z2529 121)⟩,⟨⟨(R u32 Z745 32),Z3743,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1409,(R u71 Z1997 71),Z2683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2688,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u112 Z778 112),Z3752,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1417,(R u71 Z2004 71)⟩,⟨⟨(R u7 Z292 7),Z2797,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z928,Z3946,Z928,Z928⟩,Z1534,(R u112 Z2255 112)⟩,⟨⟨Z468,Z3098,Z468,Z468⟩,⟨(R u6 Z1069 6),Z4021,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1716,Z2380⟩,⟨⟨Z610,Z3422,Z610,Z610⟩,⟨(R u121 Z1251 121),Z4113,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1847,Z2547⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2706,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2076 57)⟩,⟨⟨Z315,(R Z2830 u56 56),Z315,Z315⟩,⟨Z957,Z3966,Z957,Z957⟩,Z1560,Z2276⟩,⟨⟨Z503,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z503,Z503⟩,⟨Z1105,Z4041,Z1105,Z1105⟩,Z1745,(R u112 Z2414 112)⟩,⟨⟨(R u6 Z642 6),Z3495,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4134,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1883,Z2583⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2742,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z868,Z3909,Z868,Z868⟩,(R Z1479 u125 125),Z2154⟩,⟨⟨(R u1 Z383 1),Z2850,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z998,Z3984,Z998,Z998⟩,(R u32 Z1601 32),(R Z2324 u105 105)⟩,⟨⟨Z529,(R u128 (R u112 Z3304 112) 128),Z529,Z529⟩,⟨(R u71 Z1148 71),Z4061,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1777,(R u112 Z2468 112)⟩,⟨⟨(R u70 Z677 70),Z3557,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1322,(R Z4158 u56 56),Z1322,Z1322⟩,(R u6 Z1921 6),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2777 u56 56),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z896,Z3929,Z896,Z896⟩,(R u32 Z1497 32),(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨Z434,(R u128 Z2900 128),Z434,Z434⟩,⟨Z1037,Z4004,Z1037,Z1037⟩,(R u65 Z1676 65),(R u112 Z2356 112)⟩,⟨⟨Z569,Z3372,Z569,Z569⟩,⟨(R Z1213 u96 96),Z4081,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z717 71),Z3651,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1360,(R u7 Z1968 7),(R Z2645 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2692,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z798 1),Z3757,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1424 u96 96),(R u112 Z2042 112)⟩,⟨⟨(R u7 Z296 7),Z2803,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z935,Z3950,Z935,Z935⟩,(R u32 Z1539 32),Z2259⟩,⟨⟨Z474,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z474,Z474⟩,⟨(R u6 Z1076 6),Z4026,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1722,Z2395⟩,⟨⟨Z618,Z3441,Z618,Z618⟩,⟨(R u121 Z1258 121),Z4118,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1851,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2721 u61 61) u181 181),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u65 Z837 65),Z3897,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1457,(R u57 Z2083 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2836,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z3970,(R (R (R Z976 u28 28) u52 52) u148 148),(R (R (R Z976 u28 28) u52 52) u148 148)⟩,Z1575,Z2281⟩,⟨⟨Z510,(R u128 Z3245 128),Z510,Z510⟩,⟨(R u7 Z1118 7),Z4046,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,Z2419⟩,⟨⟨(R u6 Z650 6),Z3505,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1300,Z4138,Z1300,Z1300⟩,Z1890,(R Z2591 u122 122)⟩⟩,⟨⟨⟨Z163,(R Z2750 u125 125),Z163,Z163⟩,⟨Z873,Z3915,Z873,Z873⟩,(R u32 Z1483 32),(R Z2165 u105 105)⟩,⟨⟨(R u65 Z399 65),Z2856,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1002,Z3988,Z1002,Z1002⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3318,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,⟨(R u71 Z1155 71),Z4066,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1784,(R u112 Z2474 112)⟩,⟨⟨(R u7 Z688 7),Z3599,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1339,(R Z4163 u56 56),Z1339,Z1339⟩,(R u70 Z1938 70),Z2624⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2783,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z902,Z3933,Z902,Z902⟩,Z1512,Z2203⟩,⟨⟨Z443,(R u128 Z2905 128),Z443,Z443⟩,⟨Z1045,(R Z4008 u56 56),Z1045,Z1045⟩,(R Z1687 u105 105),Z2360⟩,⟨⟨Z577,Z3378,Z577,Z577⟩,⟨(R u57 Z1220 57),(R Z4086 u56 56),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1828,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z726 71),Z3668,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1371 u123 123),(R u7 Z1976 7),Z2676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z806 1),Z3816,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1429,Z2049⟩,⟨⟨(R u71 Z303 71),Z2817,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z945,Z3956,Z945,Z945⟩,(R u32 Z1544 32),Z2263⟩,⟨⟨Z481,(R (R (R Z3184 u58 58) u64 64) u190 190),Z481,Z481⟩,⟨(R u70 Z1091 70),Z4031,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1730,Z2401⟩,⟨⟨(R Z627 u69 69),Z3469,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1269,Z4123,Z1269,Z1269⟩,Z1863,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨Z88,(R (R Z2726 u61 61) u181 181),Z88,Z88⟩,⟨Z849,Z3901,Z849,Z849⟩,Z1465,Z2124⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2840,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z981,Z3976,Z981,Z981⟩,(R Z1581 u96 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z519,(R (R Z3263 u123 123) u125 125),Z519,Z519⟩,⟨(R u7 Z1126 7),Z4051,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1760,Z2424⟩,⟨⟨(R u70 Z661 70),Z3524,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1309,(R Z4149 u56 56),Z1309,Z1309⟩,(R Z1901 u69 69),Z2606⟩⟩,⟨⟨⟨Z189,Z2758,Z189,Z189⟩,⟨Z880,Z3919,Z880,Z880⟩,Z1487,(R Z2169 u122 122)⟩,⟨⟨(R u65 Z411 65),Z2889,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1022,Z3994,Z1022,Z1022⟩,(R u1 Z1647 1),Z2336⟩,⟨⟨Z556,Z3322,Z556,Z556⟩,⟨(R u32 Z1168 32),Z4071,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1795,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨(R u7 Z697 7),Z3613,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R (R Z1347 u28 28) u59 59) u155 155),(R u70 Z1947 70),Z2632⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2787,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z911,Z3937,Z911,Z911⟩,Z1517,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z451,(R u57 Z2928 57),Z451,Z451⟩,⟨(R Z1054 u69 69),Z4012,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1698,Z2365⟩,⟨⟨Z590,Z3385,Z590,Z590⟩,⟨(R u57 Z1229 57),Z4103,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1832,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z732 71),Z3696,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1403,(R u71 Z1991 71),Z2680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2700,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z821 65),Z3823,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1449 u157 157),(R u57 Z2067 57)⟩,⟨⟨(R u71 Z311 71),Z2821,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z950,Z3960,Z950,Z950⟩,Z1549,(R u112 Z2267 112)⟩,⟨⟨Z495,(R (R Z3209 u122 122) u125 125),Z495,Z495⟩,⟨(R u70 Z1099 70),Z4036,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1741,(R u112 Z2410 112)⟩,⟨⟨(R Z632 u69 69),Z3475,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1286,(R Z4128 u56 56),Z1286,Z1286⟩,(R Z1876 u5 5),Z2573⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2732,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z858,Z3905,Z858,Z858⟩,Z1475,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z376 1),Z2845,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z989,Z3980,Z989,Z989⟩,(R Z1585 u96 96),Z2306⟩,⟨⟨Z525,(R u128 Z3295 128),Z525,Z525⟩,⟨(R u71 Z1139 71),Z4056,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1772,(R u112 Z2463 112)⟩,⟨⟨(R u70 Z670 70),Z3547,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1318 u122 122),Z4153,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1914 6),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2762,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z889,Z3925,Z889,Z889⟩,(R u32 Z1492 32),Z2185⟩,⟨⟨Z425,(R u128 Z2894 128),Z425,Z425⟩,⟨Z1031,Z3998,Z1031,Z1031⟩,(R u1 Z1655 1),Z2348⟩,⟨⟨Z564,Z3328,Z564,Z564⟩,⟨Z1193,Z4076,Z1193,Z1193⟩,Z1799,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z704 7),Z3641,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1353,Z1952,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2792,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z921,Z3942,Z921,Z921⟩,(R Z1529 u96 96),Z2251⟩,⟨⟨Z459,Z3052,Z459,Z459⟩,⟨(R u6 Z1060 6),Z4016,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1705,(R u112 Z2369 112)⟩,⟨⟨(R Z602 u5 5),Z3412,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4108,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1837,(R u121 Z2531 121)⟩,⟨⟨(R u32 Z751 32),Z3745,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1410,(R u71 Z1999 71),Z2684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z786 u96 96),Z3753,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1421,Z2005⟩,⟨⟨(R u7 Z293 7),Z2800,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z929,Z3947,Z929,Z929⟩,(R u32 Z1535 32),(R u112 Z2256 112)⟩,⟨⟨Z469,(R (R Z3102 u122 122) u123 123),Z469,Z469⟩,⟨(R u6 Z1071 6),Z4022,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1718,Z2382⟩,⟨⟨Z612,Z3424,Z612,Z612⟩,⟨(R u121 Z1252 121),Z4114,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1848,Z2548⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2707,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z832 65),Z3868,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2078 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2833,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z963,Z3967,Z963,Z963⟩,Z1571,Z2277⟩,⟨⟨Z504,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z504,Z504⟩,⟨Z1110,Z4042,Z1110,Z1110⟩,Z1746,(R u112 Z2415 112)⟩,⟨⟨(R u6 Z644 6),Z3498,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R (R Z1295 u28 28) u58 58) u154 154),Z4135,(R (R (R Z1295 u28 28) u58 58) u154 154),(R (R (R Z1295 u28 28) u58 58) u154 154)⟩,Z1884,Z2586⟩⟩,⟨⟨⟨Z141,Z2745,Z141,Z141⟩,⟨Z870,Z3910,Z870,Z870⟩,(R Z1480 u125 125),Z2158⟩,⟨⟨(R u1 Z385 1),Z2853,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z999,Z3985,Z999,Z999⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z532,(R u128 (R u112 Z3307 112) 128),Z532,Z532⟩,⟨(R u71 Z1150 71),Z4062,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1778,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u70 Z679 70),Z3559,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1333,Z4159,Z1333,Z1333⟩,(R u6 Z1923 6),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2780,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z897,Z3930,Z897,Z897⟩,Z1499,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z437,(R u128 Z2902 128),Z437,Z437⟩,⟨Z1039,Z4005,Z1039,Z1039⟩,(R u65 Z1679 65),(R u112 Z2357 112)⟩,⟨⟨Z574,Z3373,Z574,Z574⟩,⟨(R Z1214 u96 96),Z4083,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z720 71),Z3661,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1365,(R u7 Z1971 7),(R Z2646 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2693,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z800 1),Z3810,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1426 u96 96),Z2043⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2804,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z937,Z3951,Z937,Z937⟩,(R u32 Z1540 32),(R u112 Z2260 112)⟩,⟨⟨Z477,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z477,Z477⟩,⟨(R u6 Z1077 6),Z4027,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1724,Z2396⟩,⟨⟨Z619,Z3443,Z619,Z619⟩,⟨(R u121 Z1260 121),(R Z4119 u56 56),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1852,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2722 u61 61) u181 181),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z840,Z3898,Z840,Z840⟩,Z1459,Z2086⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2837,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R Z3971 u56 56),(R (R (R Z977 u28 28) u52 52) u148 148),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,Z1576,Z2283⟩,⟨⟨Z512,(R u128 Z3246 128),Z512,Z512⟩,⟨(R u7 Z1120 7),Z4047,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,Z2420⟩,⟨⟨(R u6 Z651 6),Z3517,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1301,Z4139,Z1301,Z1301⟩,Z1892,(R Z2592 u122 122)⟩⟩,⟨⟨⟨Z164,(R Z2751 u125 125),Z164,Z164⟩,⟨Z875,Z3916,Z875,Z875⟩,(R u32 Z1484 32),(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u65 Z402 65),Z2857,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1003,Z3991,Z1003,Z1003⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2329⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3319,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,⟨(R u71 Z1156 71),Z4067,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1786,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u7 Z691 7),Z3602,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R (R Z1344 u28 28) u59 59) u155 155),(R Z4164 u56 56),(R (R (R Z1344 u28 28) u59 59) u155 155),(R (R (R Z1344 u28 28) u59 59) u155 155)⟩,(R u70 Z1940 70),Z2626⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2784,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z903,Z3934,Z903,Z903⟩,Z1513,Z2214⟩,⟨⟨Z446,Z2908,Z446,Z446⟩,⟨Z1048,Z4009,Z1048,Z1048⟩,Z1693,Z2361⟩,⟨⟨Z578,Z3380,Z578,Z578⟩,⟨(R u57 Z1223 57),Z4088,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1829,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z727 71),Z3670,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1372 u123 123),(R u7 Z1977 7),Z2677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2697,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z808 1),Z3817,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1430,(R u112 Z2051 112)⟩,⟨⟨(R u71 Z308 71),Z2818,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z947,Z3957,Z947,Z947⟩,Z1545,Z2264⟩,⟨⟨Z484,(R u128 Z3198 128),Z484,Z484⟩,⟨(R u70 Z1093 70),Z4032,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1731,(R Z2404 u48 48)⟩,⟨⟨(R Z628 u69 69),Z3470,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1274,Z4125,Z1274,Z1274⟩,Z1869,Z2568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2727,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z850,Z3902,Z850,Z850⟩,Z1466,Z2126⟩,⟨⟨Z368,Z2841,Z368,Z368⟩,⟨Z983,Z3977,Z983,Z983⟩,(R Z1582 u96 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z521,(R u128 Z3291 128),Z521,Z521⟩,⟨(R u7 Z1127 7),Z4052,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1763,Z2425⟩,⟨⟨(R u70 Z664 70),Z3525,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1312,Z4150,Z1312,Z1312⟩,(R Z1902 u69 69),Z2607⟩⟩,⟨⟨⟨Z190,Z2759,Z190,Z190⟩,⟨Z882,Z3920,Z882,Z882⟩,Z1488,Z2170⟩,⟨⟨(R Z417 u105 105),(R u128 Z2890 128),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1025 u5 5),Z3995,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1649 1),Z2337⟩,⟨⟨Z559,Z3323,Z559,Z559⟩,⟨(R u32 Z1174 32),Z4072,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1796,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨(R u7 Z700 7),Z3632,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1949 70),Z2633⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2788,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z913,Z3938,Z913,Z913⟩,Z1525,(R Z2221 u123 123)⟩,⟨⟨Z453,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z453,Z453⟩,⟨(R Z1055 u69 69),Z4013,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1699,(R u112 Z2366 112)⟩,⟨⟨Z596,Z3386,Z596,Z596⟩,⟨(R u57 Z1231 57),Z4104,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1833,(R u121 Z2525 121)⟩,⟨⟨Z735,Z3703,Z735,Z735⟩,Z1404,(R u71 Z1993 71),Z2681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2701,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z824 65),Z3824,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2070 57)⟩,⟨⟨(R u71 Z312 71),Z2823,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z951,Z3961,Z951,Z951⟩,Z1550,(R u112 Z2268 112)⟩,⟨⟨Z496,Z3211,Z496,Z496⟩,⟨(R u70 Z1100 70),Z4037,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1742,(R u112 Z2411 112)⟩,⟨⟨Z633,Z3488,Z633,Z633⟩,⟨(R (R (R Z1291 u28 28) u58 58) u154 154),Z4130,(R (R (R Z1291 u28 28) u58 58) u154 154),(R (R (R Z1291 u28 28) u58 58) u154 154)⟩,Z1879,Z2577⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2736,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z860,Z3906,Z860,Z860⟩,(R Z1476 u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z377 1),Z2846,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z992,Z3981,Z992,Z992⟩,(R u32 Z1589 32),Z2311⟩,⟨⟨Z526,(R u128 (R u112 Z3296 112) 128),Z526,Z526⟩,⟨(R u71 Z1142 71),Z4057,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1773,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u70 Z673 70),Z3550,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1319 u122 122),(R Z4154 u56 56),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1915 6),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2770,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z892,Z3926,Z892,Z892⟩,(R u32 Z1493 32),Z2188⟩,⟨⟨Z428,(R u128 Z2896 128),Z428,Z428⟩,⟨Z1032,Z4001,Z1032,Z1032⟩,(R Z1661 u161 161),(R Z2351 u48 48)⟩,⟨⟨Z565,Z3351,Z565,Z565⟩,⟨Z1196,Z4078,Z1196,Z1196⟩,Z1803,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z706 7),Z3642,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1354,Z1958,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2793,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z924,Z3943,Z924,Z924⟩,(R Z1530 u96 96),Z2252⟩,⟨⟨Z460,(R u128 Z3095 128),Z460,Z460⟩,⟨(R u6 Z1063 6),Z4017,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1707,(R u112 Z2371 112)⟩,⟨⟨(R Z605 u5 5),Z3413,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1237,(R Z4109 u56 56),Z1237,Z1237⟩,Z1839,(R u121 Z2532 121)⟩,⟨⟨(R Z761 u48 48),Z3746,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1411,(R u71 Z2000 71),Z2685⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2432700 ok2432700)
