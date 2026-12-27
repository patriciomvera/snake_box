import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2444604 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277149) (lf 155653) (lf 155653)) (lf 125906229436579) (lf 46734412161093) (lf 123710025179345)) (node (node (lf 1187857) (lf 1572869) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 6376005711) (lf 131407411962059)) (node (node (lf 963857191877664902) (lf 14227767313) (lf 963857191877664902) (lf 963857191877664902)) (lf 3825639465) (lf 52232641372183) (lf 208915598639164)) (node (node (lf 4228128799) (lf 138550948364346) (lf 4228128799) (lf 4228128799)) (lf 106115557138589) (lf 121510733455565) (lf 3277089))) (node (node (node (lf 1597603) (lf 3178861) (lf 1597603) (lf 1597603)) (lf 96218610196643) (lf 5839118407) (lf 6778806307)) (node (node (lf 5570256915) (lf 16643981317) (lf 5570256915) (lf 5570256915)) (lf 12953460911) (lf 16040714439) (lf 1639368545190641708)) (node (node (lf 6789122479188201341064) (lf 92369177608216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 136904298930391) (lf 140204243271870)) (node (node (lf 14966579351) (lf 15301640264) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 9298154428528259072156) (lf 3473717))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (lf 58827831894059) (lf 120410416455883) (lf 827429)) (node (node (lf 46732801155093) (lf 12483354682) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 6107619411) (lf 16040730801)) (node (node (lf 120409073885339) (lf 12886278184) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 12765570287955625000986) (lf 3547567)) (node (node (lf 8264866511433774596240) (lf 128657222615126) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691323553) (lf 105784551419033653416149022) (lf 3162431))) (node (node (node (lf 918828892453732484) (lf 3473791) (lf 918828892453732484) (lf 918828892453732484)) (lf 3020251173) (lf 5436448837) (lf 827433)) (node (node (lf 7822230220957683957892) (lf 16643981319) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996881045) (lf 51132995624981) (lf 1728691)) (node (node (lf 6241361941) (lf 119858847760436) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 53332555816989) (lf 3178773)) (node (node (lf 12013887651) (lf 136354743648356) (lf 12013887651) (lf 12013887651)) (lf 5570617411) (lf 140202699579551) (lf 3277139)))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (lf 125906229502117) (lf 117111747289283) (lf 123709890896033)) (node (node (lf 663569) (lf 14227767301) (lf 663569) (lf 663569)) (lf 12819243183) (lf 7449731147) (lf 130857656139978)) (node (node (lf 31338296188951) (lf 14630469649) (lf 31338296188951) (lf 31338296188951)) (lf 8120639529) (lf 1540282755446259734) (lf 16980345020)) (node (node (lf 6375596059) (lf 14362869846) (lf 6375596059) (lf 6375596059)) (lf 139100905971885) (lf 139103053766813) (lf 3227941))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (lf 89462576903014139050622984) (lf 117661100425350) (lf 7181459523)) (node (node (lf 14161191059) (lf 17046683653) (lf 14161191059) (lf 14161191059)) (lf 12953460905) (lf 53331750412361) (lf 69826438324303)) (node (node (lf 7969822190145161576584) (lf 10201137176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864792845361676440) (lf 123709622493337) (lf 3162371)) (node (node (lf 53328528793625) (lf 17046683720) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 69825498701915) (lf 3408183))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (lf 102816082665643) (lf 129207314784459) (lf 15369781412)) (node (node (lf 86321931657363) (lf 1105992) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 6107586579) (lf 15973613744)) (node (node (lf 120409073868947) (lf 119858042454056) (lf 120409073868947) (lf 120409073868947)) (lf 105015911276715) (lf 122610379350171) (lf 3178765)) (node (node (lf 2617548835) (lf 123159932829786) (lf 2617548835) (lf 2617548835)) (lf 106115288670369) (lf 123710025195679) (lf 3195205))) (node (node (node (lf 647175) (lf 1105925) (lf 647175) (lf 647175)) (lf 11879686315) (lf 630853) (lf 8121000009)) (node (node (lf 47830433718291) (lf 17046683655) (lf 47830433718291) (lf 47830433718291)) (lf 846776247694688404) (lf 1531274456545656852) (lf 17114783959)) (node (node (lf 12684861595) (lf 136351522422836) (lf 12684861595) (lf 12684861595)) (lf 68723570810909) (lf 68725987057749) (lf 3227927)) (node (node (lf 29139809902627) (lf 138554169589866) (lf 29139809902627) (lf 29139809902627)) (lf 13356277955) (lf 9371954918371161129118) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 8412526040113556504708) (lf 954875284410613892) (lf 1013431976714764448)) (node (node (lf 1712273) (lf 14630469637) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 14027448523) (lf 1071985919098699946)) (node (node (lf 10330428900450345582600) (lf 15301640209) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279119897) (lf 8191327264458147414166) (lf 210015244632158)) (node (node (lf 10805829787) (lf 15705047146) (lf 10805829787) (lf 10805829787)) (lf 9298010295745849426076) (lf 139103322218701) (lf 3195179))) (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (lf 828759099802173604) (lf 40136939708425) (lf 15369789603)) (node (node (lf 12013756563) (lf 1105937) (lf 12013756563) (lf 12013756563)) (lf 3959857203) (lf 15101206735) (lf 17114718443)) (node (node (lf 50031738740763) (lf 123155503644696) (lf 50031738740763) (lf 50031738740763)) (lf 34638710399003) (lf 1008925627905638552) (lf 3227907)) (node (node (lf 123705863954589) (lf 125358553464916) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866543) (lf 69825498701903) (lf 3359035))) (node (node (node (lf 756683911430455428) (lf 3441021) (lf 756683911430455428) (lf 756683911430455428)) (lf 129205167038635) (lf 129207314768067) (lf 581671)) (node (node (lf 117108525670547) (lf 14362402902) (lf 117108525670547) (lf 117108525670547)) (lf 33538661720085) (lf 14295916739) (lf 811059)) (node (node (lf 1286173) (lf 136350717116456) (lf 1286173) (lf 1286173)) (lf 855787295844221098) (lf 999920078253867162) (lf 3293453)) (node (node (lf 3422871587) (lf 138553095848026) (lf 3422871587) (lf 3422871587)) (lf 869299194305052832) (lf 140202833862863) (lf 3195211))) (node (node (node (lf 9961593105864873607174) (lf 10200743941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685025453) (lf 14832738507) (lf 1621361843262521384)) (node (node (lf 5838725143) (lf 11274616849) (lf 5838725143) (lf 5838725143)) (lf 4228276247) (lf 121510330671253) (lf 136905775325369)) (node (node (lf 14832378013) (lf 12482838586) (lf 14832378013) (lf 14832378013)) (lf 106115557187741) (lf 68725718556749) (lf 3424537)) (node (node (lf 55528894308389) (lf 139654889193596) (lf 55528894308389) (lf 55528894308389)) (lf 15235342531) (lf 53332690051105) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (lf 3154452519) (lf 47833655337027) (lf 1859683)) (node (node (lf 3422724115) (lf 15301640197) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715651750) (lf 13893198023) (lf 8389484621)) (node (node (lf 101715631349909) (lf 16644186232) (lf 101715631349909) (lf 101715631349909)) (lf 136902151184565) (lf 9076798001593970114710) (lf 1720444884026638398)) (node (node (lf 10671579287) (lf 14227767368) (lf 10671579287) (lf 10671579287)) (lf 4228341791) (lf 9298167940976811344076) (lf 3178801))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (lf 828759099802157192) (lf 58829979639883) (lf 1876069)) (node (node (lf 46730922074131) (lf 11275395112) (lf 46730922074131) (lf 46730922074131)) (lf 417827) (lf 5839167571) (lf 17114718383)) (node (node (lf 102815008792731) (lf 138548666662936) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455804051482) (lf 52233044189211) (lf 3416479)) (node (node (lf 123705863938201) (lf 139652204838996) (lf 123705863938201) (lf 123705863938201)) (lf 1144019321196232862) (lf 69825364451407) (lf 3522875))) (node (node (node (lf 9887797121271134814212) (lf 3359103) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167022243) (lf 1679437) (lf 7449665575)) (node (node (lf 117110136316053) (lf 15301640199) (lf 117110136316053) (lf 117110136316053)) (lf 11363464594523139899412) (lf 14430134419) (lf 2023635)) (node (node (lf 6241361947) (lf 12886376500) (lf 6241361947) (lf 6241361947)) (lf 855786745484361882) (lf 1810525) (lf 3244303)) (node (node (lf 11476967587) (lf 136354475212896) (lf 11476967587) (lf 11476967587)) (lf 4765294659) (lf 122610245099679) (lf 3211601))) (node (node (node (lf 1433759) (lf 12080021509) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 990906280989769924) (lf 7181459531)) (node (node (lf 118208171548823) (lf 12482723857) (lf 118208171548823) (lf 118208171548823)) (lf 1396146674166186006) (lf 990909030104334484) (lf 136905708208312)) (node (node (lf 8117414157133615939732) (lf 123157785346106) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021045) (lf 123709890978005) (lf 3244315)) (node (lf 99517145063587) (lf 1613893) (lf 1585320401457250336) (lf 3359067))))) (node (node (node (node (node (lf 155655) (lf 3342685) (lf 155655) (lf 155655)) (lf 99517413531813) (lf 55531042054213) (lf 123710025179297)) (node (node (lf 139273) (lf 1572997) (lf 139273) (lf 139273)) (lf 7449600047) (lf 7449747535) (lf 131407411962027)) (node (node (lf 963857191810515078) (lf 14228267092) (lf 963857191810515078) (lf 963857191810515078)) (lf 3825639449) (lf 1540282755446358086) (lf 2072796)) (node (node (lf 6375612447) (lf 139650460008506) (lf 6375612447) (lf 6375612447)) (lf 139101174472885) (lf 139103053766869) (lf 3457315))) (node (node (node (lf 873787397950718084) (lf 3195245) (lf 873787397950718084) (lf 873787397950718084)) (lf 95668787273862) (lf 98530627489893313900199942) (lf 876643)) (node (node (lf 82814444134824463330082835) (lf 16644087928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751766697) (lf 16040845519) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 98966247473176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184553) (lf 123709622509721) (lf 140204243140798)) (node (node (lf 14966841503) (lf 15704342600) (lf 14966841503) (lf 14966841503)) (lf 8523341855) (lf 9298167940976408625308) (lf 3506485))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (lf 58827831861283) (lf 129206509478091) (lf 6778560549)) (node (node (lf 46732801187861) (lf 1572871) (lf 46732801187861) (lf 46732801187861)) (lf 12148170915) (lf 5839151171) (lf 1949904)) (node (node (lf 102815008776339) (lf 11274879016) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648939) (lf 12765561280206010400794) (lf 3383707)) (node (node (lf 8265006124671624773776) (lf 136353804124246) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557171377) (lf 123710025195735) (lf 3350935))) (node (node (node (lf 253969) (lf 3506559) (lf 253969) (lf 253969)) (lf 368683) (lf 6241787981) (lf 991305)) (node (node (lf 7822230220957885309060) (lf 16644104312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 846777897163571364) (lf 1531274456545771588) (lf 135255098540210)) (node (node (lf 6241624093) (lf 123157382692916) (lf 6241624093) (lf 6241624093)) (lf 68723570860077) (lf 68725718605909) (lf 3227925)) (node (node (lf 15235113123) (lf 138553766936676) (lf 15235113123) (lf 15235113123)) (lf 6644359235) (lf 9371954918371161194702) (lf 3375445)))) (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (lf 6641602578041397330052) (lf 125907840311491) (lf 123709622460577)) (node (node (lf 1187977) (lf 14228168788) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 6375989319) (lf 130857656139946)) (node (node (lf 10330428900450345598996) (lf 14630920282) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 8120639513) (lf 12617996332616565440534) (lf 16980345020)) (node (node (lf 4228112407) (lf 14631305306) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 123709890928845) (lf 3309861))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (lf 101716705222823) (lf 117661570228358) (lf 7181459491)) (node (node (lf 10403111059) (lf 17046741118) (lf 10403111059) (lf 10403111059)) (lf 7084346957107568115856) (lf 53331750395977) (lf 69826438324271)) (node (node (lf 7969822190145161560200) (lf 116558433779736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116994424494424216) (lf 136903762026649) (lf 3187075)) (node (node (lf 53328528777241) (lf 117661971955796) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117051) (lf 53332690001999) (lf 3424567))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129204361732267) (lf 120410416439491) (lf 125909249589412)) (node (node (lf 99516071190675) (lf 14227767303) (lf 99516071190675) (lf 99516071190675)) (lf 837768498751226002) (lf 102157552558725185994768402) (lf 15973613744)) (node (node (lf 837756402579759250) (lf 123156577386536) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276699) (lf 121510733373595) (lf 3195149)) (node (node (lf 2885984291) (lf 125358956118106) (lf 2885984291) (lf 2885984291)) (lf 7121298999747529801888) (lf 123710025162959) (lf 3342661))) (node (node (node (lf 385055) (lf 1089543) (lf 385055) (lf 385055)) (lf 11611234469) (lf 761933) (lf 8120999977)) (node (node (lf 2080579607) (lf 17046757502) (lf 2080579607) (lf 2080579607)) (lf 4228325399) (lf 121510599237829) (lf 139654621749462)) (node (node (lf 14832345243) (lf 138550545711156) (lf 14832345243) (lf 14832345243)) (lf 11658617006051033448476) (lf 53332555767837) (lf 3277079)) (node (node (lf 29140078338083) (lf 139653681234026) (lf 29140078338083) (lf 29140078338083)) (lf 13624713411) (lf 9371954918370892693662) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (lf 8412526040113757855876) (lf 1026932878448541828) (lf 1013431976714698912)) (node (node (lf 1204243) (lf 14630821978) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 14027448519) (lf 8389484645)) (node (node (lf 88520954929301) (lf 15302008932) (lf 88520954929301) (lf 88520954929301)) (lf 66524279021593) (lf 9076798002144061571222) (lf 210015244632126)) (node (node (lf 10805829783) (lf 16644571256) (lf 10805829783) (lf 10805829783)) (lf 9298023808193998979228) (lf 139103322218653) (lf 3244331))) (node (node (node (lf 1351813) (lf 3473779) (lf 1351813) (lf 1351813)) (lf 792726454291169416) (lf 5436416071) (lf 15772442819)) (node (node (lf 7748434236364146507923) (lf 10200743943) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187619) (lf 15101206733) (lf 16040943823)) (node (node (lf 50031738707987) (lf 125354526933016) (lf 50031738707987) (lf 50031738707987)) (lf 33539064487963) (lf 1117012018962530456) (lf 3260675)) (node (node (lf 106113677910169) (lf 128657088397396) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866527) (lf 69825498701855) (lf 3391803))) (node (node (node (lf 237585) (lf 3473789) (lf 237585) (lf 237585)) (lf 102816082649251) (lf 981897982156300482) (lf 7449894983)) (node (node (lf 117110136283283) (lf 14630469639) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782372) (lf 14295916691) (lf 679987)) (node (node (lf 2214830107) (lf 138549740404776) (lf 2214830107) (lf 2214830107)) (lf 855787295844221082) (lf 999920078253801626) (lf 3326221)) (node (node (lf 6644129827) (lf 139652607492186) (lf 6644129827) (lf 6644129827)) (lf 869299194036617376) (lf 140202833862815) (lf 3244363))) (node (node (node (lf 1302663) (lf 10201636888) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 14027432133) (lf 1925227)) (node (node (lf 84023517438318590189256710) (lf 11275477032) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3422871575) (lf 990910679573217476) (lf 16712122584)) (node (node (lf 12684861589) (lf 116560715481146) (lf 12684861589) (lf 12684861589)) (lf 139101174472891) (lf 68725718556701) (lf 3490073)) (node (lf 88255274378863047984037892) (lf 14161633475) (lf 1585320401457348688) (lf 3473751)))) (node (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (lf 335911) (lf 47834058006599) (lf 827491)) (node (node (lf 5570207763) (lf 15301910628) (lf 5570207763) (lf 5570207763)) (lf 1369121227842879504) (lf 14966972619) (lf 8389484589)) (node (node (lf 119307817394325) (lf 16912449553) (lf 119307817394325) (lf 119307817394325)) (lf 101716973658265) (lf 123709622509781) (lf 140204310388927)) (node (node (lf 12819095707) (lf 14362001480) (lf 12819095707) (lf 12819095707)) (lf 8523341883) (lf 8265136760400524181660) (lf 3375413))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (lf 1400875) (lf 58829979607107) (lf 6778806341)) (node (node (lf 46732801122323) (lf 12080021511) (lf 46732801122323) (lf 46732801122323)) (lf 417811) (lf 6107603027) (lf 140203773485263)) (node (node (lf 120407194837147) (lf 139648178307096) (lf 120407194837147) (lf 120407194837147)) (lf 11584825526706189451290) (lf 51133398278171) (lf 3449251)) (node (node (lf 123708011454621) (lf 119861129461846) (lf 123708011454621) (lf 123708011454621)) (lf 106115691421881) (lf 69825364451359) (lf 3195197))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (lf 837765199746654370) (lf 5436448843) (lf 1612349146315407398)) (node (node (lf 117110136348821) (lf 15301927012) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608667668) (lf 14698569923) (lf 2023603)) (node (node (lf 2214830101) (lf 12080185396) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 53332555817045) (lf 3260687)) (node (node (lf 15235063971) (lf 138553498501216) (lf 15235063971) (lf 15235063971)) (lf 5033730115) (lf 140202699612367) (lf 3342673))) (node (node (node (lf 1695903) (lf 12080685108) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 1695823) (lf 7181459499)) (node (node (lf 118208171532435) (lf 1572881) (lf 118208171532435) (lf 118208171532435)) (lf 1396149973103722518) (lf 990910679573102740) (lf 16711876792)) (node (node (lf 1302559) (lf 125356808634426) (lf 1302559) (lf 1302559)) (lf 139100906021037) (lf 123709890977997) (lf 3277083)) (node (lf 125905424130211) (lf 46734143692867) (lf 1585320401323032608) (lf 3391835))))) (node (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (lf 125905692598437) (lf 55531042086981) (lf 123710025113761)) (node (node (lf 270353) (lf 589829) (lf 270353) (lf 270353)) (lf 11879702699) (lf 5302214727) (lf 131407411765419)) (node (node (lf 1253401) (lf 14362001425) (lf 1253401) (lf 1253401)) (lf 8120639541) (lf 1540282755446358038) (lf 2072764)) (node (node (lf 2080595991) (lf 1572936) (lf 2080595991) (lf 2080595991)) (lf 139101174472877) (lf 121510733455517) (lf 3522851))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 95668720124038) (lf 118211393151171) (lf 811075)) (node (node (lf 10134659219) (lf 16912449541) (lf 10134659219) (lf 10134659219)) (lf 11879686313) (lf 8781650092566125297862) (lf 8523735147)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184537) (lf 136903762043033) (lf 140203706269886)) (node (node (lf 8191210140627843104918) (lf 16643981384) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11732696719070832476190) (lf 1826911) (lf 3522869))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (lf 10994520702001000833058) (lf 120410282221763) (lf 125909316706469)) (node (node (lf 83417800140907063963435012) (lf 1572999) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12148170899) (lf 5839151123) (lf 1949872)) (node (node (lf 120407194820755) (lf 116559507521576) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648923) (lf 12765570287405265141786) (lf 3178761)) (node (node (lf 8265006124671490523280) (lf 138552827412566) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557171361) (lf 123710025195727) (lf 3547567))) (node (node (node (lf 385041) (lf 3539327) (lf 385041) (lf 385041)) (lf 368677) (lf 663629) (lf 991273)) (node (node (lf 1237015) (lf 16912449543) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 1531274456545771540) (lf 17114800375)) (node (node (lf 10805813403) (lf 125356405981236) (lf 10805813403) (lf 10805813403)) (lf 68723570860061) (lf 68725718605853) (lf 3277077)) (node (node (lf 8338730055520019054755) (lf 139653278580836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5570650179) (lf 8265145767599913156766) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (lf 8412490009117514285188) (lf 125908377182403) (lf 1013431976714764496)) (node (node (lf 1319057) (lf 14362001413) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 7449731143) (lf 130857655943338)) (node (node (lf 10330428896601853558792) (lf 15033171985) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638497305) (lf 122610110881943) (lf 2089087)) (node (node (lf 6375596055) (lf 15033958496) (lf 6375596055) (lf 6375596055)) (lf 7084401006900703232156) (lf 139103322218709) (lf 3457321))) (node (node (node (lf 565253) (lf 3359091) (lf 565253) (lf 565253)) (lf 101716705222821) (lf 44535120453701) (lf 15772459235)) (node (node (lf 12013723795) (lf 139271) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 12396576851988690042896) (lf 8523735119)) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (lf 1116998273120665752) (lf 136904298930329) (lf 3195139)) (node (node (lf 10625473221738958618640) (lf 119860995244116) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 140200686117039) (lf 69825498701911) (lf 3506487))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102815948431523) (lf 129206509461699) (lf 125909249589412)) (node (node (lf 117108257235091) (lf 14228185172) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 14430150867) (lf 1704112)) (node (node (lf 981871590655615122) (lf 125355600674856) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 122610245001371) (lf 3244301)) (node (node (lf 6644080675) (lf 128657491050586) (lf 6644080675) (lf 6644080675)) (lf 869299194305118384) (lf 140202833862871) (lf 3342663))) (node (node (node (lf 647199) (lf 139269) (lf 647199) (lf 647199)) (lf 12684992683) (lf 14027432139) (lf 6778593321)) (node (node (lf 5838675991) (lf 10200743953) (lf 5838675991) (lf 5838675991)) (lf 3825524759) (lf 121510599237781) (lf 2039929)) (node (node (lf 10805813397) (lf 139650057355316) (lf 10805813397) (lf 10805813397)) (lf 106115557187765) (lf 68725987057741) (lf 3375385)) (node (node (lf 55528894275619) (lf 138555109113976) (lf 55528894275619) (lf 55528894275619)) (lf 15235326147) (lf 9371950412022486253726) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 1026937276495052932) (lf 1013431976446263456)) (node (node (lf 1543675923) (lf 15033171973) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 14966989007) (lf 7181475917)) (node (node (lf 101715094462613) (lf 15704342545) (lf 101715094462613) (lf 101715094462613)) (lf 106115288703145) (lf 9076770979996205891734) (lf 210015244501054)) (node (node (lf 12819112095) (lf 16913006716) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 139103053717709) (lf 3260715))) (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (lf 828755251310133384) (lf 1663051) (lf 15772442787)) (node (node (lf 1220629) (lf 10201653272) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 1008921229322190992) (lf 16040943791)) (node (node (lf 10404224882845128286226) (lf 128653061865496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638576115739) (lf 1117015867454570648) (lf 3326211)) (node (node (lf 123705863954585) (lf 136353669906516) (lf 123705863954585) (lf 123705863954585)) (lf 864796144299262110) (lf 52232909938767) (lf 3440955))) (node (node (node (lf 368657) (lf 3506557) (lf 368657) (lf 368657)) (lf 129204361715875) (lf 1053955576194228418) (lf 7449894951)) (node (node (lf 99516339658901) (lf 15033171975) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608782356) (lf 14698602707) (lf 203416228479026)) (node (node (lf 1946378261) (lf 139649252048936) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 990912328639266970) (lf 3162383)) (node (node (lf 87650737709102135901454371) (lf 125359358771296) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 869298094524989600) (lf 122610245099727) (lf 3342667))) (node (node (node (lf 1433735) (lf 11274616837) (lf 1433735) (lf 1433735)) (lf 846773498580123812) (lf 14832771277) (lf 7449960523)) (node (node (lf 87421443301523) (lf 12080021521) (lf 87421443301523) (lf 87421443301523)) (lf 1396149973103820838) (lf 990910679573217428) (lf 16712122552)) (node (node (lf 14832345237) (lf 117660227125306) (lf 14832345237) (lf 14832345237)) (lf 103916399665325) (lf 105180088500219139439820828) (lf 3162395)) (node (lf 88255274414894044227608580) (lf 15235375299) (lf 1585320401457348640) (lf 3490135)))) (node (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (lf 319523) (lf 5839069255) (lf 7181475939)) (node (node (lf 1812127763) (lf 15704342533) (lf 1812127763) (lf 1812127763)) (lf 11879702701) (lf 16040714443) (lf 8389435469)) (node (node (lf 119307280490633) (lf 17046683665) (lf 119307280490633) (lf 119307280490633)) (lf 136901614280873) (lf 136903762043093) (lf 140203773386943)) (node (node (lf 14966579355) (lf 14630469704) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 9298167940976811344028) (lf 3391797))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 12175256455500821782594) (lf 6778806309)) (node (node (lf 29139004497941) (lf 12080701492) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 5704933443) (lf 140203773485231)) (node (node (lf 102814874558611) (lf 98967321215016) (lf 102814874558611) (lf 102814874558611)) (lf 11584834533905444192282) (lf 52232909905947) (lf 3482023)) (node (node (lf 123708011454617) (lf 123159664394326) (lf 123708011454617) (lf 123708011454617)) (lf 106115691389105) (lf 69825364418639) (lf 3277117))) (node (node (node (lf 1679517) (lf 3408255) (lf 1679517) (lf 1679517)) (lf 1053937981860438178) (lf 5167996997) (lf 991333)) (node (node (lf 6641530511650192507012) (lf 15704342535) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973740197) (lf 14698569875) (lf 1859795)) (node (node (lf 4093911069) (lf 116560312827956) (lf 4093911069) (lf 4093911069)) (lf 33539064504365) (lf 53332555817037) (lf 3326223)) (node (node (lf 11476983971) (lf 139653010145376) (lf 11476983971) (lf 11476983971)) (lf 6644342851) (lf 140202699612319) (lf 3162451))) (node (node (node (lf 1695919) (lf 12482723845) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 5436465227) (lf 61030076801067)) (node (node (lf 711652314142883974) (lf 589841) (lf 711652314142883974) (lf 711652314142883974)) (lf 1396149972701069334) (lf 1761367) (lf 2072701)) (node (node (lf 2214846491) (lf 128655343566906) (lf 2214846491) (lf 2214846491)) (lf 139100906021021) (lf 139103322218715) (lf 3178785)) (node (lf 99517413499043) (lf 46734412128323) (lf 123710025212121) (lf 3440987))))) (node (node (node (node (node (lf 548871) (lf 3342687) (lf 548871) (lf 548871)) (lf 125906229469349) (lf 97926681079912863791333380) (lf 123709890961617)) (node (node (lf 401425) (lf 1089608) (lf 401425) (lf 401425)) (lf 11879702695) (lf 6375989323) (lf 129207851638955)) (node (node (lf 18143619768341) (lf 14362484822) (lf 18143619768341) (lf 18143619768341)) (lf 3825541145) (lf 1540278906820018198) (lf 16980345020)) (node (node (lf 4228112411) (lf 14228652116) (lf 4228112411) (lf 4228112411)) (lf 139101174472861) (lf 139103053766861) (lf 3178789))) (node (node (node (lf 73733) (lf 3342701) (lf 73733) (lf 73733)) (lf 1384489) (lf 113263053914246) (lf 811043)) (node (node (lf 10403094675) (lf 16912523388) (lf 10403094675) (lf 10403094675)) (lf 12953460909) (lf 1712209) (lf 7449960495)) (node (node (lf 7969822186296669536392) (lf 12886147096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 136904298930389) (lf 1148553160883421374)) (node (node (lf 1318945) (lf 16912449608) (lf 1318945) (lf 1318945)) (lf 106115691405487) (lf 53332690034775) (lf 3359031))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 129206375243971) (lf 15369781444)) (node (node (lf 83418980732527781374738436) (lf 589831) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550824099) (lf 6107586627) (lf 15973613744)) (node (node (lf 120409073901723) (lf 117659019165736) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 122610379350219) (lf 3227913)) (node (node (lf 1335331) (lf 139652339056726) (lf 1335331) (lf 1335331)) (lf 106115557105825) (lf 140202833862875) (lf 3178821))) (node (node (node (lf 253959) (lf 57349) (lf 253959) (lf 253959)) (lf 499757) (lf 6241755205) (lf 598057)) (node (node (lf 1677910035) (lf 16912539772) (lf 1677910035) (lf 1677910035)) (lf 828761849185206420) (lf 1531270608053633044) (lf 16712130775)) (node (node (lf 10537361557) (lf 128654940913716) (lf 10537361557) (lf 10537361557)) (lf 68723570810925) (lf 53332555767885) (lf 3326229)) (node (node (lf 1351717) (lf 136355146301546) (lf 1351717) (lf 1351717)) (lf 6644392003) (lf 9371954918371161194654) (lf 3424597)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490145) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526037914533249156) (lf 125908377247941) (lf 8302034753247350751392)) (node (node (lf 1450129) (lf 14362386518) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 7449862223) (lf 129207784521898)) (node (node (lf 10330428900450345598984) (lf 15033573472) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279119913) (lf 9076798002144061571270) (lf 69826438225983)) (node (node (lf 6375858207) (lf 15302393956) (lf 6375858207) (lf 6375858207)) (lf 9298023808194401632412) (lf 123709890928797) (lf 3162411))) (node (node (node (lf 1122437) (lf 3391859) (lf 1122437) (lf 1122437)) (lf 97318121808009) (lf 4899528773) (lf 15369789635)) (node (node (lf 14161207443) (lf 1187847) (lf 14161207443) (lf 14161207443)) (lf 434227) (lf 14027448525) (lf 8523735087)) (node (node (lf 50031738724379) (lf 119856968712216) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 1117015867454570708) (lf 3219847)) (node (node (lf 106113677910173) (lf 123159530176596) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117023) (lf 53332690001951) (lf 3522871))) (node (node (node (lf 684626317392527492) (lf 3416479) (lf 684626317392527492) (lf 684626317392527492)) (lf 129204227498147) (lf 129207314800843) (lf 15369535652)) (node (node (lf 99516339626131) (lf 14362001415) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834773) (lf 14698586323) (lf 811091)) (node (node (lf 981886983952629915) (lf 128654135607336) (lf 981886983952629915) (lf 981886983952629915)) (lf 102816351084699) (lf 999920078253867210) (lf 3260685)) (node (node (lf 2886000675) (lf 136354072559706) (lf 2886000675) (lf 2886000675)) (lf 869299194305118368) (lf 123710025162911) (lf 3162443))) (node (node (node (lf 647215) (lf 1089553) (lf 647215) (lf 647215)) (lf 11879686309) (lf 13758980293) (lf 8120770601)) (node (node (lf 5838659603) (lf 10201735192) (lf 5838659603) (lf 5838659603)) (lf 4228276263) (lf 119311307415701) (lf 25233924152)) (node (node (lf 12684894365) (lf 12886425658) (lf 12684894365) (lf 12684894365)) (lf 106115557187757) (lf 68725987057693) (lf 3408153)) (node (node (lf 29140078370853) (lf 139654620758136) (lf 29140078370853) (lf 29140078370853)) (lf 13624729795) (lf 1843297) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 2751782947) (lf 1630279) (lf 1013430876934635680)) (node (node (lf 1812111379) (lf 15033475168) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 16040730831) (lf 7181475885)) (node (node (lf 119309428007063) (lf 16643981329) (lf 119309428007063) (lf 119309428007063)) (lf 106115288703129) (lf 9076798002144061472918) (lf 1720444884026638398)) (node (node (lf 14966595743) (lf 17047224446) (lf 14966595743) (lf 14966595743)) (lf 4228341807) (lf 139103053717661) (lf 3309867))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (lf 828759099802173576) (lf 58829979623499) (lf 1053967672365564066)) (node (node (lf 29138736029715) (lf 11274616839) (lf 29138736029715) (lf 29138736029715)) (lf 483379) (lf 1728595) (lf 17114718415)) (node (node (lf 10404368998033204142098) (lf 136349643374616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455804051498) (lf 1794139) (lf 3350935)) (node (node (lf 123708011454623) (lf 138552693194836) (lf 123708011454623) (lf 123708011454623)) (lf 1144019871287591070) (lf 69825364451415) (lf 3506491))) (node (node (node (lf 237573) (lf 3539325) (lf 237573) (lf 237573)) (lf 129205167055019) (lf 1053962173398212802) (lf 6644359207)) (node (node (lf 117108525703317) (lf 15033491552) (lf 117108525703317) (lf 117108525703317)) (lf 11363446580124630417428) (lf 14430134467) (lf 2023651)) (node (node (lf 4093878299) (lf 102266661453876) (lf 4093878299) (lf 4093878299)) (lf 846779546229620890) (lf 999919527894007962) (lf 3211535)) (node (node (lf 11208532131) (lf 128657893703776) (lf 11208532131) (lf 11208532131)) (lf 1597507) (lf 140202699612375) (lf 3178833))) (node (node (node (lf 1695879) (lf 11275378728) (lf 1695879) (lf 1695879)) (lf 7449485359) (lf 14832738501) (lf 7449960491)) (node (node (lf 118207768879251) (lf 12080783412) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973103820822) (lf 972894631594852500) (lf 136905708208312)) (node (node (lf 14832607389) (lf 119859250413626) (lf 14832607389) (lf 14832607389)) (lf 103916399665309) (lf 105181121531399715726917660) (lf 3195163)) (node (lf 95119098552483) (lf 8338874188302428700867) (lf 12986944728738600452128) (lf 3539287)))) (node (node (node (node (lf 1597587) (lf 3539307) (lf 1597587) (lf 1597587)) (lf 385063) (lf 5839052867) (lf 6778806339)) (node (node (lf 3422740499) (lf 15704563818) (lf 3422740499) (lf 3422740499)) (lf 11879702697) (lf 14966972615) (lf 8389435437)) (node (node (lf 119309428007061) (lf 17046839422) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280857) (lf 119311441764505) (lf 140204243271902)) (node (node (lf 12819095703) (lf 15033172040) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 9298167940976811278492) (lf 3424565))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (lf 58827026554915) (lf 12175328513094859710530) (lf 827461)) (node (node (lf 46731190542357) (lf 12482723847) (lf 46731190542357) (lf 46731190542357)) (lf 3959840787) (lf 5704933395) (lf 1144045712696787118)) (node (node (lf 120407060603027) (lf 102265856147496) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 12765570287955625001034) (lf 3514795)) (node (node (lf 7084274890716363292816) (lf 125358687682646) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691389089) (lf 69825364418591) (lf 3309885))) (node (node (node (lf 1679533) (lf 3441023) (lf 1679533) (lf 1679533)) (lf 1417261) (lf 630859) (lf 827465)) (node (node (lf 7822122132367603810436) (lf 15704580202) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916265447573) (lf 1744981) (lf 1859763)) (node (node (lf 4093878293) (lf 117659824472116) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 68725987057755) (lf 3490067)) (node (node (lf 15235080355) (lf 128658162139236) (lf 15235080355) (lf 15235080355)) (lf 5033746499) (lf 140202699579599) (lf 3227987))) (node (node (node (lf 927837191354318982) (lf 12483338298) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 5436465223) (lf 13355938164155175485482)) (node (node (lf 963853893275631750) (lf 1187912) (lf 963853893275631750) (lf 963853893275631750)) (lf 1515577) (lf 47834326425623) (lf 8389369917)) (node (node (lf 2214846487) (lf 136351925076026) (lf 2214846487) (lf 2214846487)) (lf 106115557138605) (lf 123709890977949) (lf 3211553)) (node (lf 125905692565667) (lf 55531042021443) (lf 123710025212113) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p2444604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b321c3c38715092c462398646961f2c3c2c88702961f1c0c382859315092c365218452961711dc2084b0993aa14844df4b078e061c141c28a1482230c340248110960b197c33089429607064c0cf83d0942b162450a4b01893a12443654aff86b61b7c1724afd8b96183257dc28b0d852be60fd8af78c62192257ac2010c912bce1cd886c9433286444e4af194ea20f2576c27300c12bae18f86f695bb0c7c37a473f91421cfc17f800110e22bac37386e50df62b744464aeb85fe1bd2561ca6910951cfe39f88a0956b0d6c382473f956a21e40008871005600a4576888d15d60abc16b87a30e7e1fa437d852b15852bbe3588a3a95db000443885250dce1bdc000887115d70c944404ae98b5a21b4573ca530a052b9642087f0956b2ad40008871063e1bd437d86e515bb14ac29688a91112221444a841d09722b742d68ae39442140a570c85b0fd92ad644686e7000221c418f8a9b8a4a1bda546c6d715391eee42487ba949f0e2438247e58c5a1b8a000c0010fca22841888807805600a41578a8c8907081c240c62d0c910bce240848280031f94450887900020bca3d8c31515650bce01380290616220417981110dde20ec3a187b1149e201c55a8874900f069c527880710ea2a6c1ad836d067221f254dc31515351c2e2c6870a956f00b40148ab695430b041b682e2900f293c43a82ad056e2a823aec8070e6f01c439b875c8fcb03b43f24adf86c20ce256cc6df0d151f9644687e505fe29ca3f2c88d15b2148428e8895111222043f28add805a00a427485590ad21c0c4524adb8da6139a3f2c7e90e7e1e8c37386f50fca0c64157887895b3223437386f295af0fa421346ad8d5a1c421bcc3790e112b560a4835895a727ec3804ad18f360b5a000c0ed00012b3e030840f0c9927ee4fd879e959b27ec3f34ac3957e222250cc693113121b62d687148ee70a4c03f473994322162084c55f0be9000644681090052009c440800105d60bc439c886c85e71dcc39f82f28f3b16c42fc848389061c4239cc8810052009c37381110ede1ce43ce87e494af0c6437b486d959a2282179c8450ddd015e427879c800304240c28029004e015c17682f302221db43b787730e861ce439f88590f3a211400088a915861ba43f2c02b0052295a000cac300022abc44a4057821204b4072805705fe0c2c53988a080af00a401381110eda1d0c3d382f5055e0adc43c887d0fca2a44454400180ae21b400088670e2a1c4c2d885a905022b12566c6ef02222114564c8110ee51f960168029004e04443b6876f0ee61d0c39c873f0f4e21643f28845159129063738a40907f1a9432d473b8e7620fa3bac8470ee9123e38a848f0e252b2e1ad870695931c5417a86ef0b4a1b4c45084e70dce29044444ac785820d4a562c071026e1d5c3bbc8490eed2b0e37788a0821303b40844ac18a0612343884abf805a00a43c64abd8d6e12c4364478d8972139a39ec73d0f192aee36a879b10b620b2555c5d5089e155a551c3730e0929863748aa2821329845558108956f15a42744aab91020e5455581a706462aca084c10914c12a3e15483d0821304244508a4f10ea0bc4450802b00522adc5474ab98b2a1c0a55bc881156b0e5418a81a715670aa41e94ab1907a2136427884c955f1b9c54b4a7b94d21e6a530c88d14c229ec4504aad8a3a1bda53dca7b155721d433388849553282c3cd4a9187562812530ca9102122982553c5a90e292a962d285129547133428d85cd0a2529865308a4f10e9298653082ad055e0adc43c8aa190fa220418a836d0cba226410382e2953f0de43824a6185ea29843d34a9d840e192254dc2a907a92a460768a908f4b133c2bc85508e831d043d24a91911a086c43a810905e62a4453d88a095330c8c53b4a978a421bca54ac3230de92a2654487e495232a4443a4a938e8621643894a91842a00ac014865d113222041548a6d151f21e4546c2d715171e74544c739150f20f43774a85870a0182541c73f0fd12a0616b8a7f8fd229f640887a294f7220453cc32314e529de154823694eb213c3f24a738dce1bd2538c31d0df129be36b864894db0c54535c207046129a642d885894cf175c28c4a658abe1c02531c85914c31d0c41d86ee94af295c37a4a5f866e29763a187b094b70ac452cc02b00520b5a52bc31905ae21e252ac58d0e05294e3f8884110bd294618c86f4949f19bc4424a4d8c461b52525c4c10b6a10842814a35946a1e721c1c3830e0929263bd879590521e52523c2b106c20b4a522c1770b3e11c43474a4388e21c0a520c4cd0a3a144a51ec4a1147928fe12c8690947b0a5c03f4a3b8dca1c7a51cc24906a928de35b871e946b213c41e4a3381e203bc50048179056205a518c0b509c928be05686e2945b0d4c0d18550945705242a84a2987520d4a513c0ed05ed289620184e29447086c17a4a2194321fb250fc41d133d287639c879d05a9286e05d84e494331d0c3f14a178e861fb42814a158b0e0182509c6b10d1528463ab872f80b21cbc3a547298e52003a507c63308a21a3a506c00f00b21ca442387489417216c3d34a0986f61c22503c44f0bb6153a502c2c106da0d4a501c39b0e25280610e821f13ff003c038872d10921d5a4fec75700e127ee39d885093f30fb41f5868893ef079c32649f5881a19324f9c30512b1) (ReplayFast.packedGroup 6 0x1cc641c87308fff20e440c478990721e223b4c8390ed11d8e41c87628e8f20e43a347fb9092208a3e8c8490fa11e4642487908eb7211c3ad47c1908e1f023c7c8470f1d1e1642087848ff3213c5df47f5909e1fea3d9c84f0f651e0e42d87828f8b216c3fc474f8f8a1d3a3dcc7c50f71028e40880a28fc320443ff47df90221fd20eac82b03a91b5641b86d48fbb20d436a478590621b523c1c82d0da91d7e41986d489971f84265475b8fba132a3a9c7df099507563c181d48e9f1e140ea40a38ebe028a038c75b00e101663a980588e9b1d3402c47358e9e0162007c735001d1cce399800e8e631cc40074a01807a2802585c6ef13b12b5e26e8b82907f18b460548078c4620fa14dc305100d03ce01d80f2810f021c14d41ad810a06b2063c029018d07d601581f483e700ac0f94423807e108a203c02d080d012e013804a895b0224256404d804e0132062c029018912d618c8aa088570c545e84429808e2b5a213c0351615105602384288557011c21541bf808e109a06ec0350829014602080508123024425a40318062037206fc03101bd038601880e0811f023c155408d811a06fa0e2c08d0389013e020804e838302340e04a3d808e28f207ec04301f90406021810081ff010c07f4223808a088a081c0430205104601a841081c700c407142138066084a0e1c08d038508960228224882700d4209421180660842106c0330419083e019820e841700cc1054bcf811a2f3a5eec03117b92ebe2378bae984707e4101825c984305dc2d18a4d80be0e4a299c6130c1a06f4299482f909e20bc5264c17919a240c60b83a7075201fc1548c1a983f113c3444c1d894612543654c1b8d8a125c3664c198606289a60bc9991206222c331865f136a26c415483230dea0f3436b837106de018458886cc903b20ac40e4c1587421c4a609ca6316691e7e420879e982316dc4d64c0f840a192240dc84f103530360b283ce8eaf16b45f4474b8dca1c82354cbfd0d5201c43ab88490e961a6c34c805898171a24604c46f0c8d301e0ce8352980b13044d54c038966184a600c25106a11d563aa807097ff1ba42e6872297fb15bc1b4870097f70a0c14082f497f30e8c5fbc5b30e2902f605e836905a920160b082d48ea30164402875097eb1b841a94bf38abe26b25f8c60b0d992fbe1918bed8dca1bd25f5c19707a52fa615780ed06060be45ae850897cf102c3234be583760f42396c72d001d2b6656c835097c7095c1a84be18dae191a5efc0b505a91f263ec88490f911fc642087f10a092f76053816701c12f6e36f862d0c6209741a84bd986aa0b1c12e4bd78d2626ca5eac25906a1144636c851097a70d6c0f382d297a3081c5504bcf832205940e04bcd836e051c0d24bcb85521b125e4c44d0d112f1e26089ac8a03140417c4bc5856e0e6c19c4b8f81da2e3c5924b9f90a220342b78b9f0e012f0e1d185bf0e29165e2cb859500c1164e2c8859300c12f0617382e302e6037a5dfc82f0da92ef60fd86488ee701143b94bbb8d720ec43904bb992e625c44bb8a25897628925dbc2890d892ed614486c89767133428e84f4976311d43814b5b91c601fa1f9c5510aa60fcc22a4b2b96562d6c59f4755908e1d525d7c3eb08a92eb636a8b5b0a052eae15882d297531b943794ba784b21a3a3f6c85b0fda141a566cacd09c51f9e42087e6974b1144344477190821dc25d1c6870aad2e8636984e4973f05742fa47af8f8a1eba5cec62d0c8d2e6e3438358816302c40a542cb85961b8a5ccc6a30d112e5e16087e4972b10d43444af195e2138a5c9c6e90a1d29f6266850e8fd31fa453e82d497231ba438f4b8f96ba0bda519c2f714660bd23acc75900e12e3620e8b249717203442087f1167d2e2626085a7167d2e1e038875b10521e040d64b8587360adc38a8b6305ed203e408880e9707007c0a48b3697031b842288557069e283a5bfc6df0d112df62608b3e96f70d843804b3d8d121b7c1a94aad84360be242cc6e715591d0e3a1885916792de6373851d0de52dde06c812a96eb2b0c3804b73909a202a51fc635147d2dc6096854096df0e543904b6d81a60ba25b5c68306b12da6352871096cf030416b4b6585ea2d8e42f87ab90821eaa40ac84110292d8618286ee96bf0304544ca8909c92d763fa88110f5918de00e801f0c6d2d6e3f7884f105d2d6625c841d0806140c51084e296972d2c18586ee969712e45a5883a96af0d6c3804ae395c62ce25aac7ed0e8620242fa4b53956a0b525a7c4b9169d2d4625c8b3e969f030459c8b4d8fc62d2e07687430fda14125a1cb4305a92d2625c84e2968f169c2f94b4595520bda5a1cae10f352d0626e814a967f03b42824b3d964e1c4259dc31d0de92ce625c84e4966f11542ab4a678dd2299a59ac5ad0e212cce2618728966315643814b2f897a12fc5064b2d821e1e9e3d3885b0ed92cae15b86d49653160c3814b278d461b1a218c50708620432396c8490e5928465088070964b03b42834b238cfe117c21e4b21817a0b523c6c0c10f191d263a48058963f024404786cc95632ac43774b1d89722c6e06084e48e570c4437747298e561ca258cc41d0a052c5e42a8a8309c92c5606082d495571354555423d847a090c2a0853f025e04cc21d843714191f3e42387ce9627133c2a84ab98e0a2ae41c34a858966)) (q (ReplayFast.packedGroup 6 0x17cc2fa847f02fe0f8c3c187dd0ebe1f8c3f084e509c614fc05d83d9085a118420387c70f9e1d54394843f043207a411f81d487c7156c2f9847f11b222641f18c670fc61f142a0853f0266116c636c6270c463142633c3e309ca138c05d842d08c2319a1efc39507be25144d689ab12ba1304158861b0ff21ea41808a2287bf0f7c4dd895f137a12ec1588c558ab631543f18c638c361e0a1efc39509720f7c44888d3121225244b089d103e20ac4383c61b0f061b543f1879b1662138c1ff83010e0e085c3d782f487bf12e46368c630c360f7c3e9c2b70ff10f7e47a88bb10f2156c25c87ef1016140c2f9847f18de1f8c54187c50a8214fc097813307be116c3e987dc98df138c201895a98c7156c25c86ed056230f430d87dd150612e46314c6d89720e5446a89db112a24344a5896303e20ac461d87a90fde140c30d87dd0daa2a0c3f08741166214fc1ef8c6b86020bd410b870698d30ac43fc4c65864a1bda61fc61b0f0930ee61f89da82b730ec0ad83358dca1c8a0adcc2f02b625e44b9898312f625dc4ba855b066a29d45dc433592e625e44bb84bb0ab623e445f87ef1016217428185050be617d438a871108fe05fc14180710ef60cd42a087fd0fce2ee219ac17f013a054c09a415b985e056c4b6895d12c6259443c88bb11ea25844af855b0976313453a87f509c6150429f840507fe04c4097813318ca140c3ef88630e2a1c441ce8335091227f43fc86210e593196242861b0ff21f4e15e87310fa61d3434b843e82b70ac4617815b137226c44d589b7135a13044658901111231343fa87f90c3e188430e87030ab2150429f813102661cb439887d318a6140c3ef88630e2a1c441ce848913f9314e242845f087d056e1588c2f18a6226446c891113aa27944df89cb0ab613046268a750fea1fe42718b390a8214fc1ee80c1017604c422e815b18ca319e20387c70c4e1ca20adc7df15c2218c4048715073a056a632c503085a17cc4048c5794d22332629cc2f18a612ec62b894b12aa156c6268a7518c7138c201894298c3233462fc7f910b9315e25d8c2f0dda315c61e89dd13b630fc6264c5d94860fdc23b8702987f29d44cf84031662138a383c2b105ae2eac06180bb06b60d7439887070e9a156461f4c3d8976156c61e87ef101614142f985f50e7e05fc180861b011207c425d82b10f0a1f7436a87fd15061d042a0853f16722eac097845b01820d7462dc1ad18b31cd43c04c3d89760ac461e4c578976271c4de855b189a29d462ac4e30806266a629cc2f13a627244a489bb060212e40f8890911a622446238c4d90ba2332623c2b114ea015c3fc82d71756187c31080c301760d7439487490ace30fe20284e2987730ec4a8866113c130ee61f8c3b188e26c44a289ad13562574625c30f098231261588c48988f311c49e866b12c9311e1588c470976312c626894b13aa0c3c6244c4d89760ac42ad8c4d1132253446c830f0dde20f441d884514ea1fd43fc8ae1101e189c31186251672138c29f8a4b0be602ec2308c51887e313e39887d2989b0ac46188c4998921bba625c9bf0cd6251a624cc3d1079311e4e5866b129130fe6208c3f12f225dc2d38974987f30fc622c963188725842d3895e987f0ac461f883d186531064d789ad0b4e26aa61fcc3f09761fe430d89d50b4e26fa61fc9cb137612e461ec61b0ff130ee49f866b12f5056e25d855b0be617d417980710f0206b40a9815b0a8213943f387fc9873156c38886a3187220343f387850c7718ec2714c398be6129c361479d8bea1e742b38a10986f25041878958986b217c39d8c338dde30c61848305127930be6178c31139216dc4de4c318b5216b44dd4c2f93ba271c2d389d2985b0adc17a4c2b84961a32614c9d90abe273a613c5df0bc2006a612c8230d2620c2605c0db07020b925e8c0ed0a112efe36c84f107d615525c1c9dd0abe274a475c2590d15239e02380430a29238e0d0810091bf233449248db93ae157c4e648d7919a25ba468c9eb0d262792466c39b0e29232603c85ea8bcf18d416186e28bc7179c03d85e2918b134431986e281170684081405181160142460c9d50abe272a45ec0ed125d22e645a859f09e522d627b817509e522c616284d30dc5229e134868a90b70074162885a913f13fc17c484983b2212243fc62d0d1619240f0884890d307c4523485b81a60b9c17282730419213e22883f6909309ac1054023911e008a423c88b1091210644188469073229c4204837912e20e241ac8a3106d20ce45588349063227c419482d910e20c2415c87b105920a6439882a9047226c414481990ee208a408c87f10311f0e4378810808300bc020403790d600da03fc0250f8501460178050809f00bc027404b8106012a026c0830099012e01c804a809b00e4026401b803601fa00cc01900fd005e00b807e804723440114849919a008a423c8c50045210647380229073235c011483791c6008a41ac8eb004520ce46f802290632324011482d917a008a415c8b5004520a646d8022904722e401148199182008a408c8b1004501d603a802280e701cc0114047808e008a022c045004501060208022806f00dc01147c390d2008a03bc0770045010e021802280b31f0c02c400f8f86003a3b3c7c30ecd01c641480708e6b20a439a473390521cca3a9c8390ea5) (ReplayFast.packedGroup 6 0xcc42d485b30b6226b444888d31212274433589cb0dde20f441d884514ea015c534880f18d627f43ac87550efa32246458c8d1636138c27280c30e5e118463f4c8d8ad6159c3974c8b861e1d9e1588766991326b448488d311220c3c15884bd097e1cc40f482d71756030c06084e106ba06b439785fb09562672198c3310479116e22d89d10b52311222dc45b119a16a4643c66713392a063738a8098d70e7438986a30d5631ac4e64b2f83d207bc5974c7398e61bda540c5250de517de186859b81822a0458d445b90c6203c42e87f510be1f9c158832f190e26d445088e1139e12ec2ad85a90f0a2c6c2a0853f0c3204bc0998131086a116c4f0867913ce31ac38287030d1e05dc13682910b36096c23b81d90c99116e1f3861d0c421cb4007877f0faa06b42fb845b08fa10fa643c85f188a16a44d6890911a62244373879f0ee21f9c15886f30dea149417f892f133a030416b82d5022207a40f7835f0be22c6c2748c5308021d22629c4bd097e1ca2625c4bb120d30d642f879f17732ad45d5423d8562254c4a28949097616a411e8951186a1c443518bb9129a31ac483894e9873221c3614bb98b5212ec61c423d929216a44a2855b097622dc43a88f1056208f44a7894117721f8c3e28a690f06150429f87150e2204cc09883e7073a1a8c2448c6b0eb22534310873097731b9c62586f7064a2ee2625c525177313940608920847b22dc43a88f10562233442f885d0f0a1ecc3fa8c830c5608f42a0853f025e04cc098843708721cc43a6875906ba0e7419b43df87be2ee46254c3d89921cc25dccbb9187a31142d48c5297732ee44f84c858dde20ec53486a51405320e3148c81898e1fe263fc1ad0bf531f6337899e98f7254c4f6866f134d15762ae8c79895617ca636c3f90c8d221e58880908ecf0d740f782d282b730bc0ad8639110e1d9c4db89d113b625ac47288a5138a27c42ad82b1119a121625c885f10c61f9c57284850f09285e50b883a98d718b434487030e0a290c6354767985e1d9c4e389b912da12e41588c6d13d6188c5d6841d135131de19289968ecf30bc3b389ab1376257c4de84bb0562156c63689c1119a217c42e878518eb1fd4638c6790a7d1d9e31c8c2f18da31c44b3895d12c6258425c855b119a217c42e88630fce2b943fa880f09ca138c28185050a7e15042f985f5012a0f6421b812f085a041c20380c50ece1f2a638cc6d185e31c415889ad139a12e44834c73864a262a638c2b118da30bc2608907188a253a636c62d0e061c14323847718d705dc2cd4c6594a61c42630c0c10ab61392443cc2f110e25ac4a989f1188b23341cd830104363112627c1e70c9131165b18c2c98770e6c5114913864a1bea485c39b05ed221e4438c3a920f188c35287f910ba1c4247fc7df10c62332443c667130a221c47f8ab891270244366448d8ca6140a198c30f0dde315c41d415b8bc60cbc0ad833113c6263c44d891315710cc62f1832f02b6137c617848d112627444ed896b13da22944e2895313e2130448581f10661224e449888f120d224e6228c2f0c36313c4494c55873e0e745084c4f856213043c1883b189e27bc4858954989f0ac42608c6092170c3c37748939126242c6274331907a20ec42280570fea2b84534880f0a0614141988714891b30bc246888f138a241e4838ab9131112362468c539126242c4e88c4f9572262a246c3df091a312e622896a9893217c15b8784988b23dc43d8ab912b131060998a0c891b123461ec953187721dc4798ab91281123615884c10dda30ec2468c4113e221b442f8c3d0f09310615884c1188a1fe442e8c40988b1bb461e8c418e2a2ee261ec61d0c42187c260885f10ba2b943fa85030a0a150429f803f0e7e04cc6278c52891b0ac426084df0c361e0c3ee88090f361f7c1f1848d0a0915862958c64891b1bb439f81f1056213042b0855d06022cfc0778bab05ae031c1ae87630e990cc60c583e3007e0e74388848d00e21d543b28781187a15042fa812f066130f615885610aba1d241ae82d91756025418680c6987730ec1cd89f098770e6c5dc4331866206b41868baa977322ac48f8ab9132d0f8e04480850bf10f7e4ed8897121e2ae44c6415b82b60f7c4bd83e312ad2d8615787f887c7186c157897312ee12ec4bc855b0f061f8c5dc43df87be31041f1870793aa26fc2d389ca87c7311415883e3137626f425d8c5487c70ac41ca84b907c6169c44888d3121225244e881f10e0d0f8e158839511aa276c44a890d129630ec0f887a90c361e0c3f1879b1662138c1ff8c6a87bf0f7c1f189b113c222644a688d913aa25944df89cb061e0ac425c855b0dde20f441d884514ea1fe45708485901e140c63385f287c70f8c4a289ad1356257462589b487c70f8c4e18947111a241446789bb12be26f418781f109762d821f1c4b907c6121449e866b12d1121625c84851122234c4848949139e07c41878b618dde311c41e4485856212e424289510c361e0c41d8b60890b19ac61e43e3929627644b1830f18910f7e1ef89b11132253446c89d512ca26fc4e5855b056212e41f18a750fea1fe427284e30a7e0f9c05d845d090a140c57088090be611f46364c6f880e003c3e544858ab6138c22e84e501760f9c46c8899090a31b21f1c4b90562156c48888d911321fbc40585030a0a))) (q (q (ReplayFast.packedGroup 6 0x12ae3a483fd0e590f7e47b887b160d012e2d68c8e804b056c01289db00962632088c62d010f1a944eb404b921e225c583402582b60f7c012895313e2012c49c80c1061a229448d88e5056214dc04382d50f361e8c52e8a69150604440f481ef119a16cc2d884ab13fa0e7419b827d0e2512ae6468b1b050312f425f872c82230304158830d0a6e021c16a87a315921e6c5348a5d123623941cd8339066e1c54389818904fa16c44fe8777050204444d34281831206ac2f88137097e17da043c0c1061a0d7c140839b03e2278c0f388a51236239415889a7010e12ac389885f0fce1e1427386190ed512ae352848113d1021e15884bd097e2cbc043856708021f8c2744281861a030415882d70f462a0c3cd8a6914160d741af88a5123623941cd87150e2616cc2d882f705ea2fec07382170eaa27f43ac87310e9232341fe404b92a60c04025899484ef135437385250451012e29b8953009627b464d89c50b5a3112114c7a910ba0bdc38a80e51549021e5058a5d14d20bd438a871317f2085c2d8888e8097229448d88e5020a021c1cd804a810f1bbc41e80570ece240c422880f107629a40f4886f10e60e7c1ce870f010d00961ef815b004a0202079c4b9138d020648f88ab160e265a012c025010203cc4a888f3186d03ce0408025061e24644c94081804a03cc479808112321bbc41e80571771021e3b481ad0f39012e15886ef107a015c16b80c101761d9c4818a59108a203c41d8a6910861cf43d987130e2a16cc2d882770b121d544fe87450efa1e643a48777191a06b409b85fb067a12ac0e7804b010e08a213bc27704fa0a04114833d026e19bc3bc8747009521ae13e8a10810314dc01581e903de2464377883d1076015c5348903010221ac439886f0e1e0e7c1ce86ad0b131bbc41e8a750b1121ae43588af160d21be377883b14d21c542d885b30e2620f402b89030f6629d40f4802b056230d40f7802b191a1abc4fe408190de02045834c358efe223c25e84e307ba1fe2447c7330e621dec3ac8137111d24664518919160d223e13e833c90e71bbc41e8057120620ec5348a750e221c4c2d985b1073a16263aa875913fa1d2464683fd0efe1cc2079c0250a6e250407985890b6616c44c988fb1186280c38786ef107a015c48187b305621c14381835b0ab20ce419b888b0eff12fc05d8a8887fb12f41fe84e28ed70fe4326458981e60ac438a839f073a264c47d88c311021bbc41e884500ae203c48187670f3a1da42c481ac8ed31df43bf8755191a0bce17985f28b13220446188fb01820b5c0f4888e81e7217c39d86ef13250096648830119221da461a858918a216cc2d885ad0e1e0ac4382870310e60d6c1c28559163e1e6c50a8a0b14ba0094435886f06720cdc13e80710eb21dac17b82f5013a03cc10b8731097a17da628c70506b62eac62b879a8b1316243b44c3583ce07c42c487050e060e1458f8a15006a193c44d45898d460cbc38287030b120e3413886c4911f1c14381835b0ab2030416a87a31506203c58d84e90bea17cc62981ab08c21d223b4c769186a280a3b4ca031922322c2d685b10b660ac442f879f0ed221ce382870306b60e1458f82d5142a03044478c9b10e51da642f879f120621743d981ef03d200ac15885370ed20e7447d88c30eb227f4382835b05aa02ec6288c950e611da642f879f120621743d987ab056214dc382835b05aa0ce405d80c1026e1de43b480f305ed322e648871110be1e7c3b38c991915326e1928a9b8dce2a6a64cc39f0e2221743d9885f0f560ac4382835b0672061417b4c8b873614dc648871110be21743d9879f12060ac452c870506b62eac16a83390176030409b87790ef61dd43be81ad19320e1458f8c8b03d207c40f3885f0f3e0ac452c803510d6226c39884bd0f0a18643264c9990c6203c47d87350ace17d264bc3e318b617d264ac4bd0c521e12649c635049e1a2a648c8f31281323e25c8504991728543814c8981da248263dc4b90f09240e158835f01860b52479c87711e62c1a1efc15b12060f7c63d40458036005c0224c7f85aa055419c4c518eee1e44123833b012e04da623c62d0c992cc61c287049207056c1ef89b713e2240c2d68b791389240e622895287bf2ca41ef488b84fa2b121efc88b12062c1c4c3423d89362eba0adc3df02b625b44ae896312c2156c25d823d12ca2d4c15b8b3096a7258c4b085a911992cc642f87e70f0a138c30c8c6c847b0adc2d488bb10f223342ad84bb10be217443187e70f0a1fd440784e30c3e188430e85410a7e17cc202813308fa31420adc3df047a276c4a5815b13b20c3c5458b31139226bc4a5866b13aa0c3c25d8b5297a7189431389fe96a70ac4377883d14ea1fe4271861907f21c145e9864c82b70f7c11e89af139212ec4a589db02b6311c63b893101822d4c3d18a831662139263bc6e718ed2d4e1588b5298ef149437b83251319311e37382ff061a1bdc292893088b70fe4273423d85620f7c0ad823d115223a448e895513e226e44e984bb0ab6116c4f7830f0dde20f453a80570ff2138c30c8c4713ca2ee41fc89f6988f07c4623445b9372156c25d89550562116c4f2833112760c342cd8b1b03ce1f8c3c18c6b8c321922198c6e70661116e37382b103e217dc49d83318a4a31dc37b423d87be056c11e845b061e) (ReplayFast.packedGroup 6 0xf7c3c2879700d61e7244bc86b112e212c534886d150226ea44bc52b10d6137c3b886d918e5222e26684f680e30ac41b0839b10d622444698909135a15a45bd884b14ba29a419b87130e2a123c13e85b300e121ae2af85a916f62b0c38a4185887e1f5402c88ad001d02760c2809d026d20065588b7a84ef09dc1ee474792aa14ac0288997064a049c0728aac87bb255433389a884ef0f7429b802504ee252c1cd8301121a225446a82b106c21d1c428884b0f3e297453482d506721c4c38a848f02aa025c357818915891d1e158836116f611ac3a3857502b2058419c82d50f3e1ed22bac5750e6a20023bbca8b05a909de1ee8537056200941b0839b04ee2514478887510d60bfc445871510be21743cf884d0f662dec5fe8339066e15642b6812d0476098c3a687630f12225c4a8877711e70c0c4904777899e14ac37b84f509e61b5c36d86e7177e02d40668b130aaa20643bb82d8912f0c4444b48af8032206244bc263115e031c16c81cb112d22be004809705b2225e32081f291170bfc2d68947186221644a8486b90ea23c415883610ea621ac38a885f10ba1e7c42687b317560b545bd8339066e09840e580970ada1d343a887350f121e5c3bd81f3026e1a4c035824690d71d4c45b88f105620d842d985b110d62144425879f14ba29a416a8339066e1c4c04b888a90d716b44a385b10b661d4c45b887511e20d845bd856d10d61bbc5bc895090d70ac441e883b00ae1ecc5348bab066e1c4c132886a84ef0c0413b47778936079c2f581e500f2088a33ec019106909de13b84cf0a6e0ac41b087530cfa1dc4428884b0f3e29745348bab0ece0b5419c83370e261c540f4809704fa16cc09b877b0f2a1a9412347718ea60ac41b08b7b0ada1d1c3bb871510be217443187710f3e1ecc4078a5905aa0ce404b83e30e5e23cc3a6477796f6156437682b106c216b444b8777120a1b9c28e8bb3045202d450e48978e7e2d1452c47778b660d843a38b7b0ada1d4c15888250e6a000c01d877b05ee04dc3d487b306711d4e1588361115d19f629b82b106c21ddc428884b0f3e1cec52e8a6914b22eac3b382d506720cdc43687130e2a07a404b827d0b6604dc3bc877b0ec61e5406382470cfa1e143a9800711561cac48b47778a6e0ac41b08b7b0ada1d1c3bb8897123123ce1ef87d90ec623ca44bc8970536228248cc71510be217443187710f3e1ecc4078a5905aa0ce43978735012e0f7c3ec876511e701b40c2817d018e17e408780490959225e44788250dde238213bc89706020ac41b08277115f2ff4428884b0f3e297463f42779202222429b82b106c209dc38a885f10ba1e7c3d5884d0f660bdc5bd8339030a15b41ef4277919624044448537056216b441288ab1356213413b892a915716c42d982b106c22094428884b0f3e297453482d506720cdc38980b7111520962d885b305620d845bd856d0e8e1cbc3a889fd104a22ac389885f10ba1e7c3d983df067122ae15883610d5609f419b86a10f6a1e7c434474785621d1a44bc901111214dc4da830f0dde223e1588361107a20ec42680570f6629a45bd8bfd06721c542b685b307bd21ee42a880f0be921ce2b68c78812b0254262850490df0a9c366479d8cf6091a000c029004e00040864799889202423bbc9170cde23f23b5c7a3159204323b4cbab0ece19ae0f48a0c8957103427943df85621d9c16a8735012e1dec09b43dd804a0f7c4ee895506630c042b48b7b10a21cec3cf87e7123a23a445482b106c21bbc5d589030ece0b544f781e90176030449d8331138e12e45a4878507ba1ca43a4840113510f7e158802506c20e6c1ef8895121a252c255866b00d61dac186898d1262326c4de84b90b7e1da438a476b85620d843b5871510be21743cf8ae5109a1ecc16a8b7b0672030427081851262141463b89bc8ed70ac41b081890b7e0ce44de87b50f3e0b54060873d98ee24c2335c94b0a6e1cf4180890d112a0ac41b086af0cd61c4a39ec94b0a6e1cf23b4c85f10ba1e1442687b316f60cdc2b885730cf6074c13187510f2e091a39ec8d5112a243418082b106c201c4247866b90be21743cf884d0f66240c3b38b7b067215c439e87750e9101c6158836100e21d543bd866b16f615c42b987490e8f1d9c1318a5f0f3519ae158885110961e7c52e873d067112ae4a582b106c22764187866b13aa2c2c41e883b0f6629a419b87130cee08ec35181110d16275a1efc2b106c215a45bd884b14ba29a419c83370e261c5413e83df0ad22dec4258a690e2a16c42d9871306c20ac452e833704fa0ce442a880f10a21e7c3f3884d0a6e2adc38784ab11e222dc03889fd0ef604dc06182d909ca072c14044ab860212aa2c4c0c305b112ae3f3870f0e2a16cc389827d10da1e7c1588bab12061d9c16a81e9018212ac13b858887bf16c42d9856916f6214439d83df186625421efc53707bd1cf6158890305aa02ec09b43df8ad22dec428879f0fce0ac41b08ab707be0c3c470891713fa1ddc387813701860b6427281e905011c3e25f8a1a87bf15a45bd88510fce2adc42a880f109629a439d879f05620d843778bab12061d9c16a88e1122e07a405d83de8bef16f456045f18b7a2b9c3564589919e24141ef44ab91da22cc1efc15b05e716c4179415b8eaa12ac4fe402582b600944b583df12b1)) (q (ReplayFast.packedGroup 6 0x2eb266ec6230f09336e1828800887b0f6c21e487b834e21ea668c4bb19a1336636c871e99af03c428247bd8e6a1ef41b54cd5837e1462669c5d30e4533460608c8c999f0ebc3914ccd8f0620ea5fbc39f17ed118e23084631691332e0b1815f167133262e38722998f0e845fd8712997b095c345463b94ea18ec3fc402f805e00cc65e4cc5834606741aa4cc38a42295a30fc61f0c421ca2660c3270ded32fe34f861f0c42283265ec2a9047132ee3ee87df16492d0e25c80c116862cfa65cc12b024e064c0e14cb780fa0ed265ac3ab0e4532ce3c1884a9963069c2fa4caf89361552562c51b1589242e10d862512160be2656c31f195703641724ca9883e10844ff438b87120e2c0304aed8e0a1c0c324817715d9318625d8c60994f265c4d483230cce2552273c4b901821fa42734ca58b562f4250eca1d0f51328e36d835306b209b41c94ca186a609b41ac4c9f84f2073c1224c9d8da20b4a487c90f0032005c41b4c998c420acc3fc4c7d807e1cbc63e4c9194161e0c17b82f50c4a039c0758a00991b0d842b182d514fe1392645c317154131fe0cc80fc98fb122c0c789fc84ff0bdc13f82f88833130c20c8506856b02dc15a82d498f3006400d804298ef16e43564afd89622bf2639c515093e10a262cc62d0d7d315e366826f0c9131462db89be95a31e0c5684c458966185a61ac4bb0a8130ce052803097e70a9c3644a3581821cac51a82d4977f072c1308246977307340f94b7d989e291a3b5c029004e1cfc52c876b10e12dce54187dc96a706f43084b4593122cbe2db898a96432ecc27b858b07d2104a3aec4cf0af213d22e0c75d0b812c5662f8712961718ac3984ae78a4e1bda562c4cd09e92b062be8702956300fc01d85068fb701643ed458985620d7c2c44aa58ade0d943804a8187d611bc2094a5f87ce13e250dc6290d4121ee43d8b7a93f704b419d491f8c521cc248cc419112d242e07787308f3b0e644fe41d383a61e7247bc9fb16f522b61868b14915727ec16a48978986140a447cb7b16e617ca43fc4b90a0521ae3e2880890af16a44c548258932115237fc6ff0a9d20062b48800900b2124347478182fe0bda3b8c6350dc51d1e0ce80b28dff06742aa43e782ce029c018427782ce13e20adc2b106be2012038c2b106be2c82012c02500e225b449e896302b625741f389610abe09dc5a9885f10ba218c3d5880f0e8d09de49e827712d10f9e038802512da056c4ae8963127a14dc1f3877110be217443187ab0f66203c3a382b707361bfc1b1c36304c60cda37fc56d10f223d42b787490eea0e6c15b821b05fa027437f83388e8f2134380836306ca1d1c3c0882512be0e6c15b8307144d2096373851d0dee0bfc1cd83308f03256447a88791246326c4af82b70736086c17e80f10bea17cc0d6846518b11dc6038802512da056c4ae83e712c623342d68b7912bd1d1e2d285ad12be1b9c28e8a410dee039417f873d856e242a1f3c07107ce25b223ec715073a0e7c38085f305e60d8c2328a1087cf25a449e8c3107361bbc41d8a0b0663086c61642778cde256a0adc8f510f2258c2b4815b12c216a425d8b5310be2174431884d0fea203c38085410a7e099c22f8365066601643c287d507ce19e421f847d0be5056e49e815b060e09dc4b489630ad223d443c892312b21cf442f885d10c61f9c572884d101e1c041b183651936257c2d684b906611cf64b1827712b20e6c491896910da326c4af42779862056a10bc46d0121056e4b1856911ea22ec43c893d0cca25a41cd815b10a2212c42687e70f5629a443687130e2a123c4af85b304ee248c15b82f7185a2fec073821713fa1d64140873112b60fec27142778dce135429282b70451056e4b1893d0cca25a41cd856911ea22ec43c870106c60d9413b815b0e2a217c43187e70f56203c2fa85f308ca1d2415b82f7185a041c10b8c5309c9086647b801700360064415415b92c624f4332896904ee15a4380836506c60e6c47a88bb10f216cc2d882b70e7a1c4c42f87e70f560bdc61680e7042e08640ad473d92c616b44af86e709aa16c42d988f5117621e435186af13fa1cbc34e869912ca259c316887f0dc509de49185690e020d941b1839b11ea21e413b895f0b5a12e4436885f10c61f9c572880f06632d2428285f508d21cd43c0817f035909de64d895880e3009413b807112aa0c044aa833113722e0c5bd88510e762b943d5879f13a60ac41b082d5016a1bbc4f788250e8e24ec5bc8b7d138d0cc619889dc80e309dc012873d060201c23b3c84d16f51d4e2b48bf280e309dc01280710e7b252c4a48539873621aa038c277056200941b0807113920e6c39e879b0e822974534885706721c5429c8b7a8e7b0e6c3a9873d135e0ac41b08bab0ece0b540f480b50ee2212c5348715104b2de461747719392243444a88d505620d845bd846b0ab215943a68bb3185e26f438a84c110be21743c287b3067204cc31287308e7b272415883610ac62dec428884b0f3e29a416a871501821cf4617475398fa27621efc83d10761ecc53483390a721c52038c277004a0e6c3a9886b1122234c484888f0dde273c038879b0e8229a442b88250e2901c6435890911a622443a9807109be0ac41b08bab0ece07a444b892f11561c5442f885d109a1ecc5bd877106720cdc23584b70ea2) (q (ReplayFast.packedGroup 6 0x7643244e0386e20dbc0304e01855e20ba1bec37d06f601826ffc7030e0a0dec2cb4dfd8d2627126fdc693138137e62668df78cc6266a6fac41d175937ce35986b5002d346632e866512992c7e58f8d189a3f2c7c68f4d11963e3442008cb1f00212bb658f8aec959f2c7c5674019963e006200bcb1f002d006e58f801a984f2c7c6134597963e165a2c9cb1f0b252ae658f8ab8961f2c7c5874387963e0e1a50acb1f1429013e58f804e947b2c7c51e4061963e01826f8c2670f79333625c8ccd0ddd37be25e84bf140137b658f85850b0201826f5c0d902de05c465586e109e937a613982109bcf18bc31888348cfb2c7c00d867c96b72c7c2ed85dd16b5379658f85cd17fe2e441d98a3d1726145c26c80fc9a3b2c7c68e48af963e006c4574de3814a03f2603c1a3180d378658f858b0b1e01826efc5810aa9377634786890522096a6edcb1f0032005c00d88109bab1a246ea868c9bb31b5c38d86889baf1ac4344868d0e42375631a828f04b5374e58f858700221c126e8c17505c92c1e58f8b069b9f217c40685ad166a15a45fc8cf90d5e17cc5cf870113fa118c133872e9b9b0c8c37d47478dbe1b740d087469b970084226825c9b932c7c22480610afe04ec2a84d9f8332367a6e3c14106ad3716128868a9b871a944b34dc1837a18526dfc29d0d9133fe1d783ad043103ee07d80728fb7067c05944058ad216b45ac84b910be217443187e715ca21344078b491672140c3808cff080a057c210869f0fb536f63618dbb8922085a6dcc85d140536de1cd82b705f936d601289569b671b14134808e9b6312e425d895f0bae25826d7c5210a1d36b63fc885d0e3136ae34989669b530adc4ab4da788e211526d2c19f0769368e2ab854f02d6052a6d0c05b0b45367e055814a98f32c7c00b8c789b3b1d4c4d785631391366e23b85a29b3305cc1c94a3389722eb436a8421083e1ebc5194d97851e1a2a6cac5df1b271aec38f4d918d7a1c8250eca1d144d363e58f80190036005c41c4d8d852a011658f804498cf1b3c6334c8d8976323251ac3111469362e1668d8a96870abc5a1459d963e059c03045998b3201742ce4ca9807e32a2646c2b11919362e386802499a30ac46684b4386062d0a5c3c085170d2e9e31a8ba69b131b9465341d384c6074a6a7c4991a9d340e0ec8d0298ff02ac63f4d87963e006400b801b10811dce58f8772808b0064022404b936e27c402589c49b0b00841054d83856e0be26c0c2b7105d35fe2b48c6d169135f605a84e89af70b1c3714d798b52157c2f94d7794ea2d226bac30505a935ce56e85309ae321241a84d6f8ca62cd26b6c0c106060b526b5c31b05cd35a644f8b3e9acf1b942b04d6583b20832533c4d514cd32962108ca49ac71ac46b0c3ab0e41357e15782f89abb0b1c1a84d5b86e61c226acc5b10d5930661578c189aaf104c6aac01f0061354e5ba87129aa311ac23285fa9a9f0fbc0df4d4d8b5a289c5ae8bd09a9713042db8b189a9300740a54d478e2a062c2824d458ae61c02200c5710802138a6a1cb950a7d18ee31d84069a83136c37145f795c229a42fb4a2b89ba28aa69fc20105d134f642f87e71a7731b42714d3981be0ba269bc4510a9d2b6e1888a3501822b6a69ac1a90be934ce1f881be9a6310742608b249a5f05241ab40e3823e038a3edc7db095934b63ec84ac9a5705242aa4d2987da104a693c7f91a4b1ea45134a2f8982317c67740af815e28ba094c129025602940814d2381b213d244fc6d3113d34860ba8427003e037a68fc2c105c634761ba837700c1346e36b868a9a331b6c1a9835902ee09b40304d178fc2218a689c4cd1a253456318864c9a2714742794c3d898e30f2688c7030b26343e1bd870490e721cc2f985f5095205745084d0d8bc2333a661c6e71985342e15486cc903f1ee440f4cdf8af22b12657c059104e1a82477c4cf195e2c4a414c8ef0032006c00b8828912f0abc66f4331866225d21c5c3d9112d0046008838a98f3004463c4aed80222bb2022c01100892b3e0088ace80eb004403a4073802201ca021c011008501de008807691cf004447340478022011a2cbc0110b2d164e0088592978300445e04ab980222ae21c3c011070d2c1e0088b06942b004450a406180220182684c17702d60d52683c5b70e21341623784529a0709ac12d41c182e20702680c2e505d20c741064b0f80222c3a67fc5ad0be533f604686128917141c2458504821703b408548f791ee291a67dc41d0982169c2814cf98b7a1ab267bc1b707a533ce2608cf299eb1a943894cf38b6e1412678c4b10d8533be2db871499db13042d3850499d715a45a44ce98972141a673c54f09461a22672c6bb0bb61c9a0c1c18103061c525a6c3fb1419228e2b18700910712ec2b184e480230044441488b8a3e222a44dc2570d2121de14b83b68cd707bc335441b8b7a106c28147e98326040a2e0c3ff0e61139e38a848f0b8110c606084b909ce0b543cd87a315c22b2421847a781821fa458e466989762c742db8b4c831b1c041ad8ce0806704343d382f8805f10745f4401180660044451866110ee0c8c01740eb8cca206201ac5590e0100561d182f7031a1c52009c3a301d60bda008c0150026004441686690067226c01a80330c9d338e26784f899c316a438a8541072a04b41a94cdf8c36) (ReplayFast.packedGroup 6 0x36ac4b24f43869e1a3a7a0c68f069e1b8a5cdc6df0a9a2e6a5eac2c717a93cfe0b980b2868f15541a3868e9e730b1c79c4ed78d723b5a79ec54f0aa211bc0a080609e770b243714f3984b20d6272fc2c106da397a79bc40f1d393cd62b489b29e67051c2e485529a730b041b68c8b1a713cc62e3860c9e5f1ac471f48c980fa2322774cedb1dd13b862678ee109e93cb62678ee11c6a2ebc03d86169e5715a44ca4efb9df62712415c82b130d3ca617482e3063e037a664c6e519913c9e0df85109e4b2654791c7011d5a25ba790c0731b0d3c7e25c89869e3b03b439e4f1b893e06fa78cc2e707860ba2055c0ab00853c5e36c86fe9e2b26044bc856912e5390e72189ee81e703cc4dc4ce7889e339a789c9790b5a25d2058c16901613bf64c38efd13293c4619d83371e1f061c09b424786760ce413d82469e1b04ec0304f0b92ea3bec5bd424b802e04fc12580609e13171c77c8f078d621c92782ca5910f130360b48c0c9e070adc5d64f0193562c644cc4eff87c6243277ec98d19d6262277dc9bd0ad226aa77ccbaf1dde176c3924ef781de32a277ac0a500853bce34482910d1d1e364e289b712d61e3449c424b8d7a092c3454145828a01ca778c7270a9e3bbe24e8bae9ddb09b41744eeb86c20cea473c515014a239a12ac63504aa1a2a772c13b028a3b940304ee9932e3b9e4c48b3513193b862a78ee10aa93b9664980729dc7271458c89a69b530abc6d44ee1833a185a76fc9bf1bf6271276ec7111db71a944c8485b873626023f4c12b10b61fa40934ed99502104c23b854e9daf0a843644ed5802e052a769cbcf07a13b464ca8e5d9cba263a767c31905c93b36147828904e93abe1f683eb09b61a3c6cb89f9069a155c0d18eae9d970c144b24ec984a21a3a751c1a31d453b1e332894e9d8b31fc2884e658bae399451e8b909d8727144b58c19127139962eb8e649d3b0b0474e4ec1869a155a75fc19f18f1343e6878a14805f25e449f898312ae25c44ba8925043616b40174ebd89d6109a75dc97f16f625a274fc4db1d3d3ae613687049d3f007c2288e9e9d6f15fc0304eb59b86280a759c17502ee0ba2758c97501da2492757c4a300353ab61b089589d570a5c5da4ea98036006400b8c249d4f2134752c70113293a8e03d819b175e155a750c2b719993a7e2ab816b0336052a74ecd1d05d13a6e0cd807309ba1542743ca2b1d0e153a74cc017093634ae26e8d2a96db0b145b64e978a32143c2928c7e9d2b11bc1f5841086630cc44a34e9392fe25a41588338800300044384c5f8c46317c67a4e91804a260a747c83b14d23a3252dca5b10f93a3667a89909d172fcc0304e898d4a1c62743cbaf07d601da742cb630e313a0e182896c95bf0ac452e8ade9d030c6c172420f841e09d273fc9f3132539f62ed854f1cf7136c26e80769cf3006c00b8e77984a363a736c41d0a2d185e0538e6c877f1bdc1df8616871f017402f838e9ceb07dc13a4e7387620ecc00c4d97852e365a738c1a30336154a737c07b00fa0ee2736c167029539ae1588ade9cd3188c4d94e678436252a732c4d51725398e1c387089cc325d425c8972992332444d84e5f862e32aa72ec6931321396e4f389e10d2627b272cc6a513cd395e35289de9cab23444f84e53811e1b22728c31d05c5393e4f1866112a539364f889c50b5a276a720ce41137d392e30d862313bd392611181e49c8f271c4ee8ceb1371390e4e185ad13b139062d689d4992315a44ea4bd3882a1292415c5691319204623984108f7705040b9835687fb32443c183a117a503ae0ba81770ab2005c00d86db07fa390c40886ef107a21345bd884110560b9418a80ea87fb006c00b817502ee390c377816b00ba2c7c1fe8e250756361a1fec05b0db605dc0b5835704ba017458f8395107629a400b801b0dae1c4c38a86a30b4a1a2422983fd0afe20da1fec05b02a2017400d8017006e1f0c03f86d9065e05042a88559142a161458f817502ee363c42383951c8216c42d98e430dde20ec422873b14d2282c3898a8310a21c0413386af13fa1eec397836b07fa0abc3878e4594020bd2721c6db05fe0c14172882a9c831c5442f885d10c61cec426880f0ad21bbc38085f3060a11946f84e3f80c238f622486889b8f34746e34e3b85260eda71cc1990156040a69bc05d00be0e423cec4db1a6d0e5e1cb879c9a671b7428a8513093e34ca712c0191c4938de23984770c2d35a63f787a91ad138d626788ef175e15523bbc4f9016a1dda719cb4909c612ec4dd42bf857e1e0a718c0b5025538be36f82e6911703644454c41825e3102704ce09138138b63ba81349c571ae43904e29881a18bc323403189ee22d40184e27936e2f5e5eb89b0991b03044b78c8d132917f62fe87029c4b005c00d88329c47128c0d182970031388625386ca9c3f1e243a647458036005c00c8022809b1d140264e1d80c2103c2794e1b8d26268a70cc5291bc213d270bc0510a5e049a70ac2090c9937262e48dc88a2f12e45d645118a22145a709c5630a8538461c0837f00c1383670685509c1f133c5898e0d8a9e0504224806094fb1b9c28e8a7c98030dec6004e0b8616249a1efc83d109a0d8415883df16f5382634989be9c0f1b6470386b90d6e0064669c3af19a5095612a80189c0f1b6466c8721034617441d680189c0b))))) (q (q (q (ReplayFast.packedGroup 6 0x4266333894a9f433e8423e50978b5a2d6284ac01f01f9424e1cd8972a123271c35289c0a11f268c35289a8a11b395c4f2508b93661a944dc4ea9875e3aa48324c25802e006c612508984de09cc1e850878d76419c842c6d70e3d420e75b9034a1033db44ed4b37a0c633647978b36a0a34144392507f896615ec299507d860225a283dc0ed060e0be283cc3ad075e3ec263dcc7b138541de0ff864ca0eb261c4ac8b67124d41ce24e84548597008431782caa0e333344c4444b80f6007c225814b0aad41be139816900c129265248136a0db186c4b24adf95be212a65bc07b196d41462bc9050a0d73adc2a850699d6e37242a7424b84aa092c03a4c63852e0ebc6ed801b00321d1400b884710460adc25c8c62a0cf1aec60f5065875a0ebc6c74ee588923b92831c6b9075a1c92830c3b300e63fae26e8feaa0bf0eac817505d8d1609447074dd78c5a3e9a3ccc6b11bae1e64361505b87a60f3c1538390a06b15443098ed58322059476a4b37966e14cc2a784b3096240d259bceb70afe15ec1538abd166d41663118990a0af1104030505584320d846ed50538d62413a828cb1319c6066c30b504f8c5a365c3458d030c9940b612b86b907623eb4816868ca09b0a3c34685470e05412e3588eb90e3d412626285af140131e635c8c78a08f0e543925045861e21a2821c0190036208a820d03f13413e7e2a48f9e9e6b3cd44f4503f93623d3c4df503d9332266c4ad84b9201d40ee4ba89711cc22c6281cc07b00fa1adc1da8724a06f007c01083f505952cde76a801b166d40d67cc84549f5333542eb819f0336155c3748fa8a06706ec3094fb986420f4a075c01901d5376626785510c2e13e23ccc7990bb602426ebc05d00be375a3ccc6b10e3e1c9436b8dd91f4e1e6275cceb91f713d2631984511e9140c6523895897471b740a48ba31a5d40be1d883b31b0d3ae635886d71d721a2a816c6d717361c8a7dbc05b1f6d40ae36d82e4a05317d44c64f2f875e1774392484f89b6213a6ebcf2f1bae0182813c3b31ce6006c00b884681ef03dc0214dd78dae11246eb50258bba361a811c4b913114086128901d141e20ca177c2ef0ff1407e1f38e34a03b094469741dd851a0774112501b829201da80cc5870e05374e224837c9007374c381457780b2200c2bb501784b2079280ac16d02de0b9210bc6c9042e1a3215fcc53057e1ca2712d0051c4a20cc12b8d2ea0270b1c1ab5011851e0d4a807c2b10f052d062a78b410aa50bee3d782fa921f006c4874f3b9c060e9c1e846378c6e3cea806cb691345402e4bc82b112c5402604480850bf53f8620e8bd09f4316c42d98aa51fc21d247d08712a00f259c1b0897ca00b18d47d380190d6a0952801c97916f6258a800c3211fff06f41ea4ffd88922e9a7d9c8470ad220da3edc2c91f661f6c00b4ffb8c6611447d38fad1f1137466e880609ff305042ab4dc78582371c0304fdb89663f6a13ac375054a094410182749fef0abc3c24ff59f62051c7f9cca11f8d2e963198ba49fe33b043464fef89aa05241648fb315560d642ec8257002d3fb631a88ea9fd70b247d94fe99f4e006a707cded1c1d3f9e46689789fcb005c45747d78bea17cc0c187550fae11942564fe38d5a315438a4fe1954a31527efcd1d05823f761a9835102823f72427c633109d3f7612880609fb711242bd8478982b1abc60a4d4586d235126b2c26b1ac93f660c88fd782ca02327eacc9f0cfd3f4e7e982730c5a080400884491bb93f4e1048a150e110c2e18589229fa301ec2e483f293ef015c4fb4fcf860a256a7e6c30512b93ede26780db1f6d27de4fb8a469f970d8415883369217189c4854fc9861224fa7e3cded16253f0e7e189a68cfb0ecc1d880170cf93f1622a8d2a9f8726642b4899e9d333a64515467d87620ecc33e4f9b9f3639f233ec67d0cca22ba7e0c5db146d3efe4d3841d13893ef600d834b0896155a687cd0f0e053eee03d83b69f7328543814d2f859234ba7dbcded09f13e5e16081491f2e28aa7dac4db0aa2153c0a0844500c13ece0a48a2b19420d4c2ab8ded1d6e05dc23885a29f63005c33e4faf8dc20d627d6c6b519792f8e6cb8be29d6f15ec75b4fab8a4637027d4cd4f0a31335600d8c7919a93e9e22786b30d113d561d38f549f4b0d9c3804fa389e613e406c85349f431abc3aa4f9f994237b27cec2731bd93e6e22580769f33112c00d4da180be36825edc62f0c6201d45ed4f978aae11c468e8f95958e0d5c147825c9f2731fc28c4f918c5e3e3e31888409f1b09cc1c94f8b8c5e18c40214f8989b6006c0a385569f0f1ae43924f858dce14627c1c39b132d3e0668e82c11e5136be3738dae9eff18241e84f7d843625127a9ce9d058209ac7a94f7b9eda27527bcc6b113f13dde35b87249eeb0a9c70182749ee709b43474f719c060d5251cc37b14713dbe4c089a7138a276c4db841d0b5a0adc28b4f6d8d26275a7b5c52b1a453da629386109ecf17542ec801a9ecb0b043714f63883a386e70d89a09e6b3cd44eb4f6185820db418c8f5f86a20a141e64f5d934226c473689be9eb71b6c1a84f59936a12e44e14f5787a20a8400d4f5585420f427a9cd1d06a13d464c4898716a2249a7a7c4b916313d3618489409e971a4c6484f4989b61bfc6738ef300353d1e3728bba9e8b27045a189349b57) (ReplayFast.packedGroup 6 0x260a82ac87b1b521b946648ccf20c61bd47e08019002e415400d82ff19fe1d144148847215620b23d3c7a703720e3c86589f114a627a43118f6ea1971b9419a8fc120c9431e86389b88f4f0e3c52987a6a18f26bc4ae909312562bcc5b18c188f4f06e46d487a7218e25e44ba8e61130625f42d68906a18f0e3c0dc8da90f4e431a864cd730a9d431e7748024a18b1ea460c4ee9952a0aa419186d70db243042a78b01175e191a3d3c6e5066a418c37a8fc1075e0bfc1929055003633fc3a28019002e20a47d987a7108d06e60dc899494a7431440242cb8a5a294a0dcc38f059606e47748fd712de428e0279023132e0e6c4c38989124e26148518940a047081c18e8af7046b08e411a829f044932ee4f5862319753f5e296831f0df53ba63728cc90e3e0a5c16e83b49d5b184c7eb855283730b2c0dc838e900b18b432386491d2a20120dcc1b91311294e19386fa837336a452986d70db233745ee8e39037225bc4c38927130a256475680ed060610c20dcc52d0df60c9c0288123037206d40a58647003e3a54213854e99bb1b6436b8d730aad294e6d486f50de60bfc296896f130e249c4c289591d5a42aa165c995218e0b2c1c78ddd19ba25e44ba89830b5a3ba4529903a99bb0e3c86382cb1bba261c66e89bd09720adc8644ddd8c5a191c3248e95041208046ee4cdda0b215a436f862d0c5e18c466e90230e02210418f835b01960b92863d0c7071d43264ee8ee913ae20bc42e50c7959a25ba862c62d0c8e192474a820503f637726b9ce950c8d2b7631690c48c971b946b98ba885970b2c3728add0c950b2e1c7864b0dca2bbc51d86b90d6e0cd437a83b5064e066c16586dd09ba136c44380730c9207fc04786cca18b19243238e9521773bcc681868ea1630c9c37a50598ad226244cb84b91a7a2bca811c927131212e44c889970c4616b45954cdd856e21444258a691dd203cc66e89ea959b261c4c6856920b2408c31686cf0c8e0fe456650598ad241648114acd959a3c8a751c1710349192e19a86e5071e1bd451d86b70d722bbc1da819b21620b7619a86e50dea28ec35b8aef05ba1b7426e84db15ea01ca16ec19b1d4615442ab847108aa18bc37182dd0c9542c619482cb0dba137426d8bbd00e50b2e2a8855708e2115485882ca871f0e3c801c9e30cbe269a43dc52d12250e3e43d838f05fe400c850831906460c945578da9160a25ec4df8965126626840768361086142e6754899aa143430c4c74b8f8a5a2684499841d171d41be25c861b1a4d400e4d8898706462c121c7c38f161325ec32f8970871f2c241c74ea98cda251a6f4c2a9046e08e40eb8de917e20f52584c87b0df614b40278fa11d5217bc80189b1161224cc4d089e5129a12e41cd903d883a4282801c87b0df614b40278b051f430aa411b823903ae089414a82930d96182c1e94ea98dca33245778fc120c63aa265dc0f31352271c49d841d197522be32f8928871f263c43d89870df614b4290861b115e1bd436c86db071e15442ac82b71312261425c90c8915f1bec29685211b5225644578c638606249a457cead0c36249c06082d50f36197c81e487b90f61b9451d83351f821ae437a82ff154a3e8418c832320ca0ebc67f8c63002e006c6ed80190f3622bc43488229f43265443d8aef1cb92a9637284d519aa066c0cf8f850aad29261cd8569131e220447d88c312821a7c10d869d185a1ea43d687ab109a203c42f8aa51f4121ee524887b1319292652490a920050e3e06f82e505ce0e3c837509784e60182801c87b21893f0e2b4898690f7292430b90bb1492185c539887b13b627544d789bd2016186c25c878510a2400c32f8fc290f729cc43d502b8d462cd2549c4910d8521ee52486170dea1b642a88a9310f528ce1818a32952740ac549487b825a21ec549c9e313e2186c7b7487b9b5221ec54989e501e62b7e86589a895272a4c84d839b15be2dea549c95f212e259243dc973137226ac4ae8a930b5a21ea815cfc30cbe3242549c9b712e626e485c836105521c0436283d310961a8c1ca8a928c2f294418c86d90dce1bec2a8854f0a62185c708844908da110436186cd05161afa06fc0a702ce037a30bd02b0236185c0cd83ce94630ab43698a3105c9430e32f8984a047256415890231329425e84b895aa0473c8c42890230f0940c65ac89a69493430c2ac90c70a6e25bc4c682ff219a0c744c7861b130e265c4ca839b1b523c8c756885110961e7c3c28a6914ba12fc67a8bf70e260cdc19c895920621abc5df890314914336582898ea18f1bd437390c6a197186c864c4032159431e4c690c592de261c4ca899707362624436898f110223ec202509ba13625ea85dc3232175430e85b82a90646430685f817702e20f5285fc5a3217b11d436650bb804a2c144bd50b9804a25ca1c0c38102ea40aa85bcb05216b2684333894ca13342644cf50b39c9a3b8a858c01f09ba41cc2ab50af935219b44aa50ad96e6138a855c0ed086142a637384d50aa2153c6a78e969f0b353c7c250a784460a5434550a5899e15e429384f29a2b080468a50a3883a12e4850c21b05f5427e08080b29683017402f84490af641a45a05043802e410a3f4c0d9063e14ac3f442fb964a03b418382fb0fed32ee15b8cbaa13b1f7c3ee4ae9883a2ba284dc97512e625c44bc8f15212d)) (q (ReplayFast.packedGroup 6 0x21ec86f8a531e89437e02782cd13c626fc4d0893306c23d3c3f78057115a37a44a650d9859a186c311898f14a6264253dc61b131d223e01a85a5111e1d0c5608a7aa1a343643794e6d86521bea53dc2b1006a1d0c2e385a5059a434413f8a7b1cd93f8e25c87dd175a1f7c20e8c8f1d5303b44944a7b8b8e16941b082cd21a209fc158887b1d523f8c15889c7125a233453d8d6c9fc712e43ee87f9175a1f7c42e841d208226a4529900c9d5318e41668fe31336013c6f48ea89fc70ac425c865f0f061fe4425885d16f6351434f8571135223f444288c71fc509fe4db89ab21be26c4529887b04fd437e43d8639009e185c6f4c3231bd23732868c98721a2262286ccd890df5434625c82b10fba1f7c7a78984959b0a7c3624743806a2b343a150c7864a1bd2566c2cd0c36188c5668f0b92f6294c4be4acd9e162b34166904f97d600927a2c9e906c23d125f5c323055230742f581a317d52b36566896ea0771204681868a959b186c55282cd131e2b344ca4f0b8c4631546c8c5dd0bb6435c6c84c558bba176c37286230c32361c62a89909b23005c00d80190f3220c262acd971c551d0e01a8743209d2d861d68d908e8716943a1888f9cc240ec5b087ee8f8f176c2ee90d71bb51d0e1668b070b4a0ac44478f0b218e1d0c15887c718a9431e78585a50bb6177486b874509722eb420e90d29e170c945198025055230742f581a321a128ce2ed85dd21ae4332447c2cd160e169486c8a33218d1d0e4e389bd138a3bec785888f004a212c25382a90e85437658e893a946728cc4e389c51e16432656188cc946728cc49889db06c22d0a519c2b12192229448d88e513e224e442d8a32a19312e486450db967e24ea863d0c7135543662d285db0bba435c3a28829219a2d0c1b08b071b1d435e37290d5875a38aa866c01700364332869c0170036006441650cd8032211a827d04f12dd42ae3168d96a09f00d44c485a50562261c25c8df5130939b64e28c559cda269a59bc2a50d89297613886c88f8f0ac425c90c9143e2eb220fc4c3083e2eb201ac04d006a186c31189e713c20b345294397809e08e201ac397158201344f6804d0f8e27841668a53009a26d44bf82b1138612e43c2885f0f06212c47089171142279c01a89ef1a8a33d467c869b0d32315201ac397215601344da897f0562270c25c87830f36212c1b08d6d126e00d40de8613134a2cdc24b86c120f20f4c333832112a11f1e026877d8cbe2692396c6b10e4a1a2474a904e872f013486a861b0c4643344f341ad93b2238448b88a113da15a41b086270c4a186c25c870110a2212c42a87e715ca29744078ceb21a61c3c39487310e5a1df43e38779035a118463384070a0e12a404e83971cd5435602689b512fe433c85550d3818615ac27250d183660f4a867c9d9138612e48648b0713d9433656e89e08d531aac3544e458bde362a709c4bb1c2536563748d9488fb0bdc07880ef1c890f8e1f1847c90e70f8c4394dcf956e373a3edc1490fb5319e01f8c668be310842f84f5f874e3d7a7cac2c11f2937963748de49ec30e9c7b04f7580be3dd27a9c05f1ea53cb62788f2c9d37068c74d4e978dce3a5a5a3c55b168d3bae1588eea9d3f3a7c3ce4d338dae34ca6efc4cf1bbd41de3189076a1970b3473f4dcb80fa372a21ec45d087934862788d2081630d140584d0587d63412864c2b10ad232ce6598b7a835b12e458d85f30bf616bc0d650ab809a264a0bec17d026d422e2d68b68a0e327cc377506b812e091a82accb31e45406679188511b521e127e9d071132532ee3168fd30c912cce85789e4954b1c0c2be8aa4809b01345608b3286bb1c141ae87030c5e285413982710c9e20443664b33809a1c0c552c587142a1c1413887a78d9a306c048435da0322bb2026c04d0dce2a5c3d3835d009a1ee4191831911f128764a98667134d23e601288bf92e20e3e333893e86bb0e3c1ae87a7063e1e321aec38f14a6013429b87b906ba26523dcc6e717220cd47e086b915490d761ae89868f4f29cc026478d809e408c32bc9850cce25021aec98d132e15a4791885110a6212c42a87e7103a29a44078ab705e63b744c885b30c461a944ac896f14d21c4c807839d11f6230c25e89fd0fa20a040dcc243164501361c781b9009a0c641ae887b14a21b5c36c86db0cae38442bd90c88caf0b8c172820901be41aa30bc9990b7b199c4a24577898a2cca1c0c20115ed0d7e32b82fc86bb0e3c0dc804d06322fb452886170dae0e042d184770c8d01360dc838f0a6e36a43d385ef10f601344c088a5123626dc4e2896b12720c0c07690cb13e2216c39e8a1d0f520d741af8a75163a1e34233857684ff16f44dc404d90f636a482a8a53009a26ac4ba895f138e24b41cd836101820c0c16a879b141629741988e6b152a04b466e404da0aa21ec6d48cbb0f7223e44b988bf1cc2255c4be8925105e030418180ed0ede1ea43f7810d002609fc6af850709161d5410d841d00991ee643d9055197616f425c8da90f72259c491882f01da1fbc283841d12b51ee61b084b910f60e6c50e89350c461b543dc8e6b025a24a466e8a950cce248250ec0c1060628722decda911122404465895d212626cc845892b06c2306418187a90f56015c3d9882f10be0ad45238fcb09861c640e582410b7a16fc4ff4cbb9976) (ReplayFast.packedGroup 6 0x394468f80b506b611241a38ea58ab2261c58bcb390fce214475248e39f4e005a427c14909ba0b0403d80f50fb60b846978c07162d1f6e0a484dd0166238c3ed40f5819603d405948418dda06b40888fad0582309442086d91e3e114408888030dda06b41608fe900f61bfc7c485590b4a301c1ad8d1d08ee213c20b85031d4e1fba612cb2b184a01d47904e3f82920b0468e82df089202cc47185569ba3359410682731a5d32a62248d1c962f052426e82c11c1a3fac2ab833f0892374208ec6ed035a3c5408e4af58bba41821bac62d0582080480b411d8dda06b40888803058232a408e8e3f15ea1b7431786311f22052458b8ca1041236841ba8e9b1d9a3a6258bc2c11f2e05244718f9505be02ca57acaf51e8a2c5c79f4f458412192279fcd1d00c205047ca4e3f823a044465486ed035a0e0471f8b170dae14c437c4e3f8582347468f82e50412037c7ca4ddd840e0f7247fcd2b1065047637681ad022223fc18f838105822c5c36b86f9023a195a6b5c667130904761039023023a35aa58bc64708de2c5a654c6ed035a044440182c10c5a375c5ce8fad0c9208041048ca91fbe34740308eaf076e301c03984dd019e1f6a654c449162f102c23b8d2b108123fe18f80d58582347468f82e50412035403046539e8e3f0473087448223262447f86ed035a3774351835d0ca604444ee86e51e8e28ec7e085dd121d044635186a50222275c6eb86491f5a1a24345890f04d6051c5298e3f09ba0b2458b8c0703423cfa329c6ed035a23fc6ee835d130e26544ac8f1511f6220435184b9132e16b435786a5132218b46eb8b9d1f5a1a243458a311b0e0fe43f7817b14a633ac28180930fc6194c65482b30f05377637681ad1bba217c4c68b35132e3c563728f471f8240bc785cd870bba1c8a77ecca104b937764c384b911fe1f9c4ac835d1dfa0fe45ce8ddd13213bee4d18667129d3bde3728f471f820864730c5dd1beb0ecc3914ddd8c463fda62ac6e51e8e3f0462a90cd0bba0cd22b5c56b035617d26c8c3b3028e3ce403c85dd20c235fe2288f889a8311443484cbb99ca113c35d8a3f1cf63fc262ac3b1204d23fe37681ad1a1e23fa612c44f0d662cac51f807691ff25644ca8989130e23fc4cb898f184a2632624c7110d463fb2612c5691102230c47d87d7880a21b42d68b59097217c430d82af0f0a0e8440687d6965718cc6a048ff8dda06b43728f471f8240947a38335076623fc6c74b1780f2051c2a8855708e230846d085a306ae05d43ed8a5308aa008412e4a5388a2096403948ff9e8e0cd45778e730766309246fc04d0b8a0c642e386fb1bba180c30088df05420f4c14b86ca91bf1afc361479981e23bda325c64b009a171458385c90f3227144df874518d237ea3ccc04d0b8e169425c88df0f32186c4d088ff1e9d237e4f289a90c363122325c9b10cbe2662246c48d05fa25744af804d0b4a21ec5298da912ce188c7f1448d809a0bf42d2906d12ba257c25c887b1656248a17ec96f12b20bf402685c71fae428a17ec98914f6261c02685c70b4a192a0d6c035035a26d44e1896913b212e417e89ef1c86237c30c861b0c4627844f38cbb13da15a45188d3d0fde123438848df835a0bf44f7897f1c86270c4da879989720a3a17ec2fd035a270c46f86230f32279a518ca751afd237e4da89d912fe237c58389ed0ad212e415b90ad07f22f843e348df960e0adc4f0861b136a12e44ec89ed0ad242b420189a48f8f1f1c7e08b5b20f238aa3e3c7231f8241e227fc207070208d217ec993035b00d40d682fd146213fc30d8b070d9e1f1c4ba89791e2a260c46f897a8f8f00d40d682fd14621f1c27f86230c362c1c3678619009a169458b8c55138e3bec69e88cc98ab37744d189eb13ae0e6c5744b17937e27944ea839b15d226823e3c61b1cd237744d844ff8c46364402642fd94621f1c58382fd12ea39844bc8f15130613fc46fc97314a21b5c69e908b1bba25f227fd09b13050bf617e804d0f8e17ac25184950d850bf617e87c7160e0c6402685a5034606840cb83cf07a60d6c27f89c7138a3bec864870089ff13fc7b789f089ff0aa402685a5097213fc84c80510ad2048438080b5162d13fe25c84ff165624c227fc4b90ad21c04428884b10aa1f9c5728a69101e2ce464790db0bea041c46f42fd8f8e013462a85eb137201342d290930e2a217c5728f01009a16944dc90930e2a217c40a87ab056e26ac6fa89b11bae2fac4d98f7d100e13fc17e4df597d636c6330894498ab0c640d1819707a60aa430b4a338cce26623e3c04d0bba176c2d28a330f8e435c3a290d30972312615b8df4946301344ab904f0bb6177486b8218835b25bc0d680351462256440189870c36263c30c898d20b22652518cc55009906b64b78035035a261a447c7ef0e8729d442687f916ae28c20d6c04d035a16944c4864b8972265c147cc49119906b60d6880312b106b6026864b0359085e144828f042d06b64b18db112d615a480c4035806a09fc4da897f035a17242e28fb10e86223c31189e718d30a8435a86c4911f270c2d284b918d21fbc7a789a4835b09fc4bf89c3136a14dc4478743160e06b2447c27f12fe26d4867874384fe264a368d04d1c5509fe01a82cd0e86223c13f861b0c463c2a13fc5c70b4a436458386d1059a186c311827f059a))) (q (q (ReplayFast.packedGroup 6 0x2a9407e8519008e0fc40fb4aa580f601e40a380731f1209742388f7094933fbc0a483a9074e2aac66a478d8b4605042ab8f8508a2010a0d4c1a9009a16940118aa510062c5c52488ab0f192d965b188d6949301444cb89851492149418f88d710c6203c42f87e7132a26344c38569131e40a420181a71c6213a2524c987132a25bc4c6892712820c1c5244b17954a008c449831d009e13fc8504aa5835201342d28aa5132e26544c688d710ba21347e18f2291932b0c4644a7385823ca40a088e285bf0b7c471490b8c6235ea471d01106ad226e31984511ece1ad444d48d18d9a1b0c145808e87e30fd41f88846835306a432b48c98e023d2c79a484789aa3a5c2ab41a9835242823b8c65f131d10b6163877086bb24d434989328353265c011889306ba013c81184a9085a211c42f88630fce1e7c40788c90b4a20543f381a91319232617f90a90ab2261c4938959055e03045b384e903ce0fe432748478046211c254c6e709aa18b45ce8e951f5a3d042ab85551ece109a216ca73004506a62168edb035110b6795898683533bfc2fa85f3130e22044c28927132225642548b1b0352188c0608def09d210b432d48479dba16941ae80230dce13548548da118423a341ca8feb17b6211c3718519058e07dc02348ab863e2a6a44fc73d12dd224e1938a9a909f0abc3e1484798fe3e2c07e86e300f2067c5ec483784ba0d523edc5571b4e15422e0c0c10065084e384844506f907de1f48646822309cc10940cf89aa143c6a7854e80471bb40d681f70b8207dc0678b07138a04444df8dfb03ee033c08889bf0dda06b485c8b0705520c8c5f590c114561e740118635106e1d0e36c86f4822307dc06786ed035a2c1c3a184b506da0c64100820914a23d8436b81111f2a3cfc0a48be70045044610482011bae2e743a28111109e01ca3a1c1f7019e1d0c3ed8839928e20ce333899a8f872d94389474791561c0213acb73163507de06786ed035a1d1c13a82c1096a0db40fb83ab068e35941a8473999620f3a0fbc0cf0dda06b40fb8405982e185a0fbc0cf160e1d1c20289d513b63db43a389d50dda06b40fb80ce880b09d406783190dda06b4160836d05ca02d47b084b50e8e2c1c202871706a20e54801856916721f8c53487c30cbe1ce44d447c3a11a2cd44f2471798463592202c31905820db417280b5096a2c1c07a90030ad2101459c8d65041a1f8c1a8902114d20e544364275819e2c1c3a386ed035a09d437283ab18aa435c7e087231cc2363c2d29043121e15a4357cb5921a509d63e180cf160e1d1c37681ad106609d480186af11a215a42d687168d5f1abc4b24837960e0aa41918beb21823e9c706805f11251abe2b4889911b2279435782af0b5a0aa4242902b0d891f0e3a380cf0dda06b43e18833982e36c44d847c38e8e033c37681ad0f8627540fbc1f70faf19844a541f7960e0aa41918beb21821bd4515879d0db220dc706825903ee3dd23e1c747019e2c1c37681ad2006101435787c30b5a42ba3e1c5690e2f2d642b488c712b626a447e88850fad1abe2b484b911322364488896513ca253415785ad060217c42428b3517861abc3ac90411eba1fdc3d7890a880b2c1c154832317d61bd48608a2b0f3a1b5c36c86db1f4e38342a8805f06de051c7ee90050d8a3eb47129043072a1f0c03f86a30b5a101438b4747819e1bb40d68b070e8e12d41b68319040208245288bed0dae3d844198f951e7e052458886470d86102c03b86be906708241008dd7173a0fe408888110d861a8c41c8833113e2cd442f87e719d6211c42790cc913f20dc427890e906720cc4278e24907320e44278d8e8e7315a42d687150e722ce2420c44f1cf615523a3c0cf160e1bb40d687470dca0eac62a90d71dee2fb47e087231cc20c942d28d8f121e20a42b48b4e8e8f033c58387430fb61d1c4d7895d136625144dc8f7d055e422c18085ad10be241c3d58815113e201a3a3d0990e8e210436b86f50de60c9429848418ad212e45188d3d0fde21042d683dc90832c6480689a88fb7033c5838beb1dd11d1e25c896b13d20abc31187dd0fbe42ca3a1c62d1bae20141548653910e1b322e0c6e50ca5033e0678988823b1f9c3c284e305760ae42e0411188163abc7ef40cf823a044440180cf1da10d1e3728b3a84eb42044ea40cf8dda06b408880f51e2a033a07ac2c10c6a09647d6868b0d6600640a383571ffa3472067c1110dda06b416080cf0dae309413a88c90dda06b408882c11006033c36b80f5184a0d1c6f9827502920edc00b8ca1092a394a1a3c2750582301c0d1874706b62e6c05a8d2a84eb052436e8ba31952155a07ac0cf0dba1b5c08886ed035a0b0413a8c25029203d446482570aae11246e340f58dda06b408882c1023a200c06786d7184a052418e80f5076e3a647f583530ab216941ad8987068e38bc05a8b16868f1b7430c82e10166039425c8c8f0fde1d0c81889e281eb1bb40d681110582033c36b8c2502920c7437c86dd01ea14c2067c1111006047437681ad05823eb41a38841003e13740a488e31ba201ec07a87db019e347c71f901d158e023c85f8e9a9a3f0b047d688e300f613740a480f50fb602d468f82e308920d6c695cea51a552b8e25c8ae2868f1bb40d681111f5a0b04401831d04ea210426e814911c601ec07a884f0fb6) (ReplayFast.packedGroup 6 0x3ca2046c0dd0086008c68880fd011a1ad472e8e4e811b023406e804300a2008c3618605096617fc300807d1cda1bcc36d8221050e007c7e242878116048c5ee80e102e6238a110c6d71979023606e804300a22edc011808d096601e46888feb020608842bf86090c0e03840918e6c844314340a08061053a1b12046c0790d960a2414e8eb70119070614386c481bb008c0e080dc811b0234296860c838317142e48d8681bb010c07e80230c6e08841db807b028e1e3435f81c101ea037474d80731fb63adc68e901c8f1b0b0436184b31a3a36cc1ab4221804618dc16080431a22088231bc043004634443c68e6d06521bd436c86db0c6e0edc03d81470aa2155c75b86070d861b3435f868504e20d5a40ccfe5208619b4869478d808601440118d1101fa14b437d86f31c9e1b6431b8395076e01ec0a381b5033e154409185590af615fc75b80e115ae40741ad82710d8a1a8c6a98d888c6f1b6c110c22106ef023c134827106a1088636281b11836361a0d8c07b03be1afa021c0230596013c02185c50b92361c14f81b1063a1bec11b8601052a1b2a0d8c0230596010c2e285c91b0e013c31b829f1a220ddc37986010d99010e01182cb009e34440218079053e06c418e8237047238ec11082031fd601d475b8fb48363010c03c86370086008c165804f01fa34441bb86f505fe0a7c03c807d00460b2c0278acd0d6a36340d88233055a079c7258edf0f1a389a3dccdfd137d1e3625c87830f3641d2286c2531f5e15421bbc29f0db606c4566422b8db22c7c2a841b180f201f41488d8d06b20d4411981411f19010e01182cb1a2203f402182c116760c7436c86fb03620edc7f58bc1040607e475b8fb51046197c41641b1828e154475b8607054a1b32021c0230596010c1db8d8709621432021c02300f6051c0d8819504561afc02186c30966181c7e8404380862cdc75b422b804606c41ca81470596013c07e822b0db21b6c2a89069054a094436686c506ae181c35182730df608cc17f82151b12213c3c6422b8382008c16580fd0de61bd417f8377054a08b41158eb720d228ac7998e9b0dba1b8452981e486ef008c1ca81470d9a181c2a884b7130e26241bb82af0f1b256c32f896486ef2e3c83788ae8363051c03d82cb1a223fac0ef80ff0d7e06940d88ca30de6182c36140fd804603f42e285c906ee20646c3878d0f72211c0a080df1ea601842598afb1509211e1608ac706b234741428a848f1b17241948e6d0dea18043c68877176920661bb802301fa17242e2852d1fae1bcc254878d0f7321dc5db478d8db61b5c688878d028219247c68d708f1b1b6436b8ca30afe35cc2aa4377804603f42e485c51b0e0ddc31bc87715990dde01180fd0596013c2e485c51b0e0a7c542863702820a7c3668acd0c020a4437986db06b107de3168fac81fb008c68880fd06ee01f425883b71fd61e343dc808d0af615fc75b81f718360ca413482711eb61bd23c6c4b1059614360468eb7054a306a046c6131fb202342a8816f17e90dde01180fd0a1a1e343dc88191b0e0ddc2bd857f1d6e2b5c0fb437794560ddc53982010412211a129ca2b04a60924423cfb500e90dde68e8377096633f240cc7b91a220ca46c38e6d0dea1b5c36c86db19ba050432486471f1a212474a83510a9e181c75547b980a234442968fd70de61b5c36c86db19ba050471c8bdd0c92048c3238f8d10923a541a8854f10ee0edc14486090d951e36011850d0596013c6c3829f150a18dc2bf814107e518de14f8061159a08146c682328a1b2e7474a8ffb084e1044259860d0a5a3ab207ec0231a2201ec03c814719ba1bcc28680fd0d7e181c361450d973a07040ef8e95084e39c21f6c64f0c920fb420844a9a1a6124e3338fe4891b12344ab44258c5a3b221f8c2af1ad907de1048f808087051c0218f3283bf07040a38feb1e7201ca0e0c07900f635fa0d4c20905d103f60a38f330aa23a5436e86468087183c2368fd08047008c02185d70f71038e15086c48087008c0d486e7152a010c52888f88087008c0d48b73173612a402185a51936176426a86e701c618dc2ea8e4f03be03f47b382a10d8a0e9c351829103820d6c769835483bf0b1c00c86e3074e0a8412981df05320d44351835b03833954464871081c7008c0d48b730086326c2ec85d50dce13544858a510dea1bcc28680e301fa3d9c31783a70542191c44386cb08160a4479d8bcf1ee1038e1648149002e02cc471817301c503f64168667103102c644e88dd122a2842023c89911b22444508404383522e6c01190a91b4212a437384d51936011c31b804300420b1c37181e301620ea41d380fd19aa14642498a3d0d8502c61a883591c063a5c23a81bf09421b0a021cc9b0dce135402183f10dc602c41d483a71f7902c626a86e700862a940e080fd1f0a14642ab842501623d5a023c023193642a437384d50dea07dc1de83a9074e42f466a85a316023fe2021c04700861462254cb9b16e606a401184d509521e3444d8a490dce10b44234a498bb217547f783a7002d211e40c882d0cda208a3c6c0230dce1354423842d0f19211e26a8a488f1b008c3c68449108e3fec02344a98952008a3c6c02309aa1e348544b9b954606a25b9c02314f206a258bc96b055e25ac49c8aab86062d9a0fbc02309aa1b9c4858da11fd6)) (q (ReplayFast.packedGroup 6 0x1e7476c8dd895273e9c36b8fc08cfb0b7406783bd0d62383c416805f1b8a024436386d7054a19f4393482d8d76113c51f882c94e7197c4ea4a098a9e3b942a848df9b22361a437c58314110ef61de82dd10de23e45ad441f8c4a107a437c3bd0bba176c46f484f84763c42254cf0f06750ef616e825313250a7654084130d1a11cc14e437f9492198c332862d153a250a14ec2850d8d033e06783bd099e21bc2bc854f16521e94831829d109e1adc7778ed5206a376425986c102760ebc03083d106fe12a2427c4cf0af2153c828872505122eba1fac52916a50a7683183ab0292051c78487250e463e6414e43bd85ba264c267886f019e15e42a7884f077a12cc2588baf08aa3edc1fa8a7300c104463498110909f213c267886f019e15e42a787a5077a12c45d790510d723b54308852914bd213e43780cf0f4a051c26785790a9e0ef425984b108aa3e641d88f86877b1e942bc8f310c2614a47ec40cf85ba033c1de86e90f8e2a921decaa5109e37b42c083bc909f033c4378aa5159a418c267854f109e3bbc5498bae959b0b743e386db20c60eac39286b71fe92a9616e80cf1325080e1528203047129ce7a28a488923129c59340cf819e16046f68253077b0a9c3d342538cc62612088c9a30cbe277a067c86f099e153c2a88d4f019e0b7412984cf10de15442a78111092238e44278f2d175e3be458084f5077a0aa41e0853514a70144090484f899e21bc2a882dd1f4612a40cd8dd889532ca426785510e4a1adc76a8dd919c613cc09d83e7023e416a248c11104a6133c437854f09522a047778baf0922213c52986d71e8a2a74729484f822212a4267886f0a9e2a045d78b29109e294e65b8ef0909f1b5c4f986ef107a26544278a2b8cc6256a427c9f300ae2df44b744a985ba2ca45398ed082232ca412984cf10de15442a78a2b028e3e64254811107561c94391829d97c20a72254c4cf15023a1c4578f3c8223133c437854f04a615440a38f99145604447c7864682230b7459484cf1f4621bc2a782530aa2051c7cc814114560a740888341069a12a42208f9b00c2213c1528e749493197433189a0909f42d44ca86931d8d0a7635b84a882232ca4267886f0a9e15440a38f99028228ac39386d70db612a422084911f360184126884f06a20444724425390de418c267886f0a9e353c2a88253019f1ba406785190a3e31fa129c2dd1652133c437854f00fa2ebc03c85511f46376435c807d0762050412987270db60d441c9850d053921be2e385db149216040488ded10de171c2ed8a490b0202446f68a530d7236fa529c5dd0bb6361a524cb290b8e17742ed85d705ba294c7d88e5b1492103c5524a538bba176c52988df91f2237a529c2dd0bae171c5298a73081e17742ed88df0b8e176c552c0910d721b0a539c4cf19c613cc29a80cd1f22191a529cb291cba293632e89e29493133c67184f30a6a03346f3864691f31ae407148df8cc6434a464c65d208522be0ff8af69137382c377484f854a1b1a14ec29d108f024436348378bb6177400d482d899e176c35d844f183e155c319901a9053005c00d80409047033427b48198a562baa402ca810d190b764028f1505ba2bbc2e386e50d621c847e08805042e208a16ec6e51f820b7238ec52b19810b7616e852b175112a600c8e7685bb201478a8819100a1b94267882305ba0d1c78583b50e3a066c2ab90370fb50b76402881910461b9441486f506520b7439185dd09510b761da871d05b920a64028b291da1208e3728a3b0e4217741da48198dca1ae45db8e2a900b20143728fc121ae2a5425448058bba0ebc19a444b8aae153c0b5844a87e7051c1d985dd00f201ec57a864b09b60b042a883f31b4220da3c6d01503851d0e03c80730592192a365cb750e21192e77e83588c6f14b46604605937243744e343f398420fcc286c05d149912d603e8fba891b01f403d84db1f32153a1e4c2af12c9013601183c90b8e013468786e519920ecc1d8848d1f822bbc7398e78891b008c1e485c7009a33241d986e5196a1c7c5d4852d205e127424b8ead1d6e123426d8e7b084e41da246c55702920d2c06e86e287db107444b43c980462abc02142fd888a11e213fc8e31a5e0b1c03a41b18c5e18c403a40dd8c5e18c403b408d85922b52021c0230dda010c13f82fd091a237c3258b088087008c02180dd058212d41b6831905ca06c443d804f01be0d5c0468d6483630db425a8a5110f6080410486d901be3adc7ca85551d2a2e7206ec04301ba0ea41d3802310f6013c04681b1096217141f68288836306c486642898962171436582a707823adc30941b190521d1486982191fca03b4060830300920abc10d803281bb008c02181b101ba0a1e07e90b681bb0a8401180dd150a0a447018f3b06a21b6c5f886f28363008c68882890086143407e82870362206424e84b107911436011887b009e023440286bf096217141f6c49d0793306c1538eb70c26153c1e487428513010c01180dd01fa344443d82871fd603fc5e68cf110310a1e2e285c9103103f66f482cb009d0376011887b009e023436184b31c061b141f682a710923574105408d86463e846e640438046037404682c100860a4414b828b06a22a1468e404381fa010c04680dd176e008c1438d1d09661b0a143c2c1158e0d440a081491aca) (q (ReplayFast.packedGroup 6 0x1b460568549051a262406789870c5a26544c68a31107a1bbc4f98a9d1e9915260b2846709320ebc4644499815a00dc78340eb815a059401b80cf01d6343c22586bb089e28fc73d8e7d0aae36840a0814900c220d43198e3c81d702b401b80eb0a921b5c36c871b0932113c76086908a9302b401b8cbb0933417c075c0ad09321b5c8338499051a00dc05680cf02ca1ac40ef8d8f0db21b5c34582511c1a03ac71e85a2893300dc056837f8d621c9a146c0ad006e412a06ec6d7183d02b606780ad035a02b406e8165006e0eac3e386d90e4a1adc3688fb0815b037406780ad02ca126414689ab137a27144e0897519b6257c3dc87450cca251a146c499015a03740b285370f321e74524837f13ae25f415b8cdb12ce1d144a783090dde333441e861905190dfe1bf86ef0cca198c31182ff09723f3c3a28fc912960adc2b48783215a1f8c42583f916721c0432380b515fd10f60eb822486ff12e441e883b108a29d4426881b06fe2b844078abf19d615a4804852f16721c0434c869b02be1cbc02c87d90faa188c417847f0a920abc21e89fd1be20904353867e8f3b27a44c08623056e333418483050cba254c4b5874513c51e6601b8165019e26dc4d98e6912e61c5e34989b10e2e16ac3a2c2a914da0e041124717819e0adc4ae8fcd06c21bbc41e8665109a015c3fc894517961c0452384b70ab2079c2a78eef0c9d126606e8165006e0eac24c87230e4a1b6435b86d10e8912660678037015a037435783ab1fd605943cc879d0e461c9436b86d90d6e1e9432383ab0e461b6c067849906da28141a881410e2e34e23d2c0cf175e155c2a781411b3512662b484b91c96126441e8a75167221343fc87a50e020b3c4b347a58ff21a4c1e4479d8756059401b87230e4a1b6435b86d1121d1e661d58165006e1c8c39286d90d6e363c368c14704561f6c22285568d5f305c2d5c66512890fce3a6862916150a1618285aa81bb264c06780ad01ba26444c489870972119c4ca8623131a25bc2b482b71fa642b482a8f4d07f2177206ec989019e02b43d28ed1065e059401b898d132a26443118569050a0bfc4f98e0b1e9a0e0427f82c1153a0fcc41480d50dae1b7422080dc850b23ec44086ef1fa620f41578a75109a1c0466582848bbb081c32745af8282415a056cb070159152641d8ae10b5e15247a784ac81bb1b8c06e85568bb709ac12e40ad815a264a06ec14901b902b64c889891a1e02b22ebc9f31b523332056c7a50bae188c25c86ef1076200c05645d7900627ca23fc42108fd0dfe311837e8b570abc6664549908a203c41d8ae10b5e323c0bf85f88a5f00fc01d8ce9119d11fe2d5887e86ff26f44bc84b90fa50bf64d2840313c10a3625c8a3112f236044eb42858d3237c210cc64903870814030416f8b5e335a0b2c03701171ae404540958c32313a045cbb71f0d01fe0ed8210806f04a42ee85db0116006441b8017121e175c3a280cf0b4a2d6c0b28d8f1f66033c8668019002e01146c386af208600dc3778665060a3f9410c82a914d900de03f8037107a20ec4228a75101e33ac59c85f3094e06c4570838b012a20c47a7816e83631ac4361416f897220f44228a75105e203c67582b9049631ba0b2c08b0bba176c5838d868253033c02641078ad212e441e883b108a1cec53a8ae1101e2e7c59c887f191e2ac42f985f508fe041a071c4b9107a20ec3fc8ae10c4e21fc3cc8c8e8117022c09486bd01c504a606785d70252022c81681ad130e26344b7899519b60dfc4ac412981163ae435e86d0811723e4067804d0115041e0bf8107170d02b64b7900f12b1022e06785d7011604a2046c663133d022e4c985d713121e9405682c107620cbc0678803059a175c2ee85db0b4a29240b286ef05fe0e04045808d06a20d640d880751a3a1524443840b05f9022e1d8828d050a226c535808a82cb12e441e883b108a1cec53a884d15c2203c55f867d1dc63bfc2b48ceb173e1c041258df0815b175c06780ad0253094c0d640ad9326175c4c49071025205bc06780ad0b4a175c4c3883d10762b840b2867c82df1b5c5dd41658bae169425c8a311dc504a676880ad87621e74381408b80a214bc09481c302ca05b40b78e1706a602b404547a5819e261a3ceca150a9228e233ec9af133e3d3c4de411987a204641e644998dde1974765429f853e155a233c65d131d0ef67868fc686170c1418542dd840a08c214fc49907de1f6a0a5c05d088a01cc0a5424b88ce11842f940cf907e033c358867d053e0ef416e84cf0af21e945a08a070f3a282438f8fb10dae092a41fc0cf0d6219f441f862d1bae221c34586490d8e0a14681483f819e0ef435884cf152601ec5668a08905b0eb435e87248cfb0a7c1de80cf05ba383c816882d10de112e6c88fb0853f0ef406784cf053e15e43d28a070f3a153c22486b114121c7c36b905d154a092c81d429f877a033c358867d053e2b54225862d1bae2e747a2883f0c921a2c7bc8fc70496340a56ac4cf00f628246f6858119260244363826904e209bc5078b6d00e5112e14f867d019e1ac41de8aa51bda2b5464984cf00fa113c22580770d1a2dfc0698d031dd928263ce8a08853f033c358867d149218b46eb88870c921a2c3638d03053e2122549c0cf15262b5633e80cf077a1ac45528acd8b0202443614aa5899e) (ReplayFast.packedGroup 6 0x16a45fc828310e529ae2e6872494cf1f7c6794a3f932e00d44c54a3d8abe1b3c63a4a398bc2177c0744a31807600f46af42838e220a0c38a4a1b86422aca50ac6e519a62d8407485d11b25282618c86fa940f18b44f9c7030c8e11dc576490f94f61e1247fccb70e42128c391414f80f6053c84f46d18b9a1b42125c24b09c5237e17988d7970e17d2464c55b0976166a074d0d3002e198c7d840a38562130409980e9016e0ad405187a2914f33cc2db8c6489271f9c630404598c21fac3a08041956a0fc200bc0171b0d006e02f88d0802f005c869401994621fba00bc0450036006400b80411532124a44fc5270de5221e26186290ff121be27b8477176520fe54a8994887b10f411c48378e76226a41ac9b90ad227c2418c35b114520b66fc84f48f9705dc319847707d63dcc030463b8a56244a2d7cf4911fd031648480351239002e4268a750976228c271826702be11a43a4873500b21d943e588271062002c06282cf105a16bc3fc400b8016026431d483194ea12ec27184690fea100c1fd86a1105a031404c80970ff219e4709482d94ea138c234870f05661ca2243c00b012e384c61a8487087d20a623b859e9047149c3ae48039aee1fba3edcb8313e11f664de89c50abe26ea3e9c9950abe262a3e3c9bd097226ba079c0f3006a10c23c0c35706a2066c43b44318f0210c44d547b99f0625ba3d8c9cb13a21a4c4e6479d934e100c4f14799896623423c0c431178d1d5e4ca8563130d1d162e6860c8e5b32846cc83528e3721443fe88cd110223ec2af84c10a8214fc38bc70108be055c6f846c98e36169452080e50d923c8c2ac8bb3016a227c55487168d931b24428471b8a3a133438d80b509ea1564075471b91ae217c3cf89950e2f36a44ac82d506c225ba052c0a51bc51b263d5889e8ca7215c4c646518a3a13343738c731481029603d81a1085229f2018c4cd0dce13dc01880a5003e290478d85148c3f14ac26988228bd7086c6af45e5841201822ebc3d90845171e6ce89d113b6156c4db45af8c3e286a159cc9905661a8431587f88a93260c4ba897912ae1d5c49244978342112a22ace830ddd0fde36f86e107ed112e2f280350bd510c625d84b913750ed611282950d890bf624b84a30c290a8e04c815f14190a2618c8c0a8257036c18f852b1bd604aa115c18100fa0a2c61c41819836194a094c4bb13a503ae46b8ac31e4503762388060819f06043c0408b806a265a01bc2fd136900d609480370b8e022c84383b501ba00dc2e3808b0456033c0758455054600d44b486d916821b6c36b9079105a0a247d843b581ba264a075c0dd01d50a8e06e808b205a112a06ec08b006e171c843808b006e171c06780dd105a1ac4783871f1e5e0eac36b872d1191037604580370b8e0374358871f19b21c9436b82a320d2365c1da42a3914e1b1206ec45501b90a2601b85c720d206dc41680cf1c220f441e782a304de09a478c83171c92283c77a80df034908ae01b85c709aa1ba45ff86d11f51052e09b824681bb40b446f408b806e171c04586b70e4a03741448cb681bb052c0458fc10d6e00dc25886d90b5e1b2422a8e5a8117052c04580370b8e3ec411580dd17fd08ae0a5808b1f6208ac0678037006a25a44c99079036e1ec4184c9510cce26920a5c0370b8e052c18486b705121c92208c0ed05f219442834309882200dc2e390390297022c01b85c7029613543748bff01ba33520a5c7450822022c01b814b13821e744c883af036e10c417f830907a60aa44a7443193223b1c3ce8037036e0ebc4be82b7019e26cc15487b106fe401c4b3893501da10c44d1414b9bee10440458745019e00dc2e3871b0db2052c36b85d70e2e0ebc0db8f2f0a92188c75082ff07a61b0415390828a93152417f8ab31f9115262a486ee829700dc2e3801b0032052a38bc0cf12e6033c73480370b8e1c5a2ebc96f130e0adc3118ccd0bae3d3454e84668e371c6c1298cd31bb6011400c82b71052188c666866505fe29dc7f2471ba19a334c4c34411811600dc2e3822b082213543748bff0f322e42208c22b011600dc2e384110f3a26441d58f768b5f00dc2e385ae88231c6c01b85c7011608ac6c383ab0e461b5c3a280cf00361a4c821864720fe104238dc71b006d1e9634c869b0e991e7600d8017003220c23a2c08b006e171c3a284d50dd22ffc5c880dd0f33335451e849d1cca299c2ab852318fd1b26537826f0d911d160458455019e1d144e289b70f3a26523a2c08b08aa00dc1158d8f0e3712c435b86c28b5f3adc2a785af0aa108ae01b85c70766051c730822b0db215ec2a846d197fe0a5c5c8408b806e171c0454549897220f441782b70933198c4b84455958200da1bfc1b31f7100de09480368297005c3ed8da3002e052c22a428d8fbe141a075c7c7132502b60a387da806f02b401b86e9146e03aa0b2c3f909d103ae05686e9006e13540b28cd501d60a341bf819f1b223a7c0df8a66851b00dc82580eb806e02b40b284d50dd2335439180dd89aa067c0cd829f14cd02b606780eb035a03ac056828d09321aec06e8ce50a921b748334549889e1aec0678a071b42375227fc13703960cea24cc0cf006e059405680eb051a1b442a4871b0e8a12641d78ddb0032243c4148cdb0cca33fc7f2831509fd1d1601b90651e0d1c6e86683af1e0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eda455c989124e250481e8984911722c446280728fd3216c761461f9d6e2c9a09fc13f00e50b9e25c8a170ddd0b2625c85f6835313c40d48dec858b12e457886ee82c70b1c16441079076041c534828282bb05740b185f4824f035c2c284f48207036418f852b00a204ac5bb81270326187c45581030fd20b142078cab212e0b9a30fc127063e14ac5bb81930c3e222c0814a839d9237b2529c079008928362a0853f02aa0f6c50648d78b5a1f8c53a87e714d217dc4058b9f17860a0c46b4a3b8a561bda169cad305a51b4606c8cb8864f013429386fb009a0c9c18e86d0810f021c4ee48d1863a133c40c852b01b2348c36d8e811f3a0b9a108c21110af017c3d346d1904642942bc901e8bf32e2c2fc465386ae238c12e45e18fea350a2cdcaaf0bc2133426c84d50dc212dc36e859b131a01044cb899510ae01044ac85c71316194c02085c70fc61f9c3e288510a7e15047918701086a04b41ad8ba706ae381472e459b955e135426680410b8e178426c84b70dba1b9c54a86d10b3625844b1895d12da16a469e8db516d231244b3459b89aa13342f08aaf0da21b7432481e70dce1bd417f88d1152a01042e384d9096e28ec30b90991a7a166c49789250b522da462489348b370abc2cd48d193ba26e44e988d1127528ee37389f3952a00923c6c94b0cda2752368c6e7152a42da2f0c4d70f1a17844f985210da217346f28da5196e3c9a4f9c04113e5177e2ef86b7172127ce3c685e1099a13542e384d9096e28ec4f988511b2a26547398f22947725643f385c70ca7194c4c345e18bc2177c19a49f38b8e25644c38afb124d16362c689d68bc3178419a494d8b2a243e4c3892712b232344c545e18dce178471580e892071aec35e80e88f1b1e342f085df21ae03a2468c2af11911e3619a83af075a03a435b8cd88b1b16344d9459598c625622c8c5a916d1163649a89cd18c2259a297c9490b6e2552281c591070d13763918a37076607021ffc4dd13590fb64e584bb13610f1e4a484bb12890f0e260899d0517199c4a4422f89820fb2116c99d0cda25220fcc07b00f21afa059c0b300e50706074844b0d7228ea0a7c3af07a104a60d18720824304a44dc411b87363a22020c22d0dce1b9436d89f30e061c140bb85590382163402f8459148642f42c885870b2a11d421886c3051601041c18a9f11a20c7437d814f02421e340e2807b02361afc85d82e6829f260c4f289b9056e2b7a090c6e50dce1b6c36c8a9f0e06161c2c88c2f07061ee4351871910be165421881c102422a4c61f89be82432b943f3831d153e0e0c38185950b0e10c42c88c2f14861c140bb85590a0a140c072841718ba048405a8b39130d048614582e7217607e411786bf00e604840a740418d861a8c37384310dca30bc1ad85590382010455183c305520f1c37d8b3307fe25944a6897b0602086c1cd8e8518590ffe6d486e70c361f743c187f915061f7c3cd885d0e32424c85684e50a5e00b41ff80b5121e257c4a3890512ea0c04481870f0ed1243e373850501ca294c298404182ee2344020838c8b1b08b437386e50e061c140bb81c100c200441c3837d04e21ee436686c50d461e9c2c6857d0c0e10c437d8d89121e217c38c90c315db31444e5490f9b52243a116c7030e0a05dc11649f38e061c140bb86d7045b1bcc116806104e21b3430387a6845b1bd40bb805f217a16442ca8475078623440208b3b071907060e089f30dae1bd4381870502ee09c41e1806108ee11d4327822d11a1070636681c10d9a1b5c37987030c0e42f43d341c196222bb20c0c2950381023e0c0808f0c912e8e3728d6097370a841d683d2971f253c349894c8a871a8c6a9427f867a09fc2a14b8392be310c2d6803512d92dfe0768307167e2d7439e4b7d9a2e15025bac40b00c12dce0d1844a96db18c4105408f845609bc0474b5b85860b1403947b78ba21eda5a9c5b70e312d3637384d91ec91ede2e980e884ff1f843db41e184fe238c0f082c9859201ca5a5ca95132d0a3614687dc9683149c8684b378c5a191c32490bb1092341424e868a96531acc35a80e8964f372437f4b1f85820d5a58dc6dd0d16127434744d989b2135c0394b0b834603a2583c47709ed2c0606b817709e9049e295831f01b2049a57fc63b137101161ab835103360eda020cb01009a166454f8aff008201145838559009a166454f898912b22d3c4934b07960201342ac8599153e2bfc0208045086242c43728989130a25644c589971a960abc5ac87ef105e263c5038990808b261c449898d12b2262c022892696032bfc4c3404195fe261c2d280410dca1c7c3918297076628dc0744afb9322188c57d46539636249a020c04d0b322a7c617865313a627744b68893127631843f58741008224ea329c04d0ca62bfe0268aa30b312bee157827495ef05ac0304af58a4e2b0c27a84ab01a303440394aab855e2aaa05fc4bb1106138c20080bf01722d3256bc25920252b563128c80959b0ebc1d680e89587378470e4ac18c92191c104840f00c12ad606d858f09e913762d489ae89b70ea4074407789ba136c03940759276271c5a589b880e701cc03b807501d12ace27d84f9099a14d2558c13b0aa910f670183a907a108de295804f087a08da554c9b50ac6273a552c9ed0d9627ba549c2b712e929de332894094db) (ReplayFast.packedGroup 6 0x294446446bd8bfa006419a83950e1a148429380f30a5a1b9435e89df142a261235ec2b70ff2188c35e89350fee03b43d782f7122a0c1c54a894e93bf1074290870d0a4e03cc2968a1513be2c9449349df866a1484293870d01e614b450a83950dca1fdc3d78927122b30644558b3b12b117f619a83b3076203a437287b7146d0cd62fe833491930c041838922911f24f44a4894519a224823afc99d12b6266466889288d7b268c5c68934866b006435e852d0a4e1b9401a8041066a27a44e689b3126a1bd417f8cd112ce29444c84335866a1484293852d0c461c3407986e5006a1d7c44787dd17da1f7c17f88c9121f24845c689429193010454a8b3b121d223e15b80188ebf1b9437a86230e1a03cc17f8d6b063236a43ee875f0daa1f7c40b87af1526169439286a30a03086c280865a866b1484293852d0dca00d44dd89ab125a0cd437a82ff0bfa0064668895f14a226222fecf47111d0cd629089c50bfa0cd2447c7b706691ec6428885f17f21aa2336c5270df5129e7ea880686bb11dc69441119e8e177c56f40999cba011e70d86fd1492396c08884a70a3a382420e852b009e0d740238dab0132199c5f487c9171d129e37e8a491cb605fe6e690b6808f386c37e8a491cb604440ae8e09063202644ef817f15ca217c5f686fb1caa149c5e18cf905063dec5cf804682ff1bf45248e5b022205fc31d835c82ff1bf45248e5b02220574704841d01322f420aec6e70a3a295a088c6fd1492396c088815d0dce29420aece1b02ba2f5c37e8a491cb6044418c804d0f6212ec2b180991c96223c81f415d8dfa292472d811117ae01343d8856301322d6470486e71676199c5c741118dfa292472d81111caa36ac5eb804d0f6212ec04c8e4b15d638241578f63175904466d581111ef61bf45248e5b009a1ec45eb80991c9628640ae86a30d4a1b0c46e8915094e158c6bc880d10161f9c630800a82bb12ec2b187110d96217c3f38785059e220a088c6fd1492396c07e8b8f0dfa29245848e5a81331bf45248e5b022239540ae804d0f6216a42db8f7b1c1202646618e1b01fa19b45c7415d8dfa292472d815d11923dea0aec6fd1492396c0888e550b5a2de470441118dfa292472d815d1ef6044404c415d8dfa00d43d88a491cb6169c5758e08813f169c2af883d107621144268ae1101e1c0413387f5098214140ae85f520121fe42a0817f013e1d241998e2c971723e43db4b639bc20fd25aac6b90d892c26330809895d71b9486b85df1a1a005a55dc2af15760fc2538cbbb0f6e1c7a360c1b70d8212cc21e4a0d828e28124efc69d0d32277a4b8c5d90baa03a235fc6c518361afa1f6c32517d90f262d38be8817f2d8c57940998dfa392c04c835d11922f5c02687b107da02fc6d580c107921e0c3f18882817f232402683ed0dfa1ec45eb809906ba392c4ef869b1222226446c8cc31c12386c20e856301da2c9414687ef057229d405f48c98a4e37345c786671c35026604c90b71b9a263a0e8c5630015026672589df0d321a6c48888d90dfa14b4292852b1ef632447048bd7009a386c53884b9083a1ec4464897115c61fbc3f9809914ea1fd440b8ceb0a7e283433a81d10cb52a6e012801894e316b438380351ca925de1538de0847f08fc5914047808e277c34f80b0808f1a6c34980468b7f16fc6a34971886242b43ee84030fbe2326383904083331edc392416582ca191a0a6c14d033200720a6c0ab033205320a7c1b7029d22fe6e08ed70f6d179e18282af002915260de8a1a8a0f192456082090402239a1c7c5e700e506b62958d54805f14b4575401992de25c42a48973009a25dc25d8b09008226042b18019155e21ec4ba8eb1124a013c20e85070fde29d458e895720460e3a00ccb090a9201344bb8973008226042b184bb12f20064492802f0a621b9c52886f512ae36a40d682ff1192188c0f3848112f900be58489790032373437986fb17521b9c18c802e8a9322fc2a4832312dd152658489710dea1bec5bc86e5151a149c2958975009e10742a4896f0f93085454c46c98c5e01ca2b8c55f095b169c5aa8cfa84eb14743738041112629c454a85950d9106b64ab8da904e9006619285ef0dda01044c0891317da2a6c37a89710a5625d40d68c2f0dae25cc00c8f4e890f25c467d8974880f101c3e484ac80db12ec2a0853f090e04d4036843e858b15c423482c4831f16cc0c185f4801729d40058882831306240c78e92970314a427a80e101992bd606986e2941b00a4506471b8b5a1c6a151c029054516be01a85ae853b1ad414e4af181a62bd250bc4d715e1239e0698a168e87050c3a144d389b2239a268c0771d0d049e2678126808700d402144ab9702058a070c4d10955034e26880e080e7034c039413d827a01ca0a1c14300e503260648072819b033403940cb819601ca0a4c14900e502a6054807281c3134c03940a7814e01ca049c09300e5007e00f80e0829b007c0a640ff803e03fa00ec01d02992dde495892f114624e25b0c9490ac625123abc75713152ce64e889db0b4e2712599c1630fc92c5e58b89b6964f158c3344afb931612ec4c34af1984e143a14cc25705312b7e3728a391bea005a569c6e516c21c7c39186bb075e005a057c0af01fd2a4e2828b191d51285e2c78af49163249c18389408d7b1b9419a87210d7a)) (q (ReplayFast.packedGroup 6 0x23b40f580ed165a3c720fbcdcd06460aa4295839683d724743728a9511fa199c478406580ca24740fb8d8b1b9a14ac0f541f790f607ae18188ec80cb1b946b38a9511da0c3447840638cc623f2029c84d16f6137c2b1890900a6013448b4055860221a2029c05706c20ac402984e11ae9014e0f582b106c2158c02b8a750ff2014c05d82d903ce18f4488845b0c9d014e15887f900ca018c02987b300aa1de43c9813703a63baa02ac2b10ff2015402b83610f1207d41828baa83eb18f45dc41eb8ac60314032806300a61ecc02b836105620c3c1cd82d51f9639ac05d84e1026e1fe43bd879503a5077e1868361056a01c43b4866f118d075602f805b0b4106a66e68996811737b47cf8ca118fe2902023c035008e02064f2865f135101f6468804f040501d60a48356808f00d4023808113e1011e01a80750dae18c402383dd009a37b42c085790e3a0814152804f0466089403e8295108d011e01a831313de1bbc41d8843107a213401a8559062601d431689eb0dfa27bc36f86190c7222a44748537018a1c0434d869906b6022c75b8ded13ba26e402382cf13060adc1b287f90f4a1d2425e8789057e090c10e81d50cca07d2045c84d0ab21bf401a80750c5a1c041ad89ef0c6218bc36f805f00b6022c2d181a9171e05241ab88e304d21afa0d4c2090352193a045ca750ab200d42bc89b90116082432782e902cb0fe46be408b806a1b044cb4075806a022c4f7807512da2a74067c66512a901d601a808b00ea27ba045c03507ba1234026407581160b3401a86c100ea26e424684d11d2101d601a82cd01161b044ee82af0dfa0c4c31c8559115223a429b80c509be336c3778da10efe260c41e88431076211453a8beb15c2203c06781f71bae03a40bd83a903be16942a389710be617d403a868f138e03cc7238463020a08ec23f8b1905ce0e2c6378c5b1402319c0f581d4819f1bf401a89dd0dde20f44268cdb1306137c37682cd008e1c0416381650c8e0b4406746c18626156401a8eb70af60a9c36286cd18361824377883d109a2e3c3608f3b01d105964f786ef107a29d40b244d19bda191c1b78649081a22bc135814902c60d5a246cc0f1bd9011e01a89f113de26e44ee8cdb0dde260c41e8047109a2d5a189c035062625b4741830313de24ec4cb8aff08ab137c026431385fe00d41898ddd08a90c4e17f8035062627bc1ee8a8d0de90c4e0ba8035091a0804104820700c2255423b831312762f6c323448d85fe123417186df0c91123601a864f08ee38444cb44559c5e1922040c0350101033e067814116ea0522067c077006a27744b689eb13e21a6434d88a90a6e03141f985591bda11dc4dc85a302ee054402382ad02c63a0c1f586ef0aae20f441d88450b4a015c505880f0bea2aac0678c5a87e701dc268823d0aa90b3e01a804712da27c441a89eb065e22a429b80c514ea21343808e550d3237c401a89b902be13a41fc864f0c8e0804104862f02923e52023c03513e201344f789b9059e20f45f58046859f0b3422a4047806a27c402689ef106a26e41668a75109a1c041248e83008d09261678ba0808f00d402689ef137227c4377883b141627ac41a869b115214dc06286990e92265c0238a750e1e17bc47483f301e6314c0e3848d11c60e9c0a0814906a218bc1248be700c112360e38a2912e203a42468395043a0bd2246c35306a2052412e8da1091928a60a38a2887e729d427187f908d20fca5f8c6e11a7e13625f6c0f701652fae4268d44979b18b45e6864897bb1bfc225854e97b718bc06547db8fb61c044f84ab180ee05dc0b98ab108a202ca5ecc579028e17245894bd7819a13da5c7cb8f13052f46010863510fd2f3e139817300c12f360fd820500c204fc7e34a2d80ee05242aa8dd314592cbe4c48b2f1ea12d165a28710978f30444d54bc19a0601f46824bb782c61b8a5dac40d16652e464ee804113e226e44e3891d115223a402689d319f607443f74b8f96f625b2487c4cd0a3a1b9c53e85150342243a590c0cd09e923ae0cd801c91170b04475888a90ff1a2c347849d08a5200e401887e94af26f44e4896314ae24c21aec4cd0a3a2ecc1ae84f696131f8c5708cf294af130418182af1a4d1b462938a5682570c7c295812b0da1135e29084d70dce36bc28a85cf21292b7e1b083f095171474290804d1b3928b651688e30aa2155424d80e8945b051c5164a3f86ce099464e46538c9e1b5c12989930c5e18c436e84f7019a165405384f30ab222d44ac862d0dbe079c37c8329040a165c4ca839311ee194c00c4a198b4e16b451f4a15818e002483540f5899e3f7c07a84490b0215547a4814893eb18bc4fa43898b2e0e2450a46c98c621b2250ac5970412285417486df13ea2d6a50ac597041213c432690770d910b6e54582da93bf157c7d249358f6e37d40744915899a1484590490f9bc6425420984f68edf05cc1aa46bd8aca1d322fec2971d7d16d64ad866712790cd65d485fd00321484293852d006a0cd44dd89ab125a16d44af830319a201044e245b58a420cd44cd86e5167611f63338946866b17f400c8335072a1c34290852701e614b437280350d7a1dbc3d487ef1526010415b890f16762a542ca8ec3130e2454000875f11da24bc2da856308fa18941fd90ac921f1c34079890f00320adc3728a231162) (ReplayFast.packedGroup 6 0x13d43c4852903ee001445981df03e507de23580530f660d8415881f702aa1fe211dc84d03260afc1b087010ab2015401a804700ae0ac4554823b05fe0c0c49b81bd07ea2e6c3db423b85aa02d4562829c8327064c42683610e0211ac01a80530f660ac444088c313161fe430c841303ee2644345823b04aa411c19b425585620d843d98055109a064c02389930826014c380846b1102230c01a898b0ff207dc4c882790dfa1d5c2ac85d10ba6095468280d3051507de315869b03ed104e35883c7905e26420c9c84d06c21c042ac8055006a1ecc37e82b10eae262c260853b13120ce42e6851b14c20e543a2861114d612c40c98c788783381c06943138d721edc189429d853a273a1d6c8e1114227fa167c725159a2af425882a70782378430942bf857e026402a87b30d620b3c1c5c8f903310b3e1ca83ad1f961edc11d8d1b0e3d0afe023805706c20b3416781e717560afc1c543978c5a284a1c5c30513cd0b3e02a82cf075e0eb407487b7157a12c435b82a70782184c30a8de107164214326438b9d7a3a541f484a4859f0b3c189c64905cf1b5c39142cf9716015215fc62d0d621a2c5e58848853b270c260882e84fb0aa40be864e80ab015401a804700a6015c42683610dfa0ac4380846b0ab2171c614827d112227245fe829d0f4a1a6c3b187890e920c1452382d5105e02d426f84b7013613d4063899d020a14d427e875b001a199c0f9429d909a00d413e89c917fa011c1b087011852015446086fd0b8e273414e83050c5a224442683610e0211ac02987b300ae0ac452382d513ee099404d840f081a1d2443f8775109d0a7602a8035109a0d84380827d13922ff44488047185211ac029805705621fe41828a3f195d09f601a8047109a0d843808c2900aa23041828361109a299444a88d50e02159423580530f66015c1588a4703ce09943a6815518d61fe20fbc7b3190619ec0fb41558a7630f40e58eea80ab00d431c884d008e01544e789c901321ac41b087010ea615643d982b104f209f41ca8fcb04761a2c36b86dd02aa36545668d050517432c3bb427d806a1c8439286d909363414182877684f31a34344823b0dae2dbc19b41f798820cea02ac0350c72011c02b884d06c21c04532809918521ac4822894b17962632023c0470106213404c87b303d60d84380855900a907d61328e1f03e905560aa871e80ab1b9419a8aef0d621c841ca81a31f9608ec34688050936344c0e0404783d6011c02a884d06c21bf45a087da83d7011c02a884d06c207ac4e988a3137107ae023884d0dfa0cd40f541558e420e540d18fcb089608ec24d868c808f020c02a8035008e0cbc02684cf02aa13cc5408ee082ab015402b852b127607dc1ee408380aa015c0418155006a0f74026852b127607de1818a4703ce07dc4cb417d881e1e9a0aac17d06c2015404181550dca26744c5825b952a0a2a0bec36100aa020c0aa833500ae1bf415887670b8e157c28e852b137a24c426083030ff202545234155909a29d437e89d30fb6149c290852d1372158c302408380aa4342038c3230df1015604180710a4e015c0aa8055131e1bec17f8a4703ce07a202ac0710106055402b83610562186c3fc817d00aa25020bec527059a0b2c5bc859513120b5426080b50eba262a0aac0710106149c02987b300ae0d841588dcd10f6043c52382d503ce02d43ae817d10d207a44e58ad511b22f141cd81551f9507a62938a6f0de5055602b85271b9a21ec08782d5012e05540f480b503ce2964335873108b21e4c34c8bbf04f209f417a87ab10be1c6429e87f90c321924293875d10f62bb448a890e82fb015c1b082b1021e0b545238a5900a61ecc49088b712922f141cd80b715aa3f2c13081cb18821ca43c3869d03e5043e16688c911e501c612d898d112a235404187b300ae0d8431d8b79133e24c44de8bc5073603b41818fcb1832291c03882b503961eb40f38ac90fbe07dc679841912961cc4024877902fa043a12dc08300a61ecc42683610dfa0ac45fe870108d6156412d8639053a079c01582650c9e12043a8878b1b16089c0fb81f30fa6072c4fd8e34853b096c42683610e02156453280830e1a015c1588bab05b20bfc05a8859053a262c4dd8c2f0c7622f4168892e853b0b342678ce309ea103c29585950f4e0aa46c5425b909a0d84380846b17fa014c3d982b1013219cc12d8899195e0e6c1b1425b909a026433983610e0211ac5fe8a650106014c34f825b1122262c3a887350f2e1d9414e81e703e207dc4a4429d89be1ecc02b836105622eac15f82d884b7213404c83610e021564041805705620cbc2678f49059e0b6405a84f91766104c540829d1db2017402f8bdd1bbe1bfc2518d4904b62012167c84d06c21c042ac8083099e1a7c339846b17fa299402987b3056200ac0f6863d0ea21cd43cb877b048e04b42a885a507360a3c7e580a1059d0b461818b84859f2efc163c06b026d0afe1818a148107013404142038606031a041c057109a020c4d6898b040621ec56f892e84071bf40f5c5c716f5020e0418057056207ac4c389b10a7226bc43d8aaf125610c4181882f148e26cc0f3848083d721341b088a281072134158861b0ff210c457d8661078e37345458b7a80cb1be427a82ff17bd014e47d80531202018c48b8083010a01945bc863b120a))) (q (q (ReplayFast.packedGroup 6 0x19c3808057044e02ac865815a8157213403383610e0211ac04b82650056014c3d982b10e6a07d43bd87f901420e7c461816100d6002427f40a1909a0d8438080970f663f2c73581cb0a7601aa04ec04700ce264a04dc5290a463d62033c04700ce238404d80970056014c3d9884d06c21c04132846b013a0e6c7e581cb0142089c0f88caf0cf6025c015884d06c21c04235826500a61d240c982b1059a07dc3fc802518a608ea050c84d06c21c04235809704ca00ac029874d008e238415881f502aa01ac3fc409d808e1ecc02b83610dfa0ac4166832f02a215bc0ac815b13b20ce417f81bd072a416a033c057109a0d843808067060a056a033c84d06c21c04235809704ca00ac02987b305621cd43a687510ef61e243cb809d1b16089c0fa87f900ce0584035800903960cdc19d839f026d01ae04b884d04ca0d84380846b00a600ac3a887970e9a1e2439a877b0f660ac40f98693048e028409b806b030e0952033c00300ce001446a81f314ca1a4c0a5409d812e00ac42683610e0211ac13280530e6a1dec3a4809b0f660ac416685ef037a02dc0fa81d30ff230c450d83951f9639ac0e580a10a7615d409b806718a5026e4268361015602746c58227013605ec53288d502c105ee42683610dfa1c042e384df1b16089c235809704ca00ac02987b300ae0ac449789c9062202f415a872b0e6a1d340bd883b0ef61e243498202813702ac04e8d8b109a0d84380809703ce29d429b809b0c72193c1fc81ef04fa362c113884d06c21c04235809704ca00ac02987b300ae0ac44d7892b03122ff418882b50e561e9439a883b0f121dec101ca6903e62fdc27f409b8a6e0274426836101561c0404b8a75013219cc04d8c910c8606240f7c56915b624c20c4c05706c224ac18882b502f5026e42680ab013219cc29b809d1b16089c1b0870108d6025c132802b00a61ecc02b82b109be0c1416a815b0e6a1d440fa87650f2e1fe450a809b02f721341b0870108d6025c132802b00a61ecc02b82b1062202f439a87510aea32bc3bd87970e5607b4123883b026e29a45fb409d909a011c05583610e0211ac04b802b0326014c15889371852276429b8bfd02f607d43fc8097005621341b0870108d6099402987350ef6011c3d982cd065e2f140508137013a0624168417b859a089c01240ab812e011c02983610562080c055893703ce07c44f08057115a0c3416a80b5056a02f40bd869904f105ee4da81f103de2384015866b15aa273c66f89c3110e32ba055c047040624dc1818203008e24dc02b836105620ad405e80ab012e014c3d98bc507363f2c0e5826112a20aa447081e71796013c1198d8d02f6098c34e869913c209e624089e684c700ac39a874d03ea1dec39887f9098e04da101c5ef00ae21341b08701016e0c140efc15b03a70ac40298097005621341b0870108d607d43fc84b704ca1d443cb85ef0f66015c16a84e10aea058429d80051196077c12340b7812e213413283610e0211ac01580530f66015c158904507360c3c73582d502b632bc14584e1016d058604b884d04ca0d84380846b0056014c0aa86bc815712c403d85ef012e079c023884d06c20cbc0b087010ab2306c36182a70d66128c24e84a1013240cc101864f00c2102c29981d30aa629bc26a8d49015614620e9c097109a09941b0870108d600ac02980570dfa0ac45bb8311146a1cac1cd80bd07be15d20b0c4b1008e015c1b082b1126e05844da88ad03a505860238161012d074e685895082c312c40f381d312a207c44f08161040712c460d864f054e103c6f0903300c1074e2588d0a82c3128c36140b78a7615d204bc05705620d8416c80291756014c3d9884d0e0211ac0b080b70c72074c1018735195e1dec3b2826306221fe433d83370676061c04b8279026d098e029884d06c21c04235805705620b6401480b70c7205841018caf03a6064c02387b304c627ba145c7b30562098e3fc839b0cf63f2a101c05706c22eac182804705621ecc1b18193073627ba0e9c05705620d8416c884d0e0205845d580530f66138404d81d304c60d8c19d81870a7604dc3bc87630405074e04d84e102c211ac01487350eca080a05bc05705620d8416c884d0e0205840148bab016e138404d8203109a0d84380846b0326014c3d982b10ec21d943ba87350d3e098c1b189e506760e7c29d8136816f015c158836105b22134380816108d600a45d5804700a61fe40e98311016e238465f89e083a70ac404c867300ae0d8416c8bab008e0b340e98ecb13c109e645180c683a721341b0870102c211ac01480530f660ac434f8c990e6a1d443bd87650f2e2854123856303a508ee2f7857483a721346a283610e021ecc15884e101761fe409b81871f9639ac16381d282ab21341b087010aca11ac02987b30562055411d4255977e3f2a11dc1f50ff107de029884d06c21c042b281f70f49064e02a803500a6015c426836105621c042358193057e1a6c11d825514b2291c16a815b0f4a0164413827905160a7446988a311950a7615881f7135a138405d891f0ff10a2e34d846b000a0acc0fb84e1135909e602a8193057e08ec12a83c103bd095616682ff18620aa455e86c50d7203a41d78cf683bf213426f869b06c21a4c380855908d617bc02980570562296452382d502b615d405a87a51906) (ReplayFast.packedGroup 6 0x1acc0a2805f012201f434782690d9901f611d824716521a8c02086e500d61b6c36c868500fa051c1ac8357072a068c1ad85510ab2354c801407d8476091c3428a8108a21acc0a2805f01221ad435180410dce010c372806b0db20064501885d109a084427984f70ab201f401282291e4901f637380430db61b5c03981fd03ca088c18e807c84231b9436d86f10d9a0a94137827105c600920a2c23b048e2ca435180410dce010c372806b0db637b478b844915021a141088061077a3edc06b87bb0b4a00640a288cd12be256c11b885e848f08ec36b80c48477010404c9002846f2b947f0865f126508a65e58dcd06460aa435a823684232a0467141d58db61b645e6820503f6125c2a6806101a202ca091c6d70c8e103c20680810c92149c37286e70db61b640fc81d51bc22b0c27a87bb02da048a0eac6e50db609cc137878106a20e9c35f40818dce1b6436b887f0d16080c5948081115e187a0dac41d15c5048e17e85ed0c21006e09186d70c1205c400d8c5700c1048e73681230df6010436b82fd01d20a443238649036a07546c28426836b079c19a8559130a1b6c6f082730f0200640da820d8cce254a0dac2ff11ee2562091c52d10f61b9c02083350dae01ec0fc81b51fae048c30882032142120432388491a0a1a3a101c5790085048e375852d00a221ec0da86db0b92068c0d0819d02461cb44c28b370ee107de5d3847117a107be15b897e830b017443f403d96b600f20a6c1b301f20492003c5df000d03d60a68514816f03dc092406986da3d7a01fc1db019618bc106403d81960b9201dc00305062e7c46f40398b96173c074403399e60bac6774007a0c603a2001c003119e03d45bc88cb0dce00f401c803b0dea1bcc46382ff0a4a199c45988b7167622ec15785c0800b0c5410382a904720e04324862f1c5e032c02740038066234c260803b007e03d40f7850b0fee1ebc00188e90dca001445b8667118d001637a82ff167628c445d400381ea00fc01e803311a6130401d85b70a161fcc40b88070fde1fd44268069000e00140018867016e235402088e50abe14fc2a081f70e021a7c34e8157030907de01988d3098200ec01f85b70a161fcc40b80b711aa0104472803d100e1fbc3fa884d10ce07ca05bc03f0066234c260803b0b6e142c572885f09fa02dc01f803d0066234c260803b0b6e142c3f98817100e237435181f511b2197c46341f58c5a2e7436184b11a0a1a220f9c0630abe1c0429f854104ce117c0ab8cae83df16dc2d3806b066a2352019c03301eb238433188c6806703d4019887b118500ce026866d05fe208c05a803d007200ec01f88b30066043436987ed0ed903d6026803511d200f401f88d50b5a07bc3f987f715ca205c3d7885f100e23740f988b310da0e5401a88e9007a00ec01f8be91b6e22ec07a801883e714ac48988c283df00d447488d50b5a00ec01f850883d31b74318862f17ad077e03b813f0165074e5c189628273096412881430272111c03041a98352010450389e0835301043be414b8e1e03bc58441458032280c42f885d0f56011c3f440c59b7a1a22044c04d168902162e389c5167226dc3ce8802804f018c01380391421018e0318917010a242402680890a4e074a044c085018a07a4482814511e224340a58eff101229a459a86a3179623ea042c1a903d224140428089098207bc0d4810503be246c0f4890500c6245c0a288f1066a24742db81d30a4e240447e804f0ac610745ac8ae31222030481188f48353018c48b814511e223b40d482cb121906a60f4890500c6245c47681a9009a242448081df1236158c04284ad11f906a603189170a5606a20f7c90d029617e20f4c8fb028a23c40318a79122d077e0318041122d074e0318917035305144788dcd11f5064e1c3870a83130b745b1418180a608a20bdc58b188905865388bbb0d6e24d20adc053150d056609e806082ab1b642948e1901ae2b0a0a5c5a70b5a03120a2c66711f90486221868c816f234c68388ce810305142e4855080d7020402089f1016e0f7409089b9135201ac86882cb0a4224ec4e38ca70dea2a34026896d083a274c0608b251442220a090c04d024104de3238649081e07ec10288e700c102de035852703520f72055c0ab13ca0f74035857903d207ec1028af0815701ac85285790a4e0f7431c832715023b845d385ae80d70f7403581a8814313dc580882880d701ac295804f07ba265c19182a915322f2c14a823680d701ac1ee409d86460aa454c8b3b0472075c1084097883a03b41818a0b15c2357c59284191fc23294824406b80d614c40828b91135101ae3738b4a80a7064c03383dd0326019c02980ab132d014e04e82270326019c04b802b00a61ecc426836105622774532870104ca11ac39a81f50ef61fe4050806b0012072c25440ab8326019c02389ef059a3a0c0c980670552025c0f380ab13ca02dc0278233055219245e581811836316205bc19300ce02ac1b0809703ce015c15882d5135202d4154809d044e00ac02987b314ea06f41908549183608c41ca87731f96067c0e58261024a07cc29485230f1626e407984010ea102ae0c98067008e19744f7409d8326019c02389ef00ae21341b082cd0e023a0c0ad406781560274426836100ce1c0402b82cd1c8a30dc6c580b703bd02ae4268361008e)) (q (ReplayFast.packedGroup 6 0x1a618c84c10dca010c02086e7001e30bc03586a300d2269c847855f02fe202c42e8af310da00641ca836d0e7105fe2af86e500861b9c0078c2f0dae1782034c31909821b9402186e7001e30bc03586db0dae2c6457487ef072a0e6c3fa8019140a01a4550836d025a0d442a281d904d62e5412e415589821b9402180410dce003c617806b0dae25ac4b1855f12b62c643f78ae50fea217c29f8591166a10d45cc896682472c644ce40fd95ca1eac3138625042203bc05cc35f0a15006e4af84c112c1003e091800f00362cc42c9401b8e06003e37380430dca01ac05c800f044e006c1378a1d00da199c4cd899d164e24a2036c66712b5006e007822702a9003e05c81230dce010c00d86e500d6003c5e389b712ba251460b801903d63132007c0b902461b9c021801b0862003c4dd894912c20c8c4ce841d01fa2be443d804f125e08d459281e70fde015c555400f81721b94373806b0dae003c4af896b12b616dc2b1841d16b2200c6368964801f02e409186e7001e27144a3832301fa2be443d804f125a08d406081e7110629fc555400f8dca01ac00789a71286158c33482cb1251003e372806b0b6e0abc05c804302461b9c00d84310dae10747a788970a2e107c3f786230c4e015c00789e30c9221ec0f38b16801f29d455f87f50b6e158c02988830802052c061800f04561f543bd806c8173006c0eb826f02fe0bec373804308620b1c54987ef14ea2afc3fb87af0fea2c141938667043626744d389290ac6220c29f80ed060e138c05c82f907b6117415c82b2864f006c0eb90b704de05fc17d86e7008610c41638a930fde29d436b895316c234ea17dc1d70dce20e2163c6e503ae010c373806b107216dc643852e84df21ec09142398ffa214442f85410a7e233416341d782463734091852d009e0c641548a990472075c1da417f8dca006c09180430dce10c403586d713562f1c4cc841d02aa2a7460b89b10032186c78141558036185a09bc211027d048e32b90a103e2048c021801b0dca01ac36b8a9d1316249c4c389590b6e19a45a1855915961d5a091c2cb0cad020e0fe813e8037010c36c86d70a4e05fc193808302460b2c0aa86470c9222bc206826f019a1b1400d84f48247020c193817f0a4e1b5c09b8e6c81070c9c29380430dca1b9c43d8dcd073e0eb410d808312be248c4ad83c3083a0bea041c6e70dca010c0bf832710f6149c6e68041143a0e7c1d6866d05fe01ac1578a230f521eac041885f0032048c1b1899b133a423c5a943ad928e14bc49e8921128630645ae8fe0873f1b9c372806b00860c9c43d85271b9a0e6c00c8123075a0e7c1b1899b13460f0c31186d4875b0abc2da439f8a4e373419385b50f5e149c6e6887b0cda0bfc373839f133624a44a180ed0bd50e7e2938dcd0dca01ac1cd8019024621ec02186e706c711f419dc3c30cce1074490894f01da188c1464123864e05fc02181f509022124091432782fe149c36c86d7156a2b020bfc17f045a149c5048656845b0c7433641f18dce26220bfc17f059621ec32b417f8a4e05fc293832714f616540f88de10ab21b9403586db045a256449385b709820abc6938785072a1ee43fe8b7119410c9e37389bf13121b9c19341f18a4e1b9c0f889bf13120c9e6e690b883e307c418ac2cb216d07c629386d909ea02d411684c107ce07c44ac898f0b2a249c157861b01da0c9c36a41f18db2149c27a83e70dca01ac02184f3016a08b418a8dcd03e22594330893c83e3130408782af067603b4490893303e2186c568433b855e0c9c3fb86d50a16186c20e89a0864f0abc372806b0db61d043d782d505ee1cf41ad839506a60062116c5270086272c4c58dcd04590c562d285b70c2218344c581bd037612cc6ab409797c60112031c063012d0c4603183ac861f018c65741d180c6316a001c00300c60742186c00300c6139a17ec00300c61ec2171c00311ad002e001806300150b760018a6c85a3018c001866a8547000c03182a2858f018c38b40e380c6038a15fc0630f490ad600185768567000c637411d8006047214ec0630f790a2e001806318810a06001806307f909f60318df084f3018c6f742658006018c6e74263800621ca130c06318f909560018280848f000c629423b80062e1a11bc00307c5003e001800e8457000c399422380061cc2108c0030e51080e001806313f907fe00180630eb107f603180030ea9079600180630e6d077e031873483ab018c3a8405980c601620b3c0630e990516031872e827f018c3a4409180061212040c06300061aa203ec0631401010e373804300fa429410180811c6a149c4118091064e42da048c1670db2038456188af014d020603e86e70086149c85282030dae0244070840f090204dc2838849010102463738043214a080c36b8a811e2e2ca4344408f931a28644c4407d811e01f436b864904de215a047c09100fa1b9c02186e50db21b5c6f6864917c238d4207840d00c2167409f8141027613d40fd86f10456023c1dc8c0c812301f437380430db61b6436b8481012237b47a48ce717ba1124030814501b608040ef813f092e3f1a0a2c6e7008601f436c86d7012237b46738bdd08923d2424081d500c21b941058a9b1c1e05045b98f38812301f424086e50db60814104826b03fe09cc5078075153501f636b823b048e) (q (ReplayFast.packedGroup 6 0x3f47688bd9028e0ea40108b131f8e16047b882690f4d040e4f3830512cd02b608b811509ed008605683a9141a010c0108147099e065c08186ff07e6111427c84f30246380c7b8805b04d2355408f83ca8207065c1d481471bda16047b88269087902b61d48043028e133c22886ff1bbe37b41288f708087010c0a380ad1f8e0944589803502c632841d48a5302061b5c34586a30b060d6c1ca8559006a26546a989968207051c05681631f8e32841d48035008609445298271099e155c37186810d8902b60218163099e068c0d08f9f02961bfa021c163028e01ec26780ad03460d643a181e30206010c3714103899e058c03d80ad0346051c1ac874303c61b8c01a85d90dd503f60a384cf01fa38a40b1810319420d6436b8ded1f8e1bfc0d0814b1c0a1d0a0a5c14706a632842248f3915620182091c02100f2133c6f6825d0dfe13e4662844506fa05cc70183928207242c599874281fb068c267810301fa051c0d18fc7033e133c2068163115e02ca081c14703462c4c26784f101fb01ec3238b9d0c5e02b207dc07702921552063c0910e2902e607d80b281431a6c34c813e810b27644e18e430b4e00d44e74069986241f44a8400f8402322a005c04100162654005800f131a02840828085001e1b94020800b00861b9c617806b1102262c3e984c100d2261c0a5823915ca33ec4c240698086002c4c5888101420414042800f0dca1b9c617806b09be01a44ac80c7130901a6050852b0082003c02186db0db201a2050c00f0dca002c3738041132a02140218c2f00d61bb405c898b0142263406cc55f02fe256205cc00b124d02861668085001e1b94005804300d603b44c5898d19da2b9442f871a810b002c0f84069995a03640508f6a801702e404281050dce010403489c5001e010c3ec89bb01fa223400589aa81fb18ec04240b98dce01a4372806b001e010c61786d710ba2da438889c10d460312042c0b90dce01a4042895f001e1b6c36b899b0a620a24560865f137d02e63738069010a28244af40858dce01a44cd80851b9a11f2042c6e500d61b9c02180691376003c4de8041138a30bc44687d9125a266c0098b69138214c4114847c80270c0c157885f10ba218c3d5884d101e004c4ef870104c60e845fd821f0f8501a6372804300821b9c0078c2f00d20abc08180b913b603f404289391f7e013c50e87c90791021629585c7136e3efc4018517010a0fe43118b9d13d103f602080b91b9a287205cc10300d21b9402186e7001e30bc0358155030602e4078c4df0a5624a44988871018d02e637280430206130403585f100d20abc373800f185e107c48386ed039a02e439f80f101de03f414181ff0446189c5d68123143d03f642f885d0f0a21343fa8ad50c4e1c0429f822306d20d9c22f8166817301a437286e70086003c61782af00d6040c2608907039a055407e83010172275c114894a8173130415786e500d61b6c29c801901721fe43ee878510ba1f84428818c8173130437286e70086003c617806b01721fbc42e8d6f0a1502e626086e500861b9c0078c2f00d61b6c42687f50e0215041ad812d19c20d4c42f83950f562b9405c40fd80d21b943738043001e30bc157806b0206130448381cd059a1b6c0eb8539003207ac42680570fea1fe45fe870113be3c142a0853f08be0d6c09f812d19c20d4c42f839501f907ae3d487ef10ba0be428586591669075e03486e50dce010c0078c2f055e01ac08184c1120e07340eb861b0ff237343d48e6705f1075e00788950dca1b9c0218c2f055e01ac2608907133e107428587ef109a015c3fa87f90e0228fc29f845f06d20c3a0e6c18302aa040c021800f0db21b5c2ac88db0abe13d4279893101ae07344ea80e1081e21fc066824f00c107366e687d6830701a408182af0dca010c373800f185e01ac07683030982141445387ef0fee1fe43d7865505f105fe15784c1120e0c0c0828b8902461dac3f7861b109a1fd40f940c78abe031c3f78ae5109a203442f870113be0b72063c2af0abe048c2608919083633b40b780c710ba218c426880f17fa277c2ae8c96818f03bc157886d050600ec17581ff0f3e1d8c11181cd193a0b5c1b480c682ab01a408186e500860104373800f0b8e055201dc80d00750556617806b02aa13042f8817f135e3c044cc8ae50ae22ba442f8b9f03060e8411d417f8296225433e800b0fdd052e0a584c10be20abc20f812305c62adc313861b0122088c5e1828303fd055603581050cd214c46e686168247130451787f90f0a0e8c3f7880b10ba2e2401d410380d20abc372804300821b9c0078c2f00d627244e881030862171c4d68907169e27341718b4907f226745ac8b9d1395040e021800f00d21b943738c2f133a107431d892f009e199c5f487c9129101a602186db0dae01a44b0810305122b044e5865f1339040e020804300d2274400789c90dca1b9c617806b086226b409187ef15ca29d4426826480d3055437280430dce003c617806b00d2267c081871110be2b947f0867d0c7624c2081c6e500861b9c0078c2f00d61b6c36b86a3010e040c572885f1fce1c541b68dc518920e547678ac70b3a029c22386888207267c7f0867d126208a4081406989821b9402180410dce003c617806b00d21c4442f885d15ca2c645c489a7110a24a431d80031331) (ReplayFast.packedGroup 6 0x545f4841f0caa01f42628bac80ab00bc4c380270a3a262404480230a5626144c682cd001600d40cb84c119f6018c3f7898f00aa006437a8329055e075c1e34063806a065c1178988804f195c4c2802f130e2204044898d059a002c5d481eb00d6249c2ca82af012a065c267808b0ab215b42b780a509ea008c4c480b5083a018c7f080ed17d235343cd876d15ca087c1d18065021a217c1b386ad004d022e0178987175202540cb84cf059a42840458653091a13ca045c02f130e133c1578089131a26140f5892700d60b342ca8881001610340458023131203ac20e806317d22ccc6a6884b1012087c4c883a30e021a6c131408b881a133c0f5804f00d6002c13a80a50ca2058c599848d1bda31fc0458645054a03f41498232812b00bc4c38089175201ac0f58927131a0b3437685a901b22de44c44089822a01164c3802f813a137c04a833500d6002c02681970976158c09a86f314a214840178d3d01121a8c0fa8edd0b6e4242017c09d012a04d400586f509be0e04528802f16760cd436e86df0c5a18bc0e081b5008a07540c382df0165061e06f813d030e179474e41d581d20edc1bb8c1a808b01e40fc86c30966204468e80450286193c1358f94836b025419a809d00161bcc2908a5109be01340cb84bb005e2cec0da41c1826a18b436f8095066a027400586f30a42137c1c08a51009a065c25d802f167638e40808079033e192c0da4135812a2abc09a8265013906d63dc88aa830f017c3cc4135812a0cd404e800b09be01340cb8563005e01ac4c78985080638cc3f18ae1165d02c607484b10b963eaa04ec09501620a1c26f8095066a01ac00581870de6148409a809c830f025418a80b1812a002c54b8455032e158c25d8095066a01ac00586f30a5a061c2db8a930fde2b9442687f510be02c4451418788aa065c41c8095066a01ac0058a950c6e04d64ac89270ac619a44c441298c5a2d3412c90a706e9047621a8ba6821f002c47f81290381036e6ca8a39042e1c8204ac02d012a0d1c0058a510cad0256016809501b62bac4ac40db805a036c5f780951936043c26f80350222006444786670ebd036e04a802d006a137c37e8ba9022214944a6409581b600b404a83ed1311025604a80db020a008c0168035032e15a409a81b50052047209ac02d07da261208eccfb00061fba06dc4df005a14c45d4402d89be027406d8863101e217c3f3885d0976047404a856909c615a4035884d0b5212ec3fa853f08be1c04133854102ae18e401683f9027e07cc32786470eea28f40ed862f0f0a024c19981351a6a000a06dc09500d616a425d8537023a137c2b4800b01b6138c1fc8b9d1dba2944134832516d2163206dc06b0b5212ec2b487e30fce1f1442887010163099c2a081570a7e117c21a87150e220a0c0c386a30cea122406d80b0823b11540cb809500d616a425d8569023a217c42e87e7109a1fd404c87010a7e150422f867302ae099c0ff8a25110a075430d87bf0f0a0a3c157836a823b025403585a9097615a438a8711119a0e543518019023a1f8c3f387c510a214fc2a082890131047603580950b52233400c87110d461c541ca84bb0ad209bc08e87fd10a214fc2a082898e0210d4096835b1679047604a856900d616a4388826f0ce62fe414184bb023a26842008d5909c6080c1fd87d10ff610fc29f87e10d4221541338700823b2fe42d4828309762894442861b1ab20472137d08f144a395a0ffc899061d047608e81fe839b03040014095931a073404a426980161bd204ac98d012a258c132c00b14a1025604a84df013b01340cb4095931a24c406084bb110602743f187eb0e820abc55580950f050276027899f001602743c6424f8742080a11ac04103a508ae11187928453050c1a940bf817e1cf2106cde109f5074e4d3820d001620fa079c0790766192a047c62f07d6191a023c2c31a7d008e023808f0e1a008a047c08f008e01d4115800b0b4a01ac0798035049e367400c862314a2074c6d48cb2808f023c0058a5103a6023c00585a5046a30bc65a8019008e204c3d482b11ace01d41158bef0452043c3118a23072a1c943518501106508d6047800b152a00d403585a500ea08ac2678229004a0064352821b0d2639040e982af06021f0c1ca800b121608d457a8163081a191a11ac6df046901d604785a515a601d40354023804630ba03ac07500321c34047800b14a227ca03ac70d185e002c2d28075009909763c8820284b702ec0618136849f002c26e42358c5e05247f94229929608a44a3422b93ae2704114c5ad0b4e01ac01a819680eb00842678e0f085a2ca41288ba509561a3403a8dbb14b908961d7837e844329cc4cf42138dba13d2107c22503ba1ad43454199844206620fdc05f054e09445e8820e83e309f438040a59a2602945d941eb80161c720f1c00b1529075e316800b0c92191c0fd840d02c62bd20cbc1971315073600590c6832f2674005825a831b0fdc0b14183860e288a0bfc5410fea1fba052c0a50ca1059e2b785f482ab002c160825915e9045e08b843e8297034c27c412380e613d208fc6dd177a034a08bc7d104050456005889e81b718b434440cb81b61b2470a8060808718bc31880ca8043010c26780210b06084c37f40fd899e25c414f8a7c8043008402184cf08a218cc54186fe8043))))) (q (q (q (ReplayFast.packedGroup 6 0x3c429580af01f635540b681a5179203a207dc00b00f61b7c0548fed01a60374128802102c60294078852b015e2e8c2f1834f04ae03ec27c8689088e11340308ea3002d03ee03d89f902c503c655c89f909e622e42388688814b149c6f089f909e501ee00580a91fda0374010825701a6231457a87e50d0e03ec1a9807b04c603c407e84f309ea34a42398ef5014a10540c2850d1746052c0808e370bc5061600580a91fda2bd403d88c504c6037407880a5082a034c27a8ef501a21f942798d2908e603ec343802104ae29543a58ab90bc60714080c4a5034a005a078c0410a4e14740e98075001602a47f680dd0042048c57a88c500f6098c07d861901a61f9408080b3071e1cb45d1806b030a03c44df8a95217103c629380ed01e2248a0c2c5270a3a074c03a818502450406293851d03a601d400580a91fda0374010812315ea231403d826301f6186406987e501ca04040d08727214228140c2c1a30abe1f644b182af032901ee05480fb06a60d6c0058fed15ea186406987e5118a0374010812304a215640bb85971bc201840e9807b030a02cc0cf80e5092e1c9c03581a3046e1c020d1c06b03a601d409180a90016281454a81a310f2257c00d87f10471068e1578195217226fa0cac4c1213a14120c2c0dd04ae01ec00b800b01523fb401082510b2e03ec1a9817700c211dc6f080d3118a0e3c77a80cd09da1cb45d1814b034a00c42f1414b80160f1437b407b801602a47f680dd004209442cb80fb06a605dc0308de115ea1a1c06988c500f606141c78ef509da1cb45d1814b093e06520c2c0d3034602ca07dc0dd001602a47f68af50d0e034c462802104ae094409e80a702860184074819f030a378423a80fa830b002c0548fed15ea034c46280a701ba094409e8061033e095c0a180e90d0e008410984f90a4e11cc07dc415094a1d2c2f1402184ae09440108e0f1bda03a424d88ef01f60d3c59540dd81523fb400580dd02421b7c6a08162824323140a4835881bb02a47f6800b01ba04840aac8c5014e0d62090c12101ba02a47f680d30dbe0b040b1869107d613cc2958d5507ce1dba090c0dd015205547f68ad90d1634741be8e030dbe18cc053872c81bb048406e815588e21a3206ec0a90242342406e41219fda034c00584f9176a201206ec68b015201847f680d30dbe18b4600818501b304542cf40a99bfe02a41a680d901a6002c1a588c5014e1f940cd80dd03c2061409e814902aa12d419a81210b3d061640284f882ab0374054834d00160d2c46280d901a60524053819b03c21a342298d0508e213e206ec00b01520d2c06c88c50292034c3f2813d014e0d341a081971d9e1acc54a880503f61a3406e84f881b3002c054834b118a0d342168635099e061447540a9801603640548155085a096456b8bd11636065c020850c83ef09640fb415580820554054826983a6088600a895882ab034c05480d902460e540058ab9032e0ea41d581d300d608845db81550c320d6c70183bb1476110c37b88590202149c2f18a570296157c2a14221832e002c4628633089a0d243474155875603641d4819701a6002c0b18b33176e0d5c12886870d060554059863b06ba04020d1c0d3033e04042958b0704c5067e28e886e82ab002c0688ef500c2052c24a849f02aa3784276819589a6178a0aac00b08f213bc26983bf0bc5052e52084af17a502a600582c1118a052c1b68ecf15ae02a41c7414b81b2048c54f81d300160e540cf86dd096e034c266815515ae347444586a31c4607840ca83b300d61c4c42e87f503ee2e9c0a5843508da068c03a853f0abe08820d1c5270c1d067e00582c1118a10b47b28b97071e02cc0cf81a303c21a34128833f1a010786481887683471a1c58f8d1d08e211bc27c40d98016133c21680d9099e065c420844f0b0237b42ab8e0304a2068c1ab86df183d036600584cf085a008401a8395096a0edc43b80d9162615542288263022a0084052844a81b300d4035800b099e10b406c81d30ab215e46f68ba503c20d6c3808c2b1096151c5348715004614746a7850e84c7034c2958b20846f21445728cf3131106b627981ad09f108be00c897e844701ac4f7421f887610dc09b4217828a34b20ffc62d018907e636486451e6d07d63848ad904a2165a0edc1db0e410196358870500ca1c841be81db8dae290c34441d78c661a2209cc1390d11001e374800721aa28e2003c6e9199e001a033c067189906765ea8f39033a05a400e40f3833a03ca0a5cd1d081e193410082e1029507560298db883470a5c0d184a301d107066018e62836b0aa45424159855e331a09cc25704a204e407484431b9605620cbc3a709b5063e0218a9c830f0aa47ff41358c4e088a091c197139e198c4ce40838dde20ec2fb82c5010503f6069812281d700847a4816302920d64477825701d103662c180d902c628b204fc83d0fea157c638809e81b3160c7a4409d901a214442f8b9f0be61c0411b846504f9025636786190bc1022e60e903880cb0ecc1d880e90d6e022c51b849b00ca1a32045c6d70d16019619f870480c71ba42ef8bbb01d228e46fa4043808638ba02ac845101e20ec534818e804f0aa4800401580aa02240358985005e261c013851d13121074011852b124e3f844938881059a1fdc57287af10be1ab43888595055e) (ReplayFast.packedGroup 6 0x5400c823500a61fbc6a580448153005400c823500a61ea419a806b003a002c4d585610a4e24b437b839b06060c8c198408980ea048c022801d002a00644d78963137a2ae426081d30046014c3f78b18808b011403a899880a32ae400e4045808a0084022899b003a01ac0ae80150032256c02880451336007442c83231b150146022899b099a147400e80150032002c11a8cc30ac236a44ad892907360c0c0c04045803a005400c800b008a267c19a82350ac21b44293806b0dee24a46d4895b07360bfc0298d24808b0074005856100a2005400c82b7128624a40768307008a048c67687f70f5e2ab2022c015008a0062028c1e30039011601a80bf015501060298ab903a500be20e84c11759007602081d3044201040e98045003a02bc09581eb00a1007611a8657009e408c00e8098805b00d4091401d803a0104016808900162cec017408990b20c7432b402f83a602bc0118089005d029e572809c805f01ac00a87b911622d94017408980160c7c51d801c805f005400c82b714461cf464489888043005c010800b128e2a544c4402d866a00540058aef0d62036c08740219066005e28e8ba8802b00b40448839015a005401680210152074c01180a7005e022415780170016034c4a7894510ea15844a1892106763f8401a80ab15ca217c17e8b3481a702a40e9802f14660054005856101a6199c49440d38436029c18080ad005a008405481d300460224157801701da2fa433382f91ad2268c3d5882f10be0f0c01a80ab211e2cd2056c08900424262054caa3002b029c00a8234811308d4053800b152a0052010c00b046a02240178021182e0c8c57340218016227c01040a7815a029c11a802f0152261c1168958815b195c054c0a7046a00bc00580a9113e2572054c235005e002c3688404814f002c0538a9504ca16d2053c02d0082074c011802f002e002c4c48959130e029c01a80ab1032261476e892710be2b947f040a7931a005c4c88881005a262402081d300460cbc09187d30982261467d84ad0fde21343fa85410d32054c0f840a583b2176a03dc25d048900b65bc807b005a01d460b402d96f22abc020811103a600b430b407b96f2007203ac02f046900760228234802f007400b8021846a00bc30b401d803a08d40178017182e022200ec0170082074c017801d182e251401086611361008602081d3005e005c00e8c17001618b403a806b00421a8c3458fed04a22944105848080eb00740058d62804301040e9802f002e013433983ff0e22217442687f500ea01040e9802f002e007460b81290016326c010859b121501d601783ff0c7226bc4448123086207ca010c04103a600bc00b801d182e18b432386490016136409487e5015a082a00ec04103a600bc4c38017803a029403a8017099e048c05480d31e7204b40ce84b700f61a8c005872300d61c4442e87f5023a151200ec0a9002e034c79c84cf17aa05a400e819103ee06747b4401780f6002c21680170042050c5944021802e02a400588c50c660d3c34783eb0042342413b4021802e002c462834f0c661a3c1f58447085a008416080a7035a37fc2cf40a7802e002c462834f0c661a3c1f582c10a4e13dc06b8d54802f002c054807b01ba2314216801701b203ac27b84f91bfe149c05340eb881202b403040a78016008405288c500f613ac2cf8447014d0366005842d015201ec06e80210246005c46282c1055a18cc1eb80a51aaa14ac06b8dff00ea036407582510d0a018422c8409031a13cc32385590d62105c351800b0ac201ac26081d30dda1c4442f885d0d962b943c287f504ce263c28585410c421cfc0778157026d03ae31983550d1e29141f584f28043008450740d9814a002c2b0898881af002c2b080af811208d200bc00b015201ec06e8633085a029400b817501ae05b407580af022a0362053c18d09420aaa00bc00b015201ec06e801707d61a1468484f8802f002c054807b01ba23141608633014a1a3c1a180a7002e37fc48186bb03a60aac1fb84eb02f206bc110401780160294054807b01ba18cc053852b015e149c216868f0042048c46283431de61a8c03585e3185e005c384817903a6069c59481af0e2203c4431401789d605c40c681a50942005a053c00b085a02a403d80dd0c661a3c010805b014a13d46f08171014e036635885e3034a2ca2053c123014a01ec07280ff0d621a8c00586f700d60c944538988814b01ec054800b099a10b405280a7027a0372053c4cd0a3a22d402d805d001618cc20683eb07d2243c77985150a1e049c06b8e19142e03e425185e8814b002c266842d00f602a40528061033e029c06c80dd82c62dac5db40d9801613340528061033e231431984090582191c6aa8893216d029e05388c50c66111c7a140a580161334216851d0152094405284f317660554056c6df02c60fac76440a5801602a4266851d014a0dec128805f01b2328436f81631d92283c3e583ef0b3e145426b80ad0ded036600580a9099a1474052837b04a2017c216834502420362052c25106a20d5436f81631d92283c1f780f480f73fb406980dd04a201ec36f8163014a147434489f9088e22d403040a581ba01ec1a182c1015202940fa826881e3203c084898c814b037403d834f02c60b0436f800b01523fb4010825704a2034c5d180a50bc6)) (q (ReplayFast.packedGroup 6 0xabc0328379011202b42af8699056e011436980ab044616a404e8ae5167e01b40e2800b0d96055c13e404780d602b4157806501ba067c1bc80890ad2005400c842b015e0db402286d3055a029c02380df05d2029409681c500da02140bf8b50838b02b4003822300160712023c06b015a0abc0328379011215a405486990d36005415d82b9056e011400c80ab005a088c005821b03b207842d285b30b6233d40ca83a1008d029e03580ad011215a402280a700d602b40448569055e01941b680450da60ab406f8bf105d201b404280a516a204b40bf40df80d602b4044856900ca1b4c05580b501be139454887e7044616a404e40a7805a04a40538222833f005400c80dd055e019421580af06da067c1c18088833f15640358015055e019415d82b9056e011400c80ad015202ac37e869b0d32067c01682230016086c0ec85b30b62078467a839507422b1c023c0db01be0f5c023814883c31b4c42f885d0fce205442684e509c6201c38083d90545076634c8b690d96218c13e880f0ad5029e15780ad015601b404280a716a1071636985a916fa1c42052cb1f11c6029200ac639004600540e2822e83a702b42d48c4a802b18e400a8223004602b40e985a903b1076e0ba813901d1076602881798e0a1c0c0bc838683a702a431c8023002a074c0ec82230016076c1c1805083b7187408d885f0f3e0e6c6d688650d2e1a54055806503b6091c09f86410b11076e30e824303da08743a741d9865e03720e9c63903a6008a00ac639004600540e9c06b00632ae40284015802a00c403640158c7202b4016855b098202a401186970c3a13f4042863f169242b43f187c50a7e30d400a81c59546014200ac22f057a00520d8c563097617820d7c1e90c8d05ce5158064813f130434c809e824b0c841ea8173024906b60088098820f16b4083401d9fda00720d1c5370b3d068629b85a0833f14dc2cc419d8a6e115a091c555024506662a78122832b154409141498292048a0c8c581024506362c28122830b152c091413b8276048a0a0c1410245051e0a381228303111409141798b0e048a0bac5d9024505c62e4812282db1714091415d8b86048a0acc57f024505562be812282a715ec091414b8af2048a0a1c44f024504e62ea8122826f1104091413388a2048a095c449024501de03b8122825313540914127899e048a090c30502b1006e26c801a823b118420341158052096a088c5a9147900ae01582d0811b0234056410f9f9e01d2084cecb0031040e7e6806a82033a0c11140ff853602aa07ec553024503ee2ab8122803703dc00d400b8016396207ac00b020503c60058e7e80d3002c034408580160212077c00b156503ae005830881bb002c0f740db80160c4204dc00b013503660058aa4806f002c01b40d7801631ea069c00b20f103260058eba817f002c19640af80162542056c00b13b102ae00588a08153002c4f3408b80160caa044c00b13d901d600589a480e3002c29a406d8016270a035c00b136901960058968808b002c49b403580161baa00cc00b13c100460058019002201ac4f089930c3600d4091800713861304022808500ca07bc3fc87ef16322692032c00b0032004403589e11326186c01a8123000e270c2608045010a1ac44f68c291ac6022436b89690d120abc21a87dd0fc214fa008c6b100ca1c0c3828011070a01b41c340118e06004403286b1006a05dc1c6827104da022c3458633161a1a32008c0650d62293c3828703002201b60ed84711ba901ae035807500da006402280070756022478385a500e219744b24071806a048c038829b0cba278c4df88c11d961bbc41e883b108a1cec42687f515c2203c5cf89df0a7e117c58c8a4b012b085c2f940758032011403a40898d62358c36b8fed003a2a42036c019008a01b403ac65d13a901b6035801900da19744bd406d800e006401a812300da01c6260865d137d01b60228007003200d4526806d0cba1c1a036c6b1003200d4091855f00da202c68c85f305523882036c7f50a82213404a8a6506661fe2035c01908cd011600c8045214101460058992809b002c7058992808b011456684b103610116358838a8033011431686b10d1200d436184b11a0a006485580e90766414a00cc0450d620e5c3168689006a0064316864917822e72022c62d0d621a246dd81b08083002c01a81231386130404289ed185214fa018c00b000e264a011c00b1cb500860b18228803b04e4345401b819202ca00cc19902c1005e35c80e8802b002c450897f13ce04cc097821e80170074132800b0de6007400b804d00162a5401a80150032149c012401780ea00c400b895d008a007400d8bef0b79006e00a80190bde0074005806b152a362a00bc01d15721bb400d82230042005c091803103a617bc011801d0dda006c1118d67002a006400584c115261fbc029806d152a24f200dc0170062048c022801500320e6c02881d30a72257c00d8ae8802f005401885ef002e01ac091851d003a0064005807100a2074c29c8db4806301d4376808909fa2abc4d780310042088a018c0310c760072018c01500320e6c28e900b12c6007449880310606194407282f700821ea2044c0750246007400a801901120cd403580a912be257400d887b0b6e149c4918dcd07362dfc1d640a982460cd403580750152) (q (ReplayFast.packedGroup 6 0x3e028800f0012005402c802b00ba017c259858b1586183423c80e1024e126c0ce402b80b202a400780150012064c04486990056193c1398bcf041900ae01581af008900ae082802b00da133427b88b5019630cc6998646805701d4054802b00910166007801500ea0024054851b0a5201b402280590e16022434c804900fa00aa024c41d0cce2c9405787ef000a3804032402b8e16022425b86d30982130c262802d029613e405a802b01960192015c0ed00ea0c0c015879b0f46282c5648a27021a042c1ca8049034e2a3c057402b817a0b5c0f3802b011e02ba02cc529008a146c0368059098200b40bc8223011201f47018e11045e01941cd80532189016602c807d8cce06d405740598a52011428d806d0326380c7088089045e019402987ef171900560078075001202ac20781930112005428d852900da0114076805906b6380c708822f01ba019402983030f521fbc78e8a271b0610641118399005a1304051848b00f9016603a8529008a146c03684eb00b20aa4020405981da306c36286cd175e180430583d107aa034c0cb829705fe088c11780e91e3a066c3d68a6701f90056007840f0012005402c822301262af40a78b5501d1024e15382a11bc201843db81bb0c21016603a870d00b20104047c02705522f2c02786bf052a08ca02cc70d081e191402082a91796086435f829717c9010633380ae802b00240078015081e064c0448e1100ca380c117805310ba02a401681270296088c27a811b0b4a18341fa84b107ce2ebc07e401580ea005411180590f6e1ae4333804080b3103c0c98089078238440328e03045e014c3f7807500b201140478b931a6201b2047c4290d6e0b3a02cc8bf16c612c413980d306261c9200ac40f0326022470880651c0608bc029885d0f5201d446685a50b6e01b400a80e50a2210a433384a100832f2c057401580ca36dc39e821505fe01a418182a903120112007c00914aa008a004c0090446010402880a9002a003c0168623000e0162017c08500ea00bc03640418012088c0288041000e0212020c009044600b402880410982001c036407b855205f432340418012088c0288ab9011202a434c869b001e001c01680ad0112157c31180ab00da1e0c3ee884b10121f7c3f0870119f601042a0815708720252039c53f10d617d202dc2e505d2081c05f4059815a01ac2ad84bb00da021406b90ad083e20345d68b47083a108408e4031815a02ac0368085018d0026004805080271b3435f86c5052e0a441aa835102821b7c58882188013003c00480a900d6004c00a8019001e00240758031015201ac02c842b00ca089c00580ad0112188c055805b10ba33d46ac8bf9074207940fe82030faa02846a2836901862144429879f192a1e1440e82d904aa072c591405b8ad21a6434d80ab14ea21344178d4501420afc0a282470ffe016c67a8d5917f2093a02dc21d0156217c4318815101e201c3388433085e13a42f985fb018216cc0e84059802a0064007800901d600c4005806b015a08bc0288a0310ba21340bc80890ad20014064403f83ca036c3ea81b8806302a40e9806a8027074c0bc4009802a00640288031001208bc005808901d600140ea8064801300c40448051002a006400780ad0152002c009800900da0214845885f0f5600fc72f842b008a02bc10d907a807f422c42e884d10be2054055806517fa241c05082bf056a1ffc01f8671083a003610e88068013022427e80eb0c460cbc26f80ab000a0194714816300122be40498149008e217c42e800d0f09011e093871119ea16941ca819506a60644701400d8c461a6434d884d10362ff405081df0f1e132c1f283e1094d002603286990d36137c0558813109a20bc5fe804701420024006875a808f205c43087110b66356467a88131036188c1978059008e0f9433f4059824e188c19780ab1026205c426881b10c21c4467a8d590b4a16cc023867f164610d43ea819900b201cc5fe8064808f09ec03d4013811202b42c8885d105e2b5425b84c1099201b400980ea807f199c03a40138b2221744268019015600140328bfd014208440e3803f1c52058c009807500b6011c02286470a3e033420784f515ee02ca009c55f0b5202ac07b8045002601d202dc55f0b5202ac009403f800a01942af85a90156017c02d8205043201d44fa804701ee00fa023c0750abe16a40558d330a3e00fe0098044807b081c54e81f90c9d003e02880dd055e019400a8019008e322c104831706da0ab4172842b007e003c01e8be701a9011e36982ad002a0064056804501ba0abc032836d008e023c2ac8073014e027405240a7802a006406e82af00ca011c047838900e60ab475981a3002a006406e82af00ca011c04780730ab20db402286d3015a017c23b8d151f2a027609681c500da021405340738322063403082091eea093474e89f500e5023e023801500320374157806506da0aec15c8045055a02b405480ab06f2022404e802d024e088c04780df0ade028410883d702ce0d4c09181950936065a0b3c141029218c41008acf049a3dd2047c1270b4a06540cc8141011e2b04318814881bf02a434c82af056e02b4055800b16d21b2c431827d101e06ac0b3409d855e019406e83790112011436980ad0abe02740038a9100da021409680a782fe2e2204ec0a901ba) (ReplayFast.packedGroup 6 0xb4080806d00ea017c3518711083a00ec42f405f817a017c004403b95ca205401d850880bf00cc017802d017a03c4080806300d20bfc02f4037806e00cc017802d017a01d4367801f010a040403686a30e22217c5728b18806f03c4034803305521b1c6dd86190d12188c07a4033805e007c05e806d00ca0abc031806901e20bfc0c380330ab200540a5827304da040c25c8037215a1864004868f1d2a186c3278018806f0fe43278036806703c40348bcb017a03c417f806900c6061c0de802f005a152403e808900ca00cc701822f00a62174737839502021a8c14b871901d216940cd861107ea03f404d8e9500ce186430d86470031019e35180bd01e20bfc0348063030e06f4017802d0a9201f404480650066380c1178053102601d400f806d055e1074146803b85da196a019c1531a6e02640cb402f817a00bc04481a901a500be00f806901e202f40328063020a02940808067045e00bc04980ad0abe01b42db84c1015600ec572816f00662174431884d0fea04444078bfd13be07cc34e8c96812702f404980f08077217c03685b7015a157c5fc803a805f02f4033822f01e20194157801f012600ba033c0bd003e01b4078806900c6019405281010b6e019a052c2a90149007e05e801f00ff0044004401f80d203c405e806305fe034c03f801f021200e632f8074803f148c2a481bd05522f2c05b8c6918362ca42fe8039029a1444092801f037d01fe05e82ff01e201a403180d302020aa4032807f00bd036609981d680bf0aa402f86c680ff06a405680890d462ca435981d5036603e4117819707960d6c03f81a5028e157c2d480d880ff02b404485a502ea157c06c405f8352022415480651b761e9c02f84af01b608bc0ea86a300fd036e154819700fe0dfc594407f8d1a1a240ee862d00fe08c206bc2511d92065c0c28f7081ab050c0cb40d3817a0022051c143084a2e9c05140b79c522be406680b681971a246e2812b00c1031e0938e2915f200aa05fc711092217ca05ec663021d02ce09d8194814f2be403b40a5844a005e1548bcb1836005a051c01500ee050c0b68198812b0dbc1b88ac280fb0e1c1b98503096639bc7558b0b0381018e185806506060112024c19706a500ae0a481948047352c036401582a60564030400f896212748198e8a801300540288023001210ac075400980a2002400a802b001e054c0ac8e0300c20a9c60d86cd032e3dfa007c065005600b41118051001200540118b0f0112002c054869b065e003c03580ab00920e5403e8095008a0fc43d08817103a188c55d84b7097201b40ae81950332018c63f8807082e146436b8d72812b06f404c80a301d205c404a86130966380a051c1bd013b0a845428f3a813312c40b6861280fb00ac016822300920e8c1d0839500ca0144004801500462c3c04480a901560d6c1b480a103fa11ec03e81bd1eaa03a404ac14702e20d4c370819480fb01f40748059036e022c1e7407d805a0a841e6801301150126004801500a200ac587808901260194157802d0446002c054869b001e01ac055807d00920d6c1b487130f86028442f87ab192a0bdc04a80451556039c0e48210812b009c075409380ca01a418182a9008a306c0cb854880930abc58780890d321a6c016822300fa0fc416a8045037a012404984b9013601b40ae861081270abc58a40498c52012203ec02d04460cbc05587a10f3620745348a0b0e320bd42d280630c461e0a031c4b70d9e12fc25e8199086a19fc64f81cf0455008e028802b002a002401181551ab500ae028801500562a8c044405d874207f2015c02b01d5016615481b7150a10f2015c09900560054004805105522a1435f8e031eaa023c0dd81c280570054004800f013202a401582af00ca058454680ea8057188c035856309761e0c3f1805100c601b403583ab01d615240028045163a019200ac00f00d60024054822f01ba014402c80230112005401684bb0c461e0c3cd80eb0552001455e806501a62b7c2a48044802b02a402c80890d321a6c06e822f001e01ac0558223073601742b1802b10be00541b28a03119a123c05086ab0b7607f202ec05d045e088c1cd80a901ba317a02ec009001e01ac25c806d02ba1b3c25b822f04460e6c02c80890046014406e80a90156025402e86d7001602740cc8195086a04b4604807d02a202841238243067a207c33f407d845e367c1cd80610126086428880af0a4601f40c18044813b0e6c0a9815900c2086415380af00fa288c0c182ff1ffe011203ec7a900a63d14032405d897201b40ae84b700ba03ec0ca815302b2018404982a70a32143c58185230c0e42548398bf280bb12e4036815d096e01f402e81bb02b218440cc852301263e4a03ec22f073601f4032800501d5025603584b900da057425b822f073602241ad8095025a05a46cf83390f6a1eac04e807d0a2601942918005008a060c057409d80d612e4036815d096e1b5c04e81531ae6066204ec06104e6192204ac15d045e0e6c04480fb032a054c0bb8e1101260e44032827300a61ea453785190a1e148c072804506060bda049c3ef104901f6117812d1b3e39ac28987b50a461e7c56f804480b300245878050809318ac08a402b897632543c2862b0cf619e4145827e802b1ed442f8339066e04c40978677048204fc38c85b903f9)))) (q (q (ReplayFast.packedGroup 6 0x13a42d280b5018203ec493813302c62fb202ac0690dde20f44268959009600e42b48f228097053c02989728067006c02e8c1700661bbc41e8a750136012c4b1814d137a1f1c377883b15c229a42df883d109a351402b8c15050a28fc041404b803600cc377883b14d2017460b82a9003218e402580b9020e01c44af404b8dde20f453a809b108a203c41d8ae114d2213433980e500aa04ec0b3804b10da0a0c17880e280ab00bc2b48701017e0d6c2d28ad700ee0122019ca6300ba006c60b80550066275c0438895029a258c06d87130dde20f4421884d102e351434c869b027e0abc60a882f04c2003600682468067305c02a8895029a258c00c862d0dde20ec5348a0b055e30542f380330ac612ec0818c770efe0a02019c4fd025200bc186839500421ad40ed8033011a0122010c02f1e721a2c34480cb01b2095c0a183710041015627e82a9003218e4377883d108620ec40b8a69141601540ab81511ab202040aa862316d233d42d982af198e034c3fc81e5100e12f43e6866308450206422880f107629a4339862d01ca04a401780810b4a01240ca808d81f611c470140818e2202fc351855902221a2a02ac845101e20ec5348843102e20f44268a7509fa0cbc15481150ad22adc09480550e020bcc05f835b04ce1694024807112ce188c67a8699182a034c14e81e5100e057c3e686630bae13a2038c83d109a15a43808267107629a4422880f05e6015453a8ab717d6007455b8569061e11a46a88c1509d2030411d4049805e03ec099814302c6012202ec05d00d3258c0a6815b12f1017602e806912ae32144b3406980d2056c0aa86ef107629a40b08cf480d304c443e897d003a1bba02ec01b006f2b7400c401b80360064075803700a1011e01a8070806f0204004401d907a20ec4268a6917fa017200dc2530036033c00d8025008e037c00c86ef021620ec534801d0dde20ec5348665129e422c4a3401d803a049c06a803701ae063403040478036011c031c6651279011e00d80cf00360094023805f8cca04d2023c08d0dde0064085805f0c7220f441d8845109a29a44078d5917f230540fe8821018a011c4ef8d790b2211943504047907629a400c80630c5e18c40a480471df5017634d869900ba04fa031c019099a191c3248e29081e05044248e0300c20d5c457814880bf048c046801914c600762d4862d154e1c4462483950d46371400e820b13ea2b3c0b1837106a5006e00c801b00be25b44b1895f18261a8c0ff8dc280bf017c4cb805f0072006c377883b14d220f402f801900a6018c01a806900e301c4062ce2902c5018e77380630d4607fa05cc16716d20552034c0dd1321006e02f895900be00e402f89970032017c08e80c7131a103c20680b902c6133457c87a7054a01840a0813d0b52006c0348edc8173058c266862d018a086457c8b29027a034405c40c7973a05dc44d883b14d2263476e85a915f238a4327816303ce0814063405f9456017c066c6630289017e00c817900bd01c608f87e480bf039c00c82a9173a03bc02f80cd024e01c4279819102fd03365ce803502ea0aa402f8127121638a40bf80cd032213e2073c019055205f40734179881e05fa0a0c14102f105fe15487a682f3063401d40e781ce03be33189a881cf00640bb86ef02ea0aa40bc86df0c5e18c432781e7040a031c08a808c818f0524063818d03220182063c0ef018e02d40ed80e705b505e63238018808f1a9402341778a3e06ba02fc6ef022a021c02f417582b61262040c62d00f501765fc80810e221c4c2d8805c80fb01f40d0416f80fa3efa0b4c07d1069059e03e8e4c82c301f442d404b80fa012a0abc07d1149055603e89e8811301f4044415180fa25aa0a7c07d136d053603e89da828f01f44f8414580fa269a09dc07d138904d603e8952826301f44c04123899a04d40178197027204c206ac127005e04d406a8122826b00dc0178e031ee20d4c128816300c204cc0c68122822b16a408a4131828603ea097c1db01f500de0c88066804f009c01b8e02825b146c0a5815d07ea03fa087cb290d861b14258810e823b1bbc08bc83d00a625ba089c1130c210456422880f107629a42af80be8043008407440b382e202ca088c2570065043e15080e881e312ec078403980fa265200cca4900720062061c3690ae6030c3a3410d93122b845058a6909720b1416485bf028a048410141038dde02dc001883c80fb01f41c1810303520024081c10d00fa040c3818705070e0e1423b864716da193a086c1031a31042e332893e8213124c3fe410380fa2c3c03e8d0b05522ec43d34101881a297a06bc62d01ae050c21240338252076c0198195028e03a207fc129033206546a78ec481fb12ec60240f58cc62662078cad5026a1fe2076c207031d03962ad85a9097620f441d884500aa29d43fa8a69101e0394271853f050631dc1ed811681cf0d6c47140e58ace092a06fc665129503764c6908b1311036e5b489d681a709e417740bd8d161a244248e95188d02de07f887881372afc44640999d1e1bba049c14702e20652015c077005501f6129805080d320dc42f40678256048c017c02f028e2ca2031cf131db9017e5318d070e2216a44de403b824608f40ca4037837a14a40bd403382860662017c0d91fda052200fc037017a007c0198085005e) (ReplayFast.packedGroup 6 0xb400480fd000605540a682af0276169c00a4003803218e4000802d002205cc0038013001203f4006800f020a000c05b86ef0036002c4d7400d800200b4008817301fa003460b801b8ac62d7c0814009800e00040168009027605342d3800102e60abc0168007027613040088155002b188c0b78bac80130064000802d02e6001c00480330756004403d801715f21b7c07982e68027275c44e89c10abe169c26086ef107a1cec42687f5173e277c29f845f061d001e0038000801b1bbc41e805700a6296c4bc897d12ea002e2d3809e80131bbc41e883b00a62b842438978800703f4036813b12be24b44d5856316bd000600080510006000400980750012043c02c80408003094c51580130006000402c80328003003406680130002002c08280cd002a003e08185aa800300040098003003200cc0da80470552380c00d858f03763cec007401b836a0184102808e801f0aa40da80e9005612c460e90328003004c0068003001e0ea400d8021019a0164377883d108a2b2400085ab14ea073444140218b9e06dc29180f91f5618440d284b302d601f200dc5cf036e146c0bd861112ee10f2007c0cd00260034001800f0036002e00a86ef107a29d4357800b1105006e0de809d0161005660b856309761bbc544883d00520732007c0030032006c00a84fd1bf2146c04a8afd105a03a40cb82a10232003a00dc4fd1bf2146c04a8027002a2bf4070882d032e058c1f383528027004c0288013045e022403280530fde088c00d800d0006006403a8023036e022402987a90562088c2e7802f0042148c7d580f9004a184425982a9024a01f2017c5cf036e088c03c851b02f618442c78de118760a9c057802b843218b435f401b8026014400d8002804b30ec057402180d6022466880448037043c00440158a363784153810f0d9a1b1460d86bf002a18246c68297009e0f4c8448233011500566f08177115e38a43668c1b01ee17fc2148510802728ac0ba80cc801f022c1e6400d801a0144006801b000600640108008801b006c0018019001a265c0108013019d003600d8003003200344ac80210026018a006c02500721bbc0078025002a261c41d8a691dba20f44268d451416210c40b888113223a3415781210d321a6c4178261001a04fa00ac0030032006c012802b001e00e44c386ef14ee20f44268d4514ea026c41d80a30c5a3eb40748171005e029c0ca801504be0432015c02f0c5a0574094819501f615640ac80150266032c12881630d46025c1ac835b072a354c01c40258032000c00d8025004318b401780a3032e008479c8b2900ee024c0a980d7002900960098032803b198c4d1401b803603bc111401b801e006c11780510012006431680650112014c42e839b0e261a8c5e580bc803700744ac801b003b28ac066801d001e0094377883d00a6042a012c2a900062f2c35f8297052a152402786ef046620f40f380570096014c6d48b671249007601b800f801e01440078997001e000c00c801d004a1bbc41d8a690062052c09380351dba242c2d28b81032a040401540338cca198c4a14031804a052c09380930c5a2ca401a80d9176d00960a581270a362b140ae80250332353c0898510804b052c28d815d01fd007600786ef12b2045c01c401b823a00e2007c003003204b4007801d045e0224032822300ea01b402987a910ba01040a5801b0152046c78e85a507ea011200ec01d0199003e0a580d50026003a00ec00300320074007817500c5003e096814b024e024c00780e90542065c01a890b1702022c1e983cd012a380c3058603081e11e40c0802a801f052c093816d033204dc007401d8006006400d86ef107a004c00e898300a625b200ec83b14d2007475a895680270aa40da8e030025007641e80530931006e0da814b024e18b408780b30431000e00c801b0006009400e8065044601440358009015a02242b4822f015618e4018885f10ba218c3f3884d17d6203c380835b06ce00ca018c22f0c5a02b404485690c7235641578bf90186012401f806d0062017459a4049897616a438882830d461a2421a80730a7e042411d403f825200bc01f83711c06032c09586b5025d00fe094803f00920a840ed401d8006033c00180df0006017c00d80030b561bbc00c80630c7201c2005c0c10cca2482001c01b003a088c028806b00ca00640058009055202b40448569015618e431682af00060154036808500620244388805d872a1a8c010400380ba217c42e87e718c2000a02ec5a90ad21c4405f86a30362202a02ac62d025200fc1ad8e0305a6019c0f384770c9d00fe094802f00922b5c09c81db041e065c35a8298801702b4044856900ca006411780c905620d8402988f710a2214c3a3885d03ce207405d8bf71ab21204054800b0c46164467a8c95073a00fa00ec01b003218e400e89b9028e2774454816912da2004377877f130620f441d8845132e29d4426881b17d6282c407870104ce0d6c124803313d6188c05082bf105e1f043e7824701e212f410e82f51abe062c1d2806f0d4e08fa019c673061e119423485f309c6169425b84bb00910076019898d003600cc02a898700721bbc00c863912b220f442685690e020d6c1338a75156e2fac083898900ba00744c8405d908a203c41e8a750ce60394187802f025211942348ad70be6)) (q (ReplayFast.packedGroup 3 0x261c00f870106b6003c0b2864e803f001c4158001800e29240018a77007a000200ec5dd0001006e02d8000802f120c0004005800a000200ace9d0001004e1c08000802310ac000400f85d20002006c2c10001002e10380008013292400480328007001c2338001000601347a682ff01d9000e066800304a5002600082070636010c32440038002000c0d68007132e000400387b9149219944a084830131001e0008a49000700140194001803e000c03f80008007094c000807f0066000c0038001002200b4052801d0012016400b40099b5200242608df6801320bc3d487ef0cc6266c20889288007001c00081730022) (q (ReplayFast.packedGroup 2 0x3aa000ca49000600043328135002200e2000c00714ee001c0008a490012000c006800b01ea12ec2b1804d11362a2441e80b5109a20c400d400b9492002c0048003001e029c009801702a60054690864e802f000c00b800b0c92007431781490075003e00480011492002c0038003001a226c41e8a75109a) (ReplayFast.packedGroup 0 0x201440008019000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444604 : (runProg 6 (evenMask 217) (s2444604,get4 s2444604 0) p2444604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h51 h52 h54 h58 h59 h61 h64 h91 h100 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u116 := (R u52 Z2647 52)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444604 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R u1 Z5 1),(R u1 Z5 1)⟩,Z880,Z1704,Z2466⟩,⟨⟨Z315,(R Z3913 u32 32),Z315,Z315⟩,(R u7 Z1129 7),(R u7 Z1967 7),Z2738⟩,⟨⟨(R Z525 u91 91),Z3993,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u27 Z1377 27),Z2188,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4088,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1519,Z2360,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3810,(R u65 Z33 65),(R u65 Z33 65)⟩,Z925,(R u51 Z1763 51),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z386 1),Z3933,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u120 Z1198 120),(R u71 Z2003 71),(R (R u54 Z2776 54) u56 56)⟩,⟨⟨Z574,Z4015,Z574,Z574⟩,Z1418,Z2255,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z730 71),(R Z4106 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u27 Z1552 27),Z2380,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,Z1880,(R u54 (R u52 Z2554 52) 54)⟩,⟨⟨Z437,Z3952,Z437,Z437⟩,(R u121 Z1249 121),(R u57 Z2076 57),(R u120 Z2895 120)⟩,⟨⟨Z616,(R Z4035 u32 32),Z616,Z616⟩,Z1457,(R Z2299 u61 61),Z3339⟩,⟨⟨Z787,Z4127,Z787,Z787⟩,Z1621,Z2404,Z3606⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3884,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1063 6),(R u6 Z1918 6),(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨Z472,Z3973,Z472,Z472⟩,Z1312,Z2124,(R u121 Z2944 121)⟩,⟨⟨(R u6 Z651 6),Z4054,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,Z2333,Z3412⟩,⟨⟨(R u65 Z835 65),Z4150,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1655 1),Z2427,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,Z889,Z1724,Z2476⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3917,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1144 71),(R u7 Z1974 7),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z533,Z3997,Z533,Z533⟩,(R u27 Z1384 27),(R (R Z2195 u44 44) u59 59),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u7 Z701 7),(R Z4092 u32 32),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1525,Z2365,Z3491⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3823,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z972,(R (R Z1796 u100 100) u115 115),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z403 65),Z3937,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u120 Z1207 120),Z2016,Z2820⟩,⟨⟨Z578,(R Z4020 u100 100),Z578,Z578⟩,(R Z1422 u91 91),Z2262,Z3317⟩,⟨⟨Z746,(R Z4112 u100 100),Z746,Z746⟩,Z1563,Z2385,Z3574⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,Z1032,Z1886,(R (R (R Z2589 u116 116) u118 118) u122 122)⟩,⟨⟨Z448,(R Z3956 u100 100),Z448,Z448⟩,(R u121 Z1261 121),(R u57 Z2083 57),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩,⟨⟨Z625,Z4039,Z625,Z625⟩,Z1465,Z2306,Z3372⟩,⟨⟨(R u1 Z795 1),Z4132,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1630,Z2412,Z3633⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3896,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1086 70),(R u54 (R u6 Z1924 6) 54),(R u52 Z2661 52)⟩,⟨⟨Z478,Z3977,Z478,Z478⟩,(R Z1320 u122 122),(R (R Z2143 u44 44) u58 58),(R u121 Z3037 121)⟩,⟨⟨(R u70 Z667 70),Z4060,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1500,Z2341,Z3425⟩,⟨⟨Z847,Z4160,Z847,Z847⟩,(R u65 Z1670 65),Z2432,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,Z896,(R Z1741 u100 100),(R Z2484 u128 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3921,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),(R u71 Z1988 71),(R Z2752 u125 125)⟩,⟨⟨(R Z553 u44 44),Z4001,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1391,Z2218,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),(R Z4097 u32 32),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1532,Z2369,Z3519⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3837,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z999 u116 116),Z1803,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z411 65),Z3941,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1223 57),(R u120 Z2045 120),(R u120 Z2834 120)⟩,⟨⟨Z596,Z4024,Z596,Z596⟩,Z1431,(R Z2271 u100 100),Z3321⟩,⟨⟨Z769,Z4116,Z769,Z769⟩,Z1575,Z2390,Z3589⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3876,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1039,Z1895,(R u52 (R u51 Z2604 51) 52)⟩,⟨⟨Z454,Z3960,Z454,Z454⟩,Z1286,(R u121 Z2098 121),(R u57 Z2927 57)⟩,⟨⟨Z633,Z4045,Z633,Z633⟩,(R Z1476 u125 125),(R Z2325 u125 125),Z3378⟩,⟨⟨(R u1 Z806 1),Z4138,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1637 u128 128),Z2416,Z3663⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3903,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1097 70),(R u70 Z1940 70),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u27 Z493 27),Z3981,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1334 27),Z2161,Z3088⟩,⟨⟨(R u70 Z674 70),(R Z4078 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1510,Z2346,Z3434⟩,⟨⟨Z860,Z4167,Z860,Z860⟩,(R u65 Z1682 65),Z2439,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z903 27),Z1748,Z2488⟩,⟨⟨(R u1 Z376 1),Z3925,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1158,(R u71 Z1997 71),(R u54 Z2761 54)⟩,⟨⟨Z565,Z4010,Z565,Z565⟩,Z1414,Z2222,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z723 71),(R Z4102 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u27 Z1546 27),Z2376,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1003 u116 116),Z1866,Z2541⟩,⟨⟨Z425,Z3946,Z425,Z425⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2067 57),(R u120 Z2841 120)⟩,⟨⟨Z609,Z4030,Z609,Z609⟩,(R Z1451 u61 61),Z2280,Z3331⟩,⟨⟨Z778,Z4122,Z778,Z778⟩,(R Z1586 u91 91),Z2396,Z3596⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3880,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1048,Z1905,(R u51 Z2613 51)⟩,⟨⟨Z463,Z3965,Z463,Z463⟩,(R Z1294 u58 58),(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨⟨(R u6 Z642 6),(R Z4050 u32 32),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1480 u125 125),Z2329,Z3385⟩,⟨⟨(R u65 Z824 65),Z4144,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1644 1),Z2421,Z3690⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3907,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1122 7),(R Z1952 u118 118),(R u54 Z2706 54)⟩,⟨⟨Z507,Z3987,Z507,Z507⟩,(R (R u27 Z1346 27) u59 59),(R Z2168 u122 122),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z682,Z4082,Z682,Z682⟩,Z1514,Z2356,Z3445⟩,⟨Z873,Z1693,(R (R Z2460 u44 44) u64 64),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3749,(R u1 Z9 1),(R u1 Z9 1)⟩,Z882,Z1707,Z2468⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3914 u32 32),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1130 7),(R u7 Z1968 7),Z2739⟩,⟨⟨(R Z526 u91 91),Z3994,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u27 Z1378 27),(R (R Z2191 u44 44) u59 59),(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z695 7),Z4089,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1520,Z2361,Z3483⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3811,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z949 u91 91) u115 115),Z1768,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z391,Z3934,Z391,Z391⟩,Z1200,(R u71 Z2004 71),Z2806⟩,⟨⟨Z575,Z4016,Z575,Z575⟩,Z1419,Z2256,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z732 71),(R Z4108 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1553 27),Z2381,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1022,Z1881,(R u54 Z2560 54)⟩,⟨⟨Z440,(R Z3953 u32 32),Z440,Z440⟩,(R u121 Z1251 121),(R u57 Z2078 57),(R (R u120 (R (R Z2906 u116 116) u118 118) 120) u128 128)⟩,⟨⟨Z618,(R Z4036 u100 100),Z618,Z618⟩,Z1459,(R Z2301 u61 61),Z3341⟩,⟨⟨Z789,Z4129,Z789,Z789⟩,Z1624,Z2409,Z3613⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3885,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u54 (R u6 Z1067 6) 54),(R u6 Z1920 6),(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨Z473,Z3974,Z473,Z473⟩,(R Z1317 u122 122),(R (R Z2138 u44 44) u58 58),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u6 Z653 6),Z4055,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1490,Z2335,Z3415⟩,⟨⟨(R u65 Z837 65),Z4151,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1656 1),Z2429,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,Z892,Z1725,Z2479⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3918,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1146 71),(R u7 Z1976 7),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R Z550 u44 44),Z3998,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1385 27),(R Z2196 u59 59),(R (R (R Z3210 u118 118) u122 122) u128 128)⟩,⟨⟨(R u7 Z703 7),(R Z4093 u32 32),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1526,Z2366,Z3495⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3830,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z982,(R (R Z1797 u100 100) u115 115),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z405 65),Z3938,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1210,Z2022,Z2821⟩,⟨⟨Z579,Z4021,Z579,Z579⟩,(R Z1425 u91 91),Z2265,Z3318⟩,⟨⟨Z752,Z4113,Z752,Z752⟩,Z1564,Z2387,Z3575⟩⟩,⟨⟨⟨Z163,Z3873,Z163,Z163⟩,Z1034,Z1889,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z450,Z3957,Z450,Z450⟩,(R Z1263 u91 91),Z2086,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R Z627 u69 69),Z4040,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1466,Z2311,Z3373⟩,⟨⟨(R u1 Z798 1),Z4133,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1634,Z2413,Z3641⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3897,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),(R u54 (R u6 Z1925 6) 54),(R u52 Z2662 52)⟩,⟨⟨(R u27 Z480 27),Z3978,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1328 27),Z2154,(R (R Z3050 u91 91) u115 115)⟩,⟨⟨(R u70 Z668 70),Z4061,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1502 u32 32),Z2342,Z3427⟩,⟨⟨Z850,Z4161,Z850,Z850⟩,(R u65 Z1673 65),Z2433,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,(R Z1742 u100 100),(R Z2485 u128 128)⟩,⟨⟨Z368,Z3922,Z368,Z368⟩,(R u71 Z1153 71),(R u71 Z1991 71),(R u54 Z2758 54)⟩,⟨⟨Z554,Z4002,Z554,Z554⟩,Z1395,Z2219,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),(R Z4099 u32 32),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1533,Z2371,Z3521⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3839,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1000 u116 116),(R u52 Z1805 52),(R u121 Z2531 121)⟩,⟨⟨Z417,Z3943,Z417,Z417⟩,(R u57 Z1225 57),(R u120 Z2051 120),(R u120 Z2835 120)⟩,⟨⟨Z599,Z4025,Z599,Z599⟩,Z1434,(R Z2273 u100 100),Z3323⟩,⟨⟨Z771,Z4118,Z771,Z771⟩,Z1576,Z2392,Z3591⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3877,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1041,(R Z1900 u69 69),(R u51 Z2606 51)⟩,⟨⟨Z457,Z3961,Z457,Z457⟩,(R Z1291 u58 58),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z635 6),Z4046,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1477 u125 125),(R Z2326 u125 125),Z3380⟩,⟨⟨(R u1 Z811 1),Z4139,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1638 u128 128),Z2418,Z3665⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3904,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),(R u70 Z1944 70),Z2700⟩,⟨⟨Z496,Z3982,Z496,Z496⟩,(R u27 Z1336 27),(R Z2164 u122 122),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R u70 Z676 70),Z4079,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1511,Z2348,Z3437⟩,⟨Z868,(R u65 Z1684 65),(R (R Z2456 u44 44) u64 64),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u51 (R u27 Z907 27) 51),Z1751,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u1 Z377 1),Z3926,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1187 u32 32) u56 56),(R u71 Z1999 71),(R u54 Z2762 54)⟩,⟨⟨Z566,Z4011,Z566,Z566⟩,Z1415,Z2250,Z3255⟩,⟨⟨(R u71 Z726 71),(R Z4103 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1547 27),Z2377,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1004,Z1869,(R u52 Z2544 52)⟩,⟨⟨Z431,Z3947,Z431,Z431⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2070 57),Z2846⟩,⟨⟨Z610,Z4031,Z610,Z610⟩,(R Z1453 u61 61),Z2283,Z3333⟩,⟨⟨Z781,Z4123,Z781,Z781⟩,Z1614,Z2398,Z3599⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3881,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1051 u69 69),(R u6 Z1909 6),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z466,Z3966,Z466,Z466⟩,(R Z1295 u58 58),(R u121 Z2107 121),(R u121 Z2938 121)⟩,⟨⟨(R u6 Z644 6),(R Z4051 u100 100),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,Z2330,Z3386⟩,⟨⟨(R u65 Z828 65),Z4145,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1647 1),Z2422,Z3696⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3908,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1124 7),Z1958,(R u54 Z2707 54)⟩,⟨⟨Z513,(R Z3989 u32 32),Z513,Z513⟩,(R (R u27 Z1347 27) u59 59),(R Z2169 u122 122),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z686,Z4083,Z686,Z686⟩,Z1516,Z2357,Z3446⟩,⟨Z875,Z1695,(R (R Z2461 u44 44) u64 64),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,Z884,Z1710,Z2470⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3915 u100 100),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1139 71),(R u7 Z1971 7),Z2742⟩,⟨⟨Z527,Z3995,Z527,Z527⟩,(R u27 Z1379 27),(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z697 7),(R (R Z4090 u32 32) u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1522,Z2362,Z3486⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,(R (R Z950 u91 91) u115 115),Z1783,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u65 Z396 65),Z3935,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1202 120),Z2005,(R u51 Z2817 51)⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,Z1420,Z2259,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z735,(R Z4110 u100 100),Z735,Z735⟩,(R Z1558 u32 32),Z2382,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1025 u5 5),Z1883,Z2577⟩,⟨⟨Z442,(R Z3954 u32 32),Z442,Z442⟩,(R u121 Z1252 121),(R u57 Z2080 57),(R (R u120 (R (R Z2907 u116 116) u118 118) 120) u128 128)⟩,⟨⟨Z619,Z4037,Z619,Z619⟩,Z1460,(R Z2302 u61 61),Z3351⟩,⟨⟨Z791,Z4130,Z791,Z791⟩,Z1625,Z2410,Z3620⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3886,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1921 6) 54),(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨Z474,Z3975,Z474,Z474⟩,(R Z1318 u122 122),(R (R Z2140 u44 44) u58 58),(R u121 Z3026 121)⟩,⟨⟨(R u70 Z661 70),Z4056,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1491,Z2339,Z3417⟩,⟨⟨Z840,Z4152,Z840,Z840⟩,(R u1 Z1658 1),Z2430,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,Z894,Z1727,(R Z2482 u128 128)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3919,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),(R u7 Z1977 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R Z551 u44 44),Z3999,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1389,Z2203,Z3211⟩,⟨⟨(R u7 Z704 7),(R Z4094 u32 32),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1528,Z2367,Z3512⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3833,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z988,Z1800,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z408 65),Z3939,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1216,(R Z2034 u56 56),(R u51 Z2823 51)⟩,⟨⟨Z580,Z4022,Z580,Z580⟩,(R Z1426 u91 91),Z2268,Z3319⟩,⟨⟨(R Z760 u32 32),Z4114,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1569,Z2388,Z3578⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,Z1035,Z1890,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z451,Z3958,Z451,Z451⟩,Z1269,(R u121 Z2093 121),(R (R u120 (R (R Z2911 u116 116) u118 118) 120) u128 128)⟩,⟨⟨(R Z628 u69 69),Z4041,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1468,Z2317,Z3375⟩,⟨⟨(R u1 Z802 1),Z4135,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1635 u128 128),Z2414,Z3651⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3899,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1091 70),(R u70 Z1935 70),(R u52 Z2663 52)⟩,⟨⟨(R u27 Z484 27),Z3979,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1330 27),Z2156,Z3052⟩,⟨⟨(R u70 Z670 70),Z4062,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1508,Z2343,Z3432⟩,⟨⟨Z854,Z4165,Z854,Z854⟩,(R u65 Z1676 65),Z2434,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,Z898,(R Z1743 u100 100),(R Z2486 u128 128)⟩,⟨⟨(R u1 Z370 1),Z3923,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R u71 Z1993 71),(R u54 Z2759 54)⟩,⟨⟨Z556,Z4005,Z556,Z556⟩,Z1412,Z2220,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),(R Z4100 u32 32),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,Z2372,Z3522⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3840,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1001 u116 116),Z1852,(R u121 Z2532 121)⟩,⟨⟨Z421,Z3944,Z421,Z421⟩,(R u57 Z1226 57),(R Z2059 u100 100),(R u120 Z2836 120)⟩,⟨⟨(R Z601 u5 5),Z4027,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1440,(R Z2274 u100 100),Z3327⟩,⟨⟨Z772,Z4120,Z772,Z772⟩,(R Z1581 u91 91),Z2393,Z3593⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3878,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1043,(R Z1901 u69 69),(R u51 Z2607 51)⟩,⟨⟨Z459,Z3963,Z459,Z459⟩,(R Z1292 u58 58),(R u121 Z2102 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z638 6),Z4047,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1478 u125 125),(R Z2327 u125 125),Z3382⟩,⟨⟨Z814,Z4140,Z814,Z814⟩,(R Z1639 u128 128),Z2419,Z3670⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3905,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1105 u118 118),(R u70 Z1946 70),(R u54 Z2703 54)⟩,⟨⟨Z501,Z3983,Z501,Z501⟩,(R (R u27 Z1344 27) u59 59),(R Z2166 u122 122),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨(R u70 Z677 70),Z4080,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1512,Z2351,Z3441⟩,⟨Z871,(R u65 Z1685 65),(R (R Z2458 u44 44) u64 64),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u51 (R u27 Z913 27) 51),(R u51 Z1754 51),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z379 1),Z3929,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u120 Z1193 120),(R u71 Z2000 71),(R u54 Z2770 54)⟩,⟨⟨Z568,Z4013,Z568,Z568⟩,Z1416,Z2252,Z3257⟩,⟨⟨(R u71 Z727 71),(R Z4104 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1549,Z2378,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1013,(R Z1874 u5 5),(R u54 Z2548 54)⟩,⟨⟨Z433,Z3948,Z433,Z433⟩,(R u57 Z1234 57),(R u57 Z2072 57),Z2847⟩,⟨⟨Z612,Z4032,Z612,Z612⟩,(R Z1454 u61 61),Z2289,Z3335⟩,⟨⟨Z784,Z4124,Z784,Z784⟩,Z1618,Z2399,Z3602⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3882,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1053 u69 69),(R u6 Z1912 6),(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨Z468,Z3969,Z468,Z468⟩,Z1297,(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨(R u6 Z647 6),Z4052,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1486,Z2331,Z3390⟩,⟨⟨(R u65 Z830 65),Z4146,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1650 1),Z2424,Z3697⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3911,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1126 7),(R u7 Z1962 7),Z2713⟩,⟨⟨(R Z521 u91 91),(R Z3991 u100 100),(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R u27 Z1348 27) u59 59),Z2170,Z3158⟩,⟨⟨(R u7 Z688 7),Z4085,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1517,Z2358,Z3469⟩,⟨Z876,Z1698,Z2462,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R u1 Z11 1),(R u1 Z11 1)⟩,Z886,Z1716,Z2472⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3916 u100 100),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1142 71),(R u7 Z1973 7),Z2745⟩,⟨⟨Z528,Z3996,Z528,Z528⟩,(R u27 Z1383 27),(R (R Z2194 u44 44) u59 59),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z700 7),(R Z4091 u32 32),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1523,Z2363,Z3488⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3817,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z951,(R (R Z1795 u100 100) u115 115),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u65 Z399 65),Z3936,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 Z1204 120),Z2011,(R u51 Z2819 51)⟩,⟨⟨Z577,(R Z4019 u32 32),Z577,Z577⟩,Z1421,Z2261,(R Z3263 u125 125)⟩,⟨⟨Z739,(R Z4111 u100 100),Z739,Z739⟩,Z1562,Z2383,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1027 u5 5),Z1884,(R (R (R Z2588 u116 116) u118 118) u122 122)⟩,⟨⟨Z443,(R Z3955 u100 100),Z443,Z443⟩,(R u121 Z1260 121),(R u57 Z2081 57),(R u120 (R (R Z2908 u116 116) u118 118) 120)⟩,⟨⟨Z622,Z4038,Z622,Z622⟩,Z1462,Z2304,Z3353⟩,⟨⟨Z792,Z4131,Z792,Z792⟩,Z1627,Z2411,Z3632⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3895,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u54 (R u6 Z1077 6) 54),(R u6 Z1923 6),(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨(R u27 Z477 27),Z3976,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1319 u122 122),(R (R Z2141 u44 44) u58 58),(R u121 Z3028 121)⟩,⟨⟨(R u70 Z664 70),Z4058,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1499,Z2340,Z3420⟩,⟨⟨Z845,Z4159,Z845,Z845⟩,(R u1 Z1659 1),Z2431,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3762,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z895,Z1736,Z2483⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3920,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),(R u7 Z1978 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R Z552 u44 44),Z4000,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1390,Z2217,Z3231⟩,⟨⟨(R u7 Z706 7),(R Z4095 u32 32),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1531,Z2368,Z3517⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3835,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z989,(R u52 Z1802 52),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z409 65),Z3940,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 (R u27 Z1220 27) 57),(R u120 Z2040 120),(R u51 Z2824 51)⟩,⟨⟨Z590,Z4023,Z590,Z590⟩,Z1428,(R Z2270 u100 100),Z3320⟩,⟨⟨Z768,Z4115,Z768,Z768⟩,Z1570,Z2389,Z3579⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3875,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1037,Z1892,(R (R (R Z2593 u116 116) u118 118) u122 122)⟩,⟨⟨Z453,Z3959,Z453,Z453⟩,Z1275,(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨(R Z630 u69 69),Z4043,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1471,(R Z2323 u125 125),Z3376⟩,⟨⟨(R u1 Z804 1),Z4137,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1636 u128 128),Z2415,Z3661⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3901,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1095 70),(R u70 Z1938 70),(R u52 Z2667 52)⟩,⟨⟨(R u27 Z490 27),Z3980,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1333 27),Z2158,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z673 70),(R Z4077 u32 32),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1509,Z2345,Z3433⟩,⟨⟨Z856,Z4166,Z856,Z856⟩,(R u65 Z1679 65),Z2435,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z900 27),Z1746,(R Z2487 u128 128)⟩,⟨⟨(R u1 Z373 1),Z3924,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R u71 Z1994 71),(R u54 Z2760 54)⟩,⟨⟨Z563,Z4009,Z563,Z563⟩,Z1413,Z2221,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),(R Z4101 u32 32),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u27 Z1545 27),Z2374,Z3524⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,(R Z1002 u116 116),Z1860,(R Z2537 u115 115)⟩,⟨⟨Z424,Z3945,Z424,Z424⟩,(R u57 (R u27 Z1229 27) 57),Z2064,(R u120 Z2840 120)⟩,⟨⟨(R Z602 u5 5),Z4029,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1450 u61 61),Z2276,Z3328⟩,⟨⟨Z775,Z4121,Z775,Z775⟩,(R Z1585 u91 91),Z2394,Z3595⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3879,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1045,(R Z1904 u69 69),(R u51 Z2610 51)⟩,⟨⟨Z460,Z3964,Z460,Z460⟩,(R Z1293 u58 58),(R u121 Z2104 121),(R u121 Z2936 121)⟩,⟨⟨(R u6 Z641 6),Z4049,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1479 u125 125),(R Z2328 u125 125),Z3384⟩,⟨⟨(R u65 Z821 65),Z4142,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1640,Z2420,Z3689⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3906,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1120 7),(R u70 Z1949 70),(R u54 Z2704 54)⟩,⟨⟨Z504,Z3984,Z504,Z504⟩,(R (R u27 Z1345 27) u59 59),(R Z2167 u122 122),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u70 Z679 70),Z4081,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1513,Z2353,Z3443⟩,⟨Z872,Z1687,(R Z2459 u64 64),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3809,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u51 (R u27 Z916 27) 51),(R u51 Z1760 51),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z382 1),Z3930,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u120 Z1196 120),(R u71 Z2002 71),(R u54 Z2771 54)⟩,⟨⟨Z569,Z4014,Z569,Z569⟩,Z1417,Z2253,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z729 71),(R Z4105 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1550,Z2379,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1017,(R Z1875 u5 5),(R u54 (R u52 Z2553 52) 54)⟩,⟨⟨Z434,Z3951,Z434,Z434⟩,(R u57 Z1235 57),(R u57 Z2074 57),(R Z2858 u115 115)⟩,⟨⟨Z613,Z4034,Z613,Z613⟩,Z1456,(R Z2297 u61 61),Z3337⟩,⟨⟨Z786,Z4125,Z786,Z786⟩,Z1619,Z2401,Z3603⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3883,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1057,(R u54 (R u6 Z1915 6) 54),(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨Z469,Z3970,Z469,Z469⟩,Z1307,Z2117,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z650 6),Z4053,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,Z2332,Z3408⟩,⟨⟨(R u65 Z834 65),Z4148,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1653 1),Z2425,Z3701⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3912,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1127 7),(R u7 Z1965 7),(R Z2726 u61 61)⟩,⟨⟨(R Z524 u91 91),(R Z3992 u100 100),(R Z524 u91 91),(R Z524 u91 91)⟩,Z1375,Z2185,(R u54 Z3178 54)⟩,⟨⟨(R u7 Z691 7),Z4087,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1518,Z2359,Z3470⟩,⟨Z878,Z1701,Z2463,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444604 ok2444604)
