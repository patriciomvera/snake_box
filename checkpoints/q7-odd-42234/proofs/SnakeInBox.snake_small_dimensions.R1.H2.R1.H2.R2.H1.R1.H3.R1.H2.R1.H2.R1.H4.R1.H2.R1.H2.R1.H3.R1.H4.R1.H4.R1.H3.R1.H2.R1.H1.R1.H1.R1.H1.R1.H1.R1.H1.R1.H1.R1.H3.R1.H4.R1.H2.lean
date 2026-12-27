import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2476769 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16980484317) (lf 155653) (lf 155653)) (node (lf 10699336765825203077155) (lf 12482723845) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 32439015923739) (lf 122060287959190)) (node (node (lf 253969) (lf 3473689) (lf 253969) (lf 253969)) (node (lf 31339370061861) (lf 12482723857) (lf 31339370061861) (lf 31339370061861)) (lf 17114325151) (lf 1826911)) (node (node (lf 7822122132367603810436) (lf 3162431) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 117659958689846) (lf 7449485359) (lf 7449485359)) (lf 56630687883331) (lf 61029808136231)) (node (node (lf 120409073901723) (lf 3539301) (lf 120409073901723) (lf 120409073901723)) (lf 34638441930775) (lf 7449731143) (lf 139104127590573))) (node (node (node (lf 1597587) (lf 2089213) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 16643981317) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 33539064504349) (lf 51133398278171)) (node (node (lf 1695903) (lf 3227941) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 16643981329) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1548473) (lf 105785658223678075989245982)) (node (node (lf 100615582834835) (lf 3342663) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 138550948364346) (lf 16040583343) (lf 16040583343)) (lf 12101424440460528091144) (lf 128108608659625)) (node (node (lf 85837127663781805736280084) (lf 3408241) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101167352037526) (lf 5436448841) (lf 69826438324327))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 12214255623) (lf 1368103) (lf 1368103)) (lf 103916399665309) (lf 999920078253801626)) (node (node (lf 5570207763) (lf 3309867) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 128653061865496) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 193520355475536)) (node (node (lf 18143619751945) (lf 3375445) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691405347) (lf 136353669906516) (lf 3691405347) (lf 3691405347)) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 6375612447) (lf 3506553) (lf 6375612447) (lf 6375612447)) (lf 11511308765289750265880) (lf 1744981) (lf 1076488969238724782))) (node (node (node (lf 368645) (lf 3211535) (lf 368645) (lf 368645)) (node (lf 127004935774371) (lf 15704342535) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705583) (lf 8389369933)) (node (node (lf 46731190542357) (lf 3359031) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234853) (lf 139649252048936) (lf 7315234853) (lf 7315234853)) (lf 97926681079912863791333380) (lf 59930162274341)) (node (node (lf 7969822190145161560200) (lf 3195229) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93089501971846011145191444) (lf 126459138850916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15906480331) (lf 59930565189677)) (node (node (lf 8191210140627843104918) (lf 57349) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280857) (lf 120960574849172) (lf 25233924152)))) (node (node (node (node (lf 548871) (lf 69826438225983) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 14227767301) (lf 11476983971) (lf 11476983971)) (lf 11584825526706189451290) (lf 136903762043093)) (node (node (lf 647175) (lf 3195163) (lf 647175) (lf 647175)) (node (lf 10920724719606218145828) (lf 14227767313) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200551866543) (lf 6376087583)) (node (node (lf 30238247673875) (lf 3350935) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243495) (lf 128655075131446) (lf 4228243495) (lf 4228243495)) (lf 98531217821735768159698950) (lf 1612349146650951718)) (node (node (lf 981886983818403986) (lf 3457383) (lf 981886983818403986) (lf 981886983818403986)) (lf 30239992635415) (lf 13893198023) (lf 1135037413930401964))) (node (node (node (lf 73733) (lf 3162371) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 17046683653) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 12765570287955625001034)) (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (node (lf 32438613270563) (lf 17046683665) (lf 32438613270563) (lf 32438613270563)) (lf 1515681) (lf 140202699612367)) (node (node (lf 118209782161559) (lf 3457353) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288719401) (lf 14630469704) (lf 3288719401) (lf 3288719401)) (lf 1663051) (lf 128108541542568)) (node (node (lf 14832345243) (lf 3506545) (lf 14832345243) (lf 14832345243)) (lf 31339772813353) (lf 14027440272) (lf 69826438324271))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 589831) (lf 56628003282983) (lf 56628003282983)) (lf 12685058221) (lf 6241869909)) (node (node (lf 3422773267) (lf 3211569) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 98967321215016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1663171) (lf 193520221159456)) (node (node (lf 10330428900450345598984) (lf 3490133) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 92484965266054652776169490) (lf 125358687682646) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5436448843) (lf 16040943819)) (node (node (lf 4228112407) (lf 3391869) (lf 4228112407) (lf 4228112407)) (lf 136901614297269) (lf 1531274456545771588) (lf 7449976881))) (node (node (node (lf 630829) (lf 3326223) (lf 630829) (lf 630829)) (node (lf 100617059360931) (lf 16912449543) (lf 100617059360931) (lf 100617059360931)) (lf 11732412989545260630046) (lf 105181121517887267174711324)) (node (node (lf 83418980732527781374738436) (lf 3522871) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11611234469) (lf 116560312827956) (lf 11611234469) (lf 11611234469)) (lf 125908377247941) (lf 1603340847750348836)) (node (node (lf 50031738724379) (lf 3318163) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 139653278580836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480325) (lf 7315693645)) (node (node (lf 2214830105) (lf 139269) (lf 2214830105) (lf 2214830105)) (lf 136901614182553) (lf 52232641372183) (lf 16712016057)))) (node (node (node (node (lf 9518817198302440767492) (lf 1720444884026638398) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 14630469637) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 136354006221012)) (node (node (lf 9961593105864873607174) (lf 3211553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 14630469649) (lf 128104447402149) (lf 128104447402149)) (lf 9371806279240076607646) (lf 8523604047)) (node (node (lf 47832447000599) (lf 3195205) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702699) (lf 12482838586) (lf 11879702699) (lf 11879702699)) (lf 963883583311200390) (lf 15638257831)) (node (node (lf 4093878299) (lf 3391851) (lf 4093878299) (lf 4093878299)) (lf 11437233557518980268054) (lf 16040714439) (lf 8523735147))) (node (node (node (lf 1122437) (lf 3227907) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 1105937) (lf 99517413531813) (lf 99517413531813)) (lf 11658900734477227950108) (lf 12765561280206010400794)) (node (node (lf 1187977) (lf 3408169) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 100065759117336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4765294659) (lf 1144036915530088654)) (node (node (lf 6715326495144419672198) (lf 3195211) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702697) (lf 16643981384) (lf 11879702697) (lf 11879702697)) (lf 58829979607107) (lf 1925227)) (node (node (lf 12684861589) (lf 3473779) (lf 12684861589) (lf 12684861589)) (lf 66524279136297) (lf 5704933443) (lf 140203773485287))) (node (node (node (lf 79791760533807327459983364) (lf 3293449) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 14362001415) (lf 56628540137507) (lf 56628540137507)) (lf 16980091037) (lf 51133398294605)) (node (node (lf 10403111059) (lf 3326257) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 116559507521576) (lf 3288703019) (lf 3288703019)) (lf 46734412128323) (lf 1876131)) (node (node (lf 119307817394325) (lf 3424599) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339638579221) (lf 138552827412566) (lf 31339638579221) (lf 31339638579221)) (lf 5436448837) (lf 1071986469458493610)) (node (node (lf 10805829783) (lf 3506557) (lf 10805829783) (lf 10805829783)) (lf 101717107875993) (lf 1531274456545656852) (lf 1657385143260282928))) (node (node (node (lf 1679505) (lf 3277077) (lf 1679505) (lf 1679505)) (node (lf 8486322021408760414342) (lf 10200743953) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12819325111) (lf 139103053766861)) (node (node (lf 99516339626131) (lf 3359035) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 126455917625396) (lf 12684992677) (lf 12684992677)) (lf 8412670172895966150788) (lf 15906676933)) (node (node (lf 10404224882845128286226) (lf 3473761) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163456660) (lf 139653412798566) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436465227) (lf 68726792429645)) (node (node (lf 725166411895472272) (lf 10200743941) (lf 725166411895472272) (lf 725166411895472272)) (lf 34638710399019) (lf 1540282755446259734) (lf 2072701)))) (node (node (node (node (lf 1204359) (lf 17114718399) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 15435874309) (lf 29140078370853) (lf 29140078370853)) (lf 103366643761306) (lf 136354006204568)) (node (node (lf 1302663) (lf 3391779) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 15435874321) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1564861) (lf 69825364451407)) (node (node (lf 84022336846697872777953286) (lf 3162439) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 40136939708425) (lf 15503777959)) (node (node (lf 6241394717) (lf 3162479) (lf 6241394717) (lf 6241394717)) (lf 105015642742935) (lf 5436465229) (lf 7449927759))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 11274616839) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12685107373) (lf 121510733373595)) (node (node (lf 1204243) (lf 3162411) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 117657945423896) (lf 129204361732267) (lf 129204361732267)) (lf 5570617411) (lf 1144036915261587614)) (node (node (lf 1253401) (lf 3342667) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 119860995244116) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 1630363545496281130)) (node (node (lf 1302559) (lf 3408249) (lf 1302559) (lf 1302559)) (lf 66524279119897) (lf 5839151123) (lf 140203773452495))) (node (node (node (lf 237585) (lf 3260685) (lf 237585) (lf 237585)) (node (lf 88859811120682653817520134) (lf 15301640199) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1564735) (lf 68725718605853)) (node (node (lf 46730922074131) (lf 3424565) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 126455112319016) (lf 3288703013) (lf 3288703013)) (lf 55530505183301) (lf 1925315)) (node (node (lf 7969714099905612644488) (lf 3391835) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538930286629) (lf 128657491050586) (lf 33538930286629) (lf 33538930286629)) (lf 7315497029) (lf 7315742797)) (node (node (lf 14966579355) (lf 3408255) (lf 14966579355) (lf 14966579355)) (lf 12416622745) (lf 121510330671253) (lf 24830951474))) (node (node (node (lf 1417373) (lf 3277079) (lf 1417373) (lf 1417373)) (node (lf 31338833174565) (lf 12080021521) (lf 31338833174565) (lf 31338833174565)) (lf 12819292335) (lf 1135028616763703500)) (node (node (lf 117108525703317) (lf 3522875) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 139650057355316) (lf 1433647) (lf 1433647)) (lf 56629748359235) (lf 128108474179749)) (node (node (lf 120407060603027) (lf 3391845) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366241058964) (lf 138555109113976) (lf 103366241058964) (lf 103366241058964)) (lf 5302214727) (lf 130307900350669)) (node (node (lf 3422855203) (lf 12080021509) (lf 3422855203) (lf 3422855203)) (lf 33539064422427) (lf 119311441649815) (lf 208915598639164))))) (node (node (node (node (node (lf 286725) (lf 16980353213) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 12483338298) (lf 11208532131) (lf 11208532131)) (lf 11584834534455804051498) (lf 118761685827734)) (node (node (lf 385041) (lf 3490073) (lf 385041) (lf 385041)) (node (lf 26940786647049) (lf 12483436602) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309487) (lf 6376087639)) (node (node (lf 7822230220957683957892) (lf 3211583) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3154468903) (lf 119858981978166) (lf 3154468903) (lf 3154468903)) (lf 56630687948871) (lf 196819964190790)) (node (node (lf 120409073868947) (lf 3359079) (lf 120409073868947) (lf 120409073868947)) (lf 31339772698647) (lf 7449862223) (lf 1135037413930598604))) (node (node (node (lf 1597603) (lf 2089209) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 16644087928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860085) (lf 52232909905995)) (node (node (lf 1695919) (lf 3309861) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 16644186232) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1548465) (lf 122610245099727)) (node (node (lf 118207768879251) (lf 3375433) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 139650460008506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1477220814650114056) (lf 136904835915945)) (node (node (lf 10805813403) (lf 3441009) (lf 10805813403) (lf 10805813403)) (lf 855785096552431766) (lf 5436448841) (lf 61030076833871))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 12214919222) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021045) (lf 120960977551514)) (node (node (lf 1812127763) (lf 3457325) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 136349643374616) (lf 129205167055019) (lf 129205167055019)) (lf 1614019) (lf 193520355475488)) (node (node (lf 10330320810210796666888) (lf 3391829) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3691405331) (lf 138552693194836) (lf 3691405331) (lf 3691405331)) (lf 129207314768067) (lf 15906726091)) (node (node (lf 2080595991) (lf 3187075) (lf 2080595991) (lf 2080595991)) (lf 12416639157) (lf 51132995625029) (lf 1144045712696787118))) (node (node (node (lf 630789) (lf 3244303) (lf 630789) (lf 630789)) (node (lf 100617059377319) (lf 15704580202) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 8389369885)) (node (node (lf 46732801155093) (lf 3408183) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 100067638165556) (lf 7315365933) (lf 7315365933)) (lf 97926681115943859833552900) (lf 195720318328900)) (node (node (lf 1269787) (lf 3277149) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 128658162139236) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027432133) (lf 68726792478797)) (node (node (lf 1318945) (lf 1105925) (lf 1318945) (lf 1318945)) (lf 12416524441) (lf 1761367) (lf 25233924152)))) (node (node (node (node (lf 286739) (lf 210015244632158) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 14228168788) (lf 1368227) (lf 1368227)) (lf 11584834533905444192282) (lf 119311441764505)) (node (node (lf 385055) (lf 3277083) (lf 385055) (lf 385055)) (node (lf 10920724715757726105608) (lf 14228267092) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200551866527) (lf 6376054863)) (node (node (lf 47830433718291) (lf 3547567) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (lf 118211393151171) (lf 1612349146650951718)) (node (node (lf 1286173) (lf 3506535) (lf 1286173) (lf 1286173)) (lf 34638307581975) (lf 14966972619) (lf 1135037413527748780))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 17046741118) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 104575551798932480008470554)) (node (node (lf 270353) (lf 3260711) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 17046839422) (lf 58827831877675) (lf 58827831877675)) (lf 1450145) (lf 140202699612319)) (node (node (lf 118208171532435) (lf 3490121) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288703017) (lf 15301640264) (lf 3288703017) (lf 3288703017)) (lf 58829040083011) (lf 1117020816129425576)) (node (node (lf 10805813397) (lf 3359091) (lf 10805813397) (lf 10805813397)) (lf 31339772813337) (lf 14027423888) (lf 69826438291535))) (node (node (node (lf 1122313) (lf 3178761) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 1105992) (lf 56628540153895) (lf 56628540153895)) (lf 12685058205) (lf 6241869901)) (node (node (lf 5570256915) (lf 3244337) (lf 5570256915) (lf 5570256915)) (node (lf 1053944578930204834) (lf 100066832859176) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1613893) (lf 1892581)) (node (node (lf 10330428900450345582600) (lf 3539285) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 16040943787)) (node (node (lf 6375596055) (lf 3416479) (lf 6375596055) (lf 6375596055)) (lf 12416639145) (lf 12544200348022960848916) (lf 7315529777))) (node (node (node (lf 9887797121271134814212) (lf 3178773) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875298467) (lf 16912539772) (lf 127005875298467) (lf 127005875298467)) (lf 11732696719070832541726) (lf 121510733455565)) (node (node (lf 86321931657363) (lf 3178809) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 117659824472116) (lf 12684992683) (lf 12684992683)) (lf 954875284410613892) (lf 15906709733)) (node (node (lf 32437673615379) (lf 3375457) (lf 32437673615379) (lf 32437673615379)) (node (lf 11363464596172608667668) (lf 128658296356966) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 7315693613)) (node (node (lf 10625473221738958618640) (lf 1187845) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9150418326558640242840) (lf 1540282755446358086) (lf 16711884985)))) (node (node (node (node (lf 1204357) (lf 1720444884026638398) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 14630821978) (lf 55528088969251) (lf 55528088969251)) (lf 104466222637226) (lf 119311374647448)) (node (node (lf 1302673) (lf 3244321) (lf 1302673) (lf 1302673)) (node (lf 128104984289447) (lf 14630920282) (lf 128104984289447) (lf 128104984289447)) (lf 12819341497) (lf 8523603999)) (node (node (lf 47830836371475) (lf 3227973) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702695) (lf 116560715481146) (lf 11879702695) (lf 11879702695)) (lf 1035941177349128326) (lf 131407277777095)) (node (node (lf 6241361947) (lf 3441003) (lf 6241361947) (lf 6241361947)) (lf 11437260579666835849238) (lf 16040845519) (lf 7449960527))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 1187975) (lf 125905692598437) (lf 125905692598437)) (lf 11658900734477227884572) (lf 12765570287405265141786)) (node (node (lf 1319057) (lf 3457321) (lf 1319057) (lf 1319057)) (node (lf 10994736874783114616866) (lf 102264782405656) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033730115) (lf 1004422578034032798)) (node (node (lf 7895918115861830975622) (lf 3244363) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879686313) (lf 16912449608) (lf 11879686313) (lf 11879686313)) (lf 12175256455500821782594) (lf 61030211084331)) (node (node (lf 14832345237) (lf 3506547) (lf 14832345237) (lf 14832345237)) (lf 66524279136281) (lf 5704933395) (lf 131407411994831))) (node (node (node (lf 79791760605864921497911300) (lf 3178765) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540203047) (lf 14362402902) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971885) (lf 68725718605909)) (node (node (lf 84672462880915) (lf 3277107) (lf 84672462880915) (lf 84672462880915)) (node (lf 3020251173) (lf 117659019165736) (lf 3020251173) (lf 3020251173)) (lf 55530505150531) (lf 1925351)) (node (node (lf 119307280490633) (lf 3473751) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661834789) (lf 139652339056726) (lf 33538661834789) (lf 33538661834789)) (lf 6241787981) (lf 1941613)) (node (node (lf 14966595743) (lf 3539325) (lf 14966595743) (lf 14966595743)) (lf 136901614297257) (lf 121510599237829) (lf 202317522141232))) (node (node (node (lf 1286277) (lf 3162391) (lf 1286277) (lf 1286277)) (node (lf 8486322024707295297670) (lf 10201735192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819325103) (lf 139103053766813)) (node (node (lf 117108525670547) (lf 3391803) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218149) (lf 128654940913716) (lf 15906218149) (lf 15906218149)) (lf 1026937276964839556) (lf 15369543845)) (node (node (lf 10404368998033204142098) (lf 3490145) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366442524836) (lf 136355146301546) (lf 103366442524836) (lf 103366442524836)) (lf 5436465223) (lf 68726792429613)) (node (node (lf 1335331) (lf 10201636888) (lf 1335331) (lf 1335331)) (lf 34638710399003) (lf 12617996332616565440534) (lf 68726792364093)))) (node (node (node (node (lf 1335431) (lf 17114587327) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 15436128358) (lf 55528357437477) (lf 55528357437477)) (lf 104466155389082) (lf 1794139)) (node (node (lf 1433735) (lf 3457315) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 15436226662) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1564857) (lf 69825364451359)) (node (node (lf 84023517438318590189256710) (lf 3211591) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (lf 44535120437257) (lf 131407143297191)) (node (node (lf 4093878293) (lf 3285391) (lf 4093878293) (lf 4093878293)) (lf 855785096552431766) (lf 5436465225) (lf 7449927727))) (node (node (node (lf 73735) (lf 3326211) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 11275395112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12685107357) (lf 122610245001371)) (node (node (lf 1543675923) (lf 3195179) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 119856968712216) (lf 102815948431523) (lf 102815948431523)) (lf 5570650179) (lf 6376104017)) (node (node (lf 18143619768341) (lf 3359055) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187619) (lf 125358553464916) (lf 3557187619) (lf 3557187619)) (lf 120410282221763) (lf 13355938164705535279146)) (node (node (lf 2214846491) (lf 3424633) (lf 2214846491) (lf 2214846491)) (lf 66524279021593) (lf 6107586627) (lf 140203773452463))) (node (node (node (lf 368657) (lf 3293453) (lf 368657) (lf 368657)) (node (lf 88859811120685952352403462) (lf 15301927012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 34638576148527) (lf 6241820749)) (node (node (lf 46731190509587) (lf 3473717) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094042157) (lf 128654135607336) (lf 4094042157) (lf 4094042157)) (lf 55531042054213) (lf 1925283)) (node (node (lf 7969822190145161576596) (lf 3440987) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286613) (lf 136354072559706) (lf 33538930286613) (lf 33538930286613)) (lf 7315628109) (lf 7315742765)) (node (node (lf 12819095703) (lf 3441023) (lf 12819095703) (lf 12819095703)) (lf 16711622837) (lf 120960776315076) (lf 2039929))) (node (node (node (lf 1679517) (lf 3375385) (lf 1679517) (lf 1679517)) (node (lf 22542605918217) (lf 12080783412) (lf 22542605918217) (lf 22542605918217)) (lf 12819292319) (lf 1135028616763703452)) (node (node (lf 117110136316053) (lf 3178813) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 102266795671606) (lf 3288719403) (lf 3288719403)) (lf 47834058006599) (lf 130307497435301)) (node (node (lf 120409073885339) (lf 3424613) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163456660) (lf 139654620758136) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989323) (lf 139104127639757)) (node (node (lf 2886000675) (lf 12080685108) (lf 2886000675) (lf 2886000675)) (lf 34638576115755) (lf 122609976533143) (lf 1711436585126035516))))) (node (node (node (node (node (lf 548869) (lf 139104060407996) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 589829) (lf 11476967587) (lf 11476967587)) (lf 11584834534455804051482) (lf 999917878962077846)) (node (node (lf 647185) (lf 3522841) (lf 647185) (lf 647185)) (node (lf 31338833158153) (lf 589841) (lf 31338833158153) (lf 31338833158153)) (lf 105015911309471) (lf 6376087631)) (node (node (lf 7822230220957885309060) (lf 3277119) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243499) (lf 125356540198966) (lf 4228243499) (lf 4228243499)) (lf 98530627489893313900199942) (lf 196819964190758)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307680295) (lf 100949364644900102929465414) (lf 1135037413930598572))) (node (node (node (lf 873787397950718084) (lf 2072825) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 16912449541) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723570860077) (lf 52232909905947)) (node (node (lf 927837191354318982) (lf 3162407) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 16912449553) (lf 1400875) (lf 1400875)) (lf 1548449) (lf 140202699612375)) (node (node (lf 100615985504407) (lf 3408201) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 14227767368) (lf 1450033) (lf 1450033)) (lf 1477224663142154248) (lf 136904835899561)) (node (node (lf 10537361557) (lf 3457393) (lf 10537361557) (lf 10537361557)) (lf 104465886920854) (lf 663629) (lf 61030076833839))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 12482723847) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021037) (lf 122060489179290)) (node (node (lf 3422740499) (lf 3359023) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 138548666662936) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 1585318752055590944)) (node (node (lf 10330428900450345598996) (lf 3424597) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959840803) (lf 139652204838996) (lf 3959840803) (lf 3959840803)) (lf 1053955576194228418) (lf 15906726059)) (node (node (lf 4228112411) (lf 3219847) (lf 4228112411) (lf 4228112411)) (lf 101717107974313) (lf 51132995624981) (lf 1144045712428351662))) (node (node (node (lf 368669) (lf 3260687) (lf 368669) (lf 368669)) (node (lf 127005338443943) (lf 16643981319) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672815) (lf 68725718556749)) (node (node (lf 46732801187861) (lf 3424567) (lf 46732801187861) (lf 46732801187861)) (node (lf 90673421238059478307651620) (lf 102266661453876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 117111747289283) (lf 195720318328868)) (node (node (lf 32437673631771) (lf 3342685) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464596172608782356) (lf 136354743648356) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832771277) (lf 68726792478765)) (node (node (lf 2214846493) (lf 1089543) (lf 2214846493) (lf 2214846493)) (lf 16711622825) (lf 52232641470535) (lf 25233924152)))) (node (node (node (node (lf 548883) (lf 210015244632126) (lf 548883) (lf 548883)) (node (lf 1400995) (lf 14362001413) (lf 1400995) (lf 1400995)) (lf 105016045559963) (lf 136903762043033)) (node (node (lf 647199) (lf 3440925) (lf 647199) (lf 647199)) (node (lf 10920724719606218145800) (lf 14362001425) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 140200551833775) (lf 8523604055)) (node (node (lf 30238650343447) (lf 3490115) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449600047) (lf 138550679928886) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 16040927463)) (node (node (lf 2214830107) (lf 3539303) (lf 2214830107) (lf 2214830107)) (lf 11437260579666835947558) (lf 16040714443) (lf 1957999))) (node (node (node (lf 303109) (lf 3195139) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 139271) (lf 99517413499043) (lf 99517413499043)) (lf 11658617006051033448476) (lf 12765570287955625000986)) (node (node (lf 401425) (lf 3309863) (lf 401425) (lf 401425)) (node (lf 58827831894059) (lf 92369177608216) (lf 58827831894059) (lf 58827831894059)) (lf 855787295642878112) (lf 140202699579599)) (node (node (lf 118209782145171) (lf 3539273) (lf 118209782145171) (lf 118209782145171)) (node (lf 11215841098488869093392) (lf 15435874376) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 58829979623499) (lf 136355080093864)) (node (node (lf 12684894365) (lf 3391859) (lf 12684894365) (lf 12684894365)) (lf 66524279136309) (lf 5839167571) (lf 69826438291503))) (node (node (node (lf 40134926082057) (lf 3211529) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724199971) (lf 14227767303) (lf 30239724199971) (lf 30239724199971)) (lf 16980091061) (lf 8389369947)) (node (node (lf 10134659219) (lf 3260721) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 102265856147496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734143692867) (lf 1925349)) (node (node (lf 119307280507029) (lf 3359063) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538930286643) (lf 128657222615126) (lf 33538930286643) (lf 33538930286643)) (lf 6241755211) (lf 131407411765419)) (node (node (lf 6375858207) (lf 3441021) (lf 6375858207) (lf 6375858207)) (lf 12416639129) (lf 1531274456545771540) (lf 202317522370640))) (node (node (node (lf 1286289) (lf 3195157) (lf 1286289) (lf 1286289)) (node (lf 127005875364007) (lf 17046683655) (lf 127005875364007) (lf 127005875364007)) (lf 11732696719070832476190) (lf 139103053766869)) (node (node (lf 99516071190675) (lf 3211577) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218155) (lf 119858847760436) (lf 15906218155) (lf 15906218155)) (lf 1026932878448541828) (lf 15638241477)) (node (node (lf 50031738740763) (lf 3408225) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447573) (lf 136354877866086) (lf 103916265447573) (lf 103916265447573)) (lf 8707854109071898132676) (lf 8389501005)) (node (node (lf 10805829785) (lf 1089553) (lf 10805829785) (lf 10805829785)) (lf 1531963) (lf 1540282755446358038) (lf 136904835801273)))) (node (node (node (node (lf 1335429) (lf 1720444884026638398) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 15301640197) (lf 55528357404707) (lf 55528357404707)) (lf 104466222637210) (lf 1117012018962530456)) (node (node (lf 1433745) (lf 3277089) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 15301640209) (lf 128104984289445) (lf 128104984289445)) (lf 12819341489) (lf 52232909938767)) (node (node (lf 47832446984211) (lf 3293509) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 117660227125306) (lf 16040468655) (lf 16040468655)) (lf 1035945575395639430) (lf 131407277777063)) (node (node (lf 2214830101) (lf 3457387) (lf 2214830101) (lf 2214830101)) (lf 11437260579116744491030) (lf 8781650092566125297862) (lf 7449960495))) (node (node (node (lf 1351813) (lf 3260675) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 10200743943) (lf 125906229469349) (lf 125906229469349)) (lf 11658900734476825231388) (lf 122610379350219)) (node (node (lf 1450129) (lf 3506473) (lf 1450129) (lf 1450129)) (node (lf 10994736881380318609451) (lf 10201137176) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5570601027) (lf 1144036915530088606)) (node (node (lf 7896026205551489900678) (lf 3260747) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 797232803100295312) (lf 17046683720) (lf 797232803100295312) (lf 797232803100295312)) (lf 12175328513094859710530) (lf 59930564976683)) (node (node (lf 14832607389) (lf 3252619) (lf 14832607389) (lf 14832607389)) (lf 31339638497305) (lf 6107619411) (lf 140203773485263))) (node (node (node (lf 684626317392527492) (lf 3195149) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88858040197222780681601030) (lf 14630469639) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100905971869) (lf 51133398294557)) (node (node (lf 1220629) (lf 3375413) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 119858042454056) (lf 4094009387) (lf 4094009387)) (lf 55531042021443) (lf 1892547)) (node (node (lf 119309428007061) (lf 3490135) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661834773) (lf 125358956118106) (lf 33538661834773) (lf 33538661834773)) (lf 7315529805) (lf 7315742821)) (node (node (lf 10671579287) (lf 3359103) (lf 10671579287) (lf 10671579287)) (lf 136901614297241) (lf 121510599237781) (lf 202317387923504))) (node (node (node (lf 1417349) (lf 3211543) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 11274616849) (lf 1384489) (lf 1384489)) (lf 12819325087) (lf 139103053717709)) (node (node (lf 117110136283283) (lf 3440955) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 136351522422836) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 130307766132933)) (node (node (lf 120407194837147) (lf 3514795) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366442524820) (lf 138554169589866) (lf 103366442524820) (lf 103366442524820)) (lf 6376005711) (lf 110016824868412175078228012)) (node (node (lf 2617548835) (lf 11274616837) (lf 2617548835) (lf 2617548835)) (lf 33539064487979) (lf 122610110881991) (lf 208915598770268)))) (node (node (node (node (lf 1597575) (lf 140203706269886) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 15704342533) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 52233044189267)) (node (node (lf 1695879) (lf 3178789) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 15704342545) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1564849) (lf 69825364418639)) (node (node (lf 84023517546404981246148614) (lf 3227975) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819226791) (lf 128655343566906) (lf 12819226791) (lf 12819226791)) (lf 1477224663142154308) (lf 1071984270166769830)) (node (node (lf 6241361941) (lf 3342703) (lf 6241361941) (lf 6241361941)) (lf 104465954168998) (lf 5436465225) (lf 8523735119))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 12080021511) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16980091067) (lf 122060556427466)) (node (node (lf 1812111379) (lf 3244331) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 125354526933016) (lf 129204227498147) (lf 129204227498147)) (lf 11880072519325024026691) (lf 6376103969)) (node (node (lf 18143619768329) (lf 3162451) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187603) (lf 126458065109076) (lf 3557187603) (lf 3557187603)) (lf 129207314784459) (lf 1630362445917274154)) (node (node (lf 2214846487) (lf 3449251) (lf 2214846487) (lf 2214846487)) (lf 11511025036863824265240) (lf 6107586579) (lf 1144045712696983758))) (node (node (node (lf 630801) (lf 3326221) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 15435874311) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148511) (lf 8389369941)) (node (node (lf 46732801122323) (lf 3506485) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315267629) (lf 136350717116456) (lf 7315267629) (lf 7315267629)) (lf 55531042086981) (lf 1053968771944300706)) (node (node (lf 7969822186296669536392) (lf 3490139) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638464533) (lf 138553095848026) (lf 31339638464533) (lf 31339638464533)) (lf 13758980293) (lf 68726792478821)) (node (node (lf 14966579351) (lf 3473791) (lf 14966579351) (lf 14966579351)) (lf 101716973658265) (lf 120960776315028) (lf 3080313))) (node (node (node (lf 1679533) (lf 3408153) (lf 1679533) (lf 1679533)) (node (lf 31339370061863) (lf 12214255633) (lf 31339370061863) (lf 31339370061863)) (lf 17114325175) (lf 1135028616763637916)) (node (node (lf 117110136348821) (lf 3277117) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 12214403126) (lf 3288719399) (lf 3288719399)) (lf 56630151028807) (lf 1062977070777794724)) (node (node (lf 102815008776339) (lf 3457381) (lf 102815008776339) (lf 102815008776339)) (node (lf 1499191) (lf 139654889193596) (lf 1499191) (lf 1499191)) (lf 7449731147) (lf 139104127639725)) (node (node (lf 3422871587) (lf 12214255621) (lf 3422871587) (lf 3422871587)) (lf 34638576115739) (lf 122060287959238) (lf 1711436585126035516))))) (node (node (node (node (node (lf 155655) (lf 2089087) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 1089608) (lf 1351843) (lf 1351843)) (lf 11584834534455803985946) (lf 122060220711062)) (node (node (lf 385031) (lf 3162395) (lf 385031) (lf 385031)) (node (lf 89462576903014139050622984) (lf 1187912) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866551) (lf 8523604059)) (node (node (lf 1237015) (lf 3309887) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 126456051843126) (lf 7449468971) (lf 7449468971)) (lf 98531217785703672605851654) (lf 196819494158374)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307680279) (lf 14966989007) (lf 1067481769849749676))) (node (node (node (lf 1089541) (lf 17047716088) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 16912523388) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860061) (lf 50033349713947)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (node (lf 25841543503907) (lf 16912621692) (lf 25841543503907) (lf 25841543503907)) (lf 1515697) (lf 122610245099679)) (node (node (lf 118208171548823) (lf 3424585) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719405) (lf 14362001480) (lf 3288719405) (lf 3288719405)) (lf 1477224663142137864) (lf 136355080093924)) (node (node (lf 12684861595) (lf 3482023) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 663625) (lf 69826438324303))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 12483354682) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021021) (lf 1810525)) (node (node (lf 5570224147) (lf 3178801) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 139648178307096) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630403) (lf 193520355377184)) (node (node (lf 10330428896601853558792) (lf 3473749) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959840787) (lf 119861129461846) (lf 3959840787) (lf 3959840787)) (lf 1679437) (lf 130307900137643)) (node (node (lf 6375596059) (lf 3375485) (lf 6375596059) (lf 6375596059)) (lf 101717107974297) (lf 46734814781461) (lf 7449976913))) (node (node (node (lf 630813) (lf 3293455) (lf 630813) (lf 630813)) (node (lf 127005875314855) (lf 16644104312) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672799) (lf 68725718556701)) (node (node (lf 83417800140907063963435012) (lf 3473719) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686315) (lf 12080185396) (lf 11879686315) (lf 11879686315)) (lf 125908377182403) (lf 195719848296484)) (node (node (lf 50029859676187) (lf 3162463) (lf 50029859676187) (lf 50029859676187)) (node (lf 11363446580124630417428) (lf 138553766936676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738501) (lf 8389501029)) (node (node (lf 2214846489) (lf 1106053) (lf 2214846489) (lf 2214846489)) (lf 16711622809) (lf 47834326425623) (lf 16712016089)))) (node (node (node (node (lf 548899) (lf 210015244501054) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 14362386518) (lf 1351717) (lf 1351717)) (lf 103916399583387) (lf 136903762026649)) (node (node (lf 647215) (lf 3178785) (lf 647215) (lf 647215)) (node (lf 10920724719606218129416) (lf 14362484822) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200551833759) (lf 6376054815)) (node (node (lf 47830836387863) (lf 3178821) (lf 47830836387863) (lf 47830836387863)) (node (lf 91277957943850287122169894) (lf 139650191573046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127008023109831) (lf 15638257863)) (node (node (lf 1946378261) (lf 3359083) (lf 1946378261) (lf 1946378261)) (lf 11437260579666835947542) (lf 14966972615) (lf 7449960551))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 1187847) (lf 125906229436579) (lf 125906229436579)) (lf 11658900734477227950124) (lf 12765570287955624935450)) (node (node (lf 663569) (lf 3375401) (lf 663569) (lf 663569)) (node (lf 58827831861283) (lf 98966247473176) (lf 58827831861283) (lf 58827831861283)) (lf 1597507) (lf 140202699579551)) (node (node (lf 118209782210711) (lf 3162443) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702701) (lf 15704342600) (lf 11879702701) (lf 11879702701)) (lf 58829979639883) (lf 136355080077480)) (node (node (lf 14832378013) (lf 3424627) (lf 14832378013) (lf 14832378013)) (lf 31339772715033) (lf 6107603027) (lf 110621361574202983892762670))) (node (node (node (lf 79790579942186610048679940) (lf 3227913) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003266595) (lf 14228185172) (lf 56628003266595) (lf 56628003266595)) (lf 16980091053) (lf 6241869853)) (node (node (lf 10403094675) (lf 3309873) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 11274879016) (lf 1417261) (lf 1417261)) (lf 55530236715075) (lf 1876163)) (node (node (lf 119307280507017) (lf 3408215) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638579237) (lf 136353804124246) (lf 31339638579237) (lf 31339638579237)) (lf 7315497035) (lf 15772246187)) (node (node (lf 10805829787) (lf 3473789) (lf 10805829787) (lf 10805829787)) (lf 16711622839) (lf 1531270608053633044) (lf 202317522370608))) (node (node (node (lf 1417361) (lf 3227925) (lf 1417361) (lf 1417361)) (node (lf 8486285992611741450374) (lf 17046757502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11732696719070564040734) (lf 121510733455517)) (node (node (lf 117108257235091) (lf 3309881) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 125356405981236) (lf 11879686309) (lf 11879686309)) (lf 1026937276495052932) (lf 15638241445)) (node (node (lf 50031738707987) (lf 3440993) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996881045) (lf 138553901154406) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 8389500973)) (node (node (lf 10805813401) (lf 1187973) (lf 10805813401) (lf 10805813401)) (lf 34638710399027) (lf 1540278906820018198) (lf 136904768684216)))) (node (node (node (node (lf 1597573) (lf 17114718431) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 15301910628) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844155546) (lf 136354006220952)) (node (node (lf 1695889) (lf 3359011) (lf 1695889) (lf 1695889)) (node (lf 128104447385737) (lf 15302008932) (lf 128104447385737) (lf 128104447385737)) (lf 12819341473) (lf 69825364451415)) (node (node (lf 47832447049751) (lf 3342661) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 119859250413626) (lf 11745452199) (lf 11745452199)) (lf 44535120453701) (lf 128108608413863)) (node (node (lf 4093911069) (lf 3309933) (lf 4093911069) (lf 4093911069)) (lf 101717107859607) (lf 1712209) (lf 8523735143))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 10201653272) (lf 125906229502117) (lf 125906229502117)) (lf 12685107381) (lf 122610379350171)) (node (node (lf 1712273) (lf 3522857) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 116558433779736) (lf 102816082665643) (lf 102816082665643)) (lf 5033746499) (lf 1144036915530023070)) (node (node (lf 7896026205551422750854) (lf 3293515) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 117661971955796) (lf 3691421747) (lf 3691421747)) (lf 12175328519691929477186) (lf 1630363545496281162)) (node (node (lf 8117414157133615939732) (lf 3375481) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119913) (lf 5839151171) (lf 140203773485231))) (node (node (node (lf 756683911430455428) (lf 3244301) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88859811084653856798556166) (lf 14630838362) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298010295745849426076) (lf 68725718605901)) (node (node (lf 29138736029715) (lf 3391797) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 125355600674856) (lf 7315234859) (lf 7315234859)) (lf 46734412161093) (lf 1892515)) (node (node (lf 6789122479188201341064) (lf 3359067) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140480991253) (lf 126458467762266) (lf 29140480991253) (lf 29140480991253)) (lf 6241755205) (lf 8389501035)) (node (node (lf 12819095707) (lf 3383707) (lf 12819095707) (lf 12819095707)) (lf 12416622761) (lf 119311307415701) (lf 679987))) (node (node (node (lf 1679493) (lf 3227927) (lf 1679493) (lf 1679493)) (node (lf 26940786663461) (lf 11275477032) (lf 26940786663461) (lf 26940786663461)) (lf 17114325179) (lf 139103053717661)) (node (node (lf 99516339658901) (lf 3506491) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 138550545711156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47833655337027) (lf 130307766132901)) (node (node (lf 102814874558611) (lf 3375461) (lf 102814874558611) (lf 102814874558611)) (node (lf 101167217803412) (lf 139653681234026) (lf 101167217803412) (lf 101167217803412)) (lf 7449747535) (lf 139104127639781)) (node (node (lf 2885984291) (lf 11275378728) (lf 2885984291) (lf 2885984291)) (lf 33539064487963) (lf 122610110881943) (lf 208915598770236)))) (node (node (node (node (lf 1335443) (lf 17114833145) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 15704563818) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504365) (lf 51133398278219)) (node (node (lf 1433759) (lf 3195173) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 15704662122) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1564833) (lf 69825364418591)) (node (node (lf 84023517546408279781031942) (lf 3260743) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (lf 12101424440460528091144) (lf 136904835916005)) (node (node (lf 6241624093) (lf 3375473) (lf 6241624093) (lf 6241624093)) (lf 104465954168982) (lf 663631) (lf 8523735087))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 12080701492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665325) (lf 122060556427418)) (node (node (lf 3422724115) (lf 3260715) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 126454038577176) (lf 129205167038635) (lf 129205167038635)) (lf 13356277955) (lf 6376005665)) (node (node (lf 31338296188951) (lf 3195219) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959873587) (lf 128657088397396) (lf 3959873587) (lf 3959873587)) (lf 120410416439491) (lf 1630363545428901930)) (node (node (lf 4228128799) (lf 3473785) (lf 4228128799) (lf 4228128799)) (lf 11511308765289750364184) (lf 102157552558725185994768402) (lf 1144045712696983726))) (node (node (node (lf 237573) (lf 3162383) (lf 237573) (lf 237573)) (node (lf 100616656707747) (lf 15436144742) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 6241820701)) (node (node (lf 29139004497941) (lf 3522869) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 138549740404776) (lf 4094009381) (lf 4094009381)) (lf 97926090784102505085681668) (lf 1876069)) (node (node (lf 7969822190145161576584) (lf 3178845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 139652607492186) (lf 33538661720085) (lf 33538661720085)) (lf 14832738507) (lf 59930565189709)) (node (node (lf 14966841503) (lf 3506559) (lf 14966841503) (lf 14966841503)) (lf 136901614280873) (lf 118761551593620) (lf 25233924152))) (node (node (node (lf 918828892453732484) (lf 3424537) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663433) (lf 12215001142) (lf 26940786663433) (lf 26940786663433)) (lf 17114325167) (lf 1135028616360984732)) (node (node (lf 6641530511650192507012) (lf 3309885) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 116560447045686) (lf 4228259887) (lf 4228259887)) (lf 56630687899719) (lf 1892455)) (node (node (lf 120407194820755) (lf 3506533) (lf 120407194820755) (lf 120407194820755)) (lf 34638441930791) (lf 6375989319) (lf 139104127590605)) (node (node (lf 3422904355) (lf 12214902838) (lf 3422904355) (lf 3422904355)) (lf 34638576050203) (lf 999917878962077846) (lf 1711436585126035516))))))
set_option maxRecDepth 524288 in
private def p2476769 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xa42d38527124a20fc4bc86e6987b173c61dc97d134e251a61cc367186f25244ba88dc985700bc0158029185e286450286cb142a30ac4fc8c290c1220945048c35944a169c32e85270ba230ce4928c319396250a617c02f0052208c5028a29185b169c3cb8527101a301c4914c2b805e00b4015836711b6210c4be86e698530f7c3f74c2787ae08d414d4c258f2e1f9460bc80d181726dc603c9d713a9301649d8a04980700bc0148a050fc626fc42189291277169c29349358e06247e5fe89b6916b00bc01686e717ba1f8a454c9bb137a268a380c6a50c0d172e32687f88a6f13f438143f99252269c4df436191aa21244788c0f13f20ce41e783a308b23094201425b936a22a2002c3f9048204fc0e1810700be27a40168029000227842e5811113fa00145108361051e22bc4588849107e275446b8537140205c412d8889074a15bc4178459090e218451480910616203229bcc0f184627e21b0c24113fa301c17e8c0f13f2017c4f4800113c214dc0488861105e22240b88339184a0d8434ac4030b0b2124478425b84b60e9229bc56f13d6278c1e783a308f611e40524005827e00b401480051805096e4f589e3090a120c052400585fa172c08889fd027e070c083805f13d2000c00089e1000a02444308863105e20cc44488a90fca05cc12d89b7109225344ea85b504821a0c2f58701101628a423e83a4800b070c34a800500c721244db87e4800b0bf40e1806300be0014000893b129a260c60981731112222c417883710ea229c49a8c050f3214dc2c2469585fa017c001800113c2096c453882f11121f940b989b70b6a1a54424894d12ae27542f585810af2202c3148a290c9a302a2e5c241027e070c083805f005a00a400089e10b9627f408f887510ee21e44178833106e222443188ab123e05c445a8a21181e27e461188d7107e22c460b828e98470ce460cc02d00560d9a60bc241181e27e419c89e913c20bf40488c2506c221246118c0788b20f3c1d148b593d2278445a824918320242601c28f123b300c45948b5805e00b401480050006278412d808f05fa2814284828f0a4624ac45a45cb8386041c1c5824b048e305c5108a05141a017c4f4802f0052001400089e1180e02444308863105e20cc444891d0b9605ca612c423104a2892603cc0712462124611c9d5104628a4610c79d1019305e0e1813f048e092c5028c1713d200bc014800513c202444318833123a1f9428489c1183f148c495c8451255305e09f8c071252300e42189bf0fc922fe28185eb0b061c0a312c951137a276a200c86307ff26d448e43f983860c0c60183f908020ffc120813f020e017c00088bf02e618944fe8c17141a16d41b089ab909226ac3ec4c1b89fe148a609c5b50d2a140c2f54361805a00ac46a89b706c2304c4fc4c1793fa0c0c120810700c227a4016802b000600044f085e3023e21d443b8879105e20cc41b88bb10c622ac159809104b615bc3d18c1b1442303c4fc836111ae20fc4928c16983727ac4f187e5136e0e9442489d5101a28a4247848d0149189602f81c300020c0c601840107f222fc0b9813f020e27a40178029000a2784088824b0c4a288460d809110c620cc48e87e50a1226fc42189290a46281260ec5af0b9d306e09f8c198fca26fc4218929182f301c5024c15805a00ac1b08c0d8fc62f6e5ed88d68c4b283460183ff13d200bc014800513c2281460a809110c620cc48e85cb8a12148c4918925109220fc4ea8943181a00bc01586810d7a18945fa85cb1411301e0178029180d305601780290b361a14293892310922754606c80f1813208c51448bf8606090409f810700c227a400189e11112222c417883710c221d445388bf01220acc60489f9181a27f46028983109226dc609cc0f18231f945104c0f87920e82606ca05005e00a42cf85271246249c424884113aa268c2cf87930f9a2e3c3ab8a29181720845124c09827e00bc016802b00520d8446b883f124a2814603c5230ae6149a602c0030002278408f825b0a061e8c3814c0380c2017c001800102e20ac44458c01933622fa5ffc33908460d8a5fec9d713052fee26d86e697f31db43b7806a97ef112403f4bf58c1218025f9c2fb05612fc649789c3121d2fbe3dd859101492fb63aa873897d71d7439b4be9938e263e4eb898e97cf1b5c0124be582f6060c0c08be5004a0aec160807f0a7202925f2c17b030214ec29f807f056e02925f1c56105da01fa5f0c6cf0da200925efc2b7082d2f764bc8bdb939626e25ecc117022a2e325ebc9a713112f5606a85cc97a7122c357881c97a310540ef863e979f060c31f4bcd89aa1b8a5e5c84312f92f26088838e978f136c2e44bc584960e325e1cbbd12992f0635586a901492efe41f88d706c92ef64248940974f004410f8ba6977719c403f4bb98f6e1ed40524bb790c22ed60358bb3905e21525d8c78f0e092ebe4148010975b1b6436d8024975703945d4c011174f01ac41489c310a52e963f1838d174726dc5d0c9d711c12e7e4a68b9d90922e6e4db87dc9733260c3814b978efa1dec03f4b958a822e4e354863c972310dc20a4b8f88be20325c6c25104a62e2e0088091105a27144304b8990c202425c3c7f5170b21044e64b838252180a5c0c0fb0bbd1616281868b0b3e16125bfc033019e06940c2809300fd) (ReplayFast.packedGroup 6 0xdac651cc9910f92046510805f038600044f0838306fa047c43a882f111205cc43b883310c600144084ca1863a029264fc9450d92325e420896e902327a44f088251046289451486870c9a1b0c4b5884913aa20443ce879f01212ef65de89d48707283400281c313fa0e0c1c08c96993b1a443638c9b8aee202a64bc02b0052325c6488a209933272c46b4c9780be27a40158029000227844118a2908ca117c0b88889105e2184048869118ca2754424887b029532560178029127532264928c11939625e21c1c005038600ac0148c890706052c43d8883109221144ea89c1192a28a44118c10992b017c4f4800113c2203c40686910d0e0c2c1f74c9387ca1fba644c005020e00ac0148c891452208c51083b319231f840a58c8f938232364ba8882991300bc0158c89076628844128a25191a282432e85d11282250c4a28849107e21044ea896d139a203436487c70fe9323601780290c122fd4301868109ea203c5028c1f13bd3226017802b0052052c43d887d1106212441f884511c227544a189c119111c2e3d0870a991721044dd48879386221a644c80f071a1f8434087d71442173c5fa8a0887df02440b98861050f271444440058386041c09f8005050e04441f74c85887a10521f7c9fd07de116423e8a290d1a32145108825144a203c457c9d5109222bc46a8977079e11c45008499005a00a45ff89f906e631e40168235142a321e3b386e4990b1a3464043ef93fa0fbc6358a2087df27f41f78163190a28041cf84a10829321651287e1137220fc46b802d17fe320e62889f887df017c4f4802d005600044f088210fc228a44db89b90d1a212441f89d511ae203c405830d0f3a02444308c51105e27e4444836706d60fbc0b84c818fc2302c4074c7f8bd616044054c7d909227544074c7b8886105263cc28b13e931ce017802b18e531de4df8bd70e0931d6274807e98e716b42e74c7187920e7a637c843116531b63518c698a8219121cdc78100fd0a1e1438459020e0e6c63489fd18d70f3c1cf4c6988b204fc0e1816300be27a4016802b000227841c388231452117c2328a0102e22e4444489f9105e0d9c43088d50122212434889d518c9319e32e85d098cb1e744054c639112271443a439b850e0e6c5064c618d02202a1cdca2108b2001409f8107182a27d41cd89fd18970f2c1cf439b827e041c1c38a21005a00ac6258a2108b2058c1cd8a2908be318a1cdc45903c6058c6308a1107360fcc631cb91140131864f589e30d4a18fc322860703c22074262855f0b122ee42a24c5b937230be4e589c8873720843f08a251372193441f89c90ff10a1e506839b1442001409f81c3020e017c00089e1185e27f408f887510ee20bc419888910c605c4143817298b318243f74c3587a6313a143c02d005600a461a89f518b228644118a290d0e0a1c4fc833906ce235c41f88b105150a1e4118a2913d6278c4f4802d005227846078c5104da11ec052856f0a1e02443018609141230744a08943109220fc4ea88b1102a0c041434c59805a00ac37f882314521a1c62c89f906720d9c46a884913aa1e5c40a4c59879e278c6078c51063a09bc101849906e530d61e98c351432313e13383a0986b27a4016802b13c2208c5148687186a27e419c836711aa21244ea88150f56313a61ac9eb13c627a44f08c0f18a2098c23d80a50ade02443d6881513aa21244a08c1d14122fd4304858f0c053076017802b183930be62c89f9185e27d461a8a1918b60e343eb83db005e00b40158029051622c441f894312f2173c3738a09142a317e3048c5d8e3e1fba62dc02d0052238442488b4986b00bc016802b00520a2c45788b1109220fc470898312860e343eb87070b9e13d450486090c0530be62c89f9005e00ac0148c2f14321c8c6148609141228144128c3498b300b4015833706ce0e3462bcba111a9315623b8b90988f25e438283fd907e26121cdc005027e070c083805f000227841cd89fd023e21d443b882f10662224431817107fa311c50c4c538d0e203a626c6810c01311e6268c4698a30f0c1cf4c4d84ce30ac4fc8339005a00ac1338c4c87fb00b401483fd123a27d21fec3cb07fa28a423e839e87370e6c623c9f5182b00b4014891d923a0a2a45ac8af0515229e353860687fb27a44f087e1136e21244ea880f101a160c627439b974a0cdc19f89f914020f5c21b88b506c3285411a837280c7018c4704259981a0d8a002c107038604fc0028361022227f44fa824104b228841e983a084b309644fe89f50482017c001800113c211641848255114e20bc444817107fa0fcc60a89f9078a0e6a12cc9fd13ea090402f8003000227846238c5104b2229c4178c2b111227e419c817098a3311c3eb87e3136e21244ea8983129a22fc02f89e90002278461583a513f20ce45008171090e2224514882f101a2184627c7ad012131366158c4a91bf211c46f4c47988e30ac4fc4c4b988a27e2624c83f115726e43f04837889e01fa1c4cc0b0fc10d8600289f5048204fc0e1810700be000c00089e1071227f408f887510f220bc41b8889115605c412a8303185627e419c8c4714420d846114c47805a00ac622c7e31372310e4e588d706cd30ae1e283a08713283400289f5027e0e241c58c03144230ac61fc725140a30fc50a4c41908a252261fc02f005a)) (q (ReplayFast.packedGroup 6 0x181a602cc31137125f634086c291e330c42e8484384820e8208ec97d144204741d38107005e00b4015802911e220944118a251452210c4fe8c2b14020ce4211836911ae20fc4928c0490870ea442189f491e30e9c00289f1104a208c5128a2911e228343468c470fdd23c61d388f098f31fd4621cc07138d23c600289f1077f18343f7411d93f225f41d38a21000a27c408389eb13c6009c62187e7023a31e44fe8c71181e23c424f805702bd0476510897d074e27e462180050002278463c811d077e21cc4e188ea98f3208c51487e7074e00144f8810713d6278c013884318f1310e00289f10fde1834506882510462894514868d188d25f65108ccb12fa27e40838825144a00bc0168029140a310c2d389fd0a4e30ac4928a01107e235c5ff48b1939622c2621c02d00560cdc6218ccc99ab275c4bb4ccb800a0f9c4f84c9f8c4a17aa4a8c9bd12a130fe4eb894c92fb25f400289f107c2041c4f589e3004e20944118a2514521a3462387ef187e31e6502805702be05740f180fb193e28225decbbd1015311e3078a09140a31cc32e85a7128a325c360497d941a00144f8860d020e20945128ccb141225244a1883f199a2812421c7250e46210c50a8a1907161e5c6238cbc91672ff44bb48438e4a1c8c50a8a19197a1e5c4be880d108627721b0c1e302bd0016083800514420d8408889fd11660ee463c89f8997332f450a4c7998a2116465c4c49812211a460ac86513362412459c361022227f40028a21020e305451487e108fa00b401489bf108622cc1cf83a50796090463c4c158fc226e441f88d7189230544fc4c498fc226dc42489d518a211644194c0389fe1c0a1b0c107000a28841b08c0313fa0ee462488d7182b308c5008c2b08e20f2c1d289f504823052601c00514420ee41c1c02d00560cdc6224361800a288460189fd020e27e462883c307060eec4fa84990fba26e441f8979197a0d821c1c0051442300c4fe810713f22834628847d1452116401580290fc226dc4df89c11092210c42289d51252220c40783830295326e2ba8c9a92cf270c4b34c03800a28841d98c0298cf26fc4218929192a281260fc33109592526017802b18cd21a621b8372907b1fc44134383805e00a434086bf0c0e13d41c1413f812220f44344005929204444fe8107000a04fc60f4cd18846101260fc3a7005a00ac60f89f9104a208c6158a2514522804346833908460da446b883f140a25b4655c5a70d8d307e6388459104632ac51448f1805e00a43918a05183e2862148c98313ae248a002c949022200140838290915f16d4341862c852327f414887eb104a208c6158a251452280447889f918a2303c22c8241115e20ca148c9fd104a208c1e78a25145230ac3468a0111e227e414887ee91e300b419c842317fe235442488f1080a22d622c839e8523208c51483cf005a00a46288c0f08b21264120880f06e627541488849116a27d24a4ca0d020e252409f8cd0991332242934cd199a218245048a05193f00bc0158825144a19742d38c9f0ba1334e4a189cb12d930b6017802918593346017802b104a28946688a090cba17444a1883f12da31343614cd1805e00a45fa86030d0213d450285a70a461b1c64b8926999f1f5c2e74ccd924a3252663c8d9080a210447a4cc3897e144a4a4ca0d020e00bc0158029129218245048a05104a331c5124949998611645068107005e00b40158029104a28946658a090cba17444a18945129220fc420884510fa22c44e688dd02961fe43fa81e3083a1d9c50a8ccd0fde12b43928325051e27d2666c02d00560f3c1ed89fd13f20e1c1b34ccb904628a44f1802f00522fd4301868109ea163c50285a70a3e248c4938849108227544b786c10c8e176c25f851310161e443698a1c99931eac4054cc3941a041c017802b005220944118a251452330c3048a09140a331e32e85a70ba2250c41f892512da147c36084f5198b1a043034cc3805e00ac0148a050b4e330c504865d0ba2250c41f892512da147c36084f50d021812661c5a7005e00a45fa86030d0213d428f8c7d1245330619b83669977169c34086c6986b0f243f748b78306106a423c847116d30266038976911332bc3fc405f987a2fea002c005020e017c08889fd1812288465d8459111230d265fc44d06e532f6017802d0dcd32ee61a83b913f232e66598a29196f11f46284cb38fba31ae4db884913aa20ca604c05f022227f40838c0908b231aa657cb8511b130266598c08983f32bc27f8c1f131532d65c2894499670014655805e99631e5c3814caf8482099c50c8a05195b13fc3834cab8d1a203c4ea884912d61b1c2d38a0499071e5c3824c2b88e20e7a4f4c487082920ce346880e9023304445843838a3e281202fc811038600044f0838306fa047c43b883310c6001408389e908b2017c444c3a7073d017e000805f038627841be811f10ea20bc444817107e611640028107194a320a4f4c9eb13c627a44f08c3507760ee44fa89f91856099c1318c51143211f423d8a29014a15bc04887ad192320345cecb9d13a930d601580291921204602f81c3000227841c1837d023e21d4417888902e605c400281071442204422c83f318e227e465283b513ea30d450c88251046289451486870c9a1e5c3618ca99016329e603896a994b00b401580290296) (ReplayFast.packedGroup 6 0x1d546b84d7d99ca2fea6bcc41d100935a606d8d691aea35e45514d7b8b5a17326bcca9f01b61b944bc883f13422a1c2d387cd0f2235de4118aaa90a701ac299892f10a535d667286e49ae71f945ee86e49ae31e444058d6f93aa21246b6c9770dc935ae2a286449ad31d5454f4c3d9a22136c61e4d678f421c0a6b2c7911abd358e4e68d61908225ec3724d5f8d1a202a3feccb50ff9036e54f80db107e337455189a110462aac3aa87911abb1f342d38a869277136c49d4d498fce0a8a5c2cb8512f534fe1e483729a7b169c3e64d178b4e1f5266eccdd01b5342621e8a8292fb1e8438248458c8e1782415c4d90dc50db62db8bae81b7036c53b821d14f634fc1ec8d3f1a12036c53b8213043608744e48979041e2a7c4228a8b06da2a9c3ae88298cba1fd21b6c20f12f2272406d8a77043a086c1098d091a7e21145458a73154629ec4a18a9f012e01c403689ef1a9203541b68101004202e406785451a8e28bc4f580a71a2e26ec420896f1a7a135400888291056214c035865f03d217342d78a9312fa191269ec6e31a7a356e3a98d598c8e20126a4c0db14ee087453d86df1a921134038806f1a95352606d8a77043a29ec1078d489aa711341bc484594e629dc5518a7b150e013454f8d5306f2175c2ea8d3709b2133c4224d57899617826aac7531009354e20e844d154e35463ae87f69a93200c1bc488384961c1a422c3a7145e27ac05385e101aa1f944e088451106052c6a481e9175135261d381470786042453f4d3f81b629dc10e8a7b1392083c54f8d49154e1d7469f4d4f8cbe35362d885b317512e8e5d1838e9a93036c6a48a769a971e1c4024d49843a29ec1078cbe9a8f1d7c6a2c4dd0dc534f637185d10b921d7c69e4d0992f22a7c6848d369a7b16c469e4d4381aa0dda684cd09150d34f651789eb014e03640708ba89a13036c53b84db1516183c539804d099e136469d86e1043a29ec109821b139226b410785a71a1234f453f83db1a7e0dcc55384431506350619f87d89a7f1fdc20e83729a7b183c0498a33079234f2684c60f14e62a3c51789eb014e1f5c2dc8011105220ac429806b03d20f6c5398a8f041e024c5198d0914fe34f61bb837301ea04cc24c8c709a130ebc088814910f621fc424884111c2268c1c882770fa9036e10780b50162036c54d8d0915461c8c3f582a29a77182454384db151534266848a9f12f234de3aa86e29a13036c54d820f153e02d40588d0914fe099c1e582989a131b8413a89790fba26ec42089a31a6e342454385a71a761f52416c9c5105934ee16c87dd137621044d186e1145e029c68885a715161f3430587930f2a29cc0868d398122217c41588c7065934263ee89c1108a220c4dd8841134626dc42488e10dc209d44c88979145e27ac69c8a871a22169c54587d50c160b6453983b307220cdc6844d398dc209d41078a2f13d602d405880a7048207d414c83a7150e344426c85a715161f543e6860b05b20c045398257114a20ac429889d00d6088406f81e9028934de3ed8a9b041e02d40588d3704820a641f186169a6f2a3c3ee89b7109223843ed820f016602c469b8107022229cc69c83a7075a055c53d80fb0c2134e6547820f0fba26dc42488e11a6e044453981070fb6235c69c838d07c634ea5dbcbb7012134ee22c80b5016602c40ab80d50c2203ec53d8365083a12b269cc20f067e0cdc5418a7b07ba21a269bcd3714e634e41d383dd07220cdc53d4d39816a02c414c8711054534de3ed81390c2d34d616c87d49a5304442f74d0983f20cfc1a18221113a20ac41488b9002212cc39b88399a121cf206dca9f0eaa1e3c06d482f8522147206dc27512f2083c51789eb016a02c405386e31a6a2a8c3ee89b7137627044248841108a260c4d188830e0a1c0c3e687cf048207d425885510a2e15cc16c829901b60e9c53d822107ba0f1444e889f114629cc53f882b105e20e46948829109a2454008805309be03640a34d35950e136c5458609151e34ce27f85a70f9a267c5ccc9d71731036e13a894311ae28bc4f580b50162029c3ee89b713762124420898313461c1438187cd0f9e090425885510a2e0a641d38d33105e20b442a8911002201ac26f833d01b616cc1b2819f0b9934ce17e80a711920cb2698c337071d34be39f87390a9e14ca696c5ad151d34ae06f83649a5328bc4f580a7021204345c64d2784821c12692c6810c7d348e429806a9a4320845554d0b8d021a1c6854d1f8ff2347662d87e09a371f843ab8d19970e26ea68bc3a70fc134562d68d1381c61732688c4db0dc5343e67286e29a1b0ee43f04d0b8c7a2a4a684c3070561341e406845908252ebe4158bae9a0b13fc2f54d03938231042e64d0181c60d9267fc2ab055e18b4314816902de14c42968ba8925f270c49744f189821574278439784060e5c1bb4cfd8ff2271c42489d5171d33ee1e58cf984ce0a8241bc451106d33de1e5839c99eb159c2754cf38ace13c2678c3b519df01340a54ced96a618245a24ceb8c8a18f430380d10ce606125ddc673177533a62268374916322c446b4ce78c16180a672cbdd0fb9338e66f8c7299c3173c66fc94319bb20fc66dc9b90fb933665ce880e99af322c3ee4c67823a319c3ee4929934e24a2666c9bf0fb9332e34186c2988f117c4194c1b805e00a460d47198e32))) (q (q (ReplayFast.packedGroup 6 0x1c45398131075603444118aab1b360e3c47189cb1392381c3fc8a83083a38fc6ae4d9b812e01c473048499b6e366c38c8aa31b762a3c3008dd5012628cc3238e051c2604c42ef8d770c02034453f809700e22124730c45908be2a0c6ae841b0e9e1912424caa717c220341ed87ef06ee212437c8a969cb71f5c2e64dd5954e2a3c38c8aa31b7601b403886470cfe18246ea85fc9cb32eb42638d6a9bab18241e787ef1baa29cc27a8e591cb5397e3b38cb11cbb37cc3fa4e5b9466025c26385129cb31c7c3918a87152e29dc2d38767009a1fd472bc525139a249e4de89269cab065c3614deb8f4236b26edc0f506e923a648588e88e331c645474979804203446b547199b6e191c38c866d154e25e47108a9e92f336dc38c8a870b4e19b455386470fba26fc4d389a512f2395423e8a7f1bd637f46ed4e559b7620743c687cd0ece376e3668a9692f31f6c41347198e3229fc6cd89790fba26ec4de89db1bb6348271fc6450e9e10626edcbe1101933763a7841a97c31e5c6ed49799b6e025403789ef146611644108aab08be2a0c21e84150826060c1068bad05911d3611a82988e33366c3a68dbb0e321f744dc89bf1396269c4bc898913de28cc71f8607025a2eb466e8be09c7f2a6c27a87030f2e348238ccdbb0e3238fa727c6d30a891c660948719079a0e8271fc74d0fb618624a1c7671a211d366dd89ef1466191c4a18aa70e9a180409687dd1372272c4e48e0f175a2a7a3a6c943154e191c3a68a9b0fba26e44e589c91c1e38fa726c4db0ba11d3653f8e4f020e250c5538dbb0c8e17f47268aab1cae1f7c4db8e5513ae1e34470881d08b20e3c19f874d1505395e03680711bd619fa72ac4f51269394e4d389890e05393627a8a7f016a02cc3cb87dd137226fc4dd89cb134e26f44e4898913b61fe4384880d171e10741258459150629dc7268e5187c612b2727cdbb0c01250e6dd860110422aac6dd87dd137e269c4c48943025a17f427a8be719622a6a71ec4591019250e53f8821155636ec3ee89bb137a26dc4eb88e113b626e44e58943016a02cc04a809313de28cc2fe8e3d074e0ec41d983ad14ee29cc53d844d024612b424888690452131c0124e3d9c7a20346128ddb8f22376a71fc6d3153d38f653f81071b6e19b454580b50166191c22c845f150610f42568e4d024638fc71e83909c9b024c51981311c97034420a4e3f82460f8c53b824b17ce2a6a71ec9ef14661f5c19b833f0b9a29ec54180d508860de42638207004936de3238a931c7a38fc5518d210d0e36da724c21d06cd391e27f8e458bd61c0c721cbd712a53906605880a9c7f209471ec06d00e219f271dc6471c731d9c7114e3788b20e7271acd8b0fc938ce3c88df91b0538c64ee87d31c5f269c4d24e2d89fe38ae2d3851c980b1f7460285c89c5313fc6d58dff0bd5389e3cb84ff1c4b327c4054cdd953e1d5466e86e490c7218c0484e239a321f72710ce0f1c3f316c3ee4e159c2a36aa70ec68719ae191c4b78daa9c370244432899b112a07aa70cc80f1b4e0e3a70bc96f0d91385664b87e492e725d44b94e13812628cc07d80f502611d3623b874c9c1f1d5c3fa483f9b76191c04b8071107e357601081831ad520fe5f3883f15352f865f08a96907f2a7c3c787570fea272441f89a11ab9382e3aa86e49c1320fc707474d8e9a36ec04a809300de01b440e8413082a382c0c3801f1c11382e0c18e0a9c23316c3ff4e0f93921fd23a6c8031b76025c038806d0e9a19f2706c7670dc51d3640e8e0b0042060c322841b0e9a1512705c097012a28cc4f78be7175a1f02704c74b0591381605980b107c2183c6f4488991120d8a6f8c9c70ff137066ff86c29b7737046dd8823154536ee3238dbb154e1f744dc883f139238143fa8dfd1be1381e21187f89c0b1f744dc883f139236ec5538dc10c8e02d405983a7103638042564e03820e034a700c41d0ff137fe61f896a9bfb1f7c3b38d189093275442489c71bf71d9c3fa4df397fa271a6e0cdc10d02191c6f94df98f9a37de4ea8df593ae267a6f9caab154e37cc3fa89c7109227546ee4df38ece37c63ab8def952e37b63668a9e9bd702cc05883a7075a0ecc53d8a730c1637a607d81609bcf310c3fc4de59886202a6f1cd190fbd37863cb8ddf973a202a6eec80b1b061e5c6edca9f0da62a6a6eccc2f12d9375e1e787ee9bab02cc05881291ba70f540af4dc19b82025c049866d0d6d37463c787029b9f1f1c3604dc981aa37226e6c0f506f1372e0948ce69b93132c2ef4dc7843a1b9266accd511c137163a5841a9b872e746c14dc19b3636ee3238dba9b7f1e5c4054841930e21044ed880a9b7b09dc3e74dbb8d0236ea200c401012136ee4128db9954636de5438db59b5636ce64b87dc9b63202c4ea884912d636ac5434daf81c60d9a6d6c24b0e0936ae2d386c087fb092c3ec870507fa26b26d4c38d1b4f276c6d2c9bd11c9368e4ed8da1937a261a6cfc0e31b3b340c3f14d9b80e201b433f4d99832a1b0a6cbc01f00421b726cac94f139626b26c9c5ad09fe136c2f58bc30b912f9e51989ef0daa2f9a6c8c7e1180a35ea64bcc971375363e10e836a9b1b0eec3f14d8b987e26da6c4c1110bd935fe5558a9f01b635fa6c3c5ad0b91315e62b838e9b0b207c5534d838f22202a6bfc68d1afd3606336863c9aff) (ReplayFast.packedGroup 6 0x3c263268b389e07169c6fc8d5e9dff26944d3897091cb239459b8b25104620945a28b430b4e3bfc6af89dd134e26943e68ef78eae3bda77ccc2f129d3aee27a85fc9d433a843e648e59dfe0f945928e9515fe208c4128b451686169c7818ae91df218343f38ab70756239475d8b3c9df33be43f7872316793c1e6c18ee59886383a75dca4f1516282c02a8ebb0872128c15082a304c21b2c11f4ebb95163aec19883331dc923965748aff164a169c5278a8b14163be430687e7156e015447287cd1cfa3bde3b38bf9967e27563668b3a91cb0cdc5448a09149a268c4d0899f137a272c4eb88d911ca261c4e489d5101a202c23284670d22024443089c51dee2154120829f041e0d9c1b180df08522fe403586610fe93be677c8b3b1e0b1c943f74ef98ece1f344d1899f137a275c4c389d5196213d477c4f03904a2d0c1f28eb710d22cec10787670f9a3c066b089a29dff208c5a28efd8f2e3bee3c88ecd16793b9636986d71dc93be675a880a922b12c448a482d905a004248ac7cf0f9a0cb42a888cf09be25a448a4ef787221c2408384f5198a202a75cceb9065a27144644605936e275c47089bf134e26241c88709020e13d43024eb98ede3ae277acb39167e3af63268e0e9b9f1e34410881d16861a043528b390c9a373c3fa4bb3865a01ac5d988c89d5f01ac26f8857122726d44894be59d822ce45278a8b14161d5459f8413057e3af45dd863d17ca18fa254c3a707ca2d0474a8aff07ae2ba43ef89b713ae23844df89a7134a26e44e589c909520cdc13a8a89141220845a187671d5e1e343fb87cf0f9a10ac21485a51de701ac42a89c511920cb4778c2ff05fa0e32757cbd31d5e2072777c2c308253bb620e80d506c924464e289109dd71d5459f4103819e06940814ee983c612b2773c20908253b9616484129dc737dc3e74ee18c9a1fd276fc111156d3b763128d889db7310c3fb4ed9883a3b5e4e589c90fed3b5617484129da71ec440e4ed18f1a2072767c7911d9b1b4c59f4ecb84a21c12764cd83167d3b1e3cc879b182b024460a846c9d8b1a1c761c7a110153b063438dde9d7f0b142094ebd8d02377a75dc415039e12b275cc855113e2fe411180df06cd3ade11a88689d6b1a042fe4eb38d4a2072758c705064a090414c4eaf90422d0c74a8aff149e2a2c35686a5014a2ce4198864d1d3a37f20e7c1cf034607c2756c1e30d8d247e48f87dc9d571a346ef4e9b883a1fda74bc7670fed3a5674b8b3707963a545a0839d10462d141338b3d04820f2c74d8ea593b61e5c4de89870e093a5e1e58c2b073a09041338b3d1d2a2d044118b45025a2c944128b430f2e169c74b8b3b0d9a2cfc73e89830e093a5e3cb8e97190637d63e689839bea260a74acea5166e1f744df89a713120f2c1ce824104ce2cf4615812f149e2a2c13180a51d562d143828a4f07960e74615812d1416099c59e87a11d293aae3568eaa9d4b3a945a283cb073a099c59e82411856041c59284ff1d121f7434089bf103a269c3c689890e113aae40e878d0e093aa62da8b389d4b0f2c1ce8ea504ce3a9e3cb8b3c9d4b0f2c1ce8267167a0e741208c770fb93a8e3e78ea18fee3a7e61789a09d3b0e9c1d68ae9086e12b23c2cad104ca2cf43f289bf134e2624120878519062d123c2cad104ca2cf43f289bb137a25bc4df89a7131209043c28cad166d1e1618f831d103a1a9459c86811b5619344108b428f071e0c03e87849233270c48c4e9b90462d146af88330f2e116459e8e9984ce0e7274bca4f14161d5474acbad167d3a4e19f845f08093a4613583a49d1f01ec03c87869d1b076c0ef8bf49d1313fc74487dc9d171f84744cd8b0be139564e6896f0cc639543fc4e8788ce1a7c4074e859bf22e3a741c6770cea01fa740c68b0d8e15cc2f54e7f894212641ce4e7d8b4e1e3c3ab87cc9cf71f7c48f87069cf30ddc1b981b1020139de23d8125073d26b64d687d89943011c6504e75806600dc2ef4bc78b5e2f1a651cca306c939ce19c833715f539c630485dc9b2b299c0524d419a8236546c4485f9386217a737c4c10a8922ce38188b30dc539b63ec8d950bd539ae01980370bc139a66db8aa71aee2a5c3238767154e388c5514e6788ee20724ccc9c31331398e048811910ca266c43c4db79b6e19b46bb87190c8e398c5514e6586720d8a61dc5c918761b9a731ca97151616b460284db150d398624383a49cbb207c5554e599c8617aa619c4db0a3a30cc2e44d77904a35da729c337179137b654f8db18eba1fd26bbcdb1153635dc6f64e3f84821c1a6f6c7191b622a9c54d8647150e13fc71f8a971ca626144e589c91c1e37b2729cdb115361c646018a86970f1b8c5c3897a9c7f2a9c3b38db11536191c72e87029c2713fc5434def8fea383c3b38dee9aef1e5c6bb4e098ece38224a2c9bd1289382626d8e058b9237565c389449b631b4c6d84dbb8f9a38244d04db1953e36c438c864710462a9c3ab8aab0d1a31e46c14db18e32191c40f8aab0f221a346d84d9b9ad22a5a6b1cd630fe921fe4de897a907f26f443f47198e322a8c412883e9093394c4ee483f907e1c645518a8f00da01c4304867e907f191c6db871915462a9c6ea8dbb151e180442485fd012601b44f78a33012e01c46cd81231cb22eb441f81849b3729fc53d83370c02041c0498a33012e)) (q (ReplayFast.packedGroup 6 0x156018805480a302a4028404f8152013a029c0a900a5014601d8050809f00ec02740538076014a052c9e70149007600e80a48037006c052401980320292012ca53004926ce52780249363290c01249af94d600924d6ca670049269e53780249337298c0124975949600924b4ca3f0049258651b802492bb297c012495994b600924abca3b004925565238024927f295c012493d9466009249bca310049026e04d802481330264012404980920092023c047004900e601c80249213278c012409d813a0092022c045004901ae484806a8023242400848d192122342048c969012124c64b4893690a325a442848599336216241dc99b107520d64cd8834919b266c4664831936a20c2450c9b5114121de4da887690df26d4437484f936a213a2dfc9c50b7d24364e289609217271449848bb938a22ea44fc9c5113d21b64e2886c90cf270c43349019386240245cc9c3117122964e188a490e7270c4394897937a225a47cc9cb135921964e5886491e7272c4ac48d3939623ca187c9d7061d21764eb885c918b275c4ab48c3921623e2442c90b110912f64ba84bc913725d44ae489992ea2552172c9a705c908064d382008fb326cc3ec4897935e1f62446c9b10fb116fe49f85be90cf24f42df44bd921a12f21a4c8d306910c3e462830e85cb230c172420191360802432c8990401217644b8200834322340d0409190ce024242cc865012101ae42e806a90af215c035483b90b201aa008c83b002120d641a8010906320c40084e6f8f2e3b1a6b1c7671ac52f6601e8bd8971b00fc5c64d9f8772367a67ac78f180533ce1e68e7687070eb41c14bef80922fba08dc03d023507ae05581ea81d300ac074432d815a0cb2112c02d044908860168220844700b4111411f807a047a08cc03d0231095e01f825684ab00fc12a450580821412284c0410a11141e020850689c300bc27044df805e137a271c02f09c501460148050809f00a402740538052014a073c02b01cd330e1ed886899670f5c75b4bf38092330a2d4c03719e9145601b8cf2816f02dc2d4451180921442289c0490a2913be024851280af00dc27740438086015a2d5c0b70b5503fe01980fe820300cc0804335816a0cd202ac04300a92eb61688bf283e302cc0f84131808a04c2099c045026504d60228134826f011409b44eb806e13aa082c033020909c6023827084e7011c139426f808e09ba276c03709d913ce01b84f2847f00d411f423b806a08ea11ec035047908e601a8238839f02cc0e741038066040a4e4c55d1cdd13c601b84f09377116465949a5824618624c3c5170f9924561c68da7101912a64c38b41095211dc5a284591922245425484771d9e2d124c3c9150d9612a423b8b45104a2d0c48a845916761d9c59285a71d9e37e44064915895224545a08b3d08ee2d145278a8b08e611d4052845914161f744dd89bd13b62034419880f0f422cdc3438b3f167231b40c18bac92f715042ca4915967a12a42388aff08ee2d1422c8275151228244128b430f2e20344ed89d913ba26f44e589a712f6261c4e489a5122a2cec5928e7d0d9a2cfa48ac79719061d9c3728cb104a61f3437187f705be169c48a4f17994e1b1a4cac9a713293c5668e8d509e271194406499184660a8a472c3891abd23664de88d890c31a5c59c4855939626423d3c9890f4e024443089c510aa23943b2876300d53c2e3f08ed713713bf60ec84149dd3035c0a24eb98ea61f3a74ac2bf0825217e42f80909b9f0bb41644c1583c61b225f2c5250a4e12c427149898cc6253621587f891cb1fdc3fa842b0852198403548e1861a0c2c1c6478588ce1816349880e895312a44728b250f0a0f8c55b8e9515fe0f5c57484a1094e181246bc0df08560d92302c807168234344dd89bd13b625bc4df89a7134a2a245048a4d1516282c41385a71dfa3b043e987cd16720b743a98be5167620143238bbb1b561b2411982f703821a440f482bf167e20343ac8465176d12a64728b41164a1e141f18ab71d2a2bfc1eb8ae91a1a26dc4eb894d11c226ec4de896f066e0e9c1f68a89149a2d142d384a9166e04441c7839106121814347868b1829181636385f103ce13ec60a44a9964a169c3c283e311ca18644108b4316822adc74a8aff07ae2ba468689bb137a25bc4df89a7131226944dc89cb11ae272419b83a704ea2a2450484a91b9e3c2c3e987cd103a0b743ab8b3f0f622cf43028ecb04a63ae274ec3251dd135660ce83648f0b23945a08b250f0a2d1474e8b43087a169c3ee89bf1376269c4de89a512de3bf43e687d30ea60c9425681e31ab21b2274ec78511ca20f242dc06b12d2216a5e0c5b50bd52ee666b89a28f0b23945a08b2510422d0c3ee89bf134e26944c48bb9166e1e142d3878d0f9a1d5c59f87b118062cf23c2ce9515fe23945a08b250fba26ec4de896f1372272c4e485a704ea293c545881d0d0236d4363864d03c62ce45e08331095a3a7420e878506460b0c788cb3f1e1f1d5c3fb4bb99d2a2bfc4728b41164a1f744dd89bd12de26fc4d38989134a26e44e588d70b4e09d45278a8914122a2c785881d0f1a1f343e987570ece1dbc3b68325167e2cec3d88bb91d6e2cf45748ecb066e0eb4787841d06c60d9411188a312d2216c0358663032a1b22787c4ad03da0744786c6190c013c2e34086a51b6a) (ReplayFast.packedGroup 6 0x20d4418888b10c605cc183840aa04f217c5c48d231fda13742e850258fc226e464c9001136e301c618880b101a1a4c34884612047217c4318b891a463fb4268902110613fa664c8c11067208747f48f5ea04316cc06e8d9c89a316c426885c8a03f322c47a501d86722994550901d11aa2e842c2838f1ed2030c202501d867240041b280dd14ca2a847b4901d11c53da61c788e11ed2046a80ec8d3080a0fbc201501b911e224442f8fed2033326c360501789b61ba280ac79116c5404e1f383cf156140463e787cd06523cf2807c5b1112d40362d685eca01716b444b50018672108407283648f53007400c80468ebf1d7c34686910d261a0480087a8a0130d940c784048b7f16fc47c50078d962dba800c79120014016026828c8f532d4456f8b7916860edc3f089b919323fac4db8c0710aa234c30d8a25154a29a419c880d171e11845868b891f922b143d4836306ca084406b80df1ffe20b45da852b0eb21cda3d4caa514d220342308b8915be2de464c8feb10aa289421083f1176a1ea4800c6cd16e91ea639c854f0e7d1d7e348869315be2de41db87e1137232647f58c11144a2a945348b67043a3fe421090010ebe1ea4801cb750da62dba800c9b7180e26fc7178a25154a29a4406846117123f545da4fff850e22ec1598409017a05ca7fec04d0a4d3f563b485a50f991ea610e8dc70f5a3f523afc7a90ebd3fee0f586c49ff308746068e649fef0874374496580d6259433443ef860e0fba7fac58b13913d6e3288f5a9fe71e445c74ff19a263fbe4d589409fdb197c32d8bb49fd70edc7d6c3391f593fa61b38fe78b8e1b9a7f2c64b17693f8e3cb8b8e9fc3084410c8d4c92970d9c61b85d087e719242d78339076a038c68989411296231446f862d07e60d9261cc3b501c630e46894fdf8ae214d27eec5b10b662eba7edc65b1f653f66340810717e93f5e2de88309fab1b9c5c4855917693f4e02688630a4a149c1ff8fd189621422719c7550b4e38ca7e7c5a70f221f327e6ca9914ba2eda7e5c21d1b91145e28b86c09b93304464c86e71b920d9a7e4c60b1f8f04a43004fc195c22cd45548a6d14521b7c2e085a71f821e5442f813f111e243c4908fbc9f8b16ec47c4fbd966a169c57086df0b82178c28485250a3a3ef402684e30c8e019c7e1c1eb0d913f0619c83b70fa61f3419583290eb2217c4878d2317ca1084141836284032f5c19c88f90b7a16ec7df87050f4a218c41882af042208027dfc249048a2e2a7decb350b4e147464284cb1f77182c2ed4fb98f423ede72087de9f6b192c7d9c5a10d813ec61db87e09f5f04a41cf4fad883e08641b14fab8b7a16ec0b68b8a9f5300fc19c8c19048a09dc4188e650842215a7d3c3cf15f93e962d38b2e9f4724bc6914fa18b4e3e327cfc5ad1ec93e7666985c89f3725cc3604f998f2e3e5e6548daa9f2b37fc6d54f938c4a202a7c8c6490b993e3e73b845f0752092c6d3cda71e8d3e3638f8b2c9f17117c1c74f898f423e1e47c8f8593b2202a7c1c7911d813e0619487d28ebf1b945c4875f17693dfe2318461176d3df619f8f649ef705bc5d44f7990de215a7bbc5a70a493dd605780ab0d8d3dce549801d0032006c49f4f7189c2004448b4f6f926614d27b6c1bd018606340b84f6b88c2398a7b4c87710c53d9e73b8f6591f227627b1c1eb1ec320ec44a4f5f867223e27aec65b1eb713742e44f59906224ca7abcaed0d062baa7aac88f03d53d4e2d786490d821b0c64d8859112a07ac0c681950c5a17344a2895a9ea3242c29a4f4f8b6a17b264ec6c3193a196c5db4f4d9e9a0ec41db8ae29e9b2b241d68aca9e933d247a5c6870d1a2d1a7a4cb530d062d7a7a3c33f07193d1615c87509e8719345ad4f418d5a1abc00e4f3f944229945508ac30d861b040f481e71e7b16942cf8bb69e771e3c39c4f3981fa112c1ba4f37822217c279acf3515960eec5584f3587660ec45564f3396121d745824f31877601341474f2f8c9a2d7a796c09701261ada795c1d303e13ca65858b1f1cee2dea793c049008a180a792cabf1cfa2ad2791c587016d3c863268b589d9f3b3c5bb875d16d13c7e73b8d8316113c765bb8b711e371e3c39b4f1983b20612767c6e316d13b1e3ae86e29d6f1b8c4ac4e7788be203a642cac715c22cd4537c5a7009a1492535cae116e2220c58747c58b261f14533c09f0d711ad601a803306ed1ac635a80a10d61298e04e80990d71297e1038372808702c40214a5b8bbe17742b3867d035e010c0b04a578eae1d9c5b14a3f946628fc3b38a538c9a2d52527cabb02222c0a51dc64d168d26f64de8a3b0fe9292e523867d0bb5291e2ef81b30bb5290e096839e947f28cc51dc7f708461934576415b81f6056a51bc64d127d275e00f89d69467381c3fa876715dd28c6211876713c6289e65787f693df23e438389e78bce0e424e1c2051385278e10e8bfe93af03d44e5c37706ea0bc411d49c5837a217a4dec9bd0fe9270e1748238937b193458b4025941e00924d9ca0b136526c64ff89b0935f289c4d749ad944626b24d3ca2b134d266e50f899a92eb281c4ba496993f625a24b0c9f312c1257650d895c92b3285c4ac495793ee255a4aaca0312a924fe509893e936b11c464240a593de029249ec9ef127924de4f689368073279401c4909804e2422021c0310085)))) (q (q (q (ReplayFast.packedGroup 6 0x223c86cc1eb1e7a1b2216bc4250fee0b5c20150d78f3e3e0286ac46308c22e227b0c6c30d8207ac2aa8f609f170cfc7c550d388f2432a868c80f08c2118c3fc87f50d8240642128555176d433e340868d15d6182c7e48ae31e9a0cfc22f87e1136e2e84866c38f020e1802865ca7b0032007400d89689e1319747844f559eea4064361885f032a3d52864c68720321b045c48bb5105a15242dd8628a18f0f347d750c58c9a1a1c70390c39886203a0e1c1c3018605ca28fc42306720d9406a9009155229b45148e070c8e198473885dd0bc22d4c30784cb158e2cd406b804d210616dc27b851f0672101483c81c71cd9430668e8e06a17f149427f86cb16e142f62cd84fb0a4942ee0e481bf029112f63238aa914da28a419c8e651f5a0d94108885b01aa230473885dd0bc22d4c30784cb158e2cd406b804d210616dc27b84bd2172102428fc8f5124e254428f86bb0bd542e60e29078897b0c141598735097a1f62606cd1d1c0e26243238661181a108c5a28339155229b45148fad06ca215c06a886f0bc2132c3f08b35137226fc49490b901d2420c0268523097223e285cc0c111f142de0c98404916308647d682dd11620a3a85acc0d06c942c600d8956a1573d341dc90a7155941fe30790931eea27c442b883b10de222c83f50958d4e1a8c23c8d949947006c4d64c57961642545614695a0120ce42118e070fee198434a8007101e276c4ec89df11b2234c4b98c191cca101420182111eea2efe42d90b4800f381c32387db0672108c3468ca318ae001c53e8a8d0c1239c462680d5177d315e08e8c1918ae27f2003c69308461fdc34a8e070cc2402419c90ab1076001c01e8a4111160e3c0b988e311a61012651ce070d7a1a3434086470672108c85890b701522a347e48e7117ea29c406a81071946052285bce070d7a1a34349868108461fdc34a866120120ce4855883b000e00f401d8a5111163f240b98a35080a052441f88f4a0130ce42119008a16b41e446090b487070e0c4fe50b5811642ce3ab82b2a16332945068fc913e141fe83f80e902e60da40e182110be217b425c8830a01326244e689c711b2161480450af9512282430d8339084642bc40789db13b223646d28c2f11a60e3c70384050386198483c50af949a2a24504861b06721a3485583ef166e30bc55b860d189942b64c48caf11ad0fbe34886930672108c85589cd138e23642c28c0706ca1014201880d01ae0fba855c6910d260ce42118e070fee198434a8bb517121e7c40689db13b22364469907908091a5619c8694a1533de40744fb38cc23eca08cc87511222e240f58118a14f1a043468fc915a542961b490a101d1428e5c287f6a14302ec2dc85ec9d032ed464d8b8882331b1c74085730b7204642f8509f8f422db284ec21906d1426e4488b8903d642662cd86c6a12f07b40ab50958d021a347e48b4e8a571184231833908461a444048863171220c45da8fff0a561d8c39b50938c12183c55c4c9b8d22406464d90918cc23d8c363508f805600a400281469dd3118422f846306721a4434686bd10b22e24652888b10f22ed416b840902e6410c774508595fe2adc8348b368e67273470386610c8e108c3fb898913b623d42308463067230647328fad06ca421483c82111a4603545268409117239c41598a510e66357a846c12902b9422e1e69058a113149c542508791ba32340a3507b88c2118c83d508593b623d47038661131211842318339084639947d6907904222ed442d84091712230434882b30f4e202a83ac46108c641d2745c041007a3a2c53250839cca3eb4840c211175141fe2dc80c30bd941d63f089b919323eb45da8b890d2241d283ec4e70bb541ee5da879d171141e619c8fad06ca20ec05e888b02e541d64ed896f112241d45c45077981a3faa83acc9b03d61b1a839c1eb1d0141c626b8b34a0df0ce4836c89713991a567d682d70d2a2352835c0e506d141a63068fc6a0cf0ce4800836501ba05ca832c3690b9a418e1089044a0c316cc06e85cca0bf2f5c4464c7f8d3a31fa82ec5810bd5327e34e8c9f1991416e51c89f514ea1f6c19c901910be2e2443188eb050e21dc1e080e31a260da42e88d7b0b66411408f81f7081205cc0f48acf0d92146c0a1505988b21a347d78b4ea0af134480cc6912031134642f84d11711415679e86c0a0a71e5c57850518f222bca827c85f17123fb482790451b39413e07080d909a3348c268882ca09b0b5c204504b8d1a4032824c1cb071d411e7f68d13208b16c42d9882ca087030c08f4da78e3e2dbc3cb824b1b4e20327b5c4631ed5410646a8c99180e20cc4078b510d0218343008c4d02522c32626c8e313b20e3c4078107189940963f089b919323eb480089c112e626dc60382112052409423184611012327281fc051051540f62d68b529adb26ac6b6503ba07209ac30386a30f5140e6135850f0f51406e3c88b72993b406c0f58c9ca06f0ce43f089b919320d9c0718fad200230644e08973136e301c4df8c6f101a203c3498691205a217c5c4888f1a463fb481ac1eb0b4a1b22819c0a9015a0a3a818c2a9081140be0b1863ea05b0c041858288a0471f844dc8c31204540a63f089b7180e203c3488693101a26e464c900111a608440168339205200b419c865b20573f8447c5029a04240a42d888f8a053) (ReplayFast.packedGroup 6 0x3ba43e8501d8d1a1a4434986810c8e0ce480e8a89149a2d0455b8b37076e41dc7d889b9136e18fc4698ba102c6040c7948aff08be2e3c7a388e108161e441218b8911760aca80ec6bb0d1a1a0430d8339187240740548aa114fa2a341db8fb108be26fc4db892917420e3c08390e2a03b1a343488693206a28845328b0b08be0ea45c7901d083e3fb43cf8b88a06b1a4419c83b720ee3ec44dc89b719322e846118fed206a117c52090d498731aec34686810c8e410c7d88c39137e02a45388a8d125204a4871c60709ea1494542504395862d3c31f81031e53010c09483cd02ae127c7d74c398d1a1a4430d83b720ee3ec44dc8c9918463fb461c90250082438a61cc45921aa30de51a90c714a1068630d83ed034230dc73b8f2915962bfc53e8c3921d130de19c86930d221a3461b8a7513ea28e456e8ad115963d343f0845f171e40844dc89b7186232645d08f691e8e23840718d1317120d9c0fa9044986f1a44349861b067230dc1da9043151229345a08aff1a1a41dc22f8b8f137226dc64c88d3174234ac1c78f4711c204241218b89050e22ec3c881730566102a821c3b50c36038c4a580871616117c8218b8e810f1a44349904f08c2021a61bc68d0d221a4c19c8c37151229345a08aff076e117c5c787e1137226dc872cba11ed20e3c86ec0c711f130de872868d0d221a4c30d8339186e28845328b0b08be0ea45c7901d0842107c3cf885f1e7a223c0f590558d9225bc4a28da520c23da261bc33921c23ec44db8ba1186e40d6812803d007e0e545205025876e3ec44dc8c991846409261bc3b71f6226e464c8c23138225cc64586910d26117c2308a4110be41d444790348343186c19c8c370342203c2318461187229d44fa8a3915ba2b441dc8d0d01c626e44e08c9912e640041b286c1083e3cf261cc80f08c2118c1da8bf914122a245268b411a1a41dc4dc89c1193225cc695905497f30ed4407846108c6202c19c80e312962fe45108a650f3a435414390dd083e08647d68c3911aa16cc8228585055210240328172a1bb299451083b501c6252c09c8f3f12de251446c904720c708441b34bf9876a038c4a58d0d209e27044b9901883430ce40d08a7513ea28e456e8ad10772343407189b9137e30c464c8e2f0ba240041b2841f17f22034612879121e52fe6348869308c2202486a885f1e7a2ed44638559065a1f420d0c3b503422d046869077137226fc64c8e2f1a562fe477dc80d184a3bea5fcca4d15121a4434984611012217c5fc4d2b867210846954bf9949a2a245048d2320223f543ac8bf883430ed4071894b03422034821c61b076a038c4a580870f2e1e4487550318da62dca814c339042241147f79046810f038c1da86910d260ce4686904f1372021c64c902906cd252e05780ab01521b240a5883f12dd068623080e3076a1a443498339209e2de45108a6521aa06844a288d91a26418c1b341a18d221a4c230904f14ca218c43b80e3076a1a341be894b084207a480081a111ba410c646814492971a04349869108c2413c5108a231546299486a868d169e23d481889a312de202407183b50672415c43e894aa0630ce4167841f04322eec61c863f208a058c818494b94ca288407183b502722ed479e8f0d020e051c3e99011050615644a55057867230c464c90611f5a0d9c1089056a09f038c1da83391a1a41dc4dc89c1186232646468c2306ce0844827803d0076051a61bcc3715ba437487cc80b21ef360c87ac79721e72b6c878c6d315b143765568a3914ea1a0434986910d1a2b4c094860709ea2b3c70b880d0b4e1e7c3ee885f137e212c494804f0a49385e34690dd15a530de61b880b1c2e3b243cb90ef8da62cf270bd0ef1542385c7ba50ef901643a4876cd830f2e43ae5b986d316d943a64078463076e41dc8708fb11372270464c897318461b0c36090e783d622442d28bb4986f0ce4340868d186e2d0c5a08ab7166e0edc09487e10c0e26e44e08c9912e6010c59283cd0b4e1b240f1815701aa040c1b3863f0c8a087433884c50b122cec3668544986f30dc4068e4f9c9e439605780ab15423dde3648e17992e3ec261bcc37211602bc0558e169c9f1a3434083391c9e23644938c8b1f622b0c5a781290c0e13d459890e5084203948008369050a3dda872ce4f19163ec43468b4f15861a040948b310c0e13d45328a21128a418449386910d26186c19c90e512da234c3cf85a71712147414384d702e62ed420f84049c9f1a34340833911ea439c21090e1080a2de45618b4f02c604a431f86450c0e19c426285891c9e13ba873c61b21ce2b0c4f88a352049439e4b790e58d1a186c8728b4f141a294481250e58d221a4c340861b0252181c27a90e314ca2cc43cf85a71f87217c7e150e3876e3ec44dc89bf193224a46119025206f00ec7bb8a48a04b0edc8129036986f422c8718c36a117322c7d8908b1585438e34690e1158643745a750e1876e1f845ed9000a1bb11648634c3792de30dc83b8a6515860f3486e5077876e41da86ec96f08c21a44349885f111e07ac36490dd076e437e2d38b30a1bb01a4030907520b130de230868d0d221a4c61b8a0d14a2436a61bd0dd005e00ac51085d1076e30dc61150dd88c21a4434990dd079a28d486d4fc3911e3f0a86ec45921ba3ebc51a50dd88c21a4434990db90be)) (q (ReplayFast.packedGroup 6 0x32340d080df03d233c459841a1976a40442a381a087e70ed409c866d0c7e2a845328aa3144628846958bb51e7a151c5988837009a20143a990111346249c5fc42d58d0e02242e082d50ebe2d721afc21d16cd0b561f983b90fc226e464c8d2b184626fc71788d30d221a4c343868101120ce41af8a7514722b54336863f02c62b3c7bb880d0816101416a8307083a2e240488805176a233c3a985a11fa30cb43ea4f77947229d4348869308c2202404888f5919e21ce2d387cd0fa60b74196435f87e60ee43f089b9193234ac61189c1191a26fc4948c6f0d1a1a443498687011241dc439880d06be295454887970f3e3cf443183ff165216fe02685251fa2149a1afc3b911a61a0419c866d0c7e058c20584050b7e02ac054814b06be40ca2dfc3070d1a1a4434986870b821e447748b8911760acc005800f0b7d21ce83b83b90fc226e464c8d2b184626fc4948e2f0d1a1a4434986870b82117c404887311ea295486a8bb520223f543ac8c9d96aa257e3668b5891eb0ee46958c23193921ce1dc87e113823234055805d015223d40a581490cd2035c4af8873023d32763368e6b10121a343488c9d14a22a3c86a8bb50a8e169441b8d550f993276404846108be1a443498ee921aa3cf48088c9d176a15647fe8afc9dd3010481b4c9d8d0219b431f8e6b10121a4434990d520222ed43a98547193a20145438836993b04e402685a117f3149429384f50996181c2f0812d034a03fa5bfc66d1cd6176c2ee863f0c7a03540d280cf030a13042ae83650142024c20e8545172e20121f9c089104e0fcc34686910d261a1c340833916fe3d2452a8a9119392dfe323868d0d020ce41f6863f0c7a058c77483b71f622fe44dc8a71151a32644698fc90c1629f42ed85dd1d26157406a8b7f083a0d9c402821d0f022a52774c6810c7e058c31e8e6b0d1a0fb453b90ab15a62ab43f08fc90c1626e456585db0bba234c74984c10aba03e4077841d030a20140508b970a892fe6346868106720edc7d889b717422fe41db8fb1137232646ac8c23137e38bc46990770d02191c31f81630d761a4434985c106723ba4406840b060e2e2443688bb0f220acc00582111ea703a41b34d59867235621f9c68d0d221a4c3438681067223d41f98f4914aa327656a8abb1f920edc7d88b03137226dc22f90e5171d0fce346868106720fcc56f8ac516a20edc7d88fc90c1626dc5868ba108be43321f9c8f50d0219b431f863d02c60fca47ac0af01563ddc53a43f38d1a1a44349868106720fcc4fa8a3921562b4c55687e11f9226e44db89c11596234c5d08973171e238474988590842107c47a43f38d1a1a0419c83b71f6226dc5d083f317f300f401f8a3514a20e447e48a4087e70edc7d889b91932308c4e0897310aa234c83b86910d260ce41f9880d080a102c210830721b50fce348869308c2202486a8859112a22ec2948e6b067243642108e6506ca102410880d505661784398855d1392025c39b81a1906e3552044c3390342021c407846308c2022453a8a3915aa2b7456885af0c92367c7a94089901e1184231880b193a0ed40448a09151229345a08b391a1a41dc4dc89c1193225cc3ce8d2b21aa2ed479e864b0d81022640783f317f22d6c32f865b01113276407880b193a28245448a4d16822ce41db879d0fbe43544dc89c1193225cc7f5904f0c9e3f92827ca4d15122824812c80f08c2118c405879d10b2225419c8e171eaa10841b24c9d901e3274324865f0cb6284452a8a9116b60edc7d88c8b20e93276407846108c60ce464e8b5b14ca2a847a9c5af1ea63a2e44b896e993b3ec487489c112e63dd2043c6870d261a445088a5515222b5459c8b5b010e41dc7d890e1204a270423090d512e621647f688f5912a43620d0c3390c36068447a880f1016118c2308c9d14ea27d451c8add15a21e745c482871fda413c1dc8d0d17b63a2a827ce771596203c22c8aad079a3ebc56990438b5a40d63ee8ec991f226e2745c41f06721f84732906713720b4c4698408993b203c23084631016191c64e83b51d162d0c5458a0b14122a245268b411a1a41dc4dc8ec9182232643ce8d2b17122ed42a3855b0aae20dc8158ff7167540ae3bb88049d17202c32f865b21da022607183b5101e118423183391a1a26e44e08c9912e6308c1b38f75209e02248154c9d901e1184231880b067232745048a89149a2d041db879d0fbe21644dc89c1112a32644b98feb1c2e35662108d589c2f07ac79e86c6993b202c32f8c9d21d9331e4d588d4993b203c230846308b239dc1db90771f6226e44e08c9912e6308c7ba8c9d186f29047458c3691eb191c19c86810d261a446638a7513ea28e456e8ad10c7e058c08188f5155a0ee468680e3137232644698365083e3fb486a901d101923d63468ad3147227d453a86910d26385c406901d11ea322c3f08f291e994076205840505aa0c1c77dcfed1711385e22f8e171595331e35d8691203a0ed46638a09151229345a090771f6226e44df8c991c5e34ac77d8ee9901243543e6855b1769331e1da86bd01c6331c0548aa10296323c7d84cc7876a1a4434986810c8e186c19c80871442299431f81631dd220343cf8b891fda107c6638fac9dd3021c5328a210cb6197c1da86bb0d22202486a8fed083e3eb446d88d511ba0cac7178585191a) (ReplayFast.packedGroup 6 0x19bc07f85df097e13b4599871f009a169c292839d16de248c1208bfd0e11411e7388c570c7d400e2c485449c9f202c4128cf39b06339e3cb90029427284c31e4c39879e06864128b0c810f20f404340898cba4302043c08913b636840d08b9d15ba2d0467383a707520ed45858ac3208e1a34043905918722d3c7278cf32155411e5a0904715862db43cb89db1b4225448558b4f0b5a17ac84ac4ff1661411e5a089df12e6411c5ad8649211736ac5985047958633cc823504d8cbe03946bd4cf3954633cc84a8faea08f41345a0503b8b5a23e2673c1a101122e745a089d90672339c5ad8d998b5e23e2673c08903422e7419c8add16f22d044ed88d91f5a3664349869119ce2b0c3468b4f0d022a845328a211b423e3c5858c392116393c8558cf382520f345518a231f5e181c67983a108f240e27c7c6910d2623648008fad1b4a251419c845f071a090c1238b891fda41842684ce79542299451089db1b4223644a280e319ce0d9c5b682110f2e411c5c482490e09366656e8b4113b623648008da1067236645b68f8f0f2e2c2c81d8ac3215641368268b4ea1570f345b6812910861c12826c9d90b5a3d7a81dcaa114ca28844ef897313b623644a280e306ca0d9c20e821d0ebe2d947b08d131f12191c8158b729ec33f842e185a50d81366656e8b410672339c5618b4115ba276c46c90011f5a2a845518a231442277c4b989511b4a0ce45988dab0b4e3fb4363889103d606e423181bd071e2c2c1e6900d169e3ebc094847920760e82673c9db11b2038c1b3821d0d962d923afc5d10b9e196c7f041a18112276c493833907da339c34086871b322b745bc8b5b034219b43af863f0272315c2f084cb16623cfe2d38ffc9b3302244ed8c8b1ec202244ed8c8b1a1a339c34686870d02236419c83ed1b3242ac5568ad515a6182c5bf4ce781120ce46738f3f15ba2d6c82690e716da3e3c5858ac313b2276c6d0879711f216d43818b4f09ea372a873d04d1586276c6d2833921ce2d3c30590eb008643a4585845f071e041c30086030b1e143435b81d302b203bc36b89aca1d3182c1e6812921d23eba875c60b15ba0e9c1d48b0b02523ebc02190e9893e057a873d0e716b50b5632782d4a1cf276419c85b511f1439636186c1037a439a827c5a50fa5413656e89db11b20ed47d68d2b16b62a845108339166240c61da85c113be25cc4ed892711b201342d38fb51ffa1b0442b84cb0c8e244c2f08be51c9303547244f619f622b7a79fcb9d01113666827808899cf02244ed8c8b19ce2b7c7d88b7899cf186c2e0808913b6249c6d288d9067219b45ce8add144229945508f3f158640c4585845f07520e3c1c68107048e2cc42d38d99169e182c67385dd0bb613d406a84cb0a4209ec1b34d9993b623641d48fad13be25cc4ee8e2f022e36647b08e170f3a4132818c089173a2b7479f8ac313be25cc4ee8e2f13b636841f69037169e40c45b6879721ca2cc42d384ff0fa609f438450e595422994510861b0b822cc42d384ff13b623647d689df12e6277471789511b323d8436381bd0be140c65508a2115ba186c2e090311662169c6d587d30f9a0cac2ad896521c7169c6d581990d8d3d868088f6120cf156c4b24d9993be25cc4ed88d9067210846ac8d9906c93cfe0448b9d13be25cc4ee8e2f13b6236443f89d915ba19b4735861b11a6419c5b687971e7d419e56e866d1cd6186c46990311e7f0ed47d68d2b02722a845328aa31442170419c8f3f20ce40443a98805083a20dc202854720f13cfe09c8aa11442022c0f38f3f20eb1b1c2d28964a0631e448185067954229945518a210b82118c2308f3f12ca151c2ab855b106e40447fb88050f222d943bb8b72a06f19b430585dd01de03e42ed8e6b1f921a8c0948603097e40dc024504f93b6322c7d84ffb8b461d643e64f6b876e3fe47fb841d1aa90b560b4862c81130b54405808921d9331e407880b0f3a16d486a890b10da360c73b83391ed6331c034841f04320da4074800d02de428429a894f11e618ca7b5c5b508c6118442c889521aa385c5da896f12da192c4a888f30c5a17b40b78f6a811302244134bf9809a148a044c2d51016022487b4a1383b2190a044c08905aa284c5fc4c379e7a3fea611ca35218e29025fcc3b70fbe26e464c8feb184627044b9880f08b239dc61b8bf8a09b216444a50379e32190c36d89c8a04b3ff42ab86c09eef132c7fe4a13876e34344dc8c991a56308c4e08973137e24a460890771016203c6c1879d14263ba43368e6b1eea32646958c1108c2118c86a8f3d176a1b042a385570ab63ff47fb8f7716552fe67ba8bf89fcb09a41ce4a139dd23dd423084631e7a43543608bb50c8e192c2ab85470ab6284c5498b591fee20dc8158b549eef2a1c59788372055315e0d280cf01fd2fe6405879d101e11842318bf88b432ed40f585a10d8d2fe681288591ab2225470b42d581121a0434382d515ba2de45ad8a23154619b431e863f034220343c88b730a7a150c41b880520562e5c27681a50bc11d7e3438b5b0d1a2d3c3408c5715860ea43058b7f07e7326462641a18d021a1c5ad866d0c7e058c3468b4f15422994348869308be118440490d518ae2c2c1da81a10672107c1958fad11b623547178585209a1f3a0d0c66d154229945518a2314420fcc46d88dd1c5e))) (q (q (ReplayFast.packedGroup 6 0x1f4c3ce87971dad3cf60578f3c8233183c7ba811913e22ed285bc3a72026117c34a4f8d901e39dc22c90131f1a010401e803b146a29047d78a4914a2169c29285f1214b30fc4914f8d9cee404c407846108c611644058d830f3a1e5c7c6909320aa27344e389d111b216144b990a514e229f47d78a8ca14b118423184590846435445d90a50cc61b0c859c065067206540c683692157102410882b2a14b386c361909d8c8e19842ee8f9b01aa40945da50798b4e3e845955055a1261fbc2118e0713121fdc330876f0ece3e6c7e6871f157a2c147d78b489f3727f45068faf13e13e3673b9013101e360c405879d0f2e3e6c4a888d910fe3b5c3078ac10da62afa76bc4230fde3b5c82a8663131227444b98dab1f1a2cac10e8c869daf2a6438f8a951eea1d9c76b896ca0ab108c19c90d510da170482a821d214941563f790550e521b4c5b150558fde1c7c820c6cd16d53e6e405879d101e1184231842312de27344c487f70f8e3e3e7ba8e1b0d8d339e50a871f1431237630d808706be108c19c83b5215a23744ed89d913be236461788d312e62ffc60c8fad1c0e1a543fb82110cc2118c2308f7520f2348c20488b9216523761da861b010e0d7c73b880b19ce23745208a5114621e5c1e7860914b2317452e48dd810e0d7c30d88dc99e71b345824ce791ba010447bc03d0be2254c4948ee891bb0ed4407880b0b8228c46c1879d0f2e0d8441f88d9211e1ccc54c88b18d962a52399c3b517fe08447d6842306720d942308463215a435479e8ead1ffe19847cd88f686c311842318339076a42b4211896f139a3dd470387f710be1ccc330876f11ba348c646908e86bf021c1af882515bd0d7e043835f104a2d0c5128aa514d20d844ed8945107e236449388b11666169c6738ac5213a2c341d48f8e99cf0ce41da80e31a563ff4678836709ae1af47f08d129163277c4b989dd1c5e276c4a88da5144a2a94534833911622b141f38ce700862ccc2d38dab1fb61f4c363865f06520cac0f18bb52136118c0de900d16a218340af812920b22c3261cc5ad0bd522c64ef897313b623644a28a25154a29a419c83b501c634ac1b3875f1ec2225a2d0c5a70f2e1f321b0ca25154a29a419c83610d261a4434685a1158a4274586845f07522e3c820879f1f5a40045c48f3d1fda386c82a45a18d1a1a443498a25154a29a42d0880d0f3e1e5c5c4813f12422ccc2d38c39124a32644584c39809a33ca2d0c6910d2628945528a6908c2202486a8b330b4e16821b0ca25154a29a419c880f1cee202c22c846308c22c3461c879d10b222545998361158a3ebc5a885ad1d16392282cc3a9071d415e48d8504a06304a4306815e9ba704a43068dd2a053411447c4e498b4e1b1c87181ea9b4f169c3e94cf39ffa1494663c4cd0a1122c607183b506723eb481483668b4322c42d380e3076a25bc4d187d306563fb436481e920ae2ed449285a086c3169c02683b510161e7486a8361116323644938ead0b43135c7fe43618b4e25bc4d18dab1fda0cac45887d486bf168482c8b5d0d0e021c6798ac50c1e0f9c66389db13be23644a8897300862ccc2d3836116a243a43f78b0d08be0ea46d3835f1c910d862da85ed0d8e041c1b04e49958a0ce41b380d51c91331e04385a120b22d746798ac507ce1a1c5128aa514d2170473b880f161a11647d78b510b6a2ccc66382d521c623144b54cf38d0e28945528339076a33cc4ed88d91a563eb48188b3299e71a1c679880a9d5b0ed46958fad176939267568160986f079c5db45a1810e0ce42d090592156276c4ec89dd13be23646d289271c5e25cc61b8ac50c1e0f9c85b8b0d07520e3c08387ef0086369c0ae8e4916cd42de4698a25154a186c2e08339213a339c8738b330b4e36ac3e69067084242da61bc61b076a34ac7d68ce7144a2a942e090c10c122d4461b8b32a18343043238b33009a169c6d585250d021a3427a85fd16a143062ed84cb1e7e2cca855c80d19cf1e446735059904a021a727cd550f9d30de34685a71b56419c3e645a1810e1164231845f08c2393c4ed89dd13be23647178973186e0ed44128b0d158a168482c909d8d021a348605059a13a0ce482c842106d20674876509d850242aa82cd0e7076a2b143078a25154a29a419c90592139439e19590aba1d61f4a84ec3b5158a183c5128aa514d20e9c79e87d30d8a0c9414081e3095a10741b480d50086058282cc61b0b82191c85585dd01aa40922d0ca25154a29a430d85c110121e742d090d500ca01a448686691b562cca812c339083e427261bc0871c9e277c4b989dd1c5e276446989db124e236422f8459104a2c3461c8c370d021a344048b5120b23f245624c37954a29a47d683391832118423184590c36170481285a121ce30dc210836521db065436290eb8b4e2cca61bcfad0672306479e8c3720221f4c3628891064a078c5da84ad0eb210741b28e6504223ffa873cfad067230646ac90aba0ce40422d0caa514d21184231879d21aa217c4478b3321c61682812caa514d23eb419c8c1908c2118c2e08d2b1e7a409480890670d8140965528a6908c2118c79e879d21aa2ed48128b329c9f117c8558e4f0d021a344128b0d158a43068348b50a157117c22c8e4f0d021a3440490598272209461c8b0d16a218245fa85fd0fde04b427a90470cd6) (ReplayFast.packedGroup 6 0xce41f9880f07de19741548caf1c0d0fbe1da8521067242b48628a09149a0fba1f9c3b50a420ce4856842313b6276446c8c2f11a630045ff8fad1c0e1fdc2028403042219845df42a9876a340201dc45f07e61a04346803b0d2a421439982a9146a29048348a508e6729c453e906915190aa634383390846381c4e688d91802271c2c289450d22118c86a82870e6603740728173081221241548a2c90930ce4703842308c60394348846110b222544e688d9180227444b990d88e67300483246958cba421201dc42306720ed4290803b149a19740718e070a5732bc1b2452195121974071894a80770ce41da90ad0d0e108c2908e07139a273c4e388d9132a16146008bff06ca3eb401d452186720ed485688090d22198432e86bb141226f21f9c45f07e6404c29089d112e61ccc29089d112e61a544e38c07101627344a888d908c2118c2958065204a3d5422f84590cba2bfc55b879d21aa21b47d780e921422cda295c52113a225cc34a89c7180e202c19c8423139a2364600852b109223740728369042228b480c90d4945b411444b48dd8672108c46c8c0108c2118c64d8e1b0d8521266d58b248a57198c2954733949a19746d58a488d2b2a2432e87328a57198483d452188c2118c2118e0713121fdc330865d14122a24526876f1efe20ec3ce88951016277c4b98e1687e71184231842306720ed485683f3139a271c4e888d90b0a2314603897318022ffc1b28fad1016084407180d7151229346c1879d21aa3dfc7ff865721910fce19c83b5215a11842118e070fee198432e864d14122a2452687570ede3dfc42d879d1182202c4ed89d911b2234c5ff90b921550d863d584fd10923322004c5b70bd5001e043835f08461fc419c80090d021a1c0038f4915261824290836115763f2452d8b0301aa117c1d483f306c914863438a9114aa2844348869306720ed485683ef1012148486a89cd139e23647178ead1f5a1db480840078d1a1a4c3438423067214ac46e86950752001c80489cd138e23646d2858506ca0e3c20280bd0236318c0e146958d1a1a4434986870d02108c19c90130d2a28b451f8e07139a271c46c8585180e1014201880d0f3e1e4404888591182222c652817300ca063c159821106d1329600580bd204a0aca51fc68d21261a0451686950d221a4c21183390c8e198433186bb0bba035451f880d13b6277446c8e2f06ca0da414087d2947f108c19c879f0f2e2e243f78a3f0fee27344e389d111b2301c4b98c01204a3a0251fc76f0ece339c5da48dd8d1a424c34886930d02108c19c83ed08be20248098695145a237470389cd139e274446c8e2f12e630046118a3f031632943ab87671f1a17f45fa87ef1f362ac45848b05024e048c38f818518da19142a184ee9f37424c3f78bf50bfa04a4097812d15822af40c280ff0e3e31b45f985de9f1b2d34724c6cd1691329634686810f9a169c55a8b271f922bf2611c32b0ede1f3a600c02b005a0da251fc46121b528b651a8a411f92294246ec45f08b21a347cd86bb0cc61984340869510121a4486a8f7f11ba427234aca7114fa3f24546452b8d261a1c2118339076a42b42958007139a271c46c858506ca2ffc7d684050806035c108817311163004603880d0f3e1e44159452b876a0ce485684230d2a381c4e689cf138e23644938e2f132a161460c836517fe3eb406b82111dd2202423086930d0e3cf429589e1815a1f4a34ac80906720ed485681390d1a1a4434084230c8e198435e86bb194a1a544de904714a126f686a8f7f1d5a2376195876f11b638bc3e84695a08e2a3201dc0d7042214aa004c35f0846021c19c83ed001200ec1b0869513b627644ef8da512a230bc46989731c0e26244de8a3f0cc219343b78a1115222aec691888711ba10140e189e120b22c0a4f0c60f0c9a1fbc0218b290e3e43a45ab8a3b09fe17c246ec6610c9a2a445088bb51122295423184611c2d1a56043835f001200ec4078e7708b21a54020803d14aa308c3268a511c0e16d44e689510be51a56405879d101e11842318d83010e0d7c004803b084614844e689c713a223642c289730d2a1ccc86a88bb0d8642cc70d4733815e02ac36246958a4227444b9846108c61934548885916522254724452187da381c4c489bd0cc219343b78a1115223dfa1b0d01307ce117c8628aba8077108c19c83b5215a00ec4ed89d911b230bc1b28c191c0e035406b86470cc219347388a55152228ec84185b7112d00ee2e0880f1016360c3ce803b14aa292432681199b563764703403b88c2118c19c83b5215a00ec41f88d9211e3eb479e81190c9a09e67038dd90d8104665488732807727341b0864d1c0d002604385c106be108c30d88dd1f1a276c4ec89dd13be21fc46c892712a2368461788d31c5e25cc70389890fee19843b78767216e046402089e1145a002401d88571226292427185a70a41046621187f70ece1dbc3ab8e070cc2191c4c4861b0b820ce408c8695080a100c83f85dd01aa0da413c82811906191c2ee80d506d2084401687ef20aa41e43e950558f3e0acc460885b1daf2a743698a988233108c3fb876f0eae381c323866113120ce422c846308be118408c90931f36177479e80d506ca0da414087d30f3a1e5c82a411988c2117c2318423067204642ee80d506ca0da401682811e7a)) (q (ReplayFast.packedGroup 6 0x2cd41b390e90b4e149c587827b071926f619c88798b6a26aa237c3b70fbe26fc5eb89b919322aac51583390cda11bc402877f0f0201fc07c85210c1621e45a9446f8cda107441b836509d211ba43cc66d155628ac815880516ee1dfc3c0807f01f207bc2f081b709ce05e459a89a719ea1b5c5b8435f800e2b845bd83b70fbe26e464c8feb138225cc4df8c6f16fa29b451483391a560d7c5b4821d06ce212432386c30d82079c0a08f3d06520a3a424c3b70fbe26e464c8339043a0d9c06a8c1110910d7e0038b7b15c20edc3ef89bf125226e464c8b7d067223741af841d10060d94237c0d50bc10d7e0038ae116f60edc3ef89bf12521b7c4dc8c991a563fac4e089731c5e17045548a2906be2cd42d38fb5009a215c4898be486bf2b8446e813916fa17045548a2916be19b42ed85e12056201462b8b770ea61dfc31f86430b161514257835f03ce41d4361435f95c22aa45368a2920221e4c3ca878f027e216448b8921112a3ef430b4087800e2dec57083b70fbe26dc5d089bf125238bc4dc8c9916fa2aa4536833906be07340438ff906c60d945b4820f01aa26f42658b350b4e149c28e88dd050609ec2bf87d3061a024442c890710f211bc1c885e90176046a4dec5e11002252e37e86cb0e5923762658f3f1669021e0038b7b06be07343408ae1076e1f7c4dc8c991fd627044b989bf1c5e2df45548a6d14520ce41f6841d08420fc4043854d158e23747a48b5f1f921a14587845b21b5237656381cd0d022aa45368a290cda2dfc402860b0ea62d4c59a90110d16169c1868fc28a9b001c5bd8ae1076e1f7c4df892918de26e464c8c11155229b451483390a9a2da410e836701aa23745af8685166a169c7988ffd065213647568b8891bb19b4424cd571ed515360038b7b15c20edc3ef89b910aa15347a48b5f0d0a1cee10087338d9a2dda100cae1076e1f7c4e08973137e24a471789b919322aa45368a2906723f14100454d8d0219b431e902b100a14a45bb87530e79021e210841d039a001c57083b70fbe26e464c8feb182217045548a290672191c0438ac70a9a2da410e884906ce186c06a8f490d2b182c2ee454d8c8e10740e68ae1076e1f7c4dc8c991fd627044b989bf125238bc42a8b7d155229b4514833920562ddc34a83f1084217045548a2920ce25942a6873c810f001c57083b70fbe26e464c8feb182226dc2e08aa914520ce40438b69109218744d54087800e191c57083b70fbe26e464c8feb138225cc4df89291c5e2df45548a6d14520ce48158b77010e1a5630d86851f8a3d24100c2011f810d7e00383ef000e2b841db87df1372326419c835f1ff22da41b28feb138225cc4db8c3f137e24a471785c1155228a46ac869511ba17045be8aab155228a4515906712ca151c2a988370e661f3234acc9915c20edc6ac833906ca3fac5548a6d1452035c043864b210616ec4d5435f800e0d7c1f745218cda17721afc007083a2b841db87df137232647f58c11136e17045be8aa91452191c1af852116ee40ac34a452187e2108442a83390a42419c4b2854d0e750d7e003835f0842107457083b70fbe26e464c8feb138225cc4db8c3f137e38bc60885c1155228a419c873316d208741b3884911bb192c42b886f01d216f44d54849a0ce25942ab8ff68e670c343238ac708b22df45548a6d145240ac5bb87930e66192c5da8b8908ba072458783cd1f5e3d3c5a947338c8e2b1c22c8b7d0b822aac5548a6d145228ac83389650a8e154c40287d50f020c9403f81ef095a0f347c7845d161d0d7e1af83ef9b6a2cd21afc3f1083a2b841db87df137232644e08c8d136e30445be8aa914520ce4323835f0c963ab41f7869596d2087440287530dc90fbe323902b16ee0fbc290c3f30c3e26aa1f9c8550e7d0fbe5548a6d061a1e4c5c490bb009a2cd21afc421076e1f7c4dc8c991fd626fc49480878b822aa451489650aae154c7fe8b3480771db43e64007810e0ce41af87f10846001c53a8a3900762b4432e8e07139a271c4e88945107e23642c28c0712e60fbc86284050806203c610880d038e0c1c3408b89050e2b540b18ad10c7e19142af867f031641840b943ef8672118c22f846115960fbc34086870d1a2b4c8348aad01c6416c1b2403b800e0d7c01d83f3101a1e4487a43f38846276461787f70eae1d9c56d86cd15ad00ee0438007147229d41af84230fb6118c22f846115960f3c1f98aad0c1e429c3f7803b1c0e27344e789c711b238bc603880b0f3a1e5c42f8ad9118e23ac38f83c1159e2b5c5ff85a70ece087c7e843f3800e021c2308463147227dc53b8a7506be04e41f986810d0e1a44346880915aa217c56988c7208e191c335866f1c0e01fc4e782cf1c5e0cb43e985a7159d0fce211803b1c0e27444b983ef9b562b3a01dc46108c628e44fa8a750cc2198c87c89d913ba30bc71787f70ede3dfc79e885b0f3a233c19687d2800f0d7c043800700764314211833907de0fcc34086930d221a34290865d1c0e27344e38c2f1b4a301c40688490d2a29c454687330c1a0ea46264849807a00fc51a8a51072a41a452046958672271c2c28403060e10144e688d9180221645c4888b20de16cc8228173042241aa290c3ef07e61a3434090c5167242141d49009215d0fce211880f13b230bc70387f70cba3bda1f7d0c50846) (ReplayFast.packedGroup 6 0x171a657c5a70d221a4c53c8a3d13f21184404885f1af2273c7178cae9af330046808d230cc21db43fa4d018cc6339e21387f8946b12f40438af915ce169c51a880f13ba38bc5498caf8f9a1d9c3ab8af3190b1b345774a938f222a4a626c5a71b563ecc3638663186d28d60438af9159212f451a8ae70b4e29e451e89f908b2117c57183cf189a202c4ed89d913ba277c4938c2f1c5e25cc60087cd0eda1d9c6428aeb195e3ebc5574caf8b4e01347fe8dab0a4a12c4331865d194b138c64dc91310ad3216230846321c63dfc5da90bd009a426a626c08715f22b2425e8ae70f3a169c53c8a3d13f231344e789d11c5e25cc8718fb31efe1dbc631c32b0fa9313651e8a790f3a1e5c57889f918021b2c51986610cc63dfa606c96f1caa3ecc6914c01884a2ffe3b787f6977f25444a2900d027635ea5bfcc830ece36f43724a5b9bb21fd251ac83d097b021c57b88250979171e718880c897b021c57b8af90b8e12f451a4a2d867e0e3c7b485b30176030c80e8d9c897b2bd45748ac90fba26dc60389bf125229e451e89f9097a1a043468aeb145a2abc5bf880d14b61e5c7a68af102522efc287860694b71e445798c2514b52efe1e68faf08f6434a5bfc45908be431c5714a2d8b4e04e402686191d76149225ec5a70fba27044b989b7180e26fc6378e2f1fb636ac407880b0cbe12f43ce8f7f06563cc417087d493eb092c7a349bd848a1c122e3c08715ea2b2457c8a350b8e3d341dd8a2d155d171e0438af5159228d43ee89c112e626dc6038ba1137e24a44dc88d315f229e451e83ed0b4e26f455785c71b6a40644fa49bd8b4e2be409c8ffd09962dfc340868713792dfe4058d8315271e5c5798a5b8da62bc251fc5db147313042ae84ec946b021c5734a2d8b4e171c6da86810d1a3f2457545c7810e1f744e08973136e301c5578a3d15f2171c25e49f58d921a0434386930d1a2bb457590370cda18fc5718163067e2e3c4708e93032e386a4decaed0cda237631f873b98ae17822e3c087219e2be225ec80f10161b1c23184610f3a06647c740878672001c57080870846171c5bd84bd076a2b1c39d8b69043a1d9c3fb89cd10fe23647fb83690996035446e8b4512cf136c59a48dd8c1e177a39dcae10b8e2dec25e83a9076a2b1c1d38043166a23745a2860f0e761fbc46d871f1c5e2dc473e873291bb169c5878ac70b8e2dec19c865d1c0e27344e889730d92078c818900b16a521266ec86c48e770ea458783a7076a2b1c30787ef0e3e2dc459a85a708460ce439d8e0704f2273434089271f9221245a980d509fe0da414285248e77191c37685da897b2b8425e8a3116d112f621184bd11be274c3fb851f8eae1cca25ec4bd168a197470389d112e6273419c842315c20aa48008bff155229b4514851f0e760ce444b451f8cba381c4e8897306bd12f64b38ae10086171c5bd842306720d9406a8b350b82169c424860f19da2b1c341868f0d16013425e8e07139a249c85f44bd8672235c211836501aa2cd45548a6d1452191c33085e11d5a23745c4892512560ca461789a91a2e12f428f48499092177c70389cd13a2249c4b988dd0d922b1c0f183e702c1259e57085c716f6108c19c836501aa2cd42d385c1155229b451482790c8e198433188490c1e33b42f08ac711ba035c4919083187e0802424c6470bb9171e1db80891819021e0038b7d104a021a2a6c4ff0a3909ee852851c810f001c5708b7b076e021c5a28fb1137209ec7f48b6885171b040e086c884f7001c043827b15c22dec7d889c112e626dc4df89291372215464c8c31168a438419c828b0c8e2b842a685c7135515361db854c8d4316942ac87cc8b8f038c2d685af0b8e1a843afc5a716691a8636481c103d6223c4b386a10afe147459a473b84223f847ee85a5111e1d7a145cb7d15c22e848709077076e0ce442486cd16ee26f406a80e301ba2b1c14589ab15c22aa45368a29067216c4402873b083a1d6484149bd9af20d92424cba115c20ce43a9877716ee153406a80e301ba2b1c145873b13551d7e36481c103d51cee3408aa914da28a42d685af16a62d7c31e85291e521cf439b8b0f055a0abc2c184d1039a41222a6caa914da28a41b3875f0a9a17348388fe08a9b170c4d5427b800e09ea237c5af0b9109ee5708b7b168a3ec44db89b9138225cc64c8c31067209ec47c85c506bf36ac59a428b8b8a26aa13dd0e1076e2aa45368a2906720d9c3af8f611355080627b8008810f001c5be8ae116f60edc5548a6d0fbe26fc4e08e2f18de25cc043827b04022da410e8ff91092107421086470cda2d7c3428689166a169c364828b1c360ca481687d28517001c59a85a716f62b841db87df1372326419c8367137e24a46378aa914da28a409c80d70a9a01347988ffd190a0a2c19484b106bd0806340800716f62b841db87df136e2e8419c8201158e11bc7a4860b1f9243345874201800e2dec100866d1e922d7c34286890e750d7e0fd8b8a8403001c57083b70fbe26fc49488dd02721a044dc8c990672178406a8c5706ca10748158b770c7e3d245af86850d12080213dc087000e2dec5708b7d06be09ec5b489bd109109ee003827b137b191c1f7427b800e2b84563846f076e1f7c4dc8c99137e24a44db800716be2b1c5d08ae1067226f45a9860b0bba176c06a84cb0086))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c0c383170592029413985410f661c5c50385ab19761652516c9b717420f8c031843d13fe0eb419b87db00ea00c400a8035020e0e3c1c884590482104c14f829906220b2436682d78da61c9a031c9ff229a280c16b90c5205227cc5158017002a004c4d689af226625a41d6806308be27b44f280270fc226e44db88d3180e2e844198605101a30845164063802a004c00b913312d20eb4515845f067e00cc01889b3000e0f8c031838f020e057430587e118d6283a814c017002a004c4d689af2052436c4d950298026005400b89af2266005c00a8013135a25a451580e30766117c19f89ed13ca009c68689b9136e32646038ba106ce39dc4068c21071e0e340fa81cb11c240a45c450db945600dc0198017002a004c89989691a1a26dc60390fb1ced43160098015002e0b5c86c4d1d8cca1fd216bd14d1456280c4ff845f067e27b44f28017002a004c16b8969218a108c04391051c0e33f44e689c711b2369460385850f0a20cc6108405080600941838b89050e347451183e522620eac4f9860d0fde3c1486d513186ca0e3c0c781c29a3b44c468e42d7a29a28ac50189ff08be0cfc4f689e50066005c00a8027002600d489e837706f226b41d3841d0fc226e44db8c2f11a6301c5d087f91a020b5c201878518420e343308d230606217a8aac3ad0111454e2be9151896614ca8a7ce01082945360098015002e20844d789ff104626b489887df137230bc00b801500264414707899b0d9a37f450b449791d20e42249c0330062125c24981569a3b34748a4514b822e17b28a4c017002a004c0448e071366191c73551478cba38e2216c83b11fa10b28a2c033006a0ddc8a1c4a106f145062778606a27f014c0a3513d806600d4896513b9d921f7a89cc24b076244de63b87dea26b10f42095133806600d46a95131874e0eb4897c6b513f544b61ed8376a257208c5115129886e104a893c017002a004c323863d146d44961d38298a2471e3c1fe460588c61812890c5af0b99447e77887d2a23b067c0cd8d7aa2371e74348880a9c4b1a74712511986620c8a88bc7dd135944563418daaa227108c78550b7a16e18fa888c26308f20e8a887c821135d44365da81cb1711442e6d58974a213136c4ba5107a032202c40790ff93da27940138809061a395487f86c2a20b005c00a80130c8e197473589b2a20719b42f0510183d21b2287fc1bf176d43f610e8d72a1f717843368687127d43e67ee889d044143de4938526a1eb08745fd50f38b6616c45d350ed904228aa846c03300624232874c65d1c0d439e1f387ee944f289c1b250e1939a1fda843d08706cd436e3918a1712222572714c5ad1c51436641289ae9877136c10e8c3aa1a7207c4d750cf904628aa866c9df12e636aa52dca5b1b55432641184bca183137485fc4d5175142e62d68d891786344a85bc58b0c850496019803103da04940ab50b3843e1b92857c3e1215b03ec1ba50ab8bde429e721870685230a4429250a58a02140c5c5509d88a6115403f509b8d163cda844c111158d42164c2870485d71054175841aa1070cdc6e3824b12ee2ff45d0870507220e340e48e6ea0ff1f3483dc8a90fbd41e618181fb056141de20a84190632373a83ad01d0dc541c660889a09c6338c47a7506b890e104a82dc54b09bd2e9e10b8ba69c6f320c40682411c6d397e21487738ee61fda5bfc33b11f124463b3879716fe202c48887031cbe36844d189878d761f32488c79716fe203482d845910161d9c02089870afe41ac4d189a110fe36846458c2f0dca1b8c65e8c830fea1fdc25882410aae067c16f90471222246c28285e520e124462ab824103ea322c22c8911105a137c2d990718fba225c550838506a629f453c906f87920e72823c041208d41ae3cb8b7f101615fc4c38041101a416c0e6876713c21f3409f892120d61b8c5e589cf0d761fd2835c57f09621a342824b7f8f2e1d9c4ed89d913ba21fc6d08c2f1c5e1b943718cbd19062dfc3fa87f713c21f3c16f855705fa067c5d9506591920cb24c3c7970ece419440589db13ba21fc71789870dc5419627f84f50f2e1a0483289e1151a268c43f8c8b12862a243ee8aa120cf18242fe50658f2e1d9c69e80410f2e1d9c4d189a1133e21fc6178c070dca1b8c65e87f50fee203416f84d9033e416c823cbb5208d416e3cb876706120bfc64189830f9d41661ec8868a0ab075409850498daa1b5c4cd50478afe40de0e68b88a0670e3c184839089ef16dc27b85eea063099c1e9829e98eb17742ef81b518e92fde79c8bf6a05b006c00e8044a04b180c2c78bf2a03b132c2ed5013815e02a484450098b5e18b27ffc0cd01fd2f6e0718d0d17b60d927fcc1f705a60aca712c79d09f638927f4ce1f0fed3f462d68e350bd904760158029023a306484389f09f871d9c3e64fc193b625448064fbd8c8e381a4e9c9c7118a18a2461c8c313a53e6e0b7816901d13e361c48e769ed712fc2764f619b42300a7a7c21d1c153ca64058d830f2e2daa75dcd371812360a1f8c3f1101938c65e5888c93c302bc4f04e1788c236f63cf880c87371dfc1cd4cafa066087454a4a9393421f3251ec041007a17ba51ac339084241aa2e3c325095912f625e808715f229e451e89f9159228d4349869115ce169c65785c710be35e44e38c07152620322e3c79f0652) (ReplayFast.packedGroup 6 0x4c00b8969092a021a897c3a700c60e7c08381292096283a895c493225541e62498a2320f2433a86cc65d1b0d41e683c80150026005c1d3849314461ad44b4806308e2280c41290e9135d41e600a8013002e0e9c35a8969006e285c83c8957043a304401b8a1717f6281a83cc0630926288c1d38037142e005c00a80131d32257448890d8a07700c401a829f0482018c6419176a063018c0188035143f1c8c81844938fba26e483c89f3136e301c24983a7002a004c00b803500660dc44b483b713ee30c46088037142e27b44f28027092a40ec3eb833d06760d3c1a886e50dce17342ad84d50cbe20c43b58856892b018c0928073002e0054009845908fa11c423c8a2b030a02944078833101a1a1c012893f025231b41d08a1f04ce1e844ae4493a0f227cc1d38017002a004c8978969076e27dc7d489af087a280c19c903b00c600c401a849509260e6414c503b80c60e7c094903b141d44be20e8017002a004c8999173135d41e61d38033002e00540098035077227ec8998371135e3ea620e91729db31ed4354881c9d6306fc0e0880e920f0f343c4c129185515261d283cd026500de2a48a23104a00da03bc31d04dd00de00a8013002e1524511913d00c626bc03b8a2b006e45b4392871f12ba1e5c25e8955079e11c41ce824104de0c5c38284131db2261203bc549225500de03a803700ee00d437e86cd0f1115262a491608f6709bc1d24549802e005400985490f1e1eca2a4c063120e11f400b801500263ac44ab912f228a25a43ef89c1191a26fc5eb8e2f1372215464c89ed22fa41e47f583390d9a1c0c38288f9143e090425c839d074a0f34083896122f61f3c39b827f0a92051c0608fa8a0f3241c00b801500263ac44ab912f228a25a43ef89bf17ae018c23e89c1191a38bc4dc885522fe1f3c19589bd00c6279400b8015004e004c36687030e0a287c120827f0e721cdc1ce83a520f212dc1e68107117a20c44b080d7028d45fe00b8015002645ea8bec017002a004c7588957225e41fc8bdd16d221d241e00b801500263ac44ab912f228a1f7c4db8c07137e2f5c031837d13da27945158797097a309440581cd22f211a448380910afe1c0a8bcc3090e0944be1d383b7225d3ac603183cb0fba26fc503801700260054365895d0b4e2f5c7178031006a1b3450f878f1d621f4a8bbc47d145545d61a185b311f145ce32e87f8a2db005c00a801322d945c6088900ca2df110c1bc516d8eae1d9c4cd86cd142d45ae32987f89ef33de407351698b5e194c2e651678586106a8b2c8a10445453612d8256a1ff0b0c244841aa173045c1c75081843242027aac791101927fe0e881368f4f1c8c3f7430f8d063622031c017002a004c1878a2321b20054009801700c60c3c51189ff229a28ac3d389b31cd600540098017006a330c4b48e750c1e25841d58609141e1a340888a07066e191c3f38f5512ae42e44b789cd13b63ecc80c87f91066357c21490fea1730134346811113da2794013883f1b4a249c4a8814722620e4481990bd0bda13dc060824317153d56018803507ca0a7c12091671b551e9e00a8013002e00d4031830f1446330c4b48f5512c227fc1d59165142e17043f8914d145601cc03b865d0cfe42e401291690f4e25d28b4d14d1456005c00a807700261a04343893f0c7a1b3431f854520aa162430347a78cba00540098017006a330c4b4833713da27940139169180e2e843c2880b11c236ac4b68c2f0f4e1eca8b4c65d12d636aa85cc68d21713d568b28a17002a004c00b803500c60c3c5118cc312d2453451589ff066e279409c865d22d2183450785ad0d1a3e7c3c2883308ca26ac4a0896b1eaa17328b4c30f14460f9c4ff80150026005c01a8063198625a419b8033006205740b0810703c61fbc782871f140e255c4ae85a70752092c364916787222e844b55165a2ca2f2c4e78767105145964a18a06a2c72734414430f80c600cc01a830f13f610dc1bc515f8f222fb28aeca17002e00540098a1f0eba3ada187c06313fe45345158017002a004c187895722ba285c8af91618d96286a8afc3ad0fbe26fc5eb8017002a004c125897d0f6545761f6915d043a0eb419b87df137232641b3836321fa066c4f6802705c610cc47f876910b545761d6876721f9456e233838f0396203a8acc7711fee155c3fa4fe7817a05c265dcfe711f10c3e18791051975455e19b88f897ff10a45ff513188ce0436086838ea21713642a9851ca1f71f846c5cd8b0bdd32ee18789ff075a005c00a80131bfa285c3ef89b9185e383c3d9c6cd13350c3e13a89ff00c645345158017002a004c4d787b312c2004c00a8017135e0eb41f687df138225cc1878cbb1365436e01b803322054316343880f0c5a1164814c163082932ee00b8015002639ac323866d127e1a1c885430f875a1f7c4e08973191a26e464c8c31136e0cdc4f6802701c62f6c1b382df18d60c3c32f865b14590c3e603878505be4064187884b11f632ec0f4843299771b240a585a700a50c3e5d089ed13ca009c7ee885f03ea07dc2328ef111c20c3a635c0e313da009c6cf85cf033e155c516c433107623f23d9c9ff075a1f7c1f189ff075a0cdc0198031136e27045d08973145a055c0f181ed095600540098063087a27fc03a8073006201dc01a8299054609041c68459082a)) (q (ReplayFast.packedGroup 6 0x5401883c312d20f2c4ab8037142e0f3c4d687dd1372326424989e312aa11c487e875d133630444df8bd7004e00948bf8a2b079a258410e8c2f00661b9c2ac89c112e626dc6038c8b0942104c20a82c3030202942b786a30a8204948938693220d009e01b8a17002e0054009803100c60f3c4d683c312d2124c1e5895721fa009c8bf8a2a804f005c00a80130062018c1e789ad0fba26dc61f8c0713720f0c4b483cd12c227b44f2802706e2203c405830d00ea24fc2da907916fe17ac087810b214901d601b8a17002e0054009803100c60f3c4d687dd136e301c1e18969079a25841e58957043a124c87e89b900ea0dc460886e70ab227046468c3f137e2f5c64c8c2f13da009c0928033021e3ac474485f1201a051428084df01be326a1b8c017002a004c0188063079e26b43ee89b7180e26fc5eb83c307961a7434f8125802e0054009895700c60df44f689e5010e1e5c382880d04923122019c037142e005c00a801305c6397c1b589af01c600ca043c807097901d634e8cc8806b25448254033a1b626ca018c493006e285c0198031002e00540098a07206226b43f289b9136e30c461f80751416136c0438a0f1b0e184401a865d13e626bc0ae8107209643b2043ca0700ea282c00b8015002640c44d68063010e42344b08035806e285c26d84930fca26e46188c1113da279400b8015004e004c01a89af226625a40718d110ba2173c2ad865f21e62fea01acc2f186200dc50b8033002e005400980350cba3ea4726837101c625a2043c0752062018c043839f02521862043c037142e281c50584db0926005c00a8013135a1f944db8c0700c601cc238847908f611f40c280a5024a26bc89980870c31049624987e51372304401b8017002a004c8ae8c6d127e16bc3298c0480eb124c5118017002a004c81889ad0fca27044b989b7180e26e461780630d6a25a403a812508b211c423e8a031456203c343893f21b645244d741259cea005c0098015140e018c1cf85f7024a28ac41e89af21b639ac49f864705271a1c6d5412580c60e7401b829280eb1ad42498017002a004c81889ad0fca26dc603806300ea04940838e37073d049603a8063024a005c00a8013206226b450786b512d2124c51187e5138225cc4db8c3f137232646178c8b140e115c515847d073a125449f806308fa005c00a8013135a281c01b829300c61a043548e89014a09b450d445789ee04e42e08493006e285c4f689e5002e0054013801320f224fc86d89af1cbe1a344c485ed181a3ecc41d87d70b722ebc43882171ea50e6642287f880eb005c00a8013206226b4507849314461f944db8c3f1372326461780632076433c0838133073207540e88075136a26bc7358647229d0a4e40e87150e4d01d600a8013002e1ad44b48493006e285c03a807314063ef45158821135e115c4f184ad052627da7dec017002a004c83c893f21b639ac7de89aea0f316d483c50cf802e00540099031135a124c3f289b7180e018c1cf845908fa20cc515503b80c6004c1ce83a11d3711ec0994a239d36288c818c013002a005c41289af0d6a25a401b8a172062255c10e91051ac540c600b8015002640c274dca070926018c0188017002a004c01a87e5137e2f5c74d89f7053e098c133824112ba320c73d903b145613fc382839f004a1e3409780a50d5a207274dce9b140d3dbe3d0880c9d3709d42498037142e1f944dc88f31932304400b801500263a6c4d986b512d208747a790cf0ed21d9c3b589af21b63dbc87ac4cf0dcd3dbe0098017002a24fc4d7896913ca009c87a912b06ce0dac3eb833d067606440cf862d0c6220c42bd8f6ea257018c0398017002a004c0cd80df1cca27cc4aa8125030e26d287ac013002a005c4b489ed004e348c41d88fd225643d41b1512b93ca009c19e833b175d43d60098015002e26bc21988210979433e00b8015002600dc50b84930fca26e460886b51b8e25a274dc493006e285c3f289b9185e30440198017002a004c01a84db219e3fdc4fd913306e23a6c4d750cf806e285c00b801500261d9c4d7913321ea25a2421c107108541e634b85ec9c7f13e429144ab8d2e203a24ac5b50d0617b2249c017002a004c24989b3092a26b41d386b512d20ee44f983b713ee00c401a907912ba1f744df8bd709560a6412087071c7e182c50384ff141d38fe00b80150026124c4d98495135a41e44ae87dd137e2f5c1d386b512d20edc4fb8031006a0ee44f984ab053209043838063211a283c27f8974895700cc01884ab1c7e058283cc3a7002e00540098493136612544d686b512d20edc4fb83b913e6018c74c847d173a021a71fc0370dfe00c401a860b140e1c9c50784ff1c7e0a7a24ac3a7002e005400986b512d212544b083b513ee40c6818895d006e285c00b80150026209441189af122228aa24ac60f1ce9124e24989cd138e25446458c070fba288c24a9079225e433a83cc3a70d6a018c71bc47d010d125600a8013002e0e9c24989cd19161f7451186b512d2018c4e38c071b4225841da89f72062208c4ae8e371455124e1d38063002e0054009849314461ad44b49079130a27648958a2b092a25841da89f72062257471bc7971c6d12568958a2b20f227644a7849314460e9c0318017002a004c897845910660094306908c810f018c2388a03002a) (ReplayFast.packedGroup 6 0x10ac3838df30ffd2f8640f8aab17c232c4346884080db2a1c0388d771c8e1b7c0368d2d151625fc4958c4109b6352c539860d151e361c2d3865d0a3a2a9c27f8a9b0da6207c6bf4d4b80e235dc72386df00da34b454584db1302237c4bf892b188225dc5fe834b012a024c04b80e30b9e1f5c2d685af151e3dcc2d3851d1ffa13d453b8e5d0da6352c06d83689cbb2a6c8bb8a9f0eaa39728bbca9b0dbe391c04a806f0db61b6449e823f053a09041398c83025a1c045554d2da25e1782036c97f125631044bb8bfd06961b7c723806f1b361b4c36d8a9b047e2a1c03686090c1e2a3c53984ff0b4e1c1c2928241009a0a7453b406d80da0d2c54380d51516041426d860d1a5a173a723cd7700e245dc54585db098613b46bb91771516176c26185dd012a024c04b80710d961b343688a9b09de2a7c2a2893d150e1e3c06780cd0c86180c7b98a8f0b6a1a0c7235177a2ee2a5c8c0d181150e136c3718bcb139e397454d86d3153e453c5f08aab103e2a9c8a4c65d1c1d39768a4914f154e1e5c72e5183812a024c04b80710d021a3454785fd0c021a1c68584c71ee6151431f86db01a224f28c0d177152e1d9c8bd517f950645f60c18642a2ef45dc8bdc825154d45de54386cb15361b3454f916d9cfa19748b0c9a122bb30bc707514f8b4e136c3e690710dc5452632e84db170d45162618a0e9cd323e44718bc89a9701bc36b86cb0da602541648e69152e2a7c5f3841d00e245146a58aa6a28b107404a8093012e1d742118a83082610640c1845908ee3dcc5558c5313b244f66178ee0a24f16d47b284aa82bf178c0af83a7016602c404a8093012e16b432e8d9d01aa056408381370bda12540688681224d057e05980b10126057a831c33b20c544ce232879f102520d66038c64869320d41a4415f82c2057c0668136a25f130c276512b8d1a3782893c63f1ee5445e07d85dca21326fc5eb8c82a20f11c488281a5172144161e18374a1e711445cb50ed8886104a86dc7550e6d279e3eb89e686a31fe44e689451916225c2e683510fc1433e57d8b231bd62c7203bc3a100ee0e7a84ec021020142361b99083887e110403f499d827e267281dc68d101617ac2c08506a0731edc40e4dbd85fe36f281bc723185140c63fa87f90eda109c691489b9136277a816c7551a213f5e36686d31f7b2c144888b069f531a9c0bf863e9ea718242ed4f278ad606d403f4eed8b763f5a480c771105511a6211842908d224046914eaf9f661b04361859b032e2eda741ca7f0036006400e89b09cf31b3c36889b09ceb00bc01686e89cd745d41a088309c7f1f7c5ee8d369c6f03d407e818697ef29cc00d801d003225824fac5a50cb61ad23f6cb4b13ea2c5214ec0b501620a743f68298801312c4004401380262fda6e7c0132139341e009902c8737004c1cd4c75802631d2662c01320711ea600987a88137004c04d4a638026298a04cc013013101160098044813b004c04e40478026011a64dc0131e4d0126009804898d7004c7414be3802639e241bc013106d2eee0098bba974f004c5f1407f802601fa5cbc013172d28ae4108aa6944706d40d4841694370ea48414a17985e23e43fa8989096a198432e8eae941f15a4276482f89fe20bc6e84a0b8f1e34f2503c6971015280e00986091e4d278e0d381848f67004c023804514060e843d9483d93b6322c88b47b38026208441289ad1362269c3d98955008a01243ee89b7180e311c73b8cc500491ece5018821134e20944d6844d10d20dd45ce8013013224f43d988050366281c4cd883d08b2278c406483d802631ec209883d030d281e009893d0f22360c406868708b224fc209883d85d22eea3d9c83d0f661e444cd4a03802620844d38825135a113404d83a707b20f0c24d89b10fca26dc6038a0712aa280c2098805107a373a501c01318f6026449e8a030352061c2098bbb05d20de2503c45f171e3094092c791024a2572501c013013206cc080866d127e061c3438c7b1cee25524fdc1af03e109661d6833704b11d361eb874c93ef15d481b49f38f22324241ec013127a2e5c3bb877d0ea6208441e49ed86ea0de41ef823a93cb169c742483d934e20f441289ac907b004c02380450fba20f44d883c3074120f64dc89b71822301c41e8955171e278e3cb86d312b920f622a883d07ae08ec1bc81a5108b126c63d483d92b221a479c820f1366442437447b38026026c6e78d068e2b07ec12b46b58d1a1b02249c4dd09aa2e9a22bc66d100a3bb42f043718bde15fc2f640638436084c5d44037879611c474c40318026011c0228337067226c47308954804f085c19d8366802f0f2c1d1401380c600c400983c313f500560ea81328027124c00b8015002600c403183cf135a00dc50b83cb12ae1f944dc8c11004e286c7a781258da6266a03ac4ff00e716d434185ea8067013471f4027806e285c37f80310926018c0398017002a004c1e783c3079626b44b489570fba43f44dc8c2f004e00948bf803300ea25542388125030e26d420a89af083a28dc3fc412580c6005404f812f0f6501d60438a2a8067005c00a80130062018c1e789ad078625a41e68961006e285c1e58957043a124c87e87dd137230c464c8c2f006601d400b8015002626bc86d8a0b01c60d9c1b587d7067231aa052c12f074901d60318013002e))) (q (q (ReplayFast.packedGroup 6 0x26e44df89b7182230c44948bd7187e22fc5438bfb1a22136c27f8d0505c2361c2e787030e0e17bc885819d061644320afc0d10c7d024e24c880480e302cc038912f012505663ee8bdd0dcd02560378a2a8127024c0378aa7016636dc2f08a970bb635a436d86d9127a03bc0368097019a185c8b088211e59024e0378aa7016636dc2f08a970bb635a436d86d9127a03bc539806d1546025c04a809301ea432c1dc87dd1372326406786430e86115c40283391a11040e48f8cf4816736144ed806f154e02cc38c8d2100e2025c36686cf0a8a2a7c6858d8281671b2c366806d15462a6c54f87dd137e2f5c541406f80de02cc54b86cd153e01b455186471c4102ce0368aa31c7601ba058c183083101be0368aa319ca01bc0588a8b0bb60a740598e5d152d02ce2ed84c300da2a8c04b86cb09de17f43ee8d1b151d02c605880d5053a01b455180950126025c03880b30d9a1b3c2a2863d1ee6337c8b440b38cba02c406a806d154602cc66f85cc816701b455180b1053a19742e08a9719ae273404a8093012e16bc3fa8f730eba18fc54f8db9020502c6037806d15461774545865d016229cc05983a707720eec53d8a7706ea0ddc20e820f046a2a5c3fc8db9139a2a7c43f80b58eba1b92059c06f0bba2a2c32e806d15461f844dc8c2f1bdd02c614e80b300de1774545865d00da2a8c058816102b20e9c08380b517ce2a6c3f089b9185e057c54785fd098e24f436886db1bda2a5a0afc06d154616b470990fa816b01bc0368aa3024604845478e3502bd01be14e806d15460254049809700e234ec36586cd0d9e1b442a2893d0c7a3dcc0378a8f0c2a29cc1a68a8b01de02d46a4434d94e616d436786d1127a02e43668a9f00da2a8c36580a713d6194c1a680b50fc236744dc8c31185e23e46c3916b0fea156488e83550eca3de205ac0b5016602c404a83a702ae048453f827307620eb453b874d14f50d36329806d15460254049809701aa03b48b48d9d219625041a8834d135518560378d3b0d9e1b4449e806d154604e46bb83a707720eec53d8a77046a0ddc07a86149aef34ec0378a8f00da2a8c6a4c7e11a3726fc5eb86cb15361b3454f8a8399ea2a1a037c093012a025c14e80711a761b3436785450c7a3dcc0368aa30d961b4449e806f059238345398d490fc2346c4dc8a8b185e13bc32686070ff20334068841d0bc210643798a8306f2381c8654d498d9e1b4449e86cb00da2a8c04b83b314fe04b48a04d1b8ca61b3454f806d1a362a8a69dc29d00da2a8c04a8093012e2a5c69d86d30db61b6449e87dd017226e46188c991aee0e9c72390cb1a922a2c7058a8f1c1a29cc07191691ee62f3c541833908460d92706c12322811dc63b887f49c1701b455187dd137230c464c8c2f1cbe42fc0728a2f014e27ac70684931c1538366088e0ca17f16b451780a713d6009c6bd85cf0cce199485f4d49812e02540498e47219634ec36d8d4900da2a8c54b86d315361f744dc8c2f1aee0e9c72f89b7187e26fc5eb8c990db224f405c829d0bc2035406780cd004e18fc7b99161151e16d447c83391506450c3b886570fe9458636c86d32281450e61785b511f20cdc53f91430e0e17ac1208697074a121c5555143945e029c4f58501175e26246914e5d89963832723cd3b1b731b6436d893d00da2a8c3ee89b9186236e46bb806f07ae08ec8a14e0b80da2a8c702c7dd137230446434d77952e01b455187dd137230c460886d90db624f46bb8db906ee083c6434db9853a0254049809701aa033c07a863f151645a47b94d77952e1b6c04a809300de025c865823f0ece35da6bfc12d0c0d35de0368aa30da62a6c3ee89bf17ae26e46178c110db21b6c49e80b9053a28bc05a80b1014e025404989eb012e1fd46ba86e31b8e087c10b84cb0aae29dc14c82410e0e12c45d78d230cce19645458f730bc2033c31f4d3b952e01b45518a9f01b61d746ba429d80da2a8c14e8aab0d022e746ee4d198fba197468c461181de185a14ecd3b00da2a8c14e85db151619746bb429d9afe36e40368a871b0a268c30886170bc203bc5f38a9b1cfa0a7454f4db9812a024c04b86a50c9a3dca6c2c06d19ae2a8a6bfc06d154635de70f8dee9a771a0404a8093012e34ec3528f730c9a01b46dc4d4b8b5e30125c3c767170d34ee69d8d49952e01b455184cb0ece343a69dc4c3012e1b3436889c9127a02e43668a9f0d962a6c5478093012e1acc8bf806d154628bc05389eb0f1e1d5c3ee89b9136e30bc42a8b991af21ce428082af175d01b60368a869a5b19745f0c7571c0901b6038809700da2a5c36686cf0a8a2a7c3658a9b1aee02540498be1155634b4340881f0c7a2a9c7b98e7d0c9a4582696cbe1155601b454b86cb15361b3454f8e471b0a169c73e89a3135236844b98cf50d822a3c32e860915152f860368a970d962a6c3668a9f0f1e01c404b86cf0a8a35dc685880b13ba38bc73e917a8fd7194c3fa406d8dbe391c6bb807100da29ec8979181151617846cd80f5053b1b6c36c893c80db1b7c72380b5016201bc1a5806d17c21b4c36d829d047e34ec373821d14ee1fac6a44be1953e036c705429d951e2a6c036834b0dbe391c51780a700de27ac36d86d9047e24f405c8a8709fe2f8455387671202321c3718dc7043e085c2678a7710620a7442b82410cc6) (ReplayFast.packedGroup 6 0x1ee43dd9190a47b3d04303523b890e207291ccb1315fe2cf401b8ad0995332a43625237879a30aa6c5c5ad1b161f7291ac0f706e948ce3298630a463112c224807ea45f16bc3248d9ca45b39c47a981b10ad201fa915c63f0c7a05ec914c53d00fd489e2228e949f3b192426d8f9d234d101e2058407068a0d1c2138425175121063d0884112f948961148372a44720945a852218ea634f290fc9db13b2215444b83f50e714876135825f0e59486e20c81d7030d486621d843900fd485e223844500fd4856238839ca42727644698e92a423061c03f81d7088a483e15d8412a1e719245ad406d80da43ca793c06d1e4d4236036908c802701b40094dcf80da373a683c06d1a0d0e6e036839a98eb01b463a4cc580da331200dc06d003500660368018803b01b400e4f4180da3d02635c06d18d520de0368836977701b45dd4bef80da2fba5d3c06d174d0156036805480ff01b403f4b9780da2e5a906c2e30859482e2d885b317192e961258ba4a413087c37282e306c5481e03687a90032007400d80490e394816036866f0cd601fa901c60b0bbd06be07d81af0bb9480642b816510c547fe178823ea3fb0f447d751fb8d9e1b444d64ca380da00746514d9580da1aa43558d94a3f315a42b585e0a3ef2ff4441508380da420a8fac2f505e60dea8f9c0f707b20dd26cfc7dd138225cc4db8c07137230bc34685ad0cba357c4c486c31b3e40644078eb1061a386a8f8c6d50dae255a8f7c06d00fe2eec29d863ca16301b400e90b0a3db1a046d551eb8eae383c74f87cca3d316348f3c6450e0218f48f2c1a92329478e3ee8b0aa3c3033409851df8912104c18d881c9dfb077c77e459b89fa166c29251dd8f2e2a2e5458c82a3b719ac32151d980da006c00c801d12a9475e3a886db06320b1a8eac1b306e9474e5eb89dd0f2e357a8e8c68d1c4d390e27f8cf51c8617c28e7c12d074947360108132a3971eec40e51c98f2e3b028cac1d52329471e0ef81d70c7d4716577891115ed470e1d98ae2a383092c12882209fcf168c26c851c838f18c431481c71fcd3b262d6833f1d9104ae0958098a37f117c19f8394a37b37943fa4cf784c633da8ddcbbf0d8546e61528738a36f098414f51b5825605fc06951b388be23e44ec8814a36337946d851af85b61f428d6c3cf073946ae572833f15c546a62af8544a34f1a0c36051a58cba1d9c8d1c5ad234341b43fa519f96322b3458d8a8115f6291450d519d96320874566519b8c8a18f40d48184a33301e433f51978ece2c628cac0d10309464e5968e2b89b638aa8c8c06d0032341a5d5c5b1042e2eaa8c7c263073909ee2d684ff09b6169c13d8d04a31b0c843e0518b80da006c00e8019135d462618f87a980da1ea28c3c06d0d5e3d0400d80191d06011c02283a4a30b3c243fa4a1b8ece286a8c1c34b2301394e13a808697b70ee45ed40078696001a3dfc3ab1ca51ef63b090b28cf71ef405187be8cf319e403d867aa1cb3dd48724469885611a28c0c2750979018e0168062892700b424950a5808242927f0c02d1fc1001e40380069f7f00fc7df50fd876e43f270dc0ab1c353f3650c8fcc93ef02bc4fb51118796444282dc4b320b528be2c48a2ea2ff1bc48a2505581a24152824c6d3209145ee036801b003200744ae401581a20052650c06d19411ea600d87a8a2ef2d0c5be904b16a145864db8c071ac9450e1e1847d0739443622f8f46a217107487dc0d506e942fe343880b13be25cc84cc6870c9a1b0282ec5a720fd3de606b83669eef272431e4f2d97721f32789c5a70f1e37d467a4efb890e0e72312c68d0be218944194e5d82520f1c1d04e47803e03fa71dc79b1df5375632e8dd49c6b108c5134e1381c60eac1b24e0d8e4a366a664c6911991382e20e8db69bdf03ec30b4ded939a322c6864ddd88461fda6dcc2351b6f0f5c1b94d9b8c1e0fa43f74d858c9a388a4f3c9e71b11125e24b898c9aef249c7bb8f529ad316b47044d49820e125269dc2050475348622188049a37097c1ce4d0b8a06426a684c01f1a11234626f891711a20cb2684c20317c5339619b839099bf136c32e8b86999f11f430a425784ae229465dc8c7065932d60fa86e4933b26743d74c7f88fa33da5f3c43d10092aae2cf879d20fd2a9e65d83668ee710943b94aa389961b8a54fce1f0ff12a6e1ec90ac952f30443714a8f804203fa545cda310252a1e348909895071a1c4054a7f8eba35443728a7b883a083c1b94a778ed6348a539c2a30542080c11f4a2f898a13ba515c6811f6d27ae40781c90bd924f62d68c04923f199c3fc474d8cca135c2e44743820e31c238cc79f1e2518561e58e988aeb160c82e4457987e301c63f429d845e0de2059ccb522d1025e329846e80e315d42c187cc80df150c31e406d80e22a2c0598a97150e136c04b806d15361b4c54f806f154e3aec6904097853a01b454d86d30166366a04ac7551ae901b60368095155501b60368aa30fba26dc60380971bb90d461bb80cd17c5036e1dc8bdb01c6333a053c1e70d85025e34080a701662a5c0368aa30dfe01c454580970fba26e46088a8717f60d3406d85fc869b131c27740db814e1bfc03880b3152e01b404b80db0c321b6c36c8e0d12790a76059806f154e36dc8c18d20814f02cc54b806d154601c45458a2f014e27ac54785ad0fba)) (q (ReplayFast.packedGroup 6 0xde29b3cb1f15ea0ce42025365800e2bda9b0c75716994d56598916d16d94d2e6d18d66a663423c4f8527ba4f62cca98cc75716394bd63ab8b76a5d74bf458a8d8915654b0698c84c117ee001c5898f77963a2c448b68b1a97ef2bc45738af322da2ba2260c4bd1645024e37692df08b2132c8e38093252e060c2068805092218f423984770982130c53144c18d021a8c930801d2316266c960895889232724260809c8127024c9a591c725be4d445fb84911eee471c5fb849101461ae441393551ce14b869708b7c9e2b498c3014bf7a69e1a048e3845909962fdc78a85d725ea0f3c30793310e464baa998d3292662203c4ed89dd10fe38bc9b0820f06ee12f49b1d19d15c94d863748b2b1f9e2d8a998cb35158e2b849988ece97ef11e45fb9356a6bf21fc6d086e325f14d7658e8b19162a1a3475d535b961e0eb457c52c18eba4b029acc3c313953c568e393550bb92fde23c86a30c12182c00e801923b2462c92d90cb17ee2564651899b08460ee478a53578d46007400c8c9aa5eb4bcc40789db10fe322c97a5355a63e4a5a7bbc0a31eed4bbe1eb837506ee10741078a572656273443f8c8b0dd24bba9a9cb750f422dba9a8c81b269d390e5958b0516c62d845a48e4315794d3e51c863ca69b08f417b534b8986015a9a4c9d9101d4d1e00e8056a68b092c5d853438986026a5d1cb7b161e1f7419b8ba2a68312f4589533f96d22d1459a8cdf16f94cd65b48d3716ed4cce5bd933515f14c7e067931e9a5b2d045bc8b4f0b5a34b2995ca570fed3b3e7678b7ca5bf4ccc96f91c726554cf64ed8c8b25ed302660480b4a6674b7c8e3801b0da24cca99dcb3316ea2dbc5a88ac5161a390e0888e42a6732ccc5ba8b6f266f040c5a853338db64cca99acb6916ee2c3c1d68e3ea667027c011801f09da01ec0c29296a653295c9948b6693cb1e444f253318b4e32260268c88a65f1fdc58c842315dd4cb6244848b00354cae239801aa6531d545ba53279ede368c6f55325901e20343cb92d4a647077c0eb8640a6434c6425e8b231632244458d531f834a061296fc6d125bd4c7639284bd16222c8c58a8b1b259e2c7298dcaf115d62be48e99308a63312f45905317897a2c7a96fc0a125be008c00f84ed00f6061485b4cad96a62dc46568b34a6274c4c5b3531586723342989cd3716e94c465998b5116ea2dbc417c5a7105d4c3e5a7930d99ea260e4c18e7ca6172c4458a8b1b19ea2c72984caf115d62bcc67a8ae6a60f2de45ba8adf161a2dbc982c78f22714b369668b52a60720dc4025301a4624bfe1e18372a5fb2c542d68b12a5f7197459d52f996c62d245b08b2b09fe359a97bcf4d0fbd4bd63ee8b7316ca3b1c5bc52f396f62df43ee8bdd1d9d427e84f8b72a5e31f745b652ef8fba2d92976c37920b2040296fc6d10dae42dc206880508ee132c96f86810d461b6c975d2e725a14ba61ef9224a5a34b4459952e794ae4b8479489db10fe3684972c6e316c62d245b08cf516554b8e1ef8372a5c32cd45bb8b711d9e41c473e52df804618f429c84eca5bb092c54552db96fa1a345a852d9a5aa244496bc68d16914b563468b4aa5a72aa45368ae116d22dc457c8a1b161d4b465be8b5116ea2dbc967d1d319e94b3659a8b4516e219747144f259e4a2b02965cc091ac94b265be8b7510822dba963d1610fb934b65b98d2d16814b163468b4ea5870ccc17b52c1901e4afe60486e2a57b1e4478152bb96ea02545b352b996fa2dd475d8b66a56f3d3c56852b5969234dc5a652b3881a2012958cafd161239f458352af95ee2bd45798ae9255b197471041258f2e0492955c3a7075a0e8474152a992222562953c1db03aa106a952cb6f0ca62d5a951d2610d4e3572950c45b08ba2e2294fc23507ae0dea94ec6cb0c0618042c7834ca537079c36181cb02914a6612487a50e09498600d926097572fec83085d1175617224f3c94f11c6279a94bd0b71392190a94ac5e101aa42d28dbc229236d4a4e1a389aaa523169c8f5528f8c16445a946c23106f54a2e2fe86010a1e049c8c85289909a013a943c1951c354a1607d9202a5071c74365872e9ef705a47bd527f8d5e49fa940c12301a549fe35687a8a4fb26e44df8c2f1c5e26245ff9010a4f72b7c91fca6f15891c6e38d86ad1036461c40cc26d248d1c6e40c801f1afe1c6c246848f24a51c6e6bf881d0e36473a40cc819103a48fc74892630c0d341e02383a49033123424788190dae341c36a809c9a0f341c9265279884637744618404a4e749cc20d52778c92344a93ac129079a0e8a939c317074949c62118f0e81ff177c52380fe9e8304a47e483d11e8249be13183a2a4db17840a685daa47b0074285923ca4c71434024523f825e48fa923c3a5239e491a052c48f0149497e92f9262a4b3143c23d847924b149ae0268be4a4d30f2c627526788e21052932c12d248d498e0ef85930642498600c801d134d497e2c981df0642006a92ec4cb1a6d496e23d8ca1078611e48c883a0a4b3006c92952579142215a92ac3c51d31494e286850f00320122928c01d0032006c012524f878a313a926d2070e1e181a662c26d198a181a817c647205d492e3da881ca4930f148c752478dae1b540224be397c6040403c823a991f0eec02687e5191e051a922c3bb009a2472921c2ef066949061178376a47f) (ReplayFast.packedGroup 6 0x2d329f2cc71079250049e152ed886e4bb2973d3e516150b5e37682d72876015a4f2cb2116662c344f28b74a5c350040994a678146299a96cd2e125a24b6497342c7858e1d42a1dca39287613b2a25c09b013a0264954544992222c62a23c26d0739511651c93c6a8874ccc03b40578dda015a6d4c00715e22b245578ae304961e5c1d7845f1b522e3aa20d42916f950fe9e39297139250f6050931ea877159ca1d519fa33e2b92a1dd3c70fce1772a1cc3c906ee081c4e55437965e4d145675435a8662cf29edd3db16a150ce32e8b6ea86338844cd542f89ea359aa16c3b71f6d4e7e9cf8eb30b2213baa15cb6f16a238b45995429a6ea368c9db5407971e501c4054deb9bd6368c5c7542796ea2d3486c8b3ea84b1ea48c883a2a847163c277542187f23ff2a0fc7571d0950763ab87cea83748c46db54198d02505e5ce94159e3e360c58e53b9a32a18fa9cecb1f27724e72982cb7b16ee2dc45709305161d504e3ab8ac0a8232c744be8b1aa81f2c740038af2a81b0344022540b925626a2a04cb210cba2c4a985d3a327ca1f744df89b717ae301c5c7930aa8030774a0054078d1a2c02962d2c516f550160ea8606a8074de45bd540183aa190281ed03d16894ffe20e8f0ea77b4ef440553fd85724fee19782f6a7f301140238016a7ef1a3458a53f5878a0dca9e2d3c50d4e18fa9f9c63f0c861aa44e453f1880607140b953ef89f22e329f6cb4b1b122afa9f5cb4d1b122b0216ec7d305ba1f329f4c409080a0c1415953e7962a4f6c70353e595fa2c1c584810316014f7e57e8b010b4e4f7a9f1c75722254f8657e8d05160d4f7e57e854d160d4f7659e8b371a0a2c929aed35d16250b5e37682d6a7b7197459b535d88462ba292bd2570441484e670819d1809145619f8b0a85af0b5c28a92130142284c4e4853d26054bae9758afaa427484c3935333819a0112909c6d30e4e0b5c28a934f0d02024c26593db00ae20149e99297083a069c0b181850e5e113422786150942128c00f9333047e4f749ef935d24263c7a9efc60b00aa1c4414c53dd960a3aec58453db90420b5a9ecc3d706ed4f5e1d683b915614f5658c8b8f16094ef63cb936b963639dc58352a98032462c8bd801b255249829a1c7511e67028c16342d785ae3cca7a2c7b71e894cbe3b39074a5e705fc04c52ef8ece377292fd3290fba26e46088c2f26261b8c9975119903a4f4431e4f3381261cbc92f91190996015c9a7929727a61a042eb84ed0e4e01ec8ca93bd1e664bca95fc23106e54ae64888b049e674ae495f92ef0fba26e4799936aa233497c265934f268613b439387bb04ca01f436b82cb22314f4e9a79297277e17729e8c58d13914f3e2118408a79b180c0668c9aa78b05fc9e253cb8c064f2609686db00894f1e31e93bf0c854f1636d8098a3572d445b78d05166539ce73991aaa7870e7c1ce804504d246429e0c45f15fd4efe0ec931ea77b1c441d252bf963e2d945b98b7916161d7495f8e769e67304479953bb87b2275a9dcc45f16154ed6590845f16193cce799845f276927fe0b089d713fe0572767cb6916ee2df47678b851b614ede5908b6f16ea2c343d08b8ea76b4ed458c4f339e662c129dacec716393cce79986e2a76728e427685670c794ec610e8af68a2b19b428a53438d521aac9a153af8032061280fc7dd203e10229d1c7970f222daa95ac3db06e920f683393a30c05205640a883d167634dc59f483d902a4ad441e893d1a6e2dca9d6c4890d5200729d5cb05075a2bba9d4cb2f1ffa2b029d3c7910eae3c0a9d2c68d16994e8e3519190a74325640ac89ac8bff41542ff535780364d5a4bdc6a90f6a25ea9cfc6a50bf94e765bd8b7315ba2db49938b0aa7371d5c58440938dda024a5d2c3b1174943365bd8b31219a203a9cccb27169a45b45a55319a7264c643fa5397893a0c6417b5395968616b45a853939c0e4e467078af2a71f0f141bb538d96e62de45988b6d24e23a7e74f8e7ca7172c540888ab2a7132dd45998b5119ea2dba9c0c3c706ed024e049937f8ace44ba9a8d23106e94d1e24d8374a687462c6ca92df803a006c00c899b12b21d74687525f8ace13b241ecb3b127a2d9240ac97f179631044df87dd1682361c5a745938352075c0c240938dda024a278d08306f1024e9a884f126fe4d3c9a1809325be471c9bd868108b228e49c0878d0b26497c00e8975107a1b4c8bd881513b636846018a0324a14d0e239937e89e34dfc04992df09e24c8c8be863d26864e042c99346a7031d442088642907b006441e537f8dda4dfc04991c7269e4e2401080190b264e029c4d1c71472190c0c2807b225d4e0651c938109d94dfe0498a3926fd4e1e5b28b7b16f224445b653858fbe4e0e58283b315794e0603e91d6a6ff0c847a291d6907b269c340883ca6fb368c7b7483d907a203a9bdc0190b1645f2248cbcf092218f2938cb1f16e62de49388af4a6f32ddc59a8b7102062d4a9bbd2311b99004e1e1801306e54d862d69360a6eb2dd45868b6f1bd62b7a788c7f90cba3c429b9cb7716fa2d1459a916d16e149e619c9278a6e3181c2fe860d20a94dae4dc89b7185e301c4078b2326d62df29aacb4116e64d545bc536f8eae3f3a867cb1b219e2b329b2d365164141468288af8a6db4c7c320536b96ee49c457c47ed96021fb45695369a462)))) (q (q (q (ReplayFast.packedGroup 6 0x531e29487369a4b2e746928f28a98b26544ee54c395b62c246d68b6aa983335c4c946658cce199469154bf82420112a5ec0f706f552ee038857f134636846b354b996362b3489c8afa82bf057c62554b7a6f6481439d54b595ce0eb457e54b395d20eb457f54b18132026c1e19424a95f03f4a5254ad88460ce420154ab876e0eec5575183971e2b2c8c18ae2a8871b3c36886ef28860ddaa54cacd07622bea16bc6f505ad529e2118cfca91748649335485a7462032176c43905da104a9f7c56b0c794e967178e7ca72f1e3c70791bd234227344e789c70b6216cc6d08e2f180e25f4038880d08ce2e329bdd2050c7d4de659992a38cba2c92866d37b179d2e8e59984ff16a113ce366882709e61b3c36886ef134e43345f38b35030602e45bb8b710f1e2dec5148aa90c8e19c45dd844505d64de422c93970fba4a8c6da89bf0ade32cc4da8bd715f22c3c9ad8ba317621c0c0e593eea19b1b4427986cf134e060c41389b5260913ce41393a309e62dcc8fd818317ce191c5dd844505d602c422c82a5101a43344ec868110aa1914294873e89e74e8c41384f317ce2eec2228cb30fba26dc6038e3d082a060c7dcc6d10d9e25a49d88fb90d025272279c6ef0da21b3c4138be71776111427987b3290a21a2279d3a3274a116427953a5a91639e27dcc99b1f72257263ecc0718fa4b547b793a498f331e440654a5a40a1782a4ec6d10d9e13ac04e895d1336012404c809b12ea181ca4e54a38d023902a50c63f0c7a05ec29d807e84bb09743d4549f89ea3742a4ec10324a1526e6e88b74a933191c294863c9cf339e48fd549783062f3c17584150c8a48140da855f0cfd39e636886cf09d625740238957074a44e473c533d985e3c3a279c80d08e24cf211cc9c309e608e2651c0191945525622c8416a927049c30c5491945e181a8a0c01d23224502a47c4290ff137be2ed8def0bc152266bf9488a91b14fc00e548b830610528ccc07d233152262758606a90f105420c8319059152160c1849b05d513ce178841689d71b3c368804481272db46b38b7280af0b5c04980570ace1c7c897409381260b5c27584f30e1a2072a41d18b2862328aa40c01d03021912279c057104e19b4279547f9b4e2cd2a3bd3291c450b5e16b9476a8fb2b4c5a58dad160151ee2d38b24a8f32b441258afe85af51ec41182d6a5b308c41bb42d7a5b2130c16b52d9a8f613ac02b85670dda3dac833866d0126132c96c86d928f151ee3768726a8f319b490286db05d6060ca25547780ae13ce2b386ed09e551d65888b131c522c6aa39d2f916c10fbe3ee89b7180e3ca41f74bdf888a2f7aa38cb85016951be15b946da432105a275c4c300ae024c16b856709d651ae31b82eb240951a615d841a80af130c02b5467a2da2c4aa32c60f222d50ee994943aa8c71a8c353801c907b182441e543b96ea2ccc5a1943b16cd3ade90c8eb700fd518620e932aa8bf0ec457f54558eaa50ee3c8914e9c8339043ee53fb883a0bda9f2c4391d6f0adc9fd405780ae1bb49d9405780ae209475b52f996922da48e992f8a6772dac5bb8b2f169a4e8c907d1d318053ade02b882305ae015c907933b083a3adc36b868109961bb4a1d93a31016276c4ec887f185e4cac9894eb790463ada907d33b00ae0b5c049880528aa124490793e4a8ab208ca2a8eb79fea45f4265899b135e269c3ab86ed1d6e30444ba89a11f9d51561068412a6770b5c0499455179e18f499d945f0e922072a2fc6db0dda5182a2ad46500ae0b5c36d945f088e111403f881f0fce15748be9454a8bf0b5c36d9465083a132ca31945f135e1bb44ac876721461b8aa31c2d70db6518aa32c80500ae208c04982d71d7e518e3768a3922fa5186369944a99bb18ec66e545f8d56060c87f937aa8bb0afc21c8412a8772da45bb943b16f9516e2d68f889c834e8c72054599742339202bc6ed00ae1c9aa2bcb7316f250ec5b253e58c7a18fc2ae817b00fd4ec60228047074e0eb41d189b0a6770b5c9158ed5888a201202bc6d30dda0b5c02b8093252e06040c18ed517ce209a88ccd830f223b8a76ac4cb22321b5c35489ad12d2011c022809b1daa2562997cf4f15954b7e9d18de4a0eb47445974ed593364aac71f4e43a7622b7a644c79116f9258603f8439241d1be6162841a80af0b5c04980570df2159c2ec92050e57420c76a84f08df31be43f382d700ae1be43768d210996177488b80f50e561c8c36b895712ea25644d789610ece169c6448eb68e57015c2ee80f5222e0b5c37c86ed012628e427693b323b61cac83a8e4314c541d635184ef27ca41543014e438df20b5c1038cc28e571a042ee80f5222e34849cf86a927ca1cac4ba8959135e25744b08025136213fc79b894f18224cba395cd210db60834209933b2652107472190751796273c99546f985ae015c04984cb25be175c37c8a3909da45f403e872b0da61b5c04d82c922514e8621b8a9a8e571caca2b820f04524e82a2bd3d90e551be637c945389d213c296fc0570bba0b5c69094530dda03d451c8a1309961b5c4d6809b135e027436992dea8ab326c531545385ae015c0498d210bba03f407a87270df213a4846908300fe0e9c20982bf057626b44ba89af12ba266c2d3878f0eae41faa28c1031335513e32e8b3ea89b30bc995543b9d8e2e146a854019abe) (ReplayFast.packedGroup 6 0x10743a9950f8d9a543c17b551ba3b2007400d925100323a0ca8d89b2aa5b14045ec54f3a9e60cb2a95c01900361d9c4ac535187ae4d426fdcb61286a37eaa94d4c121b5549e240881caa4b11fc240918aaa470ccc25655219a721f52a8fd1970fe94d3e9a79500aa3b2c845a18b51161a546e2d6833f1355546624594970131545e19c9294aa2b157c32247ed8fda2b4c1d88b00aa27432c21191d8aa2318fc2f081d7263d5406a80863eaa1f1b441664ec7982230bc42a8ec6aa1b16e43478b8c9d932cfc5a687dd163a3b2458449ef936e2e844df8bd713720ec4125833f13dd542e31d856ca8372a64a0d8a84a2a7006c00e89589d8f36c47638d510eba02d40178557083a067c16f84131a460a94497873922a61cf2a84cb8d0e0d4ebea278b749ad74ebc00e8d6aaa0f1a940ed81d729221912a82c6db0135540e572825915f5540698f85e0a95f01e4a5754ff82460112a7ecbd71c5e1e6c38282fd0f9d53ee3b48d23004e0d9c7ee86e10b9d53e6872900c85171e6c3e3828b171153aea7586d9134d037606e8492a9ef4f1c2f0409381261c9aa7ac41f05b23992a79c931119d53c629e93c6a9df16b47c249f7921627daa76cae507722acaa75c2bf016153a618b820904e53e167af8f84a9cf368c65854e583060272a71cb9710094a060c1928086a730bc1a987f6a9c347d490254df9b122c3aa6eca431a36512a698c3ad1a6106b60d581ad06e9536e4888b42a9b324445a854d7818203a2949cfdd25262ebaa6acaa713090c6618c8414a9a70ce44d554d1931e25daa67c5ad15fd2a9e6088c99154d533600f810091e323c44dc54cb87ae08c414c4d4f8672085c5d58d4f11f153261e594c79a3652f652193f8a92b2c5419c8aeaa6971a345934d25940a2a1459787a1101634949a5547f83d23dfaa0dc0af01522a3427f8524a83313fc79b541188e24ee690c8fb8a73b0d5c2e753678f7a2e1472f528181de4a025d5c4db182230c45d5533d8ba217240728d4ca61701f4118941a857b02742a24227844e0af417b5305809e149a94cc65d136548ae175937aa43f060ca4b8c6d08361a9c1618018a43b1eac2818702874709bc1d1521387860e728fdd205245547be05780ab0d9142c600c90b0a3c715cc38151b19b9e2012673c66719cd3ee620a841302f63ee28c1c2490f5a1c127dfc55b0dc53ee615f807e9f47010401f87069cf32eec915491f8856247a3b8c6610ee134ee1748d3a9c1715ec8a84d259016276442a8c2f13b621fc8d880b51d8e35445f5855705be067c2bc8fa322a129fe6088c2f14fd33ae2bf85e50972141250bc91709bd0d4e1a98a16914b087405a46f795ae36b458244f390aa30bc6d8949917d5111e4ec921f2679068e6ee930882d7496c1cf416588b22e74a4240938d9a209c0b2844d1b72024c413816503464c120b2c09316e22ddc3c78b7b14da28a45548af902d62c8c260833904ea2cd42d387dd137226fc4e088d31c5e2f5c4b98ffb28fe0b746e88bb109fa0bf419688c71192217c5da842102ca079420281cd0d8d05ae0498b7b104e2dc45bb878f09e61d4c1cd817b136a4d6c3af907e82bf03d42f040938d9a111c30d93a302d60df40af8b6d163e2dcc37b82751662169c67589db13b227746d088551c5e024c4be8ffb0fa60b7427c84fd05fa0cb446388a5125e095429982af0e7d33ae1e593a31e5220349628459148647ea37bc15f104e05ac0d18447262d057e0b5882702be068e1e1844d06e61bdc11b8bbb1009057e0b58447104e068c5ce93a3290a3ca422c868102be1d4c400863d0a5213463ee84a7937226fc42a8e2f0e6e0fbe7d287cc82bf0fbc4028451089e47bc253921d02be4fe2253d3b9002d0fbe3388bbb100608cc19982f70da2312c7dc82cd014625e20d1c16b088e209c0d18753073619cc5ce8f290d024e8ca0784bd15ca2b341db84a70fbd068e5ce948508b2068c40284a12746503c25e8d65162a290c73c41a39e5252140e693a30c8e2eec33682cf2682503c25e8a01148a2a0458d8ae5159a0edc3ef911b137226fc8108c3117ae504438189bd25323efc26885b10962484a0b5d3a3088e068c5b68b1f273a2dcc585833f08be09d45c78b3113b627644ee8da111a6215471780930e0a3b2c7fd84f909fa094c0b5823515422994510861b23f602e441889330a661cdc3ad92011c1610120b5c253163e2a845328a2115ea169c3e982dd065a231c464885f175e2ed40b5842126cd068e41381a307de1e0611a83d7197d0fbe0d18447104e0fbc3a9839b0dee19cc22a8ceb274652e43ef8c0b0f0133ae1d394bd1e691e069d19415171e1a0458491e3094f26e442a94c70c790fbe1f7844d10090fbe3388bbb1b9e08dc36786d126d20dcc3d983a7094e033c17b82cd014615143228681071250520d1c447104e0b5c69283ef0ea60e6c3bf87810ce620dc5ce9415290a1a0422c81a30bc206949bd41a3a7464c2c3ee89bf0c7e18f471781a3145e1f3c19284ad07c618642ff43ef904e111c69283ef100a1144a0c863f232a4c2ca48863c87df191c3388bbb07de08cc340930b0d9e1b4441b833305ee0b34051809f069a15146754d25a7464bdca5c89b7180e460a223c82709e60e6c223867302f61ddc3a993a31a4a2cc45b985a70f9a26844cf8855180e1ce440682a52929)) (q (ReplayFast.packedGroup 6 0x349439491f5165a2dac9d185a709e62a4a692d54f05ae2dc46928b6b27462dbc3ab94351b76559e2d38b2c9a4b1b3416b894396de2cf45b08dfb139a21fc4a18b2c8e872dbc59e8dfb139a271c4a88c0716e22d2c992904b08b21d0a4c1cae72612260c57942d7863e208c18f95672a7a0b5c18f8d250e4a55ae36692c0aad31b349b95567863e349416b86cd2639417e82f8c02a41f502434694749a4b0c7c692953d2a9e483cab2cb3316fa2d448e9c4ff23a632c2907d56516562da45a49343241d559618f8d250e5209d416b94492a96191c90282cf0ece24445c38a33145229b457c8b53166a133c4e689cf0672358c2d388971c5e53f410b87d50b7220b4832554ba69e284c51c95429a4b553c692533b80322562692d54b26763492aa5d3a52676552a9d2d3a526e650ec48892faaab324445a28cdf1669349618f8d252aa318fc31e8a2f26e1552e6928e3b80de18f451786db0c0e35fc0224d259a4a38ec9bc953f25f6337c5a25539875228c29d2d32926e650ec3fa954b139e2cac9d28b62aa0f0c7413953978f2e2df29a1c79716d14cee18f86472aa234922c8c6db23ca181c1a6859126854be62b5878a9a4b38eca9f8b4516d22cd46b48b5285af0c7c1ed8d25272e0b5c18f9543272e349496cc66b2462541a692d54f063e1ca49cb91f52a7a186c97c933b25a24b649d18d252a72536296ccb3516a65584a9c51f5863e0f7c96c8a392766015c31e84e50f1617648fa52d9863e0f7c36c92d92ab1558e9ea8b68aac34e8c3c78b76aab31b6ca2555438fce176a009c66b240a08c400952d982be03d496c9204a8cf2cfca338b24a72f553c9cb5467a61a2cda9cbc31f2a861c94aac939716fa5584a145397aab20c7caa187252ac24a8e9b99467140a2a145928b11165e4a8c57e8757067e4e5aa33d3a32ac6519c3ab93a322da2bfca3d8e84aac72c745308adb275e2c2467e8fa508be0cfc5c7824b084e276c4ee89df1b4a36847178973072a3d1c38487d31b561b240e583af09fa0ca470d5561863e550c392955b8792510a148c2910e050fc667a898517ae30bc42a89dd1e1e0fc439c5557a6e64e8c99d87572ab6555aaafcc4310514df66078c71048211649be8bb0aab71d5c9d1955b2abb169c6dd555b8eae4e8c78193daaab31b34aa15557a6964a8c8de55559b42300c59b5543aa86554e18f95518fce54baaa7c823063d553699989caaa9724449b95449a8922c8aaa1d5431c772d9c5a182e196a216b45528a69144a2ccc26d84ff0b4e09eca158c330d161a3c492892318222ff45fd86e318060b8471d5549820e09046078b0ca2a700648a95541aa822da2aa1d53f063e550caa3c8231645550ea9f831f2a8655164118b68aa8754fc18f88232a832d1481e8b530ece19748d187f5067e2734587887f128a0f2464385cd041e350aa9fc91116562cec97d92d71c522d22772cee51ac927fe07d83e10c1e27faa9ec6092a5d017e26d837506e60354107805ea787496c9e1552faa5e1802a9dc3c90db650e403b86d9266554e660184f3130934969a58d24aa6b008409853c1a7822c4aa97c5fd145e4792a87cb530f422d32987cb3f0f422d12892c3a915e90c7e049831f0e4e54d45b991250e5a2cc498793552a1e3b244bc952ea61f2de49878b6ca3cb18f48f28644aa6f11fc40e52f380de4bcc31f40dd81ca0372a4ec47f0902328a8d1c65d23454fee8058b4ea71f08d49c753d98cda54029cfce8f10094cde246881c830b0284010853f030a19128f4c1a700fd0c7e18f91259042024a7dfc5571f7d40be11893f499a30ce461788d3263240bc6684ec98142027c3e049a596362c4458a8103163925e62c891e8863f0c7c39646eb81a225e4322855f0c7d0c7ea9a93370e4e024c9ec918d0f820c7c37587dd137e2f5c4d2938918fe3b224d2c6cf293a0d349cf89a50c0d1bae99b953527b21f0418a831f0636027c39382d72a02191c90282332a5e1bac5b78b3316a24e242d384ff13162f5c49589bf0a4a1f9402591248dd708cc3ee89b9185e1fe437593faaa5f024c16b95010cd61b3c1a6854523cd4f663939535266e024c2c8858d23ce54bc3ee89b9137e30bc5eb93892a6e1bbca4e8645019e4f6498c552fa66e1644049858d23ce028c05087272a6a0b5ca8087dd137e2f5ca979388aa67466431f5491a7ce2baa99bd49116de54d45ba878f1642024ca988b0d067e29a4512872d166609d42d3933716861f744dc89bf136e23e47178bd70b620b743e98bb11d964a4c17e8cbaa66f5244599872d2a6a2dd45b78727266e543e16b80931d66127424c951108fe481411986eb2a1d52e6a5c8b1b0f1e2c72a83c6ef06e55246a9980932a6254d4a4895071d915246a9a9533012654c4a488ec8aa6f4de49ed943519ea4eba764c7dd137230bc76495371c1d52460499531014654d4a998eb308b2127424c849b292154de3239435275e18f43ab878f0a52129aa48c7dd137e38bc4dc88d30e5a1c9c36886ef293a09cc1b98299255e39cc02a8123292219140b18cd116362c4473e8b1caa6b1b343935507aa0e024aa99d5330e4e024c16b881d2a22120423f866f0cd61b346b5552f8c8e54bc90255079d66541c23f9140aa671c9c16b80a12a02481432380a32a5d54c623e881caa5f1cb411983330fba26e461787f90fea) (ReplayFast.packedGroup 6 0x6c4ba5561803626caaacc78f167d47562d691d4aaab16dc2808e6caa930fc4a9ecb412a7a2c7aa9fc0e50cbe1732a9ecb4f0b5a2db48ea8b7910422dec96287971f0954ae7ae90b3176a3fb4a7dc0e50b9942ce3b590b2a63b1b345b24353805a0d4a223c757088d4aae38f931ca06330048184189803e0622919d191255548b600f953ca3e7123440c444b889647ca883c5af24653c9e793922c8883110488350d19eea43429f3c76b29f53abe7ba8eaea023278480853d3a7a6176a7cec5ad1f3948461e193e693071bfc4c14189a4220622955c7a9255520d634e8834993f140c64f54438d96510a9e1c3c3278543e601690f8a5530074954524da32249328c3c6ad230d394e1a58e52a9630074a95543f813a52c2395c07d0e5517662ec943ea34f19248d351e78d4a479a71ac3391c69532e19994caaa1f1bfcab053cf86724f3a9d6c1df275948b617a922ca9f316bc93b5063876e418aa77c66d0bb5382e2a58e0aa9bb0f0c67451518a964542793c2f51e4d52f65da8d23171251045d751d586724752a3fc6a109c151063cd824f0e09507e3cc8b888f4b1e949f6c2530e09404e3468ec29a9f02f49f443f1904a0fc2616c797229e1da43b584db101a30b44ed89d910fe249c5fd90131dd2353a9becb6b17ee2cb2951c11120953b7e9f68b069a7315843c34c33968a2da45a98b71207a30cc59a4bf78eaa453a2fccedf166d164609684ea87e30fc42c8882307ca0f6cab543f187e2164416b87ef0c1a015469c86d110462fdc9b985f916de2dd495193e726fa54f427552a3a76e51022fccbf710464dcc9d185f9286a2dac9488b2c8bf32fdc41183f10b220b5c69c86d10fde183402a92a327ce01dc2fc9488a7cf08d49fa93c589460a8a951c7ef0c1a015495193b78da208d47bbc2a3053e0cc41394e9f964a2cfc57f85a7283d34e61f8859105ae1fbc306882317ee4dcc9d18e9f16422dbc5348aa516862bdc5628b3316ea169c7298f77276e4e8c5eb8da113ba268c79486051c2e1f4c16e86911a714ede6e8939989ea52227bbcb6f16ea2c8419c8aa514d2289458693b707563a144ed89d90eb21d6c46c8da1201e45d48008ecb17513a7e1f8859105ae208c5fb87ef0c1a3a7c12fc25f1eed2fde366859084bf197402a937317ee4e8c98c8423067227344e789c719fa23647178c0725623c940718369041e001c406829f08b2097c36794bc9d3f16445898b3d15d22c9421186cd167e3a7c788530f855e34ba1f8c82307e22dbc5a18b5125972df496d85ad27890fc62c8907507e2483e3669398a3a31b345a643f18b220fc48e883db20ea1b349d185ad0cba357c4ed89d9128a225c6178e019c02553a7b2c33f1eca311a8e8c591104655a283ac823168a2cf43cb8b370d1a202c4ec8855185e29345448a09162635e43668b3f0eae1ce4157844706db16e41b650699802197434689491a0253e2621c9db164a1e5caaa43f190460fc45908b6f16862bdc475d39720d10fc616b8c4310460f3c3f7837d0fb60fc459b93db162a2a345288aeb27ce2d4c4e689c713a2394c46c8c0712e6181470b901910be23ac309813907822c9c80085a71c361b221f8c82307e22bc45748af915ce16b48e843f18b22208c987920f07e250d496a811916590fc6a3f86cd0b5a4e8c83a875707e24b2a987cb2306724c3aa3fd47f1625529e24e82a0a8ff108c59e8b450d1a1e5c40589d9185e1b347884c4398862dbc5a18b510b5a208c5be92db278b389c5994c438b22208c3668c42a61f40f45a28af923ab19748368e06988739cc62193c51635310e62191d51695310e621947f1679310ea538b4515d22cfc9878d5f0846310c78754a78b5a529c9d18f651abd529e97a91a2a8ff2dc45838f9f188d4f1658a92fd16462c743468f88a3ab4f6c5808aeb16a6543ca534e3b8dc20da22c8c8230b2135363478b888b2316444a1c3db07ca4c822c8c59112852eae8d18b4a8b2316449908e3b164228945348aa516862d9c5be939715ee0ce483491d5158a038c5d58b0d07562e3c4ed89d913ba236444b8aa71c5e009c695821f1faa35325d5cb43164241a45be8b67154a29a4512943b1666453c3b58769175601bc31e94dd0a824f1423c918a9757191c5d586d913b238f4a6e506996fa2d4496d94ee9c77164471d90692ab22da2834d44929b619748348797146624446219562a3ab0b5c1df5069a9b61974a2490690f2e28ccaac89cd139e271c4e88a1514b22a545958abd15de25147178c0712e6169c071880d0ba2406436482dd09ae51fa71dd4492a7e2d145b48b5315f21d9c19c91a28b231644ab88b2116862df45a892db272e16b440589db12a2368444b917719060cfcaa44591a74a164471d95508b23466497c85910abe19fc91891d4aae35124ab7d53f2a81536ea6d8b3aaadb0bc403f555b819e0694080554f8fae2f541ba4c3389fe169c619554b95de1d54579553d825a01da965cb11164e4d2ca7751f5a5963d3a692cfef0b912a4e1798372863f2cfc8258b4c85af0c7c412954f063e0b5c58d8b7115261c94692800715e13496549831f05ae3e843928b6f16e22c6c6928b6b27461d5c742955b160d34963668a9385ae2dbc5b88d2516360c7c5b0876715262bc46ee89d1165a25cca9e92d51b56191caa54a9385ae2dbc5b0876716e2))) (q (q (ReplayFast.packedGroup 6 0x4df4aba9556898f11a441283e5095251e426386810d461a9caba937d26e63ca478287250da2276c30685f711b201547bb820f0d9e55e4abe818300320c64069843b020955e657b8b0d066e55e2abec95d2af725d48b6899aaaf32bdc5868ac52aef0eac6d7557588d21a9c35188250db61b3490fd2a908e6487cab9c6d9289555be5b3914f1665131e41294792ad64df423483e52aa2209478287250da2183402a84c708e6127413982a0898f11a43689199292e52040988607098e0122a40c0a1013e060404c94810592157ca36556b904a1b6c366955788d251e4263944b243e060c23a847318da4502a3cc471104a0f3c234839d148630ac275820b17561b649be4c4182520f546208fae89932fec5b3431986321062263c4c9098e51e2aa4cc9b2a83048c3015519825e4642a6cc7f90fee4ebc3ae92faa8f34dc43224dd58bfa18045178dd4a8cf0fa41df4dfb9bf62dba9d2c72507be4eda95cd3750cba4ae28d4c645235218fa9bec8eb267e54649d293a326f94ee69dc8b44a6af1a8c3539356a31f120c8c75437900a15b490b53b996e22da459a956b16ed4ae66d594371659483e71788e69dcb36ac57e4e4b8a76485a6ead0550c8934562fe8a2f0c79310665083a09757011402383a088d3208c2348bab16922d4c5a5882529b12eae234882516a2483c59b452b8a561fe2234c82308d20f6c3ed8743086e0dd406a8ee5104a2eac4758b6116de50d43b38dd51af52eae7728469104a23ac1ed87db0e8610dc1ba80d51986083c5d5865d1af625044a38c071796321c619cb692686357a5d5c8251dca23ac170c2e116cd1ff622c8a8a88d3208c7728469104a4ca447594672346550432e87f5139a271c43f8c072a7a2be45b483570dc911a64118ee5104a23aca33865d0fb61d0c2348c330ffa2bc45b08b07066e1d9c5d547fda5721e5c4888d5f15de0cdc7cf44698cba16b41f6837d08e20f3c615839d0db24ee408382410a8e11a457c8b7116d228a45368aa90ece42ac28085030ffa2b846e3897712fe2f2c5fe8c3f1882273c806953f20c21ffc347842929791ff661584711a364fe40908e4b158e10743fe8d1488d31974346904b129e25446188c2f12de276c72a8c7310521fe47ba86c31abe20cc9068eb1061a11a2a33cee511d62dbc5b392db04f62cca772c823104a1b347729466a59751e44204ee5904a1f6c3a18ee507b610dc1ba86cd25960354aa0c65d1af625044a28c07139a1fd497a953d8d1a3ca2965cb6f25962d0a8d6c5410c853b9641186cd104a1f6c3a18ee52a7a12a459f8b450d1a2104120947908e246b2772cb7116d62dbca1a8ee4aa7b2094366953c9f833f04761553daa7a2ddc5be916d166954f62d693a30d1a202c4ed89d9128a25446178d051666197478893911af60d547cf553b890e346aa95c343106154665b08b67165645b45b148eb91d62cf2a82c6ab2a31519e59e94671685536e8be89a6a923420c8468375046e03dc03f547586763dc2730c7a923223984741533b85d60b2210cc5010e0501464258d2300a2086414747cb89fe29ba17fc2ff0f962e240df86c6a59b197c8ddc1e90d8546966088c312a5542562459094a2ef45dc84a915320d341a40c190fea12b060437c9094a2ef1224996848b003a4cea84ac09f0d56546483ac543290141a636c9504a0171aa476c85410f6a2e4c322919925f210443a84f7d98061c0c7ea850109bd00d601a896e9ecf53645a44f65a5722c32475d4db16891d0e3a188eb16f62d3c5b68b410b5a4b147138b3098870cfc7b348eb8e8623ac57a8c43169d349e08a900b175e27346bc4c43968220845bc865d0b5a2db46218b0b196e0f0c0838e01129e42542f74c4396822c7c621882116f219742d68b6d14ca2a84510833f11f226ac4a7896d130a25044e385cd01aa468c3fc8c011a021db420e8bb5253e2b7445f828b1b59310e5a085ad16da2d946938b0b08fa32dc1e1839d020e090485588210b5a2a845108b790cba1d9c62187f5068e0d144e689cf12a253f42f6868f2149349e410833f16ca2d04621d1a516f11d0e47583f10d02310c59e8b4b16362bc42d6882516de208c5b88d270e861b345b58f292746111a693cb1b160e3df49b54c4387e21a0483488251a4e310c58a4d27904a208c1f886811eca41d45be93971016276c4a88da122ee041c6938c0ea0eb2094a3a956e9ecb209441183f10d023d945a88b43144a2a945be9397161a16b44058c9f13b625446d091770bd6045c08a8501171a1c127b2c82307e220943408f6516a64f6ca6c8797237a2d243ab91d09ecb208c1f888250d023d9483a85ad259a1e5c713880b1efa2bf27b2d5411222536c58285ad1ec941a61f8868115ca2bac4118af90f2e202c4ed89d913be30bc4b9882512a225145748af720d219748dd54758d9a555c968526f8d9a54ea700cc31185e380447c52239bb236aa1a8c23506a123ae475953ca3ab0f4493748ebaa921a044758a5d167a28645a58b1b0b5a0ce44118b711ebe225c3ec896d13b22734620953f104a50cc8688b6e91d75524340834b104623ac5a98797101627646179491244523ae34088eb104a310ea04947491d7310c411882523aa23aa621c8230d022d143cb8c431015537ea6f8ac6aac3006400e9560aae3207c590556b8f1e2fdaab4c019003a) (ReplayFast.packedGroup 6 0x1c3436a85111e561eec04d88210e3a4ca4650826504da55e426585d90bba185c9dd925f16ca2de456e8b1f161654e457a4f2b8d561aa4795454590461a042a286470cda1b2c4b4d32912d22cc452d8b7892d31f744dc8c2f0fea18466da8b328a8b208c35486ab0dae1c3430891d91b2a529c00c899b0d964dcc8a98def0bc21d544b480d5278e00c491992951c6a151420e89af0ac22012796c7551e59184636b870d10461b54365937327a6026c30885e08e1b1b4c3864ef389b22eda5f5c48928d51c3636588231de6298c36a870d0c8e19b4733878d0f7256046ae91a903021b5cabf470d90463bcc531905d0c7a18fc5e7852903021c34733878d0f721b5c5f5899a8e1b1b5c38682bd103a15849594ef38d963bca838c439065e12b2725c39b100a392ca1b4ef3a0ba4dcc82e88230e5e09d435586a90dae1a048388d95294e39848a980192ad2266c49b89090b4e02546da87550fba191c4dc89bf136e27046f78c111c5e2e844b990cb1f7e1f548718031075a087c779507190461b5c244946f0daa026c0c19071290718442ed546fa40a19ac31b946ea0bb417436594830daa4ecaa41d05d0d521aac7fa86d70daa1b2ca82917d01363caa82ec6cb20b92fae8a98ca3231653045f5505d9042208caba8a631cce1ee46ae847720ba37bc5c886470302520a82ed575104611dc73387b91aba1e349948a632b0618fc0c086d72ad2007465190cb27624172ac1c4772aea208c73387b91aba298c3239205290606041754e5183da3942ac0d3292abb2cc4aae8b78a9071b5c00e9482aaff50c48c555758d9655d2abecb7316ca1d745bc5575904255d423b86d7265255e64118def0d561aa42f085db0c2e03bcabc8d95294e55a490390cb0b4e1e349d8907eaaf31b5404d557588ee51aaab9cb732aa336d4597554996ca36d45955515a3ca15148d4807b23295416335912e89e313c421f82e90831539640e81d70daa46a29a6c2cd269953866d58ae6a9b300541d254cfa766174c03754a78d521aac00e547990fe321aa25c6a90a82191436c94e498d31b64834950512d2432c0c18c68a84b03bc2ef4b818c1e445c07d83e129c2183c1f08b8100ae1fba4f3c9cd185e25444f38f36a7e728e48bf8750a6e745fc02b5071a7e617824c1c98315e131a63548c689beb37d46014be38b4e3d3c83887cc892f13fc12583af0222125c44147c397c6272a023c049008e026c38e86d30f850616322863d03520612866c823134d3cae40b920694c712248e549a781e23cac36b86d3134e06040ef93b4934f03c436586d31e561a0453186a3134e060c00c8319104a107499f943b29b2271c603880b1b064ae476d8cdf165d298e07886d30dae1b547958a6714c6060c866933b104a12648cc9372a76b027c99d4de79bce202a9bec76714b54cee99d841aa6e70b2405852dd96a62be458787bf158d4b063c88b2ea57340545b44d5d830635745e74f2b81e23cac05186d50dae1b4c04e8183179e19142af8825233219fc16481b5016148b615d84189e5703c4369922d1e56060c6aed5151ab94aa63c887550e6e53144064e139c262d8a916c0f1134f1b2c4d350f9980e41d65938d65165d3cae07886cb1e553f9600e801b00893d9e36a86d700893d96577833716093cae0788bcf134d3b6e3c88b3e9d3f0f4c74c49a78dae1b5482489a713662564a2a89749c2738ac5974d0787a6463a234c4691589310e29d856c985b1b3c368809a92931b3c368809c92873b6c4074517a99e2c02264cf671695131e19b8e1288d32afc4888abc87e31b4436784eb1a0d0d7e5878f65160d0c8612f8181292e1be404c425f813e028483a425d87d23c12078c82301e20974412937c84bb131c078846907e21a9c3518681104a4dcc19092b9282a0f94782872513b6183446c8055274a0d7c12f820f053e09747bb435fa7462d0c74f8b1284bf097cabc4321904a03c423484c707e21a9c35183cf064248b496086cf27850c861e78f050e4a18342fb8055222250943d494a681e320943668fe508d2131c1f886a70d461a042f188eb2552250c61686db28f203c44e580d5064219741af8dfb0ff21fd4a248427084a13243b38b68899319749de8f651886276c4ef85b1128a36844b989490ba23e8c7ba8559176a348c48d8fdd04a23b2c38387ab0a2e1412190cb6f16fa2b7c5869397276a4b72078c33104ea1b6c1a586810db2512c264865d06be1fe43fa841d0ea60dd41b980f104623cac03f84ad0a7a0c848eb44c996de2df45908a69161a2d9c5999397276a4ef4621914f1516276c3b5825110fe43e4264547988d2131c1f886a30c1a51e2616c6cd104a3f9426383f10d0230b48e2caf1238a2be2616c8eb185a19741af8dfb1c0e51221afc9c713a2301c4b993bd06bd30b65b78b7d16422d9c59993b5185951e636c84ef0db655227f2c82508d2131c1f886a70d460f3c36692a908f2290c7f29572a59701ec03c878aa43f4b7c3fa44c7a43e209426394792aa21a0495cd3731e52276c4ee89df1b4238bc4b9937525624ae459e92cb167d55ae50e8a61153a2edaaabca1514b22a545db5551904a11a4a3c95512332487c9be86d10d9e01140c194970c8a11cc2af82c9243202c2022c049008a181a90fc8250d9a11a4ab586a30d4e1b6c90f44c7904a131c21b8cb325d2)) (q (ReplayFast.packedGroup 6 0x2dbc5788ddd0e271d9c2a6c6cd16c1103e04d94830bc1031e3ee89b7187e26fc5eb892909fe3a241008d050a3a2e6406381170aee54220a8c25106d9034606882cd104605445988b7316da20845bc85a70f1e1d5c73e89a110aa3c6c294863d0c8e36ea0a8c0d1059a054432392050cd619b4207854d0b1a18ee99487dd137226fc6178e2f0fea2dbc5998a0b16e9163611b86d10d9e4ddc022454d881e054490282cf0cda191c06882cd0a9a54bc30593bb0b19184619989908b1b2dbc5128aa514d22ccc5ba8af716422b1468683b9137226fc4e08c991c5e2f5c4b98d2b0b4e1e3c6da8ffb1b4e37445d886c9176a0bf427e81c1171115360a8866d081e191c06884771d66525c3c6858d0a9a51da2c6cb3316ea169c7968b670a9b1b443678044881f103c0a8866b0cda0b3490286472672388c994823726ee1532207c1510cda0b342078647134a4ce470f9392881f0b3406881510cda11dca4b8647081e1536368895c881f4ca43ee89b9137e30bc5eb87f527110cbe5b58db116c105460a882cd01a218f4517863f065e3454303860b03aa464482a858d2a610cbe0a880d10c7e18f416688231042103c2a684cb0bb24f442ae95310bba185c197923115350cbe4d2832f25cd153616680d10c7a18fc0a88821081e5404764925e881f11dc5e7817b03025234397801b0a7225820d1c40f174e20120a8c2cd01a218f4517863f0146027c4e4847f02a23454303860b1d6641548c4831b2a02055673f906a82a3034431e80a31392027ca8080d10146357461680d10c7a028c4e488231bde0b3441087dd137e2f5c9c489b9185e18fc6ae847f013e17842ed8c5702aa054483894a10e5e51840d1454581f60dea0d1c01b05824cb420940d190461a9416686810346034432392050cd619b436787130a8a184438993bb0da248c411b8dcd0e5d15160688637240a1aa42a2932d28d1151616686a50d52068c06886cf0cda1aac3978beb00310cbe4c18d971d6e1f743c789bf169a2cbc7d289290a99034635288230346151431d85d90bba185c94b816309d2139c16684cb10421c4c35586a9105e05e4068801900fe1bcc378847f26d20cbc4d289e3102e0bda75bcd970fba4c444dc89bf185e2f5c7878b4d18062cba6cbcd9716d5205e23f8713102e0c8c25284a10482055c1cf804b25ce3adc5978fa50fba0fe42934eb79b2e1f74725c78f18ed365e5788b6f075a4f8a4f1c9a5054a0c5c1d28e73203e260e9888423130525a6578842316dd2576367872e8a8b068c35282cd0a8a18ec7fa84e722fa20be368872f933600944ba895d261a26ba389cb7316f21d5c389463b8346178435288230bb6185c07782cd0da218ec3978d948c771a94411863a8e5f1aac35486a5294e45ec4b492508c7717842ed861701de30b22a2c1a31e461a94166882310361b442a284cb1fea139c8be899b004a25d4417895c8a8b17842ed861701f203bc1cd8e4b286e026c31d933a83471a0441185451d6e1aac35282cd1046068c26592970e5e365c4f1939f1e31068e75b8823059a1a946f7882126524e343ee89a5137226fc6178bd703464e2275bc8230d02151441182cd1f521a949038eb70996130c36e82c108261074410931128ae1f74a2689b89d6f0b3490388231f523c8c3528def0bc2176c06a861724da055407c839f10424ca43c1871325ce1f744dc89bf19322f5c9848337075a0d9c94a820f083a3adca858414a40f1aac35494a700361b727d4c6ab0d521a949d68489265a36548bd9251003225a6a2895688e5f4ca438987dd137226fc6088bd725c91c4e5988b4f16e63c4c5b642cd8da61b2c166470d96ce2bdc87e8ade8a2305fc8d442cd8a2219b44119329059a191c38945118e1a1444352863d147254047d48f66859b1c3428882cd0d4a3acc9a686d5276654449ec8647240e4812386c5110d4a1c343dc8d5d1ecd1c363528e66859b208c38686470cda4ca439787130cda208c28886a525661e0c90286471d66120424c849b093a493428785fd0baa1b5c1ba82cc8e5f208c386866d0a221a9499486471cce1c4e3c6872e8e1b1444352863d0c7e28e438689690e2650149a749698d4a497a386c6a50c7e18f45318bcf03025234022801b0f72399a288c6d30d96208c919866d0c8e14443c6866fab024ca44b44511a46619b490286470cde14443869206a69b0284a725207903a208c3c192b30902126424d849d0daa481c9e9934d0dae02729a6c01f13ae4d329e9c7830dae4afc166c2cd05ee083c9e994c196ca358c5bc53d3a5764eee70f93189ad71b5436b80988cdf1b2c337472f8e5e1f74aae46f58dea015a337c8232466191c33693290cde1e34ac089698fba1cbe4dc89bf185e38bc3fa8d3d166519be4118511246619b4959870d0c8e25a4994866b0b564814167866f0e5e09d440e84811ad615bc9dd852927a61f745328aa116622d3c5b98b792b021a3c3ca946f8fea217c4e788c71c5e0cb468b53d3a65226e44df84a7185e38bc3fa8aa514d22d445998b750d1e169c3ca9520a77719ac3378d6b0e1e1652959c47f239548ce288863d147214a4411870d1bde2084919878d24bf544440e5233a652129c3ee8b3116f22c7c57a85a720bb108c7504f2b9a7a2caa288c8230d021b2c28885458c8e19b44b445118a8a208c35486ab0dae) (q (ReplayFast.packedGroup 6 0x15040c28ed9013a19ac2ea86cd09364d444eb47498cda4bcc2034593804a208c06880c7069a0b3431a895d114e25a40bf81b90fba26e460885930e9226443b386e3105e38e24bac6471bdd1d26366897482ff031c06895310db61b6404c874902fe19124bac7dd137e24a4a0d87dd138225cc4df8bd7125238bc4dc8c2f12ea3ba464a85a71af225ec5a487670f9a53f43cc885e92f7169c77484ff0a3a132c6f786471b5638e43458b0510be1e6c129870892eb1f744df8bd7125238bc4dc8c110696291458a8983232e2c6457d84ff0d16345ca7e86e50e0e218c16c88a12381164e41182cd01a2031c01288a70d9a2d8471c86470b2525a6928956922f613fc2d387dd137226fc61789290a3a132ca80864712ea1fd2453c82301a2031c012834d059a229c4ae863516de462c5128aa514d22ccc5a881b90b4e13fc3ee89bf138224a45eb896912e650ac292878d0f321e6c265953110c6217c6f78b0d109e191c90286cd0d920b3c5b38fe71106348c0f4804e914f19b4366859380de4ecc6f7434d804a031c06891fb00fa10fc23b8fb885731b6ca2540258c6a031c06882cd004a208415c952f0c16164c3c687b522820d343ee89b9137e30bc64c8e2f17ae229c4d2864712f62b9c7038b10934b01bc31f84ef03aa1c024bdc0d10f1a0b34063952f0c1624d436694cf11ba191c51949358b4e1f343669196914f06e457b8a25154a29a45998b21158a0ee469587130d9a2d9a389c5a705ba369c89b8fd50e060bf469184fd10bd0d3649a812f069a229a2c9c2b9059a0094063952f0c16015441082d70c6a0344a988eb30902127424d91410fba2e546368541137226fc323859323ce30bc49486cd003e13d413982a124f628cc8cf42b9804a208416680d112f61e3438987dd137226fc6178969134a1f744df8bd70f1a17044f187dd137e24a4a0d87dd137230bc68089bf17ae24a471785a7192a1f343b3876d0d9a2d2457784ff04320ae428e49e38f1a27166018b1492d32f5c5998c0316a11c4e16680d1004a20844bd878d165a2c6c5b789690b4e1c4c750497b804a257441080c70c6a03443ee89b9185e549c8ec918b219637744bac6cd2961257606380d1059a2e542a081850cd6144c2d5897a926b2bc458d8b6f12d22c1c1d687131e15009631a80c701a20b348fd877d08ee10e419094971d7e512c634917b003a3984ab483ad1cce450401287e10f1a13fc49a477d8cda1df476a484d8d1e217a397c0d10f6e11fc7594635818e0344207c7b72a6d101e33693d900de1b349d940c79046031c59885a7059a2db40688d9520d22c7c3528b4f09fe0be44108b791542299451086810b821cbc28e840f09962bd46f78647240a18d42038a5a8e5f24944918929185e30fc5cc89711af217c43cc89c50d8d103e19c95550b4e09e4331866109fe147429282b9139a271c4e88951173225cc2f8879912b90ae66008ddd10ae1d9c48984e2818f1a9416686ab0d521a0439787dd137e26dc4948bd7187e103ca0d80c7294e0064ab4801b232249446018909196e13fc7448d0504021e6474185b9022e5422063c6a50e5e1f7420789b9185e304434080d105f220844b080c70572191c90286350fea101e3a98f4485731a9406888231bde132c26186db12ea03d42ee861707b20ddc366820f0dce2caa063c6810d4a208c39782f901a241a441089610f6e103c3ee89bf125226e461782cd1306031c6f78647240a18d43fa82b90ea61d42063c9610fba26fc494941b138225cc4db8ba11372234c61787310996130c0638a0d14a23ecc68085a7180235e4363851d0a4e2ed445c81e309f213f4025884d171231340df81bb1572013c20380fb07b209d415981570fda07cca5f40c78fba26fc494941b18363a240638107196e4f7a4c1cb1509fe169c6da851d105f191c2658dee881f1a9439787dd138225cc4db8c3f137e2f5c4dc8c2f0d561aa434080d1105e208420794a723b20064ab4801b24a2432c8c58fb31a0224dc48480391d12341410089831805103e06882f90d4a1cbc41788210d021f744dc8c2f12c2103c4d2cae7162237743b389918d9a2caa207c6810d4a1cbc068882f10420be44b082cd0fba26fc494941b137230bc4c889a5081e191c3668a32934b1f744df8929283625844c889c112e626e44698c2f099626945068a5115d63ecc68085a718021b1c28e8bb509fa2e240df81bb262926963ee89bf1252506c4c889c112e626dc5eb8e2f137230bc60d84ff1732147438387c71349103e06886a50db2208c36d840e934b1fdc7d98d01084a169c68b852504fe2eca4c8c7dd138225cc4db8c3f137e2f5c4dc8c2f1402291458a8ae51f6613fc7448b991a0a080487189838b4e1e642dc86c717fe06f4a5e49618fba27044b989bf17ae24a45348b3316a2300c27f8e8921c6169c3cc852512bb1b1c0de813d1c3520be35586a90d4a1a048348477294e0064ab4801b24a2432c7308039276213fc74487e30222169c08b89b713822e644b987990f36205e8718f8e8e5f208c35282cd0d561aa434080d10e62201c50c8a99165a2d2c8bd8db50b4e0be483486470fba208458d89b9137e26dc4e08c8b16de30bc4698e2f125230fc4b98e550cc230046bc86c713321cbc6f784cb0a3a13ec7e687af037e06f40dd87cd0bda1fcc3eb84048e5f) (ReplayFast.packedGroup 6 0x2324826889f04411a96347813f1712245ca3f893d0d760b747f64215898a466a044c0250d4a1aa435589612ac2529c92880190036022407886cb22a620848c592991ad255a2044c6ab0d52258400d94a700321a9492880252ac21a046ca8a331042462c94c82151d0639848ec93c308fa432c9d88088842b45ec01295610036006449b8909007216b43ee8db5137226fc4db89c1180a30c45eb8c3f12e600240bf8d7b201a30e46c490a10d86045c28181951c360854a208f70842b04542818501022e2e343ee89bf17ae26e461885ad1eba08543cd8704946725846ca80250d521aac00d94a700321b4c410918b2532275600c801b2861269601e8e6292c3269483486a5004a20845f48743181a26944ea90690d4a00945f4874305f21a045198681134a0094352882117d241a43a182f912c22dba606d3db16a238e47244b9985f22e64519c7dd0ae719742d689b9136e27046458c31187e25cc72a8d7b1872403451e86c10d8615cc5194b9996422c3419f904293ab269483486a5004a2fa43a1882108fe0be4340861b14122a245268b37167a2d0c58987dd02a226e44df89b719162bfc61788d317ae30fc72a8d79110e2e64281885f181a17b41b689d515d249243668ad11676084c70249d5804a41a45898b431bba1d9c4ea4c0d820e070c0e48cb7262a2ba25ccca4d141217ac2f8836d020e1c1c888824515a1054619f87dd137226dc4e08c8b185e2e8461f89731caa30046bc8b990a06217c08b845d0bda05441ca4be98da626925ccc5f11e6e045c8728f3d21212696411847f0d4a1a040128b99134a2db4410897b96e62de45a08b4f229230bc4bd49a5804a1a945f48b4d0fba26e4617882113492fa65cc802508fe0be43408be910422fac5308b6b275e1f744dc89b7138230c461f89731af6403461c86c30276140c0de928697d71f744dc89bf136e27045eb8c3f12e6403461c8f751323041c6188c73185e16b48a48b6f1762264412083a493232dbc4c88b0c97d3009430d8a0915122cfc59e878f1306140c280882116861f743ab89b9137e322c61788551c5e39547078f0f0e6e507433082db10a52f7e27f898297372d3470f89a4973320843408b9917d22e6441080250d022e6c3ee4b9990422e64012847f05f21a045a08b3f16262d0c3ab8a4d15122824592947b0fba26e44df89c1185e38bc4b98c011e1e377468b87cd0d8e107457483250f26078c2568c4d07b22ada5ccc8210d022e645ef8be996e62de43ab865d0fea27444b9908a97bf1f745cc802510421a045cdcb9b275e55ca5cdc9b9185e45244dc8c11166640b43658b6697330fb4012882108fe0be43408b41167e12a45a18ad10fba26e46178f0f083a383c3308c8b1caa27044b989b7174226fc7178757149a2a245048b2528f6345c36387cd064a0cac0f18793181a10b42568c4d10be2adc0de81bf079a34c457f4a33837a04ec70d49e3a8660cba4ebca89167e2d0c59d87dd1d8e26e24e2c7dd2a3a26da4d2d3db1c1e2d42073c5ad0fba26dc61f85ed022a045c6c48a3d18722e24431886d07fe039c283800919c1264645f952d1761260e5cc8b9a842b140408b8115297a42943b582151ae9034663d818301a125ee3c785ad1c8a14042818aa11442253c4c2900d1762041c1208bd9074a2c2a31bcbbb0c6e2f7a3a4c7490c8925a6245881c84d3123413483a492bb37cc3834935814215048cd426384c631fa453d3d723862aba417cb751e362dba3bec27305351d262c484c52351101e76484068e831cdc5f4932a8e5f1d5c4e789951e3518d60f38f3c8b27167c166d05b17e2454215ccb2129a62bda0bfc5570aa21b02068c6d50dae026a063c78f17621f3c16c91c0804b0344366817f0372208c0128b310b4e0b345b682b9163e2a845328a21018e03443988b650b26191c902866d059e2de43b38b8729821fd46dd84d9138e27443c687990f3616144b9953117122c2c45d8bb50d920cfc7fc8427031a10222c9c2cd104600945b68b6502fe028459885a705722c7c06380d100de18f44d293b3169e37bc27f8af50672164c3c687411a66300c3b3898513162de464c892b2206201428e80d5083a38ea2c9c0c70c7e101e0eb881c82ff0344366802510460ae458f80c701a22d940bf80a3172a1ed42a0895d0cda19143a48eb316f2058c57a84590ece49e20bfc2cd104600945b68b651662169c15c8b1f018e2a8451080d119461edc3978b4f09fe101c0bf8b792a62191c3b38b0b170e37d452d87f5067e133c3cc868f139a46846d085b92a110ae601280c701a2208c8fd906905721df42c6d09519450d364e28b10830b2bc458d92ef16c105fe03793b32a01009606380d1059a18d4012834d0b2654bc36d860b0b1a1f744df8bd7030a1d2405089a502fe191c9028273105e1e3436688a71c722caa453c7dd137230bc3fc89bf125238bc02a85c1126a109c3fa82cf13c238e43b68a15157a215ca6585a7122649ac56b482f89023aca3a4c0d1018e0b34a979141172a3b642ea8499268d061606880c7059a1b6c3a4952f0c1601540c280a1134a05fc9028b0d04e65494a658eb315be1e346d6418581a2031c16686db0e9254bc0c2918a8b1b034406382cd0db61d245b7882f0142269432392050cd638e42c68b60905f034406382cd0db654bc8bd8185972a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x31c19081551db21b3401295612316451c8bb42218f6a0882197c1810df202643a588b6844315045c98e7910020afc3a840c7804a022441080c716822de432e82210e862c7c3378b79169e2dcc3ab8b0b067e468a110c0c71042009430d847704422db45bc8b73169e2d042b98757229253f44e742219042022423b80c716f22dcc5a780251682055440e87b90eae328c606818116162e4457a83372345031e01288210442031c5cd832f0fba009430d893d137230c46179339147a4ebc78893191af610741e190fa865f031c110808908fa20747648821292e0cbc012861b127a15243ee8089103a09043c68c768a93387c519432f88fa152477d40c7804a20845cd8221018e2084012861b065d2716584833f1639205661386d104e50cbe49e89c50b5a258495689911611031e41080251736009441082210c36022463480c708ee525c0aa832f102a10dc5c8841302f64bb41178237059120563ee865d0b5a26e4617914927222c241d6833722750cbe32e85ad26521f7440a89b9137e26dc6088c31185e30fc6bd9149065e1ffc3528b0916c6066c42994fd190e137416f956a818f29a45ba80c716dd31a649e8b368cdf54c43c686cb0cdd30361be8c0d1cc10ae658083ad15d5088615c822110421b2c63449d5803a2752634d3291a310ae6110808910422dd415c95310f1a1b2c5998bf716cd303623e8181181a4cec1358e7e857320841108b510b5a0ae46348b0d13222c821b8c8571a4620c41b88115206531a604481551cce10dc3dc8c0d23150ae658685ad15ee0eb43f089b7057202240aa84771cce525c3dc8d6b23150886044802510422cdc63495310f1a1b2c1104c69804a2d0c59f80890eae29345448a0902aa2bfc6348d2d16260cfc426856f0f72207422c8e210cc2198ca3d87dd137226fc4db8c2f1c5e2e846008d790f9a1f543ca8bb310be0ec485c484d804a2d0c59f808902aa5584240881d109a35a63658b3a909b1e344264d2d811205540128e67086e1ee4606956098d31d5c57494b30fc2444c5898a4d1512282423b84a9103a2b443c687b90eae55840dc927c985b03b49c74c1b8dae272a606c18109161052063c7dd137230bc8a480c71619278e17482c8917f08d41ee83728d4b140c4f140c78fba26fc717878f13c216b44db8c3f17ae22fc10c8bb1020626e46188c7310a6094c5ec8b89201a227c3528755012a46940634beb82f60e6a5f4c7951f012e663ad832b0f9d0dc642f8baf022a0dc24f1c68b1871264619f903492f7010401e8d8b14a11bae2448b1c8d53136c670440f89ae2eda18acb3109b62d92110cb41167e51ec7968b3a842b558400e801b2ad2454c5fb899a82ab00940aa86a901e10556044802502aa208423f91cb103a1edc9aa41558112103c04480a302aa009411088211736027c9599537231a462418a9275239e0854051951504d2026a10ac025042a18642fe4315804a05544108089256625841108b9b2a6e0c54051809f23121e3416b861b1322278c3ee89bf17ae25ec375870109ea1c0a4bdcc2d1042009404481552a6e1e3495989610c3625ec4c849e396de50d45198b071b2e38e44e68b611916309c3f083b115b126465048a89167a2d0c59f87dd0eae26e44df8c2f10aa38bc5eb8d790fea3c6c3e68dd1125e198425b85710a6525865898b21255a2c72355cb13163238ac5884489962240b458c4155904212248348221013e028c0128b9b1d66462418d8155104202242448025044241a43558b9b1d661e34a4b8961185a25ee3ee89bf1c5e4ca43e685a72ade4de4a3b496195fe12a489c8ad0909b13cc66d46ab811220840128a6320d2213459e422185f2009430d85e310421aa41108b6d0e8641a4244857396f22dcc5a08aa114ca178c4bd8d2d22921d5c345868f139e04fc4ca893922a23c6a110c2210d9a009404488210d522584110861b0d56264436f82f9014654dc3c6918d13c6178c3ee89b9137e30c46178e2f147a509c58e8d010ae61a846008be8947b30bc8a449e396ea2a945128a6902061f744df8beb1c5e2f5c34582190d492646366884d9466273464592f08d572d0c5898b3d149a2a2450482f90d561f743db89b9266e30bc57f8d7902a21a2c4264221932216b4354808912c2009441082f90fba26e44db8c31185e30fc6398a3d04421edc99b83f50cba451c58c8a95160a40c45cc88530d16217a1fac5e3138908863ee89b9185e37ec42a85ad265223e4110932b0fea4ebca0492fb0f1e0fd45f6422185f208845ba4991804a1aa44108b430112186c20786aa92c3009441086a920d212244b089e30dbe0be43ee89b9186230bc4c893af16ea1fd43fc85730eda1dbc88e8be98d1e1a2cab549918fba26e46178a330b5a1f744db8c3f137e2f5c45f878f0206374410c85ad0fba26dc61f8a3d137230c463989bf17ae38bc4f086a5132217b2519cb6f22922daa4f1c2f90fba26e461789e304422dd48a38b6284431f744dc8c3118e626fc5eb8c2f0f1e2ec48a4822116cd278e4f18b6e92c3208483486a9004a186c49ec6ab1685214e347914a8d572cfc59e8a8914121f743ab878f137226fc61788551c5e2f5c7078f111e361f3c3e682190cc2198c16d857110a51aa604492b284431f744df8e2f13c226e46188c11012a1d546a381f50f9e09dc16c832d1766) (ReplayFast.packedGroup 6 0xb8499a40e78d021f744dc89b7138230446188c07187e25cc7ba8115282a360c21e8b3f16122d8c5a6831f226616b46c4811727d6124c57983d91dfa33a435c80d50ade33842e684db0cbe039a249c5ad13ea28741d6904d09261dac5da956b112241ca249caab2ad6087c6b9411594da2c3c5bb8b69168a40f45a99335012a4034a6f820f022a124c57c905913222c8a249d04d0925127e340849f0bca1a0424f85890d461a9c2c685890cda1f7c4df89b7138238bc4948c07174225cca0a8d8322662f9c0a8875308e62aac068866d17ce1d4c54e8a610bc6170437f861b15e60cdc2f38ac122622e244318091121a0ffc4678b2f1f4a55cc36387d50b7e07a419680690cd1179e94090488b1316242f2cdc3161116262c4858d87660eb45ce94151b062b049d08af28b1319b43ef89b9136e27046088c0712e650546c18be716c62d343a98aab1d0e360c2c48aa329dd1626899861714c204e483a8fa5102d127e3368681004a2c3c5bb8b6907ea122e35386a324c20be4240935b07664a3c56344818eaa00945548a6d14521f7c71f8d73137e27042658e2f12e653bc59a860b0b4e136456386c71e5a1f540f481e70f260b645db43f5804a2c3c33687dd1372304469b84cb22060fd49ad83b301f62b1a1facb53136e30fc4dc8c111a6e27044b984cb174226fc71783f51bde2be21facd37001205fc3aa8b0f0b821ef419b8f4f07ea3cb43e785a71de223421fac17f161e2aa451488e1166a169c8718bb30fa90cbe0258526862b2ddca0b8b7285c32d144b38b6884e70c545a0425f8f6e4cda115c8c1056105564d087d482a3007400c801b1335053e3b68d1c82470cfc8d040c7a8f636ea012c8230049022644c85ee804b031c0448025104205440aa8123029e09cc651825f04550af61d5852a84e7009476c87b50a8231b45ca893502f2466433f93ef23ad097e091814f02aa328c12f8151018e02242c6425f82a2048c06380891da6143ca4e4151824600945a0882116f2053c0638b7302a2479c294825f16da1cbc8a4425f8112031c31d8151818e054409180251042143c9aa422b89161c020a8c0c7011205540918ca305c23acc3c68b73004a2d044108b790cba4a44598414f82460554044882104be20840918089004a399c0a787b926a9053e0448e6702aa05420a6c1812351048e1978089018e0fd44bc8eb308fa179c36680251042022406383f5065e25e4240896105ae09cc8f3853f0a7217f438085e71d66127424d84590bca053c091814d057a4904957849f04560a8a24fd30725ee33444dc44818d96179a139c32f1042179c04480c707ea25e4759849d093e126c22c80250142055427a85890a1e554c4b085e5233618f432291e5003e191c98f82730902055c0218c27255e1f744dc89bf185e33445eb949b1465179e04480c707ea0cbc4bc8eb3104200942f38541172a466497c91d68bcf031c197802510424ca42f391e70a5219bc3ee89b9185e21546fd882f28ee3c6c9d7466f818e02242f3863a8ccb2d0c71c8b3a8c7717f438080250c32048c7b345e790420fd406380890b12143c31e86470c750cbe19783f50112208423b9497129112065a18e21167d0cbe41083f5004a402c41080c7004a186c23b8eb3065e275a1fac0c707ea2084044815504424254240858d8b1a179601286192a5d1636093870109df1b642774577a3262d82240c08902aa031c1fa822109023b4a1fac0c70112055411082e11d660fd43e0457386fa1c6a245d4930bf90fd63658089018e055411082e110422134759832f8f1a4ca43ee89b9137e30bc71783ef0f9a4524875432196322c84a048e3885c3076c0eb87490e01088600c8fe482a31f04063808902aa35741108eb3004a05440c091a90c7e008c8cc94808443122c996801d008905468c88bef0e01031e01280c704420544369874282a3031c0a88ed908fa0544063808902aa088476c8459004a208419082d7093a0b8459b93db16a22c545a58b01067e2e948aa8e3915a62bac40a8b4885c3031c36680c7044220840a88ed909360b843ee89b9185e0fd42d6832f0cba38e47038e0115dd0fd60128b3b1c72191c5ca42e1804a0fd20a8c0c70d9a0542127cc010cca40c20a8c8210442031c012815501120544369847d103a1e342b987dd1372304461789bf1c5e2f5c6fd857712f627044b989b7187e30c410c8c73065e1a94170865d21b234048f787f90fea1094a588559176a348c0dc8b890e0a093c949457794122a245268b431626558459d8d0103721c147ea8c010ece321c65a8ddd2022495a0a8c025104205442b9d3db16a238e45a4415186420094410815504421f744dc8c2f1bf627044b989b7187e2e844df8bd7186205444bd8c730d4a0cbc2b9951b0cba43643fc8d01037247bc3fa84250ab22ed45c48e39160a0a2ca20833f2542094c10c8d27072915ce012822110420fd22a4c79b27d90cbe5909147163105460aa802514122a245268b3716862c4c57f9561167a0cfc0dc87dd137226fc4db89c1185e23e45eb8ba1187e25cc680832f0e0e179c2f2839508b60542197c5b90b6e094c1288b8d06da4294345909b111e1c0c0f585770d8d0c8636980c68443031c0aa80890642088412fc58d0a821b6c32281830db226b2110c2211946097c245832f12d10c8623b88210112)) (q (ReplayFast.packedGroup 6 0x277c4a88e2f12e60b747ea87cd21c61b0449a94b1107641e44b18668842b006c00c801d0d9625642d3804924a224dc48480390b5a136c7ce893f004a498434681251c4a202c4ed89dd13be251449389511c5e25cc7ae8ffd126a412a024cc9b0fce55a400d801d0032280c4d9804922f603c47b985af0c9220948c58e092af61b348a940498032006c00e8a0300921ea402386cb0e3a1ec43c682149937007400c801b193518ae4e089730d821b0c4dc88f317121694143890b1eda14d43154ea98b6e23e2022c01d0036006440788330d0201149284e89803a00649e14e838bfa180c35386a320aa0c648c84e798bbe399e2b38e709cc72d1432e8b7c88df2fcc2378b5c98c71d6c6314e4981c21732722c3db20de314413587c29abb20946ae4e41a4ca493a71dcb3909b62d7440b8b869c531f5c1dc83649c2338443ee4e2381aa03ec2e68b448bb30f4c782452196be14842ec94ee9c0314bc3d1873697bb1f8c5ee80b49bf71b64a6d4dcd952200945544d97801a02f488390090af614d26cac68d0d06362e5878025160535ae73885df09d219f24b4c9690f953576307816117024a1488b8d558ace19f2696cd6121c1349e15684029a3b2df43438b5c9a334b849918c7099a33cbc5be4a3b94762d423e1c9cb019a1f0a636cc4f0c7e190c2fb858b0e8531a64938ffc97df40f4012863b97de18ec59b475d96aa2d743ae8b58984f293c5a34c0da2d2173c5f9cb3309b62d9a5f7c63b1d512f664eb8bf3014247825dbcb7d272e202a5cdc58105b92e560c8920c97271a1c5814aab935a478253bc6471ea528f63438b5694674afc03f49f79b562c424ebc609204a2fd24d6c0a103ba2fcc83340ff8bbe03fc066802113372fd4a11860292f7183ca1249798ed229da4b4c923187e01d24b3c23700fd259610e947889fb1704307908919d913e627c84fd171525864128b7c927b193c8dd49358b4e438c36381bd1c3607ac4488bb50ed60c9c3ea490d8dca1f3c65a82d904ee495a468d0f31681213659d864916a9205e7848b5d0c922d0a40ac495020e32da3e0d2b92ac51d0e0ee86b28e5f04fc49085ad201a17ac731800d0a0d1c6e5a2903d0b9d0a7e150829f066608fa380cb4121e618ec2e646b981da1eca359c6b3004a1ae2352c2311eed1a2e35685fc8cff2db45d88b728cdf1d9c8c24093804a024a2c4c63b0b12173231dc5af0b5a2d1a31bd52300fd179e1328331054117963ee8b788b1b3c243fc45899e1219245ae44d1a4624a3403f44a789922d4a24fc7531ae906be1dc833d1ef102fe05f819b1751058607e83e10c1e06bc0b0449396a63d24714448b8b5e2d7a240c375211a03f4179807e84af07d417e82d904ad0fd60128b16861f16d4187431f8cda1a1c58b40e781ce00945be8b750f222d9c9948a690c361f74a948f2d137226dc2b88c1110aa301c98987391b0620348a8830513ed039e068866d0c7a14a401280e7161e2c2458287912a51039e06880e7063e1f744df89b71c5e301c240868d169a19b431e863f147253bc881860b019e237422688050ea60fd2240d4150cda2f9c3a98bcf07eb0fbc82493a2863f039c0688dc30f2219b431e8529147253bc18f92d70c16237455e844d07661f944028753094d0c7e3aa84d081cf03440128b690fba26e460893350996039c0128b770eaa1f744df8e2f00e219b431f9103019e025459a85a71e5a1f54a87879505b22dc47b38aa914da2d4c6f7868f15f2217c87e8cba81cf00945b487dd1372304499a89c112e605fc59a80250fba27044b989bf1c5e2ddc04a8755155228a42e0861b1b6a169c24586c70faa1e540cc82d907ea2ecc1d8848081a303445bc80e7168200945bd868116e6360c4ef897313ba38bc4ec88d313b623643c88b0b16622dec5508a210b4e36ac36387cd05ba191c32f87531fda20145f38891083a113458f8af51d26131c0dd81ea81cf1a045b985c1004a2dec6c189df12e6277471787911542288430d90df01ce1b0208ac1bf037a0e3a068c0d1063e0452245c5a71b56039e3e686c70332039a18fc681062b1b2c72041158d0204540128b7116ee2c3c3ee89bf138238bc5eb89730f4a00945878b7716e2543c89c8aa914522cd46da85a71b4e3fec36382dd03322eca08ac6cb01a1039e3ac875b12c903460688b73004a2dec5b286811b0627645858a651442186c0738b4122ea1e446c189d910aa2fb486d89dd1c5e276c43f87550f9a3aec372859f09aa45440fb8f5881cf2d945b9802516f61a0430d85c10f22360c4ec885521b6277471787550f9a167c2d382cd1d75034634080250c3603445be8b7509262d9a068c0d101ce1a0472080252771039ea51866d0b821a040128b71161e2ddc5b4848b2a1e2da45548a6d14522d4c3ee8983137226fc4db85030a0230447178bd7187e4cd43828ecb1efa2f64487836d0bd9034624f8681022a03446e18b6281a3045401286ff01ce1a8c35386810c360c7c249831502a211cc06844938f22360c75d87551f6e276c4ec89dd223221fc42a8e2f0dca436c5f687cd05020b642b8915105f653ca18fc115004a1bfc07386a30d4e1a046e18b3f062a054457987dd087a11cc4dc89bf138218dc6088e2f12e60be454e8a1d165e3e94ab984db1fb6197c6aa86e90faa3fdc16c8bb2822b00943ee89b91822) (ReplayFast.packedGroup 6 0x274e5db8b6e8b1325444a2863b0b124f723f5cb45167251ec84c40b381661faa0d6c1ad03e10b1616284188f5b1eb4230880c91a31934426c9d31dc11e1e563879115810bce179823a8e031a1c59a46b996d21a1c5aa45619cea285214ace3b1651040623a841281a311d400c409b87ae026c36a86d70d7233a204dc8250ad20f5c04d861901a23904080801f004233a438793cc820311341eb810106e608a478a4101889a0f5c09881db03a212b414a837281a30344927925529ba033474d40d1904220942b4844d07ae03441ba80d52ab60402068c09b104a0f5c65f872105e620043f880d10c7a1b4c69c40d18da60342080c10115862c2c5a7870116b62f0c18741018c763d242b087dd137226dc6188c07187e203c22c8c7b25d64f0422f85cd0c922c0a04dc09b0da611341eb8a5f1002208441285690ea633a41b986cb01aa556c10782f30daa41dc69c9333278e49a478686810202276c43f894519161e1c4688b5b22422d023c3c6e5270904063e0941516f62b1c58783b31ae5026e369809b089a0f5c36581008ac32b1c5878b53168a0ecc0888fd082032a4c3c3409b80fa026c051877b0dae0b243bf856100f615a4412880110420f5c3a98ce902020334934884c813715a43bf877b0ac201f441088010ea6026c41283d700aa46dc2f382c9109b113467483732ab6083c20c93c71e922a1c6ba884d2a9115a61eb809d0ad215ac0af8ba5089a0dcc1148c378daa02625d2c6cb0da61e0a519c3d70e464f1204dd25b24a9026604c809a813b0f5c79c92311465026e04e809b00312a1e5bd8ac316b62c2c58f8b4f0d2e16d476e8e7694830154151417582ea190a51bc19f27cd28b65a0865316b5280e0128b4693df0b9c19a49d5878e3eba4d9c33f0f9a1f3c2ce8ef1254204345c449b18d0e1e144aa8eae935f085c005802706c6066c8544963918a271a4acd20529ed255e01e803f19ca29024aac80b061a203a49fc723000d24de2d3864d1b7524d65878a07160124262b485da8fcf136c55a47b187920dd20a8c44302a11ea622c8fae82a3486c8764125980e231486240459b56334c5e34039961240b458240318ece3b8200ecb2b0eaa2cba00dceeb1675006600d801d003200e44d780311042498201cc03922f6007401892610032006c01286d3008e328c51b89d48063011c651812523161f744dc8c11006242c402287a902a222948a980390d9645ea022c04719461f744db8c07007245ec02287b08f67126c43440458032432c00d801d08b2011421b83ed008e328c092918b0fba26e46178c11007245ec49b89090d964124369895908260b246a88db1059e067c7df842c808b00c4858801d003600644aa804508b2394c22f90cb287e26c2022c04719461f744db8c0700891ec6406880f0f1a1a04926868d24a108861b3836303360b8c5164125824a00c485880471946006400e801b0f66432c1108fb08f5300e4369917a807300e493080312162011c651801d003600643ee89b717421ea44aa87e70f623a244d847b18762092c88647a9808e328c01c92610fba26dc6038045008e328c01c92611bc2011c6518031216200e493087dd137e2f5c4048dad003a006c00c91910f521ec44d847e7a19600c4858801d0036006472989548f6311c41d2462b8fae36b44048ba488b7314425e4039804a3dcc37f80312162011c651801d0036006449b80391042462c3ee89bf136e2f5c61f845b07da398451b93450f6201cc24a85b518261c7408b86830a021e6c315445b803a006c00c845b1362011c65187dd137230bc0128f732322172c65b951288b7007400c801b12aa011c65187dd138225cc4db8ba1137230bc0128f730dfe00c4858890900720ec41258f4708ba116c4f79251228228dcab486810b96109475747b1808e328c3ee89c112e6009400d801d003249448a08a3723da55a238ec24b18ed00c600e801b00321c7402380310f66209a38ec0471946007400d801921961ec43ee83ad136e26c4603871c8f631ec40189261008e328c3f08221936e301c40586810d1a088238ec03124c2007400d80190e3a4fe23d8c03124c2049600d8019003a0492110c22124a11c7622c80448cd3406470d86c28063011c65187dd004a3dcc00d801d003226e44e089730e3a45ec3698669135e1eccab485a7006119a60238ca30c9a2752018c0251ee6006c00e8019219600c447c85b524a2088434086690d811c76ab489b7187e00947b9807524a227044b9801d0036006411086811b5619a651b910e85ff39643844215a0f21a5c7c940498b6a1a5c7134047aad20124928804722f608548e99260842b006c00c801d008e45ec2d3804924a200947b9868300ea25444b786c1146e434a023c01b0032007410a89570e46208c0234215842a208c9304215842a013400d8019003a1b2c4ac85a70092494449b890900721a34092866905fe3ff426c8d5f13ba277c717897305ba1f4c87186c7065230da17fc68d0b4e248c4948927180e25c44d1881321c60b747ea87d30f9a2ed417f4669906a248c85e42158036007400c86cb12b2169c0249251126e242441192610d1a049410a808d106a13ec4b5899f12463f9c8718a8705ba3d8a10ac04924a21a3400d801d0032085436581251016006c00c801d12b2169c0249251126e242401c89db13ba))) (q (q (ReplayFast.packedGroup 6 0x1824473898796562cbc604907491cf18244738791130e27167818b4891cf182454e8a1d15822d3458489ed0d1a044478189e719ca1e7c3fa898911ce19845d949878f2202d44bb8bcb1822301c4e789a11b06261c3fa45e7a6522dd45b392db1ae102c600d85110e46122402a83e5134e098412085e7064a0ccc25182c9004a209499489c50c12287c05889ed8c1227b41d58ac121264af455a4a1fa0a22b9c7818aea816348143048825265227b40588ac121261a3488c49ed96122bf495e8b0081630cdc473838d19ca117c088938b169a02c488c80990d025282473c8e71b4a38bc4ed8d1720e927165638af9166a2c3c27e8d170756483c67249a78dae0a7a091c72307a6048a414cd95160114461f287a68913183c1f487a6803704140788c69104a04140788025134e006c7be812124d1006e99f943b2652271400d91a31f610cc62238b8e85371c8c1e986d700aa048e50f8cf905de08fa082c82901e21c8c1f283310246144452083e5003e12240788723047e01e408280550bce46d400c412386620f94414801f091203c43918025134e2094091826724d20a6c3d38015047e4664636451186620f94414801f091203c439188250d46143c6bf937100aa0a8ca99823e86630f94414801f091203c43918025134e2094198849d1d3239cc0918511267e0154a1d8f9d0032494c14f86a30c0e4dc412081070c7e191c98c89cd10fe36941ca91bf0dd63aca288c6a70a21048e0918b21158a33f458645118042028428841239ce6048c994935d13da108c8d18aea93db2acc572940925fa3fc2414cf7d01e112260788f7d104a009499f80f11f66007c24489ed019a493c519820f004a269c4128f9d10522c6459094091ac520a60788fb3003e12244f680cd249e20a481b4cfda5b63502414c8252652184ca1d8829139a276c3fa8b8f0f22513a414c82528764ca401289a719fa276461788291f5133f622f9415171e1a0476d860709ea3e4a244c825004a03c43918a3326520f7c4d3841d06de128c24c9255267e0154a1d82a10fee09044e689c710fe36942c28f9d19fa2c742448b1299fb3a4c8df81631c05048e9948cfd16462fbc5878b7d1cc6048a67eccfd282a276c4ec8951185e4bac9958ac5161a35069ca8d4116a133f696d868d16022d3458a93db0f2233f2519c0f125c601545194fb380fa08c491892e29f632c9c5a4945516993e767ce8b088037006c7c08b129f53006c7c049c5938a3e7419f8b13163251545884f9d960a2bfca2a8afc9f27249c7aa8e129f1f0f4c3d34f81968a51ec57f8edb1d093df636a86d701313c4e59a8f1316e137fe3638dff1b1138265be8b351c122da27bccb2922da2d62207c329081e3ff27b3c79f05b93d6668985c90fce2af2234c469158d3d5e3ab89368f6b1ed43db801899af335c5774f458c92376278cd4f90b5e3fba78acabf16ae49dc5784f1193b224942d38c211fa53bae27d851c829320fc0a44edd8d0e2ce276ccb290b5e2c9276acad50b5e2b42764d1e10bbd3b1e58085b516053ade5a985b516bd3ace9e08b4481a7034c04c4eaf96460ce457c448b89162d1274dc44322de106406781a502a1335e573902d15d124c62bd82b1118224c4048869b1c150cd63ee8c9719550b9e1d38f4d15920ee455682e7004a2b8474d84bd159a3ebc569868d1bc22b6491b812123e10b9e5648e9b1f5e2b54569868315923a6c66b896f066a2b7c41084bd159a10f456a868305ce078c6558ace866b27344b7864d0d861fe470381e3083a2b34173c4ad066a0b9c2094335866a0c442094e9b88fa11c4570800715991f9e3f38ab69d131e447424e618dfa1b3c2d488048c6b1b0c31a86c09cb32bac7ab868d004a2be26d1cda31b59389e40b8d1d1f31389644d862c9bb31a1c7cc4cff824213aa670c6871b05334eaad8374994737dc6c14c698e46519a3eccc6912dd022604487d8946f2df45af8cd11dc2376488a436b8d9a2da206dcd0d1372326461880e307721dac1b58ce101b61f5c51b436b81c60ee401386e1035e0dac0cf90c099371e648f187cc949f20b42698bb48bdf17ac2f78683149d31de62b8414981b0f2c6154bcf8ace177a5e1c48322cd2ede07c81b50bb9057630783e101f605725cac60f21cd124e07884930c922d7a0fec4d509ba00bc6d085af19061e5c65888971f46202c0fe89d913ba23cc42a8e2f201218a44f080c90af220c445e89330a6a1d5488c8bed19fe2eb2486d0b30ed62432237c96f12da25146178c0d221645aa1dfd0cd07da0f94412846f0e4a32cc1df89f914f22bb457b8ae7155e16bc3438dab12de25b44a28c2f0b9a1d343fa916b01c24832237c82507ca43341f6846f16522ccc5738b2b0b5e10dc0188375139a03544a28c0c88df2edc5d28dab0b5e25bc4b68945185e23cc2378bc7183a1d343fa916b0c5a2a545ca4bb7900e1a1c14a86b897572ccc595891116592e9671d8b54808b2cb40228b6095331e5c5034a938d5e0062543c687237903ce0798098916f11c4152913516de201c398867b0eaa1e4436f83ed06fa2a6452e88b70826106c20e9219086e10e40c087f70e8247144e689c70a5221fc6038f4f15b20f2c54984c91e52521434e869f150d2a4e68d918f17560064a3194a10a1615942ca4a87860a312252fc3372aed01be0378bcf0131) (ReplayFast.packedGroup 6 0x3a463408ec283fb1a1c32485af1532276c4a281fd0b91374e4118edf163535fe58d8dd3162603c4aa38b170f2e1a1c40589db13b2251461788f3104a35fc5904dd387ce04e458d8a011502208c3078e9116462b34588804314821e5c2d388251aba2c845728ee3162e1a1c3268937101632a46f3876d0ede276c0f18197176a36946e9889115f639cc0f583a902293b8e36680cc9d232c6c4118e909dbf5124750c82516413a66588807516293a464128b211c1a5122708c2171a322dfa701c66d260537ee6038e869b2f160c6cb4ddb8b4e34f43ea80711b2f0c0442f4d958ed6086c80b4d7f940216bc32485cd0ff2066c2e487f50ab22a041718d23125e221c31484b31c1e16bc31686291b2e05c404685349ae31d546b94d6d8cce03860708d9c9a831a043468fc91629349e3498eb10d85029e34980a69a331f5c5534a4f8dca1b8c10b8a4e99fb1b5436b93329187377446194ac99f30cfc418882d10c64a846934cf5a0fa03ba671c7570f2224da66acfa3297922de01588b6921b01a448647418e621d02601c5e3180502fe01580be994300946fd4c93804a53aa203c65d1c21061e0ec8406816f02dc04940f582fa4ed204cc0f5013105de0bb809882fb05f404c412d825a0262075c0eb013103be077809881db03b404c418383060262067c0cf013102e605c8098804300840c3401f803e061a098c01f026104ce00f8132948719044a4ce410d960a6a247c949091e13ae1cf8a4309d5123e2478ca0929332dc0968948985b27540948e5d091e123491e927f198a1b441378c2d013119462d7865109ae3012648cdf71a7931b65dc8d3c84bf028c04f86b304bd30266048b5e9883310456349d39a3a274a630cb5f16ae2ca48e98b469887301c5414c41956a2ea46d54c3781aa45a2604cb570b422ca2601cedf27c217b4682811115692eb63438ad497531a1c55d404996fa2d445b78b5d00922cca543cb7d272e3242520cb231622474c58a4a339c2e0ca47714a1f99c628220bcc1790131282e3408f2882a306cc635866d01ea0ba40a849ff88ca238440949ed8742082c03b497b8d961b4467f807682c347dc4db4121824230da0aec0fb07c2010c0b081371aba27fc27490ad2ada0dda09bc15d07c2183c6f481d112f64a1409b49e781f64e024f2c60f0fdd27168a2805692af193454348e7866e0ea47e548b78c5a18a40c784b31751225619b821d1ad920be30683e70fde1ba67be870f2a8119061ea860d1f8e2e0c287864103be3102320ca4324c617ec74843f18c1a0974078836f8da6006a16ac90f122e22e442f8baf00d62eb434485bd05a9033607887ef104a009437a85db0c8e03345bb8b7d16e22cd43ab85a72a1e36ea066c0f10fde1bd42ed86470bbe20940128f0506de190406682d725561a049ab80ff08f249d412092df26324b22066c471185603341f84641a74603c437a85db240a0b3c2ef80d50c8e20943208a9d143a2dd45b58adb1f4a2c245978af323a60ea41258337169a14ac48a8dbb01fe10ac23384650eda04e4ab5883b0d2222540f58ca88c834e8c32388250c822dbc7d091ea8c834e8c412864117ae2774794880d0d02116416b94970da21b3c04c4641a74603c441293751ace13d43208757243d1906340868d20ce51f21b7c0f10fde1bd496c85da816f1ca400dc0b1003620943c180b700ae009441293290c8204742538f530c8e1fd44e78e2f06de2ddc5b88a0b16690dbe99493a31a7a2eaa0c2cec306de359a08ed32902be4e8c7818baa816f0f94412801b265202c40128987094e02dc8e2864102be0474a9e8bab13b627646d08c2f10aa06148e98b60830b4e8c6018b6b030a22dc39c4641904a4ca4374411d804a209425393290fb64b440af868d2a7a2eac90f89db13b2277c3238da512a230bc4b9932b0852047430785db09964d7a08ec35f066e11a41d58111023a255c8198f371eea164e27d8c4c82bf3c4c5bb40b78b264ba4412801b130e1e0c0588c29170202dc69f823106ea027490285d701ea026429d8c4325c234647918c2b26d902de02a87831eee08c4902882f02be1784a57809900fe14ec6218f23016e5284a1e8640905f175c1ba4593883a009405888250f064ca400d85c10c3620bc3fb89c7180e239c2c993a3130e015c7a992050872318416b49878c12324a2c9c7f7139e265471789cd10fe009430d8b7716e23c745b4878f1cfa1b8c2c98ea091cf4ca425388e72a7a2da2473c7f7139a273c4e3887f1b4238bc4ca8c072a7a2ddc5b88f1d19ea1b8c64d82cc905f2094058932900361ba65b38825004a2df42e0861b0dd220bc96d46e996de4d4c5ba8f291d76276c4ec89dd1b4221547178c9b0dd120be4128b6f004a2df49a98b750b82186c34094bb20ce13d465888b3130a368442a89a30dd320bc3e685a705990dbe34084f520cd02c600d8825004a1c8c24485110c12015405883df265208fc47382a3041e08c490285e7083a10dc1b785e10996279c4f289870dd24ae44e246e9a1461ba24f3cb7716d22df4a388d5091cf128c2f3cddb1ef908fe67c849d24a902c600d848900aa1c8c1f289a704ce1c8c00d8511091201541f289a704c2090413a8825004a02c4151820f047e0b3c2f38b77158e2be45b48b7d161e13f41d580b519aa33922f3c609004a209499485e7143e)) (q (ReplayFast.packedGroup 6 0x165c4b7896d128a30bca7c91690ff22b9c3f5c0d52051165e1be8fa70b2d15c65928ed917c215c22cbc6c10b2e132c3f5894529f245a457380d50f620ddc20e9231041e45ac4e38c07118a18a4294856d0ea6360c3f5887f0dca40da3f5c95b139a383c01890368ae31f645248701140a2a1459a8ed9164a2ad42e489411862251460388c512da273472a90090c521b0405387f90fea053c2b887c705c6348c4098887125e3dfc29a800d02e11f664a38ab728f62b443ec87ea9e7f43dc4b749478b5e17244a38c31125225b462082931e7e2b825d2c7f10c122ca43668ba4a06f1a1c31490991b5605fc259857109c22fc65f88534a03f0f3c80f80a1025e05aa80fc3cf01e2407c52294470031407e351850f24ca181a7c0c609203e19747c04105820a3c22812c6d301e1041607886cb0da604127c0cf09219a093407886d3289e1d5c7c0501f8c123c2407886470c1a25248129037079203c44a48e45148a1b5c36a8c1b0d46407a81bc6091e1240c636580f0a05310743d850259fca3c2280fc0cf0c7d2f465e883190c7e190c2c5801897a306045e850178f22436a682cb9f1a09056e1ec815a9be7383c6f98dd098eb0ddc11b8c7506e9402e3e687d505b20c045d94ea58b4e273c4e88e2f12e61f343ea82d906022ecc19690e3118e1a3c6ed4d4f81d2002c6a74a999d4a2a6234cc79d0d323eda37dc6fb08a731ac229900a8df7405c1cd80fd08aa178437d8378a02f3c7480b4843991e210c92250178bc213a48d8500b98d608dc78e83789fe31dac3724fef8c9a523a2ccc6850c9616643604fe5897a3f6e866824c9fa71b3c0964fcb951e391c9e64fb3a2be2dd27d4d1e12a6a13b42ef4fa18f36507a441c4ff1a52220c5564f9d9576038c59c4087810e09326a0c3cf1a8230aa7c9c8bb11913df66088c2f0dc61fd453bc4cb14ed3dde3318d1e86171c1c18587029e8b0f1c8564ef38c120f541e480fe9dc718243f78c3507aa03fa750c2531e8d399e1c288f89bd3078c3624a938d5a2a4a4a6c6591299374e20e90289a831b540964cfb8d4e1a8c00c4ca7897a09324f5c34111f11a7e34f89ea98b700945be4a4588f211ec00c49a7934e075400f49a7a81a0754010488989b60564688821d043e085c7ee884b1a46156c2aa85d10a4e038c02747ab985e247a2c9c7dd18b6247a1fac3ad066e456a1c5c7ab0a6d09361268b1316220e2c36583f487172c644128cdf1641093641283f50d962c84126838b07ea22241f287230f4e208c3048b23162201544d382670b2522261268ab307162b9456683b51046329a126c24d07ea183c44483d518ba2c44411882516462c846a092232a3d222658883f509122b341c58ae515f60ea4739860f049a28045408a4510460f9c591882518ba2c8458c9363232e169c6dd951f11121e743cf89cd138e10a4215887f1b4a301c7fb915b1de50e2e1fa838b19f635fe244815c99f70fd458885a70716093467d8acd206e182458a882316461ad4346896b180e1b4ca0a4cfb9566208c1c58afb075e0fd441286cb194f2c8c588804d0b4e09341fa86ff1502291459091972a3e36ec4e689d1185e1e7c41f8973253627dc3fdc6b510123c421c5c3f512d20fd41e48c6500aa1fec1ba8377194e18241c58cfb0e4608fa67dc2f1047613a49184ca787920ddc1ba82f1206e317411d80230716399c2764c658792122430790af008612946f447fb87ea31943fd89690bc1076e1e4839d181e076c8e6438b879209ac1c547fb87ea0f2458885a70c122c5412685d506ea0ddc20e82f1240a31ac58b8b210d061b044b68c2f0ff61b2c8cb4c6587ea177c4b4c6d70daa02621c5c39d181e076c099428d8db60262126c28d16460e2c12686611d410e2e3318ea0851b00947be8b16849b3a844b48b130c8e0fd43268b17049a183c1f385dd19f6176a126cab312d22c4c1268acd07ea28045408a451622329c57d8c65075e01342d386471ce23d4c06a84cb1ffa248c4968929180e221442389710296051c35e91331016203c3ce838b189a0cac1464ca7962225a4589864d162e191c1fa83cf194e18247388f5319f73174a224ca787ea319658a93a718c909364b48b1307ea0f94391848900aa093467d8267093a0e72126c3f50e4612244128b211622261c58a8ab314022a045228afb2716329c2d3868d1abe276c4ec89dd13be36944a88c2f1c5e25cc10085f10bda13ec3eb85b91afe215c626883108ca09341ca4d7f8ede46bc3fb459395f64e2c58a868d156628045408a4515ca39cc1d58d7f1abe276c4ec89df1b4a25446178973206617c45ff85929aff0fd4653c79118cb1b4c58e49698b822094a04469d8d3a31921facb1116360fd458980f1162e3d14aa343f59ba62c6c7bb8acd12d20f3c6bf8b111566169c1fa8609104620945918b210f2e3b8c85f8b1687eb0fd45884a41825a275a4b4cb111f262acc7bb8acd1636329c30483f5962a29044b483f4994f374c7ce83db1622169c4118b23104a3b8c5908b170d0e426465393bc9f3b2c6c7bb8acd15f62b944118f9315660ea41258b111482169c30480ff0996275c7fe810728b2248a7c9cd7f1ba53dde1f28f769efb1934ab84f779ba61c9462c8b151046178c5208b1a9e474e3c78ec6d11e271b3c04c4dc18c9a370276fc9d70bbd37063418dc100e9) (ReplayFast.packedGroup 6 0x2df462e80cd1d7a2d7a6a6c5db00ae439a087cd41104a2df45a28b7709122dc43ab8b3502be39f45a989a11efa38345b4410b821e042c5c54d4196ee20948a48b7c977f208c58749e58146027c3598a6291030f544f2487b96a63adc7a48dfe826f220441281370166208c365933e826f1e1c44080b3026e208c59a8b53104a2df497a8bbf146d04de09b8881172a1b2c43d4cdd81320dd243dc0b310f6208c563487b99ba02cc43d882315c133760598823166921ee44080b310f6208c57c8c1b87b628c636b86d50132306a43dc0b32a8a209410e8787016621ec5188c5b8c9a358a518c82316f921ee6e6887b18b62d7243dc21d10462ddc5368a2916a61e543c98f4f10f6358a3c3c8810dfe02cc3c38d41074e0f3c1f383db07ca33743048823104a12845bb92b9166a2df45638af915c24ca43ca87931efa28c42d3804d050224941268b5f0a4a13d47414d41826e316466ec8250f0e02cc411933e8f0f1b2c44045978132272a2b8c4370bcd02ce09b80b30ae22e5476d45718f2220945ba93a32582337c3659014877f1b5c04c40b3900e1e444128b750f3a1e7c9d183bf20a202cc4b6896b185e301c4c48bff0ae21fd46ee87f70cc2093420e956b0dae1e1458483cf1a8230ac00a92668ae31e444128b7519ba4e8a059c791104a2dd440383bf20a21e1c3ce879f274615c476d93af01c6165c0538b4d1a9a290c5848337075614ac059842b08521db4ab54d4da7461e444128b75100e1e1c2b88edb077e41440718adb076a02cc66ec6cb14ad02ce0598e351fb62d622b8c807077e41443c38791104a2dd49d186ff0ae22b6c652932925720874696842b08522cbc3c88a9d143a29843ce879f189a1a4c404868d1e2255ac6088c2f22b1329636593a28ae31e444128b75274604dc4c38b4d1f4a1ad45df8f20877f1e444128b7527463e942b88adb077e42645ac8bbf8d96006a1dfc791100e1e1c9d1813700aa0f6c2b88adb047e2c244b7896b12a2301c1df8987169a1a34187941516b232cc00d43bf8f222a743cf8a610f3a20945ba93a3026e01541ed857115b608fc584896b180e1e1442f896d185e1fbc1a58a1d1db64ebc3098d79077e09322cbc68d0d6a1b0c3e38bbf22c515c613a8137100e1e1c1ed87ef0f2220945ba8a9d143a29843ce879f25823e942cb8925124624a44938c2f180e268c5f08971189a42643468b59169a31642b84be186561dbc68b4571a5821e444128b75100e3b6c9d78613219a337c2b890310f81165e3c892c12746201c1ed85970daa1b2c36b8c1b2572026426d8eda97871e445ac45e996522b3c5958b27003a2bf457385b5112916fe2da83ab066e39a209bc825026d13f63238d76826f220438f8137004a16fc2f484fc8b7f1e4409b802511021c7c95c8b750e462cbc3c1805726521bfc7d285bf0c8e550ca2747fb939e274471789731a2e0cac62645bf804a2ddc3cf8adb153a29843fa89d1185e25cc2df87871b56029c3fd45bf99be2cfc56d8b8115e608746b1413791021c7c994813716ea2d64597882316ee100632687f50d0e488a09bc1371046322209bc823026d0a0602685a70c9a383c4e689d1124e25cc2928ffd1dd244546d591ef09622f0c28441378f22220438f92b926521c8c02186ff14da2aa42f48ae1166a1e4c3ca8f2f267e28dc6d88ecf1ac6169c4e689cf13a2132c10e883f124e38bc4b990511a2e04dc1418281158e16fc94d840097871a242004ba5aa1e2dc2440d3a31102208ca874a679e3a256e37685de9103208c5b8487d96de1e3c5ba45e9aa1e2dc438f92b90e462b845be933f0bd23cbc6b1821d10f917a627e8a67004a2cd495c8b7700362b844128b7d0f06015c9948f530bc2176c5a980d50c1e169c563804d110236c46b189cd139e274441f89271c5e25cc2928d171b560a042f4814691030094a878b7116ee1e543c992b900362b844128b7d155228a4536887b114a21f6409905090f7198433185a712fe30444b989a118c62ed46a68c4c89fb299c0128b3516ee1e543c992b900362b844128b7d155228a4536878300ae4ca4587895b0bc2176c06a84fd0c1e169c563804d075e051c43e888110f620fc6088c2f1c5e24a45d0896f12021b943fb87f51a2e318c2928c4d033e09dc823839294cf009495c801b15c220945be864712b648146b1820f043a414422483db06e5256e0128947904a4cfa409c96928711f16037866b28210b1e36986db004a28e427693b3148201f43e28a67058d01be36c806e8fcf4e5c5b7406f8db601bc0c18bc30c8642dc00c91c719b9165e56d8fa5275115c630490cd049a15c480f93928ae31824812451f9f02147c2b88e0f174a2d622b8c51f16522d7c4e78e2f174a4dbc5ac451f9f02182430685710fb2147c56387e7157a338c3668ac08a3f18243068f810ae21f642f18813168a0b8424584d709b6165c3408947139a147c3fa494795c201342d38927273214922cbcdab12de25b44a28927185e23cc3fc87f51c1e0b8c2cb48138b4e1a1c84c896f12da25ac4a28927185e23cc60387f90fea383c01882e30eda165c2dd8ed50b5e202c27187970f3a243c48c85be8b2f1074017862d0c5206442598597151232922cbc5a729f245a406a87b114f22b24035804d127214942bc85348ae31fc433c8701166a3b645928ab50ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x169c6fa879b0f32296c347946e84f3009409982e904f21544335836f003618246ea8e690d4613ba1b7c2e9004a0dbc0994551804a0ba44a342f1a40a51ac175905517e909e6012813307a60ba400d82f10e4603c490286db0aa22be459a85a70cda2df4335864728222c8c16b868104f11546118837709231b6404c42f185d20094099801b204a0ba4012813307a62da4323866d240a22045be805506660a8c1078d6285d300944428025104e0ba4365855085d32eec3688673004a124411b823305d20bc436784c10ad3060c20c4551804a024c099872501251246248839b0df9134e6e7837306f20e9c06a88f10fc1124633686cf0b5110d62488ff50c850d561aa8e5a8727167c34286c083cb10849f441c1a272092c1c88393067e39ba073c82703821d7c0c5806516f61f744dc8c110dc6132c372820f138225cc4df8e2f0dbe2aa453688a90f9a0c040f286470332193c32f86c716be2d1434094ef01ce2be446e821d0c160cb45a988c70d1e365a073c7f1089a4bfca7180e683cb1f744df8e2f0f9a22a4180806513723044372820f138225cc6188aa9145229b436486c103d207940388ac701222e24467832d21fa084c57c844d07b20dec07d8e23208a2d120e0cb7b0fba26e460886e5041e1b8c4e08973136e2e844df8e2f155228a4536843500d2151c2ab84d30aa23f540bf86c9115201c40e083011c36218c04888cf065a43f410983bb04ee2be44189301161e0d0c0848390886b2dec3ee89b918221b944df8e2f155228a421a821d0ebe402a21acb7b0fba26e460886e50dc6209c57c84350ad2133c59a4569841e113497f8b0f0b821f744db8ba1137e38bc5548a2914da15a41d383d707b22b84563821b00c6215c1a1810912260e4426f82770b4e22a22b4c20f089a4bfc58785c1155228a4536837b01aa03ec2b48ac710ae244c26f85a72016018c0848c8e8ad3113410782cf05b2086c63587cf15c220142b483d7174a0dec07e94e2886b209c57c844d16f61f744dc8c110dca083c21a821b1b6e2b8221ac7dd137230443718b4509aa2be422686e5041e26fc71788d30fe22aa45148a6d1a46215c42d8bb511fe10d470388f90b663f7403181f715c2402c1eb93f50b3e21a45878b232542100a703ca2914da39ac1b983c3161d1ffe21586630ffd375e50986b30c7922a63ee88a90fa936a61a289aa9b0f167c3c98f2c995b30c454b8769267920e642d8857118220c4259883921b506c666887f916f905d60da81b102ea150c0694c3b832e066c0a54c0f81de177a496c92d16452fbe336880490c324443b392a50fe91f2e31687670fea271c603880b101e25543ce81c51712242c5c3854b09aa14d224bc6b90d0e34744888b5689271164722448b9ce636a223dc861166d076e4ef897313b625444a28d8718e627d4004906128ea3e7a099cae1166a122c2498ac717de2be41ed88851d062dc424b87cb12462ff46568241181e41bc0ed847b026655323e5cae1166a122c2498ac71d062dc43e58b5297df35043668b3509162d4c5708493158e2da44128b7d14d624ac3e586d316e129ae3b3821d12fe1b923ecc7291bad124e6a084930fb205744128b7d09820fb444286d325a51f662458bef168a35044128e630fb1124e2458b3514d62d14741849316e129ae6a086d314d62202291c0fb18e9122e291848b0c820f544b0c12913d9122e4b0852309162d143068c3b0dd22e5261dc0430a46122c5a28d5d097a2214969448b910a2b845b485c1104a398c5be8b350a46381c0788b5f091630ec5e38af9128a0f844e687f9083a017a703c5c1104a398c17086d31d9d148e41285228a5714ac1264bd997b2122c7318b451a821f663668e088a47148c3ec888505c114ae211852a8fb3148c7318b7d166a2f643ec8b5e97b33a0c07845238a463a0c1e78c5914d735043668728925b381c57c45238a4622163668d408a471824535852320ce180c0ee91e11cf1148e5358ae116d22b1c58783af166a013427a8bd90a463d4c33a866b16fa2d7c2d38e570061148e27a8609166a2b1c26585670a4639c4496892901aa22144b88e3497b3191c7a98e7117b23a0e3698d4094d739a453586471ed63d4a734c60920ce180c0ee8fa894d72b845638b0f075e182459a804d09ea169c2928923125a24a45fe888512e229ac28684ed0bbe035471ac147020e47b43004dff81de177224bcb0f16a637fc3eb84969bff2d4c587811109fe092c8554d77882612142418018821f2ddc5be8757021e273c71781371a7a2cd26a0c10f139e38bc5bb8137166a20945be8c5d8eae34f20afc3df1e09043e6a08b45104a043c5638c5d1aee37fc59a8ae10b4e013409b8b7716fa1d5c69e89a3124e149c2658da1168a057c38f8b711b5a2c3c1e4944282bf04dc59a8b7716fa1d5c69e89a31b421b2c5b8815f1b5a2d4c7718b0e9bff2ddc5be87571bfd35de6a08b45104a043c62e8b350dbe2b1c5bb8b7d0eae2aa4514813715f22ffc4c487f50cc201ac48b8d7715c237fe392898716a61b2c0af4d778b4e013469e940b17c931765bb882516fa04dc5b4803116be006c5708b350eae34f44d189a110fe3d3c57c83db14fd043e5bb8d41104a2df43ab8b45026e043c5708b351a7a268c43f8c5d16d236c47a7864728ca2be262ec3e71a822d143078b77104a) (ReplayFast.packedGroup 6 0x25b461780310b5120464038dcd0c9a47ba3bec0810106016c042805900ba050c7e680ad015e268c3e9879702a91a3e0718cf088df16bc237465990422aa20aac8231551050e02d808500ba020c02c80810da655ac05680af0286083c36595570eaa1b9460881548287050c53c865915420edc02d808500ba020c02c80810da655ac36580850106020402e805900b6555c65788111e9d1966369814314f2016c042805d01060164040956b0d1e268c43f8f4f1161050e32c8aa1225a196455086d302861a3e09b89e082871a3c53880d5015202ac4d1883f0296050c1d383af020e0dcc53e849918a11a3e36986591542016c042805d01060164040956b015a02bc07d8a85151204dc3e989a310fe40b445846598cb22a9402d808500ba020c02c80810da655ac05680af0eae22a232cc68f0cb2035405480ab0fba2704646814b14e211341ec83728d1f0e9c65f46598cb2354c55246598cb229c41dd86d30fc226e4617805b010a01740418059010255ac9ff83788cb30f641bb45c594ae378a25ac0ad015e12d22c0caa91eea47bc3468f811519156e4128aa08a23209455244f79b7a0cb21f4c22727fa1df21b5c9bd048a1c1c2c08504858f00ac66d4279828e06f40a5419d87ae21a2099c6d90db6060c0ce813323b6481490c8c92833b1b6436d81830e9e14f490c841882671b6c650406f826601bc2888d4106d620941638b5316fa1d9c0ce8a37166906765be876716e20b1c5a9819d00de09e42ed84cb0dc625fc4958e2d16690b1e5b8819d00de04cc4c38725058e09e44e285da858f04cc0ce8987166a169c3928b69104a2df43b38d410e6209d45148a6d15522d7c668803118b624dc5c38f7d138e1e6c3cc84d9099e26844628d1702cf0b64805832d118e24bc42f853502ce1a24317414187d203ec85691171702177c5db8d5480df3a0c0ce85c119da2cd45b8860f00aa2b1c099827514522aa46a085a7104a2df40378b0f02822be49d28b690ece28dc13c82c70d02506452d894f12a619843318c111c5e402c64342c78c7a14f404e406f833a35044128b7d02662cd42e08ced09ee2be404e807d1e462da43b38a3704f201bc36c853d0db602644ac91f9058d13de6a0836b033a35044128b7d16e22cd42e08ced09fe04cc13a8a2914da2aa43b38a3704f201bc59181b11bba24944e68fe710fe3a94643419d904a2f620c9d2110d964eda0a0cb71158e2c3c5148aa90b8218246768b35032625ac46a8923161e13fc56383ab066e0d2c0a085a7104a14745be84cb06ca10742118b23033a09e42f0824f98ae2f420cecb5f19a244520a0c0d50b4e147429284cb028221ec13c85e0832713fc08883ab174230fc6728d2909ee5064685950c819750846c6402b83621a3c4698c99185e108c19c8ddd0ff23c3c5ff855b019617040c9861b0cb206747328369005620ec42d88711182353c1dc8f42833b064c4698c2f08463c3c5ff87f91bba156c3478659005a216c46088670c423d7a0c9c55106964604127819d185e37743b384230ff22ffc78788d30325093e1f6834b0fe230bc0d88ddd0ece4c7493840cb985e06c412785511682247c5bd888508461fe464c83391ca6032c2e28368849f221461785511bba1d9c5ff84231e1e1fe4469819d049e2d1472981938196064c9e7886703ee459445e40cb805a30bc6ee876708461fe42ad8bff1e1e1a3c46983391076216c44588a3118223e411188670196251a127c19d005a30bc6ee876708461fe42ad8bff1e1e1a3c4698c990672247c127885b110e22e44518867125a0d941db82230016251e0fb93f0925b30bc21187f9067217120cecc2f08461fe46ee855b17fe3c3c34788d319320ce47328369077200ac0ce883b10b621c44608d4f0b8b171447c4885985e108c0d887f91bba156c5ff8f0f0d1e234c64c83390c3645ac32c8a2d1412293441d885b10ae21c446088851cca0da41dc8d4e910b30bc21187f911a60ce444288f890cf108c19c8405279e0c147fc40e98ece2cea060ca6514422e2a019c0d50b824a5406084cb0bba03a459481391a1a185c4df85e31252219c0078033044522163108eed03ee4f3a2a8cc2f0846172c2a8458d8b4e2f922a8cc2f004a108c3fc855114a63c3c4af41b18362043e087858d004a2212478c10f0b1a22162a88b68821f16343f881b1004a1b3408741b1884616344118c2f0fe206c23afc3e51e09163661792ef0ebe22142118c2f0b1a3c3c82080070e4a261c3668b2f23a62d32442cc2f08461fc440387f90cc60fb42e586471bba1d4c2c6868f11a62d545b08a1526564d0c7878bff1af21b6444388b9110a0b1c5d58f5323a6129a442c42307da2c149ea8e9308be276c0e194ad1b4a46fc128825305651d7e61784230d961b4c995458d985e43a42c68c2f25de35a4078458d985e108c2c6468f985e108c6ee8f0f0ece2a742d4c6cd1529154661792ee896b1d9c454436f896a23e2174c7dd137230c48308c052a7e430213cc2e9004a04cc00d855104f2183c3368b6916fa1d9c1b7887f0dc6132c36c84ef8db6303a1b7c02505d22da4099855104f22e04307866d16fa1d9c902801b0c8e268c4e6892d057e1b6c59a8d3d0f1a1b649f98c0e84f300941748b690aa219b45be8767240a0b3c09982750c8e29b430d8dcd06de2dc413c8b53166a)) (q (ReplayFast.packedGroup 6 0x33ec3a49066829b121499d4023829a008c0c0809f08ea0bac99d4a1396e62bcc1d68b0885d711d40a681810a86284c8ed9205057e51b20baca570fe905360c0814d26f611d4175414d829a077c0ee946b02ea284a37cc11d094d0536050814d03be060420d820d01e905d60c0841505d614f437c817500fd15a636786d10ad11ff61d0839f04821ff2548c1830c852a3625589aa95171d943b1855a95132d3c9628683004a2d6a319c6330c5e25843278582950b3d3456e912516152a061179058929f0cdc32681558b6a449c47c889708ce253c4b689d9061e0552054c8f3185e205c70787f50ff218b4314876f0eda064425b857900d602a253ecaeb0b6a2bb2245c48b0499059e3928baa8157207c2ad403d807a02aa02cc03d00b2059a060c05901810ba601e805905d1070601e8059038129e602c8f6294eb016401e8cac9073016401e8838911300f402c888883b700f40ed410b807a01640854a7180b2402a3fdc03d00b21fea536c03d00b23e8216ac03d00b20b52534c03d00b2376a532c03d00b233e2207c059007a103a527c059007a293a530c03d00b2312245bc03d00b222da498c03d00b224c2486c0591219036e01e805901b525e602c8978935f01644d749b1807a26c231ac03d0c69297602c803d210113e601e805909f126ce02c803d136502fe01e8059017d267602c803d13391cbe01e80590e5d296e01e80592181088602c82208e27016401e871294b301648d24371807a01641b849a580b226921b6c03d06d9295602c8cd494a700f47b84a5180b22eca028c05900a1293601e929281bb016401e80dc851700f402c828a885b0164216435380b20d4a524c059007a4cf251bc059007a4a82516c03d00b23dea50dc03d00b249f24f7c059007a48024f0c0592419271602c920a935300f46cf4961807a3bb2031c03d00b2018a4afc0591af1257601e80591435254e01e80591899251e01e9044925b00f47ee48f780b23fb246ac0591d5922c601e9010910b00f402c902290f7016401e902690e300f402c90d490c700f402c8fe090bf016401e8f7e90b700f402c8e8090b300f470d4857807a3cf2426c03d21a1004601e8010905b00f4416483b807a01647d54831807a20c240fc03d175d1f2e01e805917111e1e01e805910c51c2602c803d10bd04fe01e8059027d19a601e805910b1024601e8059012117ce02c883a8be3016442d406b80b201aa2c1c05910ad160602c8bb48ab70164691451580b22e32288cad912222b5a25ac43702010d2601e83488957145458f40e781ce2da2225cb6d15ba2dec58587970496117c54543f9973a202c7608b93171e2c5a1c3d23500fd0e0602c803d067e2e3c73b845f1f16456c2c190dd1ed1081e10380ed0d9e08ea188c0ed06e9098618889ee83871f5c3468833070e17b20d8c44d0896538a0aac03d12aa395433441498ca637f20a1c403081606440e140af90422c3a056c059007a194c2d78767109a1fd44e38c07118a360c3e54041a0f20e04255403f8fba26e46179172807b00f401f8a64807b208c536803d14a21a34020803d11ee294201ec825149229a40568a590ece00f452e8ee9124e268c69e86d30f0d02b601e86cb14b900fe3ee83f91dd100f601e89bf17ae3e8a01ec03d0fba299201ec03f14da00f452c8911015d00fe01e8a59007e0104012881f14aa29a44ae8030807b02b401e8a510dfe00fc020882514d21e5c3848bd713ba202c340868714aa03c43048d150c8e37cc3668a60815f209453440ad904629b201ec0ad14aa16d401f803d00821a0c85385f2815b0094536868d015a25444ed8dbe815b0094536868d007a01042f840ab868254aa054c9390a69021666f8afc8107128c15082a304c247fa040c68326f901760188b2a80b72a4c9454059896a2a840aa855b154a050c53a84b515420f9440384b515420204041805b010a016402e80a91f9a050c53a80ad12221e5c54a8f05150a160477f8da6815321c4403814314ea12d455087230ab62a944428a8d015229e461485810a2225ac6038d830da62a72054c4b51542050c53a80a914fa2214546887110f6116474f40a9910a2a342ad8aa510e2201c0a18a75096a2a8405480ab07ca02bc24487a714e2160408883ab029225ba057c885151a156c5528871096a2a8454480af1522433454081b113b2311a057c885151a16b419b80af1d16469a442c55b154a050c53a84b515421c8c1f28c5915122a1466f88b08ab712d42ad487b815602bc2888f17106521c655484b510462a82433c78f20fd20462c78a448a231a0c3468dcc896b12d45528821155214446664659846a1df2288ce2f0a2112d625a8a95015a02bc45487570d9a2a72288c9e10f221e5c76b414382862a342888aa10cb202ac057868d1b661b1a0a1c511154220441dd8a71076229f41d3814304ea2582408c6590102020c02d808500b201740a18fcd0a222a843cb907b13c11df622692fe8cb314445508659154a37343268db323dd16a63438f288a2314442d48a8d0102020c02d808500b201740a18fcd01562a148e98dc11b9916a63be89270102020c02d808500b201740a18fcd015202bc2d48aa90f2e27844cf89a9180e25cc542880b213214943408a9109ea419c07845a9815a02bc4038dcd0c9a47bc4b88e2f0fa6201c6e681371022) (ReplayFast.packedGroup 6 0x191c40089bf1c5e0e2c5eb869b16522d5c55d8a1105ee1e5c1dc80a70e261c063668b548d371dd45d440df812610f43ee89bf1c5e16844108be720561d4c06f8c088b4319b4a71817b17a10e2e8298ec115da2fbc3a9870081271b34410882502661cc46b4809307161a6c5d485a1097a015439380df0ea635e470e88048eeb1a1c6da45a1a3922c6a1c5c0550fe228845988b6d16b61a1c2d387971f32202c323864f0c9627747178d3d05ba1f4c3a985f1064a20144cb844f09421dd436f872714e64c5a049c1331ad20154412866d012640aca71880503161d4c2d08a2116622bd45b68b65163e1e5c69e89a3133e21fc6d08c0721661b8c1c5880d09b2217a2d0c7dd137e38bc2d08d550e01168658885a1163535563ee89b9136e301c4df8e2f193235541dc8ab50b422afa6aace531c2e181488d8709118e2a943e787d50f2e559a552d4f509ed1a6e5948b5716b62bb455d8b170b4e1e5c68683b91ca63edc4df89b7184a1a4c3488e2f180e118438482dd0fa6231c27b4093906e1284228841d10422094049853d23b61b346bc9195097a4c5c9b189ed2a05168e55d8b17077234aa17bc43d17ce2fbc3238b291576169c88040df826620943ee89bf1c5e1c044e08973136e301c4dc88f319321c9c6b4805510421a6c1dc8d551af2168c0c580df1a562e5ca71864718d60ccc55282bf05ee083c1b387d721892a96323831f13ed168e5d48d550b460fb45524d79889e128c2508a72975347245964aa58fba26dc6038ec10f2e169c3438c5326d622a419a845907963a72380cae720a634f234dc61b1752378455f45a38c361f744dc8c110ac226fc71783b90d32355413a8d790f2e2a946f087cd0d361ae438085a30e1242cc2ad4d7987721a643ee89c112e626dc60389bf1c5e2cb42d38d3d0d0e314c454879f066a3ed452881e714e20b6c12c8a609aab1f744dc8c111aaa2d846e38ad89aab186c6f086b91b8e2eb2099cd6900aa20844128af9158e04cc5af8d551af21d4c3bb80e69af320944108b7b16e22cd468689c112e626fc5eb89291c5e0ee42d38a2917ce191c63586751b6a0e4c36482cf057e1a240f48d7915c21b347fe8b6901ce13643898d818b020a2a6bcc2cf16f62dc468689bf17ae26e464c8c1114522fc41078233035e2da407390f50ed22952099c8251042024c36680e70ea62fbc099844f0946128453984c09ad320844128bd91ad22dec59a8b7116a61f744df89b7125230fc716807509962d7c881866d01f22e5c09994f11c052f7e5738af120a62f7c5754d6997b204e44128d6916da2cb496a8b4b0fba36d419a89b70332301c41a8ddf0f3e3ac442c4d69904a35a4598934b1bc135a63cb882523a62d3c3ee8ec1137e26dc5a38e2f180e19b469e8753100a380c5f384510932128429e91db162a46541cf94069aab20844128b7b166a2d7c5918eaf15f22dc43ee89b9136e304464c8fc5187e01d45a98bd9158e0ee46958d550c8e192c6b4902b083a20dc27492949ad328a45bd8b6901ce48243a990350b0620142de8831083a085c1b14d55904a20845bd8b350fba26e464c8af916e22d7c4db8c3f00ea2d4c5ec8ac707722c8c69589c112e626fc5eb8e2f145236d41c986890d9a1ae407389790e261e6c3844a3d8f2e28f2607cb3116b637645b64bd98c161b3436c86db01de2f64607409b889a026c4024d4f96d238fc5bb4a1786760cf43738011142d062633a8c6b0cda485c0c4922c988b0edc6224a0396a22d2425380311405311610e8c449a831e3c78d87391faa1f3c16a905a9a5342dc3594d2398ba1f745ad4c5d904613f2519c79f146513f627e8b5500de20945ae891116ae33c459c8b290da6317268acc6502b9342e3ce87ca98bb13f45aa876716b231749d389a11efa2d1a3f5c7eb0ff133e6427878693af3d4c4eb8e7099e333c459484fd16aa1fc42e08e3a99e320945ae4ced8d962d5a0c9c3db0e4a519c02a81929943435c6fb8e1689fb13f459c882516ba1b2c5ab86cd1ef113f6366882510462d7427e871f18c22d5c594806f16b2328462e44fd904613f430486cb18c113f6412882316522e5455d85a716ba01bc3af8ad50d9a2d6409b8c5d274e1d5c4d18b4709fa36ea62ecb59026e31725f1c75517c51156051809f0d6506ce0d9845506e933563c3825b04a92fc641b92c289c712cc2a58bf109c52aae1ed8c5e93af2aac4eb4cd187fe1e1a666c45f049932fe73b8fd91f15248e7fe89231252301c4b8909913a532be0358916995b36847178c8305ba30a46d34ca19346267c6d08c070309312620d8317267517663048c490bb2324e3678c75825a01da4d6c9ad13ad3136411806e87c3183c1f08522989331242738ef298933bcc3688a4098530bf45284c1f99223b121eec0fb18d6200c1ee4bd9a25e19d42ee43dd87ba4a325ddc48729b227a217bc80505ee31aa5dbca2d0c592ed634086871b022d6a5d9c90b0f952ebe07d83dd046a0dda5c9ce0d00aa1b2c90893a4971b03ec1e3860b18e9259e4b39300971703e40db41138e12044c40f4b8995da43b458b44e38a96138a554c7972976202c4ed89d91b42215438185791e352a963cb89bf136e38bc6038dbd0f9d10d60c1843495431b4c54ec13720352a5636786d101d91d2605183cb148a307a0a6c14d00311216114819c85d7))) (q (q (ReplayFast.packedGroup 6 0x202c4aa80ad0cba1fe43fa82e30f3a00c40a78b0515de1e144c49556815b01bc343865d13a225cc6d580ad165511be03786870b5e19741ed82ab101e116423789c713a223144b9862d1b56058c57e8b91199911be018806f0cba1fc43fc87f505c62cac50a8b0508de26c2155c65d13b2277c61789731b560172123c1371bca05d2042c06f0b82433412682ab048e409409b8b8f0109091e12382ab8b8203c432e82ab13b20f5661783978da605d2155c5c1219a03c436987c0848f1d9caaf40d99486184c7c740a98ca6091c2e085af0c361fc434380d9157e2cb456c85a71b5601344b7896d124e02a429240d98d0e194c2d787971f32202c55a8acf13b627644ee89451b4230bc4798e2f0b9217344de814f1846036445b424794323764502423f951e283a0f8c98f13561cdc39c83450a6214b415580aa8283427436e40878f3e091c48a404996661684024882316fa1c74369943a809301240a0808703bb1c8c4c340878282012404383cf18b2077492c8717073907760248141010e18249328602810f16840a08049010e18240f883db18b204c638785fd0c06077409841f195be021c5628b0d075e208c5be85a102822ccc3048b6715ee390c9b2833703e2008c11f8e690c0619ac8f08e70847f13d491f8dc9124907c657b83370b42208c5be936516ce390c56f8087158a0ebc0a08609009207c408386030c02143428786b71d1a1b5c36980f483e32b7c0a08609010e2b144118b33009a169c8438d1d01aa39c42ef864709963cfc6d5412387ca1c8c11f81228283208c96d804916fa1f6c55085a110462df40248b33101627747178d3d0da64ca2024c82316fa16845d581f115be208c0a08b6f010e2b142d08b7d0092169c24b86ee83e309d4411814109fa16845b787e716fa289459985a7092e274c7cc89db13ba193c3258cac828316844118b7d17562dbc04385a11046559430481410fb2004e00d89870db6004c5208057135a13947b58f27259607c43a4883c802718247a9801301fd05064118b6f2aca182404385a70b422df44eb86470cd639a427a8cb1131625cc36086811ba9021e2d0860f010e09d46cd848916660e5c586814115ee0f5400d86d926e613ba1eac3370b422d9c5b788230fce289427e89d313b6277443f8da1112e38bc85985491d9625846d388cb06590e5e043848910461f9c5b7860f16fa55947e38b830d0213d4a73880a810f1ba41ea888110462df41cb8d15010e1c4490a43978dd20f542d0882316fa2dbc3f3877526422e0407d90ad1a3a272c73f83970ff91dd65b783d510462df490a890704822d4496d8a9925921f145ae46e995be183c2d08b6710462df458686e916de092c641898517ae27744e98b8111ce2bda3a0d0e310b21b1a374cb0d02ba2bdc19b8adf075216845b38e430c1e37240ae882316fa2c345ca8b330b4e2bdc19b8adf0752183c09c88e3124a25b44d090d70dd22d4496d90e31b561b1c32381150bb621642658eea8b43401c2d088232ac9168659985a10d961c764118b7d16de03c471346ef89fa248c53b8f988b43208c304875f16fa168462c83cf0942126c36786d10d9a1b2c94e9429281a10522d0c6090d9e1b4494e933312b515169c7807689e726144d087031d96326c41690568663080c1374131826254d4aa6417982f20cc441190311e910cc61988c4c82f305e44118f4900de0cc4224c3db1e3a4ad41bb84490de65292225c4371e3a4ad221cc71f05ae1bbc6614331888e0cc20bcc17910463d220bcc43907ca111c00d87251c1a01543088681296e4dec27384e900fe1b440bc4439804a01bc223871d0a8a396401284bd049a10e441483a9066e111c037844b0d024b543d0824b122a116427992d70da21682279c4f3210910e6012806f0d020f3c238921504161d0413783170836104c0c18439240a52823a0c4470e3b1b2c198c33125ad111e411806f0d9a4b5c369891125a90cc648892d50ece201c7a48681089602c42a28331049a433460d8e591e9e25dc5e5898f139e405ca4c87f48663244496a88071e9202c422581370ece1a0425e833107b61c742798325134227640388fc3280e3d544388459121641bc638826b2a9a1d04a3d85ad1f610cc648892d5100e3d240588545089604dc3b38681097a28cc198844707b61c7427988291eaa0c944d08459039a01c47e1906f18e204fc13589391396553406a874128f630f49a54741895e01c41ed88071e92186c5c091cd269607447fd84ad0a6610743a04331889604dc198471d8d02112c09b87cf09e62682389c8bb0f951a6e0d389a68b431b3c0c1922a8a8b0e2c569444b969a0e2e346868300de009462e41138e3a1f8a06fc7dd138225cc4df8d0f29fa05fc26f8113121d024e04980df10022e5c07e82f7a2fe1782099c3d90a89037e049844d100a19d441080a717de1b6c4128a9b013a12449b494dd19d2083c1d380df026628f49de89db19161f940a8c44b163d04ce5bd8b3516e22b1c5708b0f0496491206fc0df16f62dc45709139161d037e32383f9181d029e22685a1014e2f9c63582bf244e3a6c24d815119d1029e3bb8b970ef63ce407e809d093645bc69d90ec812720940998093087a16840538b3116da2d6c3cb868710163e644ee86471c5e48845f340a79ad204cc049843d0b421f744e0897301be) (ReplayFast.packedGroup 6 0x2d7c62e8b5b083a28441a98aed0fba38144dc89bf136e083c6178e2f17ae53f45d08c9b0c1a2aec8c292ff16060ecc0e08b1712be0cfc384845d0219070655d8c5d16b64bfc58183b3033a31541bc8ad51c6e44e40dc878d03822f4c61346b9833610b2306c20f083a18340998b3886a731745ad8d7518ba2d6c214842b14220d643ef89b9137e38bca7e86b91a2e0d4a35ccc1121fa294448083528ccf1f3c3508a508cbb1a6c2094641805622aa309cc5d0fc22d6a01ec4d5007a26aa306cc5d16b61f744dc8b290ece304468845c396aa00945b4446d88da19a448245a1939a271c6d28c07101e4b722c4c9c112e6097480c8a60868f178427484e724323ee4368843483e323e41a381f086bf0d7c58481851616009458183dd0c9a38822a7c2dd0b01147e3268db489fb44f44dc435f86be33ca1eec82116190d7e4108185161600945818b0d0343193471c4185977e06840c2835f1f7906161af882315fa06145808b0f23a62c1a0c2c825161a0d7c28f83dd1046275c3238b07161e1b34584915d03090d7e27e858906be2b2c1ee8ab115fa01344128823161a2c3c01a85a715fe18242a78ae30b42149c29284cb09ea177c5238fca8b43249449488f112e2093484c802318b9162641181a1161e20a458084fd0d962c143b38afd006a2bfc0dc835f15960f7455889fd1e0610043ce879f18ba1fec384802312be2bea27ec51f15fa16240d0835f15960f7457186cb160a2ac402685a714d624ac7fe8525099613d42d08b010da613f22d0c6091d92180a2c4c6cb07b60d7c51844fd960a1d9c5848137274e24dc27e454f87b60d7c62f8a3086bf06842a78b0106be2c143b38afd10462c3c7818fd7026d0d7e365835e8a9f0d7c39189870a3d0d7e583854f06be2c0457e81a10c9a474c27ec4fd18b9155627384348a9f153c1ee835f10522c0457e8f951805153e5838afd06be20a47638f9909fb0094587435f87ca147c62c8725104620941af43dd8a3e183c2a787e9104a208c1ee87250f4e0d7a1eec5550a9e13f438f8b0507ba2b8c57e8acb161204dc5f14555904a2c344118fd7161d13f6411882506be1b342a787e90a3e208c307882506be2bf45878b0d1612033467184fc87bb147c0ae851f07c22c1407d860f222e177c32383dd09962e1c586454f972a147e57f80350341146683e85dd0da203ba279cf1b1c0214c46a0400d92de27344ed8e550d821fd43fc884d0aaa2782000c00d0002025a277d1650b0509e664c8b3901c631745ad83b90fae0d9c1078e290852235c2d985b1185e30c450884ef16aa1f740a789bf138213cc52e85810b062f5c64684cb0b862b5441887f503ea1d4c37e872116ae1c1c382851904f229b2279cb3901c61fc440b85d089df0ee426d87e3137230c42e78e4d0cce0ee43f189b9137e30444948888805300a4016828e89cb0eec80244e1952a0dda249c337206511be03485991faa1da42d2864b11521b04180868907e30cb41e4c091119d0e5e3268de285572dbc6f68ee084bb27044b989b7180e349a0c2c98513b206120e2caf301c62b020b8c831126502f666b8af28167087452f40a9918a4022008c5af0cba00c466f876718b627344e78c2f23422e1c0fc8da11c5e53f41a184d509ba00444168c9b09e624e43e5878f0d1214d44684097995e1382042d1f3152500d64118034808b301c462880f10162554314862d038a15f453040358b82197404b8179015203c462e863b006a011404289d9016630bc47987f91ba618b2042c09702f202a40b880458b8203c462e804500dd00d6037809701521704078803502f21fc432e8459264a27644ef8c2f12e621846d58085238a076c253408580de025c0548459264a021423880b393b230bc01a865d0d9a4c62054c65d00de025c0bc80bc806b00d404b80850cba02a44ed89d9128a30bc3fa87f9083a1ec406a85cd0da64d82054c097006a05e4037880b0da602ca01ac085012e05e4037865d006a17040788179010a1fc432e89db13b2162461787ea806b4c9440584590f2e31c45968b4b020e00d46d540458fe2129c32e87f117560aac0228d931865025e042806f0fe2170432e8097015203c462e868704ba064c5d58f990089097607883c90a3e30d4a218728817b1b4c36582468153021432080971c821b4c3658a57026e0214037865d0b82124c63c4097810a19742e080bd015227344e8894512e609743208fe5012e01ba12ec0a9138e301c4e68945017a021403785c101e231742d78687072e36fc78a40a9817a021412e80a9072f241c653425d8cba1b2c1cb40a98b8203c462e80a900dd02f6042806f0fe2170432e80bd04ba25240788c5d0d0e0fc45968ae7156a1e5c5de94f887e301bc2e080f118ba1a1c2d7865d1b5625bc4a28f991e29097604287f10b8201bc32e86410c1a0fc4430825d16561ae47cc8b60817b01bc2e089d112e602f4320860d07e209745d584971b5502f64e88973139a251403785c1129203c404bcc5d18821a1ca7c94e0810b17040428097206233c204bc65d00de02f44ec8c2f0fea1a1c2d788f30c52153c3fc82e30c5a06444ef8973010a1b7c04b802f096601ac48b8dab09c1025e05e89db128a025a05ec06f0d0e021405e817180de1b3479440bd8d960212056c0bd031e05c2042c08518ba11bc03786870556)) (q (ReplayFast.packedGroup 6 0x154c4db8c07033f3fcc0cf412b9a4604ac22c8731001a2d7c4db8c0717862032095c731001a2d7c27a814b06962f0c69189b70256301c5c78b8882570a944dc89bf10aa2f5c5f68d6719da2d52006c82102560034594415b8c8e176c40b400d96ba003462e8b5b052a1f844e08973137e38bc4dc8c2f0bea17ec34082f9142232ac6da87571e1e34f468b81e3102e1e4c16d815b12a62aea095c00d08fe13d44108b5d0aa626fc5eb85eb1039003627a800d0cee2d5a006c50f1ee61b5c2868b2902961cc462e8b5b02561c8456a8043076200341ec80ed212d003662e8b5b09ea14343f289bf18de24a40e98b5d137230bc0958abb009a2fe429284cb001a034c0ec8f0d0bc21b2c3238174801b2aec62e8b5b16ba1f944e08c8d191604ac1a58a1101aa02646778f0d102e1afc357800d16bd074e0e983d90e3d074e226812b18ba2d6c6748373013203b41078f0d15763cc40ef81d30b8d1c861eb86cb16aa1c8462e8b5b16ba0a543f089b914fe2d52390cc5d16b6113467483730132083c6be8b388e3f29bc55d46778e3e37420a5c6770e622c0c62e8b5b0e420214133826d16be052c3be844d248606b422c89f2835b0f0c4ea8c51095a04bc0d6414b98ba2d6c5ae829502963c2436585c48e432d5c33b824117621c7e5eb89bf1a4519de5818613a2862d7c90984591a4626dc6038f55101a203c5ac86d31479168e55d8b031eaa11649098aed1a4626e44df8c991c5e184c62e8b5b15763d5422c921315da0ee46c186932236284413a83cb242a2c5c2d18e170e12231c55287cf0fa61d6c42b461398ba2d6c6c1869322363d5456a83bb0fca26fc637800714c236f418484e5165117ae3db87bb16b237445ab4551a0d648ec1618a92831319dc0c4410d8ece1b8c08687f68977069c00f44b796aa2d6462e8b5b14222d743ae82950fc23c2c4dc89b7191610746178855187e39542098db1054a0b24330873d059e156c4978533097612dc2f5426b98ba2d7414a8b5b16aa284436d875d21fa184c4df8dfd1ae62ca471786630cc2169c53841b996aa295c371412184d60482042c82116ba06e458b808515da121c30a8ad518ba2d6c0ea86cb16a9075610e8e04837320845ae8c5d16b60a543f089b90aa22bb4042cc5d10422d7414a81b9010a2d1c3408b5b08fa314430a810702963f4459c41b983720a5433741b9904231745ad88ab16ba075413381b9162e30bc2a88aed08fa052c7698b3922922d620eac1b9162e31745ad882122862d7457682950c8106e6531848724761ee400c81b91df60e940ea84a113d106e691d8a630f7200642438ed304d64cec0ea81b918a22bb20dccc5d16b648ec1338ad514c61ee400c84871da609ac99d81d5073e0e9c3f281b916b21e34508882116ba1d5c50d471d8b3a1e643e6471781aa1caa052c24101491c466038ec28dfb556c8b746ef9aee1a6e34d841a8d7b31746408b5a8cdf20845ae42798fbe26e460890b3137e2f5c71788551e9e1d5471f87370f9e326ca7e94f322a1025e55d829518ba2d6c5088b391f3a34346ce89b90b6209e46188c2f0ba2247c04b4553852a184a220cc0b1fe5034623980d087330354647419f98ba2d6c14a87df137e38bc4dc8c2f14222d645e187571e1e383ca0e907f033e0b6c2a9842c83a311c40e84353aab6499a0e8cc510882269c5c8414b87860a5462e8b5b1e72052c55d86ef15362e344b3841d09d225d468f414b87863ce456a8b290296083c0e8923112ce01fc8828b55045a0d4c04c41d198ba2d6c14a8ad5165201340a5820f123a09048a181d116be1f844df8c6f1e620bf44db8c0702720f0c5088547073219bc68f864709d2178406a88428cdf0c941a5841d05b605ac21685810ade18143e54399841e31745ad82950fc226e46088c8716a907463f089c1191a30ec7bb414b809a31745ad82950fc2270464689b7180e26e461783c306e60ddc20e80d50ff2323c0a581070d7a32dc5af88b5101d05ae1e18a45095a06b40e8816a86a731745ad829517ba1b645ac429586a631745ad87f10cde2b541dd83b116060e645aa82950ddf31745ad8b55157628449d080fb1536279c9ac8b172462080c2a391431cba2d7c7a487dd137226dc4e08c8b185e301c4b98e550ee618144aa885a873331745ad866f15aa0eec55d83530dde1074918803f1672348c07d84e9137230bc1cc46ef86a631745ad866f15aa0eec55d83a7152a0dd2337cc5d06a60e9c5ad866f16aa08d43778b030766138455d46ef86a619bc5aa86ef0fe2205c11a93f5083a317454f8b5a8cdf31743778b5b0fba26e4617866e8ddf09d462e835316b6284459486ef16060ecc55d8baf27422d5458b87dd137230bc68089bf1c5e169c3b38e3918023f0c68b866106022942377cb2906a609d462e8b5b14221f744dc89bf185e38bc3778b17013a340460085470be2233c37e8f2316a91bf62d387671f86345c180832c8ddf0d4c1d38c5d16b632cc4348b55041e38121a9c3a718ba2d6c57683b7075a0ee456a8abb15da31745818b5b06a631745ad8b030fba26e40158b170f122d1c62e8b5b16521bfc0818c6116b254ec61586e98db252fa1acc6e506b21fda306cb170aaf00ac4dc8d2286a72d5c01b82c7162d07063b38e0f016a1b8c3ca85570ab622e449791510e7a07dc158410d9222) (q (ReplayFast.packedGroup 6 0x2d640a581df1606348c48389bf136e2f5c6038bb10482168a0efcc5d16b60034576803316ba021437f882116b22d7c3cb83ed14220cdc1d691390fbe077c7db8c25137226fc349869108ca32647178bd701223b2c5948c0911463fec3ad8223044108ae26d87dd0b4e35f468789b9137e087410f8217125229d429380db11ee4a220a5cb5f18ba052c5ad41df8f1e09e2042c03316ba208404240978ab61d6445840859652003462e8b5b162e12f413a8b5f0fba26fc4db8e2f180e1eb43028cc901221e5c47a4033801a2bb43068c5d052a2d6c3ef89b9185e00cc59c814f18ba2d6c0068aed00662ce40e982950fbe26e46188c2f0fe2205c04289c112e626fc5eb8a11012e2b548c287ab0ab6160408688f9137a24b20e9c4290ede101a04bcc5d16b6003457682950fbe26e46188c2f00662ce43f88817010a1eac4e08973137e2f5c5089185029e2ffc6fe85810ab6025c1f1810d11f218ec49687891d962c0a086c799051502161aa87f8806731745ad800d15da0a543ef89b7187e0214086878d0f2e2d7c01987d7066e2c0c1e582631df648ec606927f0d02041c2f68b46806700345768c5d16b60a543ef89b9185e02140868989193228445ff81d3216a347c3fb83630c8e19843b385830ab644ec43788a10065074e0068aed18ba2d6c14a87df137230bc5ff89c112e626243cd87991422074c3b687f31b01074e0068aed18ba2d6c14a87df137230bc5ff8275137e38bc5088de30cc2294468b8b28821b021413a8c5d16b6003457682950fbe26fc5eb8e2f137230bc086803b17fe26240e9403b8b4a00ea0e9ca1114a2070e17e8704821b369c594408598ba2d6c0068aed052a1f7c4df8e2f1372215461783ed14222b540ef8245049202145ac878f03a61d5c5cc8739131217c4115408583be09041f68ad5010a2c0c23886ff0db604340e183a5044b1b6409641c3852a31745ad8b4711ca070c5af41df87da2b540428c5d16b60a543ef89bf17ae2ec45ac86db226e043658184710dfe1e343cb8b5f247604340e191870d5a0b0c37741c384be09bc77d8e7f079a2eea086c471247630ac1d284a104de154422a408598ba2d6c0068aed052a1f7c4df8bd7268a257464e400d810a2d7462e8b5b052a1f844dc8c2f001a2d6460881c316ae043438041d9886e0de41ba83d70475070e00686d316b1052e7a48de0810b00345ac8c5d16b620845af80850c2609043698b5722121f72095c6d316ad02160068b590da62c0c4108b5f18ba2d6c5ab8797010a44e456a40bb817620b2042c82116be2d5c3cb8c5d16b602145aa8cb307f102161eb800d16b220845af8b570f2e31745ad83f9014e21a459c820f1afa2ca2006cc5d16b600345a38731069628440428b550fba26e44db8c11185e2e8461f81c316ba0a540ba8d51016a09940e988170cc610741078133085a4bfc6138b03067e3aa41c881f5025502160ec8b5f0cde052c58181d916be450c120808516ae392c2a941d9801a2d1c8b08d228297052c5ae81c398ba2d6c0068b4710424b1c5af414b98ba2d6c0068b4714220a542a989b9136e30bc5d08c3f03a6052c1eb8cb3046a2c5c19f8ea9025627ac31d8f1d06ed04ae680812b0ab60cfc1b6837082972ca456a8553136e30fc60389bf17ae26e43988295001a2d1c0a581d9044a0e640e1833f03be2d7c58b822f046e11dc894838f0592220c4f28b56873331742a989b7187e2d6c0068b4710a60a540e98ba1137230bc1be8a111d520dc458b838f157617bc6138d89179213ec8198f4b08d90e3e21b82950fe231745ad83d927420dd459c881701aa36421b8c8531a0204ac1b8422598ba2d6c14a81d30aa626e4617800d168e28443eb863b0b6e16e41b6882d044a4e8458b8d010256156a112c553138232344db8ba1137e24a414a837d168e2aec6138bc9009a40cc85e90bb0f9507665d0837d001a0d04121885d072223e4157822482972b542a989b7174226e414a837d001a2d1c1a5820f03be0764121839111f2052c112cc270c764e8458b41d998ba2d6c14a82650dbe28440ec822506da2272132c76505be3c2a0efc37d18ba2d6c19f8b17086e41641bc8abb184e0e620eccc5d16b60a540e98553136e30fc5d089b914223aa43ab88531bc63c2c33182df06e1074e33087631bc5052e0068b470aa626dc4dc833f1d522b545d089bf125230bc14a837d142223e431d85b91e1e10740998abb184e2f240268391217a090c4168a3682571d942128f0a801b052c398834b03a6076462e8b5b001a052c1be834b14222d7414a87570aa604ac6f189b9137e26dc4e08b5f0c8e205c6178e2f174225cc549928f1e1e181c55d810720aa2ca462a8d3d1a2e2c5c3c9879505b60cfc4af8953071e073438441d398ba2d6c0a5834b1422077c5ae81d3052a1d5c2a982411bc626e44df89b70cc619846178e2f17ae2e847878bb116ae09945948ad517c234f42c0842d0f2628dc7a341df82961cc41a581d983b22f0c69189b9137e26dc42a8bd7180e3d547f98459162e2e241528bed16aa32cc3658ad5268a2d5a0ecc82116bd074e62e8b5b001a052c1a58b5d052a1d5c2a98de3137226fc40b8c2f1c5e3c3c20e812b16be074c5ab8e7d1651074e3dd9283033f0f5c2f3412b8aa626dc6038731033d00360a58731069600345af812b16ba) (ReplayFast.packedGroup 6 0x12a402280f3030a2b448668edd1b46202a079c047104a012401a90ee81a730bc018404781a6011c3c680f30db6055436c8177030605f43a587b5082604d4323841d00de3d2412786751bce0122127d2170cf904d636d81550db2033c36685e109da01f40ec86db0db20a6c0aa80d30306011c0be87b51e92003402286d30d9a1e340c2882500de04d40244155808e03cc6e24135894e03be077821481a7011c07986db01a61b640bb8dc481a71b6c02380f301a601fc1e98dc50db2033a069c6db01e60afc06983771ce1034e0798e95088a0afc03e86db085219f2050c56b1211011e07986db049e10ec16180450db21b34369874f08da1054050829b01a6176c2ee912f0ac64ccc4eb851310461294358859503c2011a069c8250db6093c21d86d308da1b3441180d281df04444a78aae81a71824024800d0c9a04d2050c0f308da105436d86d30d9a1b64127843b057e191c0da8c6b00fe028407780d307a61d0c40e813580de01242238045001a03cc0c28b91094e471419b815481df093c07986db057e31ac024846d082a191c20e86d30d9a1b6402280ef0309028607986db049e0afc635804908da10540da807f0c8e107436986cd0db201140c280a1026a03be06a828d01de208c8e28469066e0af209ac13501a511b612786db0da61d3c36c843b05860afc0bb80cf02fa01fc00c83d308ea159423644758db61b4c36c80cf049e0afc0bb807f07a60b0c0be80190e9e10ec2f0856308db144c2ca88230d6110ee16182bf004647ec90280190b161b64548424f81e61b6c12784298db2060c20d424f81e61b6c12783778db2033c20d424f86ee093c2b5855f0ea1093e07983771446093a1bbc5e10d9a4fca127c0f300fe1b34913867d27e61782079c0f30db61b4c36c8183001a1b340bb80cf081a11640228185104a11dc95a837700de471412784a686ef39c41e9867c849f0cdc89340f38db61b6424c8045030a11dc037824f104a11d4068837708b21b3420c86d3057e1d143a780f301a6041c09a8429238a11a424b833707563862214c60f09da292a09ac3d3026a183c5e7829a87a7182473c40f3801a1164079933301de01fc1e985870b1e10ec2ea8428887715b42eb8429a79a1ac21e9cbf5238a11a42df84a686ef1b6421b828d2569093e06891ad0cd6481490c82bf083101161bb80450f8a0f3c0228377049e31649b98f5307a610a438780b688530ddc0228023107a419c241946a87a71b4436585d8849f0ddc02283d3049e1b4436586cf13da033499984290ba610d2214c04506ee1b4436781830bc219aca45424f808a2094024817906ee00940378023049e1b5c36a8183085211642418047216e191c86181748853511c99d424f87a601141bb802313da093c22c839d04161b748e680b71101093e022882500920094a39817914ae0ddc0378c7d128625dc4e3841d0dca1b8c0ba820f0996191c69f85e124da093a1e9c47107a5101e3928723016d0f4e68383d3008a346c99d81830d9e006a022c823008a0e8641280488537183c6ff420989120a6a022c0450d9a0f3c615921508e20824367940d189108261048ee708364a9c21d801e808b0f3c61583a10fe2003403784970c9a01141fc8a57243d0fe636c93c8808b0f3c61584710fe201bc1be83ed0992091c2da86d9008a271c3fc841d1d7e503493343c7a10612021d0c6cb001a1b4c1ccc06f0c9a1a1c123437787321b6c1e78c2b0dd220940248035079e30ac8668377104601bc23d863b001a0df41f6801524ce107440b80451be10dde1cc830d079e1b4c1bb439990462094024806f219a003401a8b3f19c62c921c7c6d90e8a05dc20c43778db60dc636c8c74861b2094024803509510a5641082550d0e0034340843d100a2fac31f426b849a2c7a12ac06f16f502ae298852d015508867ea855a83bf087487e8c4506c6066c4bc40778742342403b41d584aa07ec0078d2e81eb1b4c36b86d501ea04b466283a483833c74379945283731b443658a95297e0f1c2a2417182e214ca042c8050067104c15f8c6a801b31745ad800d15da08845ae829500661f844dc89bf005638bc58b808516b2077c5af8477103a1e343ab8d3d165104ae23b8ed2806700cc5ab86cb001a2bb41108b5d18ba154c4dc802b162e2d54095829516b61d9c785841d1df904ae34081b916be1adc2b7812b16aa00cc5ab8c5d04422d7414a8b5b001a2bb450885530d7a3edc4dc89b7061a30bc0158c071cbe1dc44c48b170b021f2c3c28b03006e075456a41b980662d5c365822116ba0034576855716aa00cc5ab826b15260be462e822116ba0a545ad800d15da28443ef8767137226fc6088c2f10aa38bc3ff86d316b206e445293670cce1e4c0e0426b8d0231741108b5d052a00cc5ab8b5b001a2bb45a386b108aa1acc3f0856f137200ac58b8477025609ac36984b6851706541b2427990ae29e4363426584c212b2110c82116be077e594812b16aa00cc5ab8c5d16b61b4c5ac8bc30b4e3cb20a5c715028504ae0198cec810b04ac019c03316ba31745ad814b167202141f686ff001a2bb450887dd137e26dc5eb8c0703be2d643c7870510422d7c6c1948519921a4c1848a61066e271481a41df829600345768701167231745ad8a1104562ca20a5c03316ba1bfc049803316ba02144108b5f0f2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c1268049011a00d4574802b12da238c19c947b104601bc06680ff18d203640828ab7030a1b241d58f8b027614aa07fc08d009200d44118122816309dc12b408d821e03fc0668023049a023424488230412209403781851ce6012422f81790b42203c369932b13b223e4058842314f904467808d3c821f208c0668023049a077425e40ff8d96033606686cd01fe0464011802500de03c40b982d719f6091c4128049049a4714088810f13b24ef40098129222103fe08c8025019a2094024806f00ae05e407f8aeb23a62bc207fc025104a0124037805700460934087842312da268472986cd094e36ac87185a723a628645b087670cc229c469640cd82322094024802500de008c1268247019a3ca498d810f13b1033608c80f10c1205cc05b80cd0dea0f9c07f41738232009403780f1004605ca123c119004a01bc412804901e2008c340817905ae05ce5ca8c59130e0f3c245412380464d0208cc00d00ae008c126882300de1a1c41280490c9a048c08c8af082472094411806f001a012432686871f32015e02b8155164904460118ca680af208c02b8b2700de0444412812302ba2eaa0b3c64d11e630bc011824d180234042c185cb12c218b41fb8fc51459057630483db14ce3162098c6810d0e10e4006412380ae2c9c037811101df0f6c62c860915561c8c07788130261044602b8b2715ce20940888c5900460934003893f02cd0446011824d15ce2094024802b13b2238c02b8b27074e32fc7d3408d804643241264057904a0234088882300de015c24486d700aa1b2c091405782220234011824d000e015c57340ef8046093441180ef097904460888823009205745678b2d140a008c126806f0f2e001c6af8ae713b627644ee8da111e638bc10c89bd0076308c0b98449001905ce1c58023049a16d43268bb682bb2cb4024808d0046093408888231e4601bc5738797005627646af41118fb62eac14d408d8716008c1268185011a208c412806f0092117c40789d900562b9c077815d175e2eaa046c1850046093419f838b156a28140888247001a0094412806f0092117c407862513b627646d28951185e234c8df85ed0b7216dc4af8d01110e24641b6825103f6141c205808d02e5091e011824d092a25444ed8823188e01ba0daca2d01e504d6012800c81e718cc325862e81df31946bf40578d96204a023c4f50521011634883608047015c412804902f2008c09a8045008e04dc411806f1e52276c6d0947d104a0124411804700ae04d403781791e52276461780f31312091c4ee8e2f13b601140c28bff036a191c33080ef0c9a0034127834701aa0ac479283e70c1e0332158c9511b4a236441f8337027204441d5908f1e6e300c1c883670b0612e42dc81f51061093e4128049008e015c09a882300de05e479489d9185e03cc5ff824713b6369446c8023008a061419b87830a22225c17583a90b7216dc2348c190222160c1c88243106103be0da8647104a01240238057026a208c03781791e522764617824713b636940798045030a116406887bf01de003485b8411081a15a43c182eb08d106d64128049008e015c09a882300de05e479489df12e636ac7838b2e81df2094024804700ae04d4411806f02f23ca44ec8c2f13be25cc75e864d222a2cba011c30d01e60d2c02b8047036a183c02a882507ca208c03780ef0046006c20386110da248142aa92050bc210a4a5b41b58742015c09a80470fe21d7c41186f881e7209441180f30369091e01a8047219a3bd2079c82300ae04d402386f9009200d4411806f089603ca102c20513c506d602b8135008e4c6a063c7130561015e0238137036a015c30490cd104a01249948817006a031a02bc825036a04d4024803500ae208c4754057826a06d4411804500de011c9948783009204dc1238185049e003415e8b9527420bac2888057238a191c90283a924060cdc63c87f5059e035423389cd139e289c43f8e2f0856158445842bd826a01144eb8dd505e21a8c068424f808e0dda123c825009206d40238a57026e006c12341b5836a0c340aa81b5219a003409a8047008a061459f8b3d15a24d144c28c2f1d7a0e820dac6cf0da2093c3048047057a4ccc2ee839900f206d4a434399857a4ccc1cc8609104a35aa1ccc2bd29fe4ccc30485dd026a011c02280cd09360bc215ec609026a266a127c609026a1b44067940d1dbd04d63658135008e295c1d041358d96209409a4247801a208c11ec95700dd04d615e8049047a011c09b824f008a04d4012800d126e17a209ac23d009205e4023878300de091c32381350732003209ac2bd026a011c01186d705d60f7c2f088dd0853315c69443df8daa10d2175c60f1a9908f61ef800d057a093c09a86d7047a011c412878300461824022882f02fa315c8f082eb0c064f942869205086a176a1efc823008e20941bbc39900910af609a843707b6179a14dc82304a9093e09a824f07be15c2127c6cb049d03be023804902f204dc40589d9185e00340778b4d1476383a077c04501de0612127c1350e460f9462c8045104601bc0238825009205e409b880b13b230bc2448185016205d400680ef147505f630483d30bbe13b425f8e68826b04d40aac035074104d6411806f01e72c940238b3f219a003467183a0808f03cc411806f0f2e20940248035008e) (ReplayFast.packedGroup 6 0x150c00643e18a7a003216ac7f10f1e3d5c02cc13502b900b6016805880c30b4416a405180c22432014c02900a102362d7808c86d71e3c60f400f801e0daa1efca8702b5000e00189ae819b03340ad407980f2056a043c465010d020e250808287b739d452743d387da4ef21e8c66502610c86190826a879f4aec0ad43a98fda04da085c07d17e10016002810a874300bc52d4399826a14821c8c07d09e10e2e0178a52870711e467b437787ae13421b6c649178d0b5e1e882d686cf0e0c0bc4361943e05e215cc2b9026d0d1ea76826a863752d40aa4317a7560412186d4b302610bc6a54826a85d74d6c12a42e785ce05f216bc129189d0b0e3ee8db5066a26e44db89c10cc619846178c0712e62ffc4aa8eb110b50b0631e800c82ff169c0f588911126213c027859b0a4e21640bf879b0a9d0af6322800c856f4e8c08c8173020a3b0ca628bec8563369c0aa429b8252475214bc0fd01dd0a461ce83c3079612f2009c013213d09ce0098a1284db004c542426980262a2212bc0131769093e009894a849b004c546415180260542123c013095508f60098f0c8183004c06040e78026039a106c0130cfd082e00982728413004c9fd41dd802652720e8c0131bdd069e00993868327004c98b41858026500a0bec01315b905e60098a2082e7004c5b9416780260faa0afc01316150576009882682b7004c5bc415580262cc209dc0130c2d04de0098b4e8267004c30c413180262d02096c01315e9048e0098ac2823b004c396411980262db2087c0130e4d04160098b6481ff444423c845a81b3193457b40cd97460362012c025001a2a4c06682c321fe10743a881630ff214a44b1862e81e316d48d040ef941e178206ccb51173e01ca066ca9310363bba040c4db180901e64c88b0c80df004c012800d169e16d45448b791e8618a202bc0131b42322c3ef867e808701bc24380250086027c02b83a504d20c5c136841308361b740d3802080af010c051806f090e0094377831706360b0477d923b074e015c09685f7098601e40ad81d10b8a01bc63f93290e1901e6009806f0086009405184870dde0c5c02b9247054a00345bc8b732afa2db477089cf132a3cea02bc043004a028c24386ef063601e2021c025090e020402b820d008502de3ef89b910aa1ce456d8b6321fa2bca02bd33b00ae1972040cc0d090e0e7c1d383a500de0094006820b267609bc36a80cf26524d6404087e309fa1c32040c01316f22dcc5b28add15ea3af45c288a480df121c03783a501023b9c8358317016e1b2c13740b780de3032040c06f090e12841cf407988aa48ea037c487004a01bc34d841280df1b44243802500ae0c6c91d8fd308a9015e99d82c900f2269a021d2a700850126012800d1686205c8044043882612ec20d403580261792011c49516a1006e21f82b70831004e0118013026e006c006882510460124994823c80271b2c009401b8046004c066803507b61b2c00d8a3080471b4c009c01300460032009c3a1008601bc5b080131696015c326808080df010c0098b4b0b6a00d406680570b4e03642e086df07c204144128abf15b20124026864d222a25bc4b6892711e644f47fe90bd0c521d5c27140238086004c5a58057004a2094037804900464e9c8204023808600944128049019a015c03780131696008c5b08767023a3c0c3c686db01de481405b8a3927e63ccc6eb40ef819a00d41ed807d0db202742cb40b7819a00d4a57802324522562009c035019a0f6c62c882501de03c45c0815d016e1ca400986db092205f2078c04301de2094024882300de036402b800d0c9a338c5b58dab12da30bc018854c81df00d407780cc81b3033401a83db00461a0406c8c5920ce208c0378687001a1c3c16b40d9904a05e40244043806a1bfc021827501b21ca46268131019a010c13a86ff01b21ca401a815d00ae010c4128c4d01e203fc02440d9806a0334412804907b631640bc88230dfe01bc0218275004603644ed8f2924de4ef206cc057021e00d4066882500920f6c62c817901b2010c13a86ff12a23d84a0c813724de0612087c035019a209402483db18b205e4411806f0086015c07fc0d9009a008c1268a0d0f2e169c4058ca113b627744ef89271c5e25cc2cd8c2312a5036601a80cd07b6015c411806f104a03648e990930fdd036602b804304ea1bfc394882300de00d407f89f10f2e01248e98ab9023204c4006880b01b2255a07fc04304ea1bfc0668035172a0f8439440438dfe00d406683db01fe208c0789093104a1fbc087812301f635741e98043052e48c40994123819a00d4556810508d1046606680351702057423440ff904603c437f8035019a0f6c412810f18b203fc0ae872881ff00d406686ff01e204e40378825021e012407f805703260464009800d0c9a3e6208cc1390dfe033402b89d70c8e3e62087c0cd006a2b4c25381058e4a2e4a07fc8250d0201bc01a80cd07b6008c02481790c12316416b849702be2eb2078c82300de474c02b40d993b627643b68da1137a059a066c1550fb60a6c1d08057019a003477b8400819b03c402b947b006a0f6c8128137167e1d5c7e78dbb0d96268453f92fa806b209401a408d8d0e19246d5896f128a2f1c7ac8aee806b208c037808d019a008c1268049006a2ba401589d901b205e46c18ecc81b3)) (q (ReplayFast.packedGroup 6 0x4643a984a30bc60df413a81790eb61d6404885b30b620ff476189db13b2277c46c8da111a621544b98659025a1224157873f07d6118c23084450af2359a1f5c49708060fac200848b083a29143a4829b13f62012222c13f018224e498743fd8d021a4c34883fd1ede27644698855091a125a1fec6910d2605e422c846110e2217c384813f0182242c4638921055e0cb4697899310aa23646d089a11b4e1414385824103ea484c51a812c8123225c47c8f891326268c4ed89850d261a447b78e1710e21c2409f8091121623dc4638921115a0cb40ea8da70e1614142588d24872305cc08c839102610c6636884bb0632122ca448a2f05790826104826b02e604640da813100ae120408283fd08e2128c2528841020a090422244a584d604c434084a3120e04cc2c88600894704dc134945a87fb0824135817d02e6046400981b50262015c0af824b09321164233846507fa21044be85af0b6616c42d68691130a26343e587870182326442a88e9121621dc69782a503ee44a4096826d19ca297c08d449982fa04640af932702e508260be81730232004c24c817300ae06d40988481020a201c25e83c3023208244ed8ec3094609a2104c20909471b4426141b5836a132224ccdeb02bd10261529128818f0c1406341b58ea606d421e88050c8e106c54e840888a736ac0aa444f823205cc0be820d268a09040af8471088b16441d244098d0e3e5c0aa41b5890204140da83c485971b2c08241b5836a09ac2408105100e015c0b987530dfe1024402867b089a113c41b84510932128c25e84e90bc20b2c0918fbb02aa4b3c09b42cb825a05cc3d0826b0272315c7ff8e47087e0b2c3408ec31896276c0af8da50889102634381730f421bfc0da826b00ae05e43a988051e5210743ad87591f1210244ec444588be0eac48a8bc9048204dc191848a836b09ac240810502e6015c0da83c58d9604620dac41b0d0e31ac1678453025a191c0bc87a10eb2360c4ec88d311e621540da88f90e6a14bc20483c50842217a1d7c435096d0d06aad84a6853b0cdc135804302bd02fe3ad87590ab5015e240810500ae02a402b8481020a1d4c05f815f066e04b482c843707b22a04a48831100f613244028101094a129a05fc0570902041423883cd19fe0e7a054c26b048e0ce40dc812c80af120408280a902be0cdc0968057017e114c26440bf8152091c0af8337025a1d4c05f40578152057c19b812d048e1d4c02b80bf9a42132202bc131024602a40af8481020a091c19b812d196605f41d78437017e056c41082550d96191c19b812d0fae05cc08c824b268a015c420898513b61a1c6189485080e10d42e684590e2e01fa05fc6470262120419b812d06860d0419f8123020a05cc0bc87f10eca1d8c222813504aa1b2c08c8013049613443498691017e3dbc22c8465082a0304aad84af053a060a05fc7d713b627644a28da1185e17342e4870b0ff212c405f44d18ec63b0c6f389df13c225cc96640a98152132623a815a89871b2c64941b398ae178427386d1030506a629482c0815312040828753015209ac19c812d104209541e1844d100a2a743238453036604c44b3954f080e310c4a040a9824610f423889b5100a104c0b181a9039e191c4108255153a12fc05484070c6e0992054c43d1042095440289b50352058c2388413078604b405482bb097512fe3eb86871c4a202a25dc6cf030502a632387d718d601fc09884071a261a1c0548940803f06a400f822d096f101c03f44ab8042007c07644a788320c641024101813e081408044a58042101a1c8c6870b5e3e2200dcd210dae10d420386d500fe060c1c8801b01da33f4245823c892f102c39f81630a520af2246c2ad055e0302245c40107d600621dac3b5024512260bc8947125a23b42ad92cd07824002243c65f1c91120636f8480881323cc42a84090c4e18840da440991e6234c2048735055e03ca1dfc60b0c0e315c28683be88f30b049df800c829b3fd44e4943d087d03d607a86d710321b541f5818302990f163eb8627081506d639f8629055e16ec0da434591e60d142988628868b23cc47c9009068a28b21b8c47901b20f14410848d24924ca436d83c306e10f1606c882126522a4ca988cb7025e1ed20a0c3c5100a4fd41ba81b3045208c46358140890305cc3aa810488f3208423c447b892a2ae223cc6d30d964ca223ac75702e511b6282891b124220b4a20813e88d3169c655861d0d91116e324808088af1e8c29b41f1937207c44db444b8b6a3412030cdd1116626146d08c1111e621544d186e50e6e2fb47008fd50f9e14c482d81f700c1036609687dd026a208406c8af7137230bc9c88c85026a26e44108c2f00622bda224c34b07720d1c0158ac4888f16bc836916a881f1f744dc89b718620c7661f8c070b5a1a346bd84570d3e255447b87ca8617397418e89d48397072c383830b19aa002c4d2402d805a1f5219dc32b081d018617d806080a30194028408d8b820232001c33b0005058627f816083731b3c0dc401f8c36007a010c61b0041111630d8678801b190c006443f8c7e00320c1c183001910ee29f800c887319ac00644358ce60032214c639001905ee0bd800c83030604006441b8cda0032206c53b0019101e338800c88031a9c00643f78a8200321f5c6a300190f9e29c800c87cb) (ReplayFast.packedGroup 6 0x16e305882102b604d409687530b4e00c43268937139a273c4e8878d10fe38bc4b98d17064a0bd4193845908ee11fc135805b24f2230c0b4811902de05b416883db14d90c9e40e84ad0d0237a217ac2f501421e2a172c7971f0d0ac66088c2f06b10a9e2d787dd0c92340a075c17b058a06dc07583e5001901b61d3826d04ea020c1d689f9014604e406c8af9062e0c6c153875318da414403682790fba26dc60389bf125238bc2d388330f0a203c15c8a6917b2212c186804f09b6149a153c31b01060eb44fc826d01b22be405183170ea609d457b80af8b4e31b43ee88a90f3e38e44dc86630cc230bc52882db0fed028e05180af0eee020c1d680d902b902be057808301460eb406c9050815f0c6c051875318d9028e05180ae852b3fcc405829504d5028e410815b026a1d4c3268ee113a225cc05181dd8d02114a051c753014607740ad81351dc2273c71782a7064a20743c682b0854f1d4c13680a3010604b41d5812303ba0a9c0ad82e5064e00643658119207209cc1aec2d502a90c9e0f68e51024e0bd48f481e085cb056c3bc827302aa0b541e242a782b604d40f5cee113a225cc3268137222a0552051c75307ba208404180d9075a056c1d5812302f204d42b780a31dc227444b9864d02aa445409b8a9303d604c4305868b0c02142c36894fe83d7169c3268ee113a225cc4e68945139e16bc6d5953f22d21724830874d0d921a241ae835b099a21640f58a79111e0c9c40f82a705c90f761ee80af82aa02bc3bb815c815f0f74041812d07560bac1d38273153a05742d381230ea60e6c0f780af19222032057c77f0ea6117c057826b064a20043e8829519450f763a98083075a0c6c0ae877720a231b2161c459182d02be22c845f095a486413540838106057c05782c305d61f744db8c071eaa1b3413942c382be0c6c57187dd138225cc4dc8c2f0b4e0ee44fe813510422c34326851f13122ffc77086c90d121db453c417f82f610fa057c08305860c6c0af8ae3077227f413682750fba169c4df89b7138238bc4948c0712e602bc6da8cab033206fc0bf86cb160d02be1e480ae85870c6c0af8ae3077227f41368275161a1f742d389b9137e26dc617802b1c5e301c4c48bff058607341e48b0f08d604d44818ee10eda1602161c15f13fa147c1618d8a83973e6c1b4408382be072c175808306360c5c57183b913fa09b413a83a70fba26e44df89b7185e38bc603827907ba2c3440787670ee2397c4c4869314d2156a13cc45904f10f760af831b15c61f744db8c07137e24a42d381cb05d60c5c1dc88a704da09d47aa8c2104e60f74414869317b20c3426d8527101a013c3cf8cf887bb33640af42798fba27044b989b7180e26fc71785a7079236d465581e3033206fc256832511521f4c3b587690f3e09e21e4c6930d2220243e982dd1b7a0f2427b41cb87ba04d40af81a1062d054e1f082c08107020c20e831b02be0c5c57183b904da09d408786ff0fba169c4dc89bf136e30bc4948c0707fa10f47398afb02a6178c41082eb2236181470b87090f0e212c1ff804f0a4e14941b7850882a72bec739815f06362b8c3ee89c112e626dc60383b9057220a465590e301122c3c09a85b52069022688d86051c2e2162041c41d02be0c5c04180891c3e0ff2044c31b13fa2b8c0af8837087a39cc044867504560c32044c31b02be229c4fe8ae301120ae43ee89b9182208ac57f80931f7649741394089960e0c6c0af8ae3077209b413a84ff02a623e482f8e6d011226143cc81ca82a7178c583831b02be145c049810304e5020e04183170636057c025841d114e1f744dc89bf185e24a42d385270996136c57f83fd100617840a985da87fb3a5c5864083810609b21f9c7970fba260c81a8de1137e16c42d685b30afe1a4c5eb846c87d705ec006436193ea1a343ee85a721c60cd44df89b706c238bc61f8835201a06f453c8f6710b109fe2da8a0712aa1a7c81d857519a109265a693a31d5509161a583b705cd051e3c78255026e048c1348aa92026210488c89db048a092413f883f1b42051c10c800487230abc1dc8ac722562afa1a2c64116390abe09b83b915710ab65868043164102fe40f80be84cf060c21f42098b5e05e44798345201209ac0b18418836b36a4526401784ce005a067c021019d050e1d5812281231314801405790420952009c01304aa11d4410815a8027120408286cb0ea612040828057036a08241c8809102e6046400981310946050c21e8805086a101c03f823327ca042c24582a50576063422c84111ede0af44ec852907e5063625d8414828712040828057036a08241c88173026204642518091196604b4009815b0286057c23883cb09d5050e0bc814313b23dbc664878508ca04fc38487cb12722a2c48f842b01ca27344e788d9201e225c4ca8369128e07dc69741438ec61d940bc8c2f11f2247c5458581125a050c7b78cc90f0a11943e5414393b6368476540918902041402b81b504120e440098119026205cc135809102be13245c789d922ea234c4ed8897201e369422f81790eb61d640a18e9308060ab4157892d106202fc4f7865f031a0faa0a1c45f0ea610744028435080e01fc119810b054a102c0c880bf110e24b40a18251237d0fae348859f195102461358481020a015c0da8209072205cc00984c90262))) (q (q (ReplayFast.packedGroup 6 0x314c20d88050d021a34160843f03ae082c106839b034a0bda106c41b087e0b047478a39174e176c2f0860b0222315c8769195077e5212105cf551699075e20d94e3205606940e5ca390bc1044620d84590142203c34082c1087e075c98f85e10aba20dc8bf88048143106c5f380d108e6126c088813b0bba02841e38c57087e162c00641118836122c160843f07ce10ec0bd83c704ce0e6c72380ee81e310dc1bc837507ae34ec20c4083854e056a036d2250131019636d86d919b9016e54e87970da60462020c5af05c900fe36c818308310096078806505d6009401f815500b6020c2d3804117ce01b4369817280db09ac39880131d110106012803f022204c40aa85a700ca0bac078806d0106191c20d86cb0d0e0c5c719817317b204dc35a896f12d62544603804083771a1c2d786491b5625bc4b6896b128a23cc60385c90c52360c405808f09ae13342be8f50822303c4369806505d600fc078815504e62a745fb82ca81e301941758025007e055402d811901e209ac21e81bb061a2f9c2d38797007e04b40bc808304da09d432381cb022225bc4ed8dab03d70f2440641cb8222268a0a1c79702f21cc40098f991a7a1a4c4d189a11b4245d40a141bb807e055408c805b01262014139801306d6106a0b7c65f0cb610cc2f988fc822336844a2879720c23e64349814281e300fc0aa85a702321e5c041812d066e05e4136827508be3f8c74289db13b2277400989451b42234c71780931d96369c16e80f1061a102c201819106b604440b6c65b0d421742088c54914a103c674287d305ba004c17d832d0e623e4c1594065904200960ae803f02b6016c078847702220c5c3b38065026a056c0aa81690c9a24dc3c6881d0d020092032c03f02b6044418b876702ba03c423b813502aa04b40bc826d04ea09cc9b382b11342169c32680311ac624dc68b8b87138e085c3c687950f260cb426c88c5103a231c4658a510d021c244b08065037618b2088c03f02b6055436581190d9a0b5413940f1807e03c408286cb007e03c408281110d9a004a0a1cecb0e0a1c0c12984f8822300fc0aa811902b604b4135802b1342108c0ae813501060cdc0bc806d0272377438e89cd0286230c93c8111060e0bec751411182da236421187cb0f0e21b408881f7088e072a0a1c03f025a09ac0ad802b01e204144c2808306fe1b34106411192c2225a078c03f02b604b4135802b134226140ae813502aa05e404187671bba27344e3887f01e204642a48c9b0dca1b8c1268217099e16f441d80c108ba49e2078c03f02b61d9c0aa815d026a24dc01f812d04d6056c3b38ddd138e16144e6887f02aa108c0ae813502f2020c3698273016a1b8c9b387931202085c2678a2d24f21174a6985bd14c903ae0618630815f1e7c685408f8e321e14685880a80cb26243318848807f020c1d680d902ba00fc04183ad01b22be403687dd136e301c0478065171e311c8288bd90571019657c87f100ca23f438c8785223619a2047c083075a09b4036803f061a036457c87dd138225cc4db8c07137e24a471787f1015e1bfc09c82750636169c1b0808f0da64142032c42f00ca10c2047cb8f05ba1f4c21788fb11fe23f448c8851119a013c19685270a4a023c66340af81060eb406c8af920a62bc43ee89bf136e2f5c60380f0807f044418b80eb007e020c1d6826d01b22be4036827520a21e7c3ce831b02721f742d389b7138225cc0578bd915d639646fd8740815f27e457b8767015d04460758083075a0364366905081d71f744db8c07007e020c1d680d915f2016c5c78ae501d62bdc21e88051506106a075c083075a1f744db8c0704da036457c89bf1c5e26e461782750ff2203440586bb079100fe3ee8083075a036457c803f20a21b4c829403f8222020c1d6803f15ee26dc60380d915f22e3c572843d00b601b47608117028605ec21a843f01d61a046c18272828701fc04183ad04da036457c8b8f15ca10f41d38e3d2a45044604183ad007e2bdc4db8c0701b22be45c78ae5138225cc0884117880e2f9a088c05b03c60c6c2d386c90c8e2f9a078c80d06fe1c1201fc03f0619016e02d806c814703c409b406d8106229c0a1812c80b7045c2f1805b05d6028c036815502720c5c3a9826d04ea05bc0f585a702222f64186820b0b62453c37187970f3a25fc4958e2b0a4e142402789191095044603681550146169c041831700b60bac17a812d0ea609cc54e8e891a7a04444d189a1133e085c10f887f10aa301c3718739202e24c46c141eb80b605720b7c05b02ba01b40aa826d0106028c02d82eb022e169c09c875304ea0bd40b789251342276469e87850f3a2a743848bd91096082c982416f80da020c8ab812c822f01b402d82eb0106028c18b812d026e055419b875305ea0c9c0f584671d0e045c4ed89dd10fe3694717839506b21e5c0b787d501621b921acc75302de1f32193c59d0f3a37e434e42f58ea61e7c648871883d701b402d82eb04da09d404180a3062e04b409b833702f204e43a987090f9621ac463816f03d616b42db85b9105a085c37289771302304460388df13421f5427b82db00ca535c1b441eb911a225c5e58e2f13b61b943ea821f09ed05be03685a702a9016e0368753026a016c410816983d6056a02dc0a300da055418b83a700b60c344108cdf02b5) (ReplayFast.packedGroup 6 0x33a4aad8b91093a1b4c0879507054101c604c87dd138225cc4db8c3f180e26fc5eb8e2f1372304413a8367011a089c1fb8071092e191c25194071c2e446c12e87c70e121ad43648b49157207a44bc44a3a7ee4baa24bc27501321f744db89b9182226fc7178bd700aa023411383f700e21d4c369810f069b35e44024071980e125c03887971fc60d32038ce73004a2e84603849709464b5c9fb80711c2e44348ad8787196a4532251cc3f180e39dc9754497892e2bfa1fbc6d3013202341fb8647044e1f744e08973136e301c09984a30d0212962fe8601145e415415e44a387a627da1fbc099011a089c36983f68843178c7c686810841125e5828d1115f90fde1b387dd136e301c09983eb0d020f4c58c8ae5162608ac58843eb858210fc51785fe844f034421e8435080e2e5c03f82bf0666089c01f40d1887a2014a7183eb07ee1d1c0689134811b1f744db8c07011a12a47598c52811b1f744dc8c31092e53e40468ab4892f0234573414da82a20a40a693f685271a1ca0a423f8d0e4ef204cc099042b1b4c049414d88be069204cc293013200943f089b7180e27044b99075092e04ec2ee823f042a053224bc64708360b3c62988091b5508fe5f385db047e1772149c099004a1f844db8c0705265054246c6810d0e122620d81ca85271f844e08973136e301c4df8e2f0912191c20d848d05262cba246c791059d122621e8be70ea6120c1f781a52746116436a8c7701dd120e6c186810d0e072a04cc7dd04ea26e44df89b710aa38bc6038099282a1f040d2868705db0f247d2841b035102664db8c07137e38bc1eb844d261606742428c6b094e04040ec80991e722f9c04d80210ea64e8c17683ee85cf52ac1734481955e455c558447f9fe62b8a239c473167511e61c48462888300945798ae315ca11043f0442f95b63fcc56543fb804a2bc457190530e0a30946f081cd085d0b4e3c880951a6e405c7aa8d8317da40d40fb830505a60fec4984473967e2ba425492b688c72cfc7598f548353360c0d4901685db360c7aa868108b20b041768d38842b08543ee89b7180e118ca0a86971699118e3c8846288d7001ca078b19233a0252231cff3126908565918b1d15f62c549c587910429118624a813688bb20b42234453905a111c228c689022a1b0a223c8750f96046c24942b584a20ad443243c798620f1c60e815888871874310861f1f7e000c07943dd91c22672162c443058a08a437e42b98d0a0ae21abcb3d15a2556489c41538d02054a19ec153087e10d403f43198fc226dc60389b91992384481a89470f95003e00782131af902b62d78c310159099e36886cf0b22060c18c82670916120c939431990060c620ffc3af100903160bc813704d2128c7e09013193e03144ed89d9128a254442a8f5d18721ce439b850103fe05c20accc1107ba1ef46188e11125a23e419e83a10b9e0d5c0ac443b8ec210ea056c8f30b9a02b4804443b84361b92218c94711f110be4e28e6687bb351c1ee4421937226dc6038ba11f160e0408381390479054e2038152870b08ac3ee89bf17ae320c4db8c070d261a4440683f3070a0c2419c8a6086cf0d9c4fc441198e62832205c855182234dc8a890168807338457944018f960ff644289472a7d031e4db8c07137e38bc4dc8855018d0f9e8288e591f6d06d626b84cd03690f861e383ab07bb1ef42ad43c78b5e1954a7d41b5836a156a1dfc7cb0e1216044bc8d44818f38440634201982230c447c939d17f502ee61f85ad040240343548da901750eae2d78f5a81c31954070417f82fe0e6a1cac6e51afa00721bfc6e5043e085c0638b2f1a222cfa063cd831eaa1e4403881cd018d0da657e8b09205a2bfa145c2e11a9d0a0ea66955b20ed051619c8421051502c605882831e8e149422e8cd10a11042674c8b1a81af035c084814483cb0ce44b08a2d117a07942c14363842e13ca1adc64f22010d663b4882a810b203c22c8084862f066c1b143078bfa180428686d729fd072e18b843f0582182c0e540f982f60c1c2f085db01f204ea197c155020a05cc1348e32864f2bbcaa586e2863705ec1cd4317947e0b0211fce8f047d072e62b81ca818f031c5f6430d829a1772183c00d1fea10fa0a6c479029a176a17dcb2b169201d45b041a98d0206a217bc6d9051a0de2151c055021e0a8a0abc5a7125625cc88a86c70c8e078c2f0815709960cba17ac7990a6d0b2e009875305964e8c167841b100a2f9c17a841d106e2c745b184e92a2d0b3e3438fb68597004c50e86cb16c61dac17a864708360b2c16782eb16390bd600987df136e301c0d289b911a632643b4876b143a1d4c4028be7083a2c74732911b06720bac438821710be22ec0c793e885d70ce43ef90b5136e108460389790c0a385c88d8708859f0b940098a1d0ea62f9c01b8647083631ac5848687059e1b2c19b8b630ed21f7c85a8fb7136e27043e38c0712e61b1404781970b010b96009834b0ea6503c5f3864708361a1caa842cb8d0e004c3b487df0d323edc4db89c10f3e1f1c6038973034a1b140ca81bf2ad50ae634487ca8567057c1358247236509ce7628254849b113454d420d9f923ebc4088dca834b314c20d81a5106e10f4228880f101a20cc34082c1087e15741f091950bb617849d183bf041506960d2880e83af00345d38416834b)) (q (ReplayFast.packedGroup 6 0x694210400f8036007479a800f160a2c6422f8c2500e31b4c5b0400f803a006c79a87df137226dc4e08c11180e30fc4b9809113fa2bec5588e170c0a446c38487870f960ffc0388aff001e20a45808517259a378405d903b12f22f32007cf350fbe26dc603911b0c0a385c3c383ff0f962ac456589fd137e2f5c71789b9186230442f186d3160e1e5c6128c83001e3f540288947090e217a038c01d1e6a1f7c4db8c07003602b40384009987e24f42da849512f236a400280090dc502b622680b30d021a1c20d81a28123007479a87df138232344db8c3f1742301c4dc801b047e4cc404884a3280e44347c5833f188e181405785f915a6090c21840919e6a1f7c4db89c1191a4cc45d08c07137e2f5c71789b91862304405686930d221b4c04880c71c2e3f8c886833f0f962b641218283928e40d2056cf350fbe26dc60380b2811f19243c2808f050e02b211fc01d1e6a1f7c4db8c07003601c40d2845f089a02cc340831f0d0e068e40294e305820f9414b40b38da64ef2038cf3525ee39cc25e89b9136e2c645008ae515f62b345598c99180e2e84898911b0e320af200dc0b300e2007479a801b160a2c243ef89b9173a2154154401b816601c400e8f3503464ae45b18ad70fca26fc4db8bd7180e4d144068d8316c2116434392d72252006c69d89691aa5068e0598071087a007479a87df137226fc4db885517ae301c61f81a305522cfc560823f024a006c9518b4c803710f400d8e8f0dae0a0c1798d52824b16bc324812485533d543c8845908122fb20d1c01d1e6a1f7c4db8c07016601c40d28459172244a469d8d5301fa0aa434086870836068c16042a9936e301c4df8bd71b0625a411fd3a32985077e3ef89b7180e26e442a8adb1b061e4480b8e3f0eaa446c3438c6d059902ce00e92f71372304403880b3160a075e584932f15c502ce00e92f71372304403889c112e626dc5d08c07137e38bc64c8c3107da3cd40eb847306ce026c349869101664ae45b18abd15de2b5c40680e3173211948318400816726dc60389b910aa304405990512a962bcc1938ac90e321cdc6b987390876084c49840b39372326405e8adb01662b020ebc01d25ee26e46088071136e301c42a8c99087a3cd40d281d707ce0d9c0ef8b6325ae360a0efc1df083620140d4875321fa2b6a0ebc1d725722d8c760841b0905075e0d28459087a32f40ef841b100a06a43a98e8f03ae2b6c5798ff718ae355a0efc46708ca1a1c20186991b060cdc38481df15b501c6038823f05521a1c15f4341887a3afc16242a9803a08fc3ee89b91e6a2704646933118620aa45828aff15c62ac456580e3188a036e72d80db21f90aa6038801d0fba26e464c8f351382323499889bf17ae30c41f687f106820dfc7b28abd15de2b5c36982a91b5e2d8416f862b071d0dfe1a0801d0fba26e479a837f155e2ab410e8d1909010dfe1a08071003a1f744dc8c990d223cd44e08c8d266226dc60389bf17ae1c641bf80b30da60fea1bfc071003a1f743498f35138232349988ac9066e0c648784341803a08fc56886d31d4e44e459e423f80e21a1c1504071847e01c41a082bf887a034421a840700fe0afc91384190936334a1a0c23f003a1f744e089731372326460883411e6a2c1457f8ae315622b2c071821d259a009c0d786e71fe20e821a0c01d047e1f744dc8c9900e23cd44e0897306fe0d021e9cb610f2e1bda1dfd05322722bc21c7c16f1a250dfe06886471b562cac5738ab501662b3a1a0c7dd136e301c89989c1191a4cc45d089b919322cec5748ad1066e456c88d82bc80e3007411f87dd136e301c1f686db101e116403882c59722489caad81d880e33cd434c87dd136e301c4aa880f1382323499889b9193201c459d8aff15d22b442338337057b1c240ef42a18836034211fc0a7003a4bdc4db8c07087a1b6c042838f172d08f657f8b131fc62cf20a5cfe3221a3e2c19f845f0295031e65c8b1915f62acc58d87970a921c1402889c5090e0efa05ec9b918221d543de80c681370d9c01287f11b062c245608af3066e27fc5ed8daf259a0b7c0b7863481332c645728b1b0f2e0e12048c7e115fe10845894071804a1f844db8c0713721924343825d015a202c14380ae803b02643ee8133136e301c038801d07ae0234a0a86810d0e1a3401c8091086a101c1bb909d299a4ccc11e409181360faa046c44d10d20d04674401d81321f744dc8c1100e226dc6038133004a0074a0a87c10d021a341b480390fba26fc49485fd084213d435540399f622cda00ec099011a01c41f684a9003a1f744dc8c11138225cc4db8c3f180e41d47d880390d1a45c41b0401d8fba26e460880bd06ce26dc60389bf1c5e2154099823f080e0074340823d0bfa415404882bc803b0074405837f257108fe3ee89b9182202f41b389b7180e26fc7178855047e0074340843f20aa08f200ec01d1b0636d45b180db158108fe11f81a90f223caa11fcb631a222cba038c0990fba26dc61f8c07054201c425194070f2e1b4c96a83d280e308fc150807107ae02643ee89b7180e04cc02a86d3021e0b1421a840706ee01fca6686a4858b0fac34093bc847f0a8403880990fba26dc60382c50c8e026c11f42c5937230c416289c112e626dc60386871cee3b92162cb1916260db458842a180e20f5c04c8055058a) (ReplayFast.packedGroup 6 0x1c400e821527461f7476089b70836301c50581ca803b003c3ee89b7180e00740d2408184ea08543ef89b9137e26dc42a8e2f180e06940408f290b520bb2040c7df136e301c0d284590c2a003a038c39117bd01a630a80928013301c70b911b0c0a1c2476086870f2e2afc0048b4a8073446c1be801d1636320c6f08309003f1a4c530401d88b2185200dc00f136a073c10a801d05ce2ee400d401d801e26d410a81cf0fbe26fc717801b0fbe26e442a800f08e244d4152801d274602dc5f682cb2a9500762e081df0fbe26dc60389b50dae1b540c184031f060b9487e401b88e210f41e580372a4612b49d18c6b064a3ae45f3400f8036003c00e8b9d0f8100760078b0500362c643ee89b7180e3f8c038400f8036003c00e801f0fba26e44df89b7182224a460383692236505423187850e321a0434686eb0f0e00e47f98fe307fe384c5b584f50a121b5c30384af29fd007e00e800f00362e74a0a8687011d0076007801f003604e400e824d0fba26e44df89b7182224a4603911b00d22bec57f8afd1c2e181426d85a70e12149c425804f050a2fea034c01b003e003c12687dd136e301c88d89bf1252007409c83b10f0a1c64384884b009e01a47f186d3047a24ec596401d801e007c00d81390fbe26e44df89b7138230446188929180e25cc126911b003a27f457d8aff15fa385c30284db0b4e1f2c38485271096013c6ca88f7152e1744364819512f100763ef89b7180e446c5d089b9182204e400e87850e3202443e581b10c8e02046238380810328045898b1117f60204109894681231f7c4db8ba1180e26fc49489b911a6446c3c287190f961c243c382871096096c0a5804f00d32c4c49d8b10803f006c00780251ce61f7c4dc89b7182232646038cbd003e5054343808f08f21104235827500d22c2457d900102b1023e0a6841b0c160c3200fc01b004a1f7c4dc89b7180e304464c8cbd003e023c57d8ae315fe400470b860522363844442841f043e3992047c01f0036009473987df1372023c25e936326822b9468c9034811f006c01287df1ce6007c00e827500d31f7c4dc8c11197a26dc5d08c0711a6446c38c915b0f961e1c143825b02962b940488b12803b26dc603868718a639dc00e8eb2803f006c0078bd9004a1f7c4db8c07034a007c22f88290165007e5ec80250fbe26dc60393f70165006e21e800f0036007c95c806907b21f7459589bf136e27042d38c6d1c5e301c4b987d30ea620341928d2108b212b43238c1480d3006c00f8b63160a4ae450a800f027200947b28aef00d22b5c97b8fb7010e26e44df89b70d021a34349869125ae30446188e2f17ae2e843e5878717324d1443b8b61011e11cc47b90210236339412183fc811f182c183406996c64ae413a87e1137e26dc7178c07101a360c01fcb2b0053169c1e4401f8036003c09c801f005241649d0820f012a2cbc6be8b3e80530fb401292f713723044014847300d200fc0eb4069936e301c4dc8025080600741e38b088053009497b89b9182232f44db8c0710aa0fb42e081df00d2106c0d48b0915e6446c0144069804a100c34c8f4f00522c2200fc01b001e007c82c93a10fba083c25489b9006730441ca401f803610f41f6800f004a1f7c4dc89b7182221546038cbd0066007c2548069161202f457140698fbe26e46088855136e301c65e843d0066007c254803f8fbe26e46088cbd136e301c88d87190f0a04fc3e589390122102c579401f87c609d421e8139083606940d4801e80671f7c4dc8c11136e301c65e83e304ea04e43438c531b06007e13c8b2e8037003c019801f003600cc97b89bf17ae1b4c1e9403380362c14007803f004a00ca01fc22700362c141f680a70fba00742544033844e0fb401984a9003a1f82019c68717b22d2416787e11bc21e7c3ce89b71382301c61f8dfb12e600ca00dc00f003600fc012801f8fba26dc603801e807f006c1f6800f0fbe26e44db8c11180e007c65e806915c600fc15086d315fe2c1c3cb83851bc100fe3ef89b7187e301c34c868718a6255453081c9092a2c045ec8aff0c92162200fc43d0362416469d9129096a106422c801f18a600fa034c00f00360fb409c808f05421b4c03440ad877e2b22034c7df1372304465e89b7180e26fc5eb911b0e321e1403487cb07f6024619b8e11050501a63ef89b9182232f4034408f8fbe26e46088cbd138225cc4db8c3f180e0fb409c8699059e007438c87850f2e00cc034cad100522ba2019cc5308b21a1c36d843d02722f640428033172e062c0f78b8b02ee21642578cab04fe2c9a014c7df136e301c38c8ba1137e31bc71789b918221fc419b83f5043a31143848259033623ec21982db12f201a414787d51fee146c014401b887a089c00d8025014e1f742548125136d006e113800f07c609d421e81390fbe26dc603801b13fa314c13c8afc80371f7c4dc8c11136e089c1f6800f003a12a465e801a803b26dc60389b90d0e023a00dcc3f180e0f8c13a843d02720a840d28bd90d0e09e40428de10db62e5c40081ef171605dc59384af04fd003e00e8f350036003c04883890f81024600d800f003a3cd43ef89b9136e301ca0a911b0d0e02445848afb1eaa102c48588708123006c007801d1e6a1f7c4db8c07282a1a4c3468687223626e438c813f1272102c58e8b4d08be)))) (q (q (q (ReplayFast.packedGroup 6 0x1f944db8c071b063d5496b8459035a0e74040c313248501a6004800f00161df410780910166003c005877d041e002401f8d3b003a02440b280690102080c1484081801e00fc048800b07861df4226823b18ea0bbc0b5850b01010246007800b0efa083c004803f29ba03541e18091012a1f745608adb136e210c87c40918dae003c01f800b0efa113411d82ef02d6143c040c00f001611343be803f04760bbc0d6845907861f7466c89b70d02301c30381a50f8500fe004800f0016537405792b9007e2d840488b6116c61134817877d04520e0c164801d29ba3b04040848b025e050498f8801087d02ce04a8248815f0024007800b29ba00fc3be844d041e127c0a04069812a2c7201fccfd249d0026007800b015e01a400580af0012003c1e186d316c21e5c01f8090815f003ca6e86db0111026618583311cb9022636c80ec8013003c005800900d31b4c0344077889a03f420d94e280d30f0c049801b80ee1b6c3e140098036003c00594dd01aa113481786d300d21f744dc89b7138230446188c07187e25cc65c8e170c0a446c3c387cb07fe0024049955b067a1a046f08b4b167a16b405d8c390b9e12c481d4069a9ba1df411486d3089a40bc06a83c3007e0e0c2488ea72ab60a9c245833c807f1b643ee82c3298d006e007800b0efa083ca6e80d50786113400d8d3b003a28043698b1b1aea1e5c3a9876b1d82201420d84351626533484e840f18ea2c5200ec4712269006e3be820f089a40bc11486d300362c6c3cb8ec11aea1d4c0ff401b88e2029c162400b801e002c00d801d25722d8c0348b19097a00fc5b0808901234b5c6f0408982524444040c7dd1d8226fc2458bd7285e181a034c90725ae370a00ec01b0016003c1be801d097a09d401f93a300d21f7476089b9137e26dc42a8bd7180e385c302911b1e521e1c09f868d25aa096c49c8b4d03aa320a034c12922221f7476089bf09163f24038403f82720b5c3ee89b7180e00fc419820a807f1f744db8c07137e38bc13a90750b4e0f2419a8db50332022200ec01b0016003c00e808108e2241c0349135274600fa040d40f15ca4d8c3aa82451ae501a61e692370242485200ec01b001e002c00e93a300d22c743aa8c6d162101a600d93a30016003c2388907226a00fe15287dd137226dc42a8c0717da500200ec03705ae2c749fb8dc28037003c005801d15de006c58c84bd1ca601a40408b610fba1e5c6f089bf136e38bc603803f1019020659d813905ae2d2459587dd192e0d82034cbd925ae2d246f08b611376185200dc00b0036003a00ec00b001e007403484bd0da609d409c837d0fba26e44db89c11822301c61f89731972385c302911b0122020404c92d51cb20ce411583f2813337845a583610e5d02060408ae881231f744db8c07137e01c4340809080e304a45eb89290c0e13d40384091901e11648fe4081936e301c88d8e170c0a1e1c1ff8709118e26fc5eb8e2f13723a9c59e880b196221cc6758f5e80d30074007800b0036280458986d3163602646f0401d801e1f744db8c07034a116400e8069097900760058bd9001e006c9fb8de10da62c6a00dc37d07da241c01c8ec10d0e1f743cf879d19b226dc5308c07187e3ac40e48335092a2c9a005c00f06fa006c00e8a15157a2bbc59d8d0d01c60ee44dc89bf136e48bc6188c991c5e31bc603800b163200e495c8b631b063d5488d869314c236f418480b715ae05b43e98b9920c6139435d90211a2629242d8838a801734344e08c8d136e301c4dc8c9918620ee40718a151ca6385c3028d2b0672446c3e587090f0e2f6c6d7889f109621dc20f82232aae23dc18e800b0ba2047c26b913e807310f423889b51d7e02ca00ec01b001e1f744dc8c111862326442a801d010212f465e803908e211cc89a82a5012241445f68af2812326e464c8c1105ce32f461887f1017a071456d8c451b1e087472d8ff102dd020600d801d0fba26dc60389bf1c5e26e400780af274616a405b911b290a02041a388711216036c20583b91581020600d87dd136e301c00e800f015e26fc71793a30b5202dc7949485223626e46088cb9010221c4048890b01b502de1e5843d08e226d40e7817b095a548c03f8325080e393a057c2750fba26dc60389b9186230441be86ff006e446c05b8e170c0a1f2c384890b01b6024405783b913e22b041f0840a81231f744db8c070c0a446c70b87cb121626e464c8c31182232f406390010122056456040db95e6100c20540c7967e3b6c167840a816f0d1c58e9239017a2b9200ec01b0fba26e464c8c31182226dc007801d097a32f401c843d08e226d475f86d3016604947538ec081671b640c1403985ce4d8c9a08acd15662b946d780e301b50076007801b0fba26dc00e8038815f2adc1dc8ae881230ce480080e317b6107c43d408181322c4a01cc7dd137230443698cb9137e2f5c494807109ea04cc3ee89b7180e1b4c01c868d0d263ad49fb8e5925aa2cdc55c94951c2e0ee418c40398fba26dc60386d31016378401c905307722afa038ccb10aee2cf201cc7dd137230444db8c070da626fc5eb880b101e37848298ea700722afc59680e305d6344200ec43d044e0494254401b80362af45778d0d136e301c10a8b631b061a04343848925ad006e00d8215003a0b9ca0784bd26c635c200ec081003a) (ReplayFast.packedGroup 6 0x7e0038b69042a2ddc3aa80e68033361c60887550dca085c3de88f319320cdc7e290350b6a16f42218452801f3f1423790350b7a258440f8583121e0d6c2d384de8017041c819400986da2cd2003c009000e003c0dc8009000e003c00580190fba26fc4db8e2f180e007c01986fb089a1b2c08e93a3017634f43a988051cc208dc1d7403387b252443bf8116803f0f64226829315024164a4884a719d2040403d80ce8033003c2268db90011003e5ce800f06fa00fc0198009003212f405b8b11159a1f742d389bf1c5e435c3668b1d1b063d5488d801e803300fc0078033001209d43668ca50052202c40686cb00321f744df8e2f0792169c04d4029887a11c44da817b003a0e6c5f383af0576063200cc7dd137e38bca3d8b3d1d4e07ac6f0400f807e00a425e800b004a001c09c83670fc226fc4db8e2f180e003c9a08e73281e2b3457d8b1115ca446c3c280870f223d545cc85a70f9623dc057400f804a00fc3f089c112e626dc60389bf17ae38bc4dc8c990052002c01980070272002421e804b0c8e0ebc20388010b56023c340868d0d261a4405987911eaa1164007947d0cf604743688e6104e2270c17782390646060421481830032142c2ca40af938225cc4db8c07137e38bc4dc8c9921ae1b242c48859066e02ba059c02516122bcc56d8b3f1f4a0cdc86b86c910b202be072819706c9023e6c18dab165d012e21e8025007e1f844db8c07137e38bc4dc8c9906ce00a425e800b0066001c00487f117ce1d4c1cd808f031607bc0bd8b0915e62b6c59f8b2f1f4a0fbc0db833721ae22a43ce80d506560d94831816f110a1a4c6da402984ea002c01280090fc226fc4db8e2f180e012c3659415017600a4a42404b804a00fc3f089b7180e0d9c00383e3001600cc004843d095202bc32383af10021b2c1198333021653a415d8299009602f45799021016502f67aa8459031902ce9d187e1136e2e844df8bd7125238bc5848b2f1f4a2dac19b8db50fa6149476586931de213e2057c03f095210f41f680250fc226dc60389b918620d9c13a800b0066001c00487f117ce1d4c1cd808f031607bc0bd8b0915e62cbc7d281b7066e31b445480d5216a1e7c16d8a5102de135c2e8408f9b061a04076403f800e0024019803f079a0834366800d011e12f4a078acd15ca4fdc3c8942c811f002401986cd0836001c13a800d061a182c65287dd137e26dc7178c07034a202c0149074807f00cc00486cd000e00340128389011d003620d8be70a320e6c30580f8800f001c004803f015e1964a6e877d0786556c117823701660ebc36584c3001a10fc2c5874308aa29141d140b3800e00fc05794dd001203543668ec1054e3b6a057c0b3007e02bc17387e11382323499889b7180e26fc4948e2f097a002c0038009016e503c9a08ae515662b3458887911b06446c34785a70d2607a419d87d2816f10f44da801d02f6270c1cd8e610dda093a059c0af001602cc7c1940e816700fc05782e70fc226dc005843d1d82049476d40af80660024003800b194a09d401f86cb0fba26fc4db8e2f180e02dca428f290792169ca3d809b940a2b9c5888b2d06720fca01fc0090df6002c0048033007e0b9c00793a31456025e20d843f18ae178437880bc807f0024003803300d22e7401f4069883606cc4da403f8066002c0048111000e1b2c1e5841b061a3ca409d8681298e10fc273873a80671a1c00583150011001e004803f1e6a001c3f089b9137e26dc4e08c311c5e2f5c6038c8d266200cc0058069011a5054231911b0d261b2c9d194b9290a385c2178871171e1c245588b07161226f45cc8947090e025a046c44d011a126c20a955b02f61cac1cd83af17cd01a636585a88067001c01f8f350fc22704646933112e626dc5d08c071372326425e800b00d21a4c34880330d1a20a41058e5915722b4c59b833708ca038c83184310f9500ce003803f1e6a1f844dc8c99136e301c5d089c112e612f400580690d0200cc00780ae81230d5c57f40699b06026c59f4033801600cc003c0090df6002c01f8f350012003c9d1809108361f844df89b71c5e2f5c60380691b061a0405990cf000e11fa048c00f001600fc79a83890b5100fe004878104ea002436f87f1004a02441b3800b01b61f844dc89b71862326442a8c07007e1a1c34686930d2220a472c8b4d15722cdc10584651fe61e4407184c714be1c2409f82df113a24e40b782230ba207dc705873e81db20040bf40db8016024401282750fc226fc4db8e2f180e41d400793a318fa01a40148d82818f1b2c04940918016024401f8681001e00943f089b7180e16a405740bd858220142ae883681772cb457e8fe3162102ce21e843f06362012057c133094900fe01287e1138225cc4db8ba1180e26e464c803e8123002c00793a30bc6009413a87e106ce26fc4db89c11c5e2f5c6038c8d034a01a46c1911b0d260f242d386bf165a2b9c57e8ab501ae374419b846d097226aa034caf305960fba01fd4151e3e026c2544033804a1f844e08973136e2e8460389b919321a1c7608f1f01363b6a007c6cb0011002e3668009801e002c1e18009007e00cc5b187dd136e301c6c18f550f524b5a019c00b089a003c01f8f4500121df410787dd012a26e40198b3e807f0024007800b07861df4226803f00d22af45b18ad70776)) (q (ReplayFast.packedGroup 6 0x3400486cb02320f2c12a8a9d02e6004c0aa836b1a7a267c1068c071d22025a020c00d00020954004815f008204c4365811902aa011e0008a9d02e6004c0a18647008e34f2020c00102be003412a8009153a05cc0098155008204641b58d3d0836011e4cf8c0705290106365800d8002041412a8009153a05cc006813117ee055201cc3cb087a11c44da918f1a3644d40e79523059100360008255001205cc000810502aa123471940098d9a0024000800d042a04c40008255025a064c21e890700720494091894129f10036000812d001205f4082821d04aa00940af8337042a04c436981190496535464140098d9a000412a800d0da604643cb837d042a04c413a812d001200e4135804b008204e409483c102aa03fc47785a709162144303804f008d012e0008255001a04b410a81310da604640828009007209ac3cb8179008204a40aa80ff229e011424587690ed601c446d89dd2002217c406404180020854098812d0246038c12a800d0da60464082879702aa043c02a914f0ea60f2c1a686db0c8e0a7c726824112822ff4641400980021e5c34385af0c9200247c284bf04d6058c4da400d80020854098812d004a057c36986cd0002095408c8797066e05e40828009044e09ac22f8fe3122a276c4ee825110fe236444b8e2f21664004496822080131a1c02040079a960242000c821000e003422680090dbe012c5a2806915c21f744dc89bf186238bc5eb807b29ba1df41e180d5045e08dc15383af098640ac40286cb16a61c6c5bb8ba507362dc46e884b102062e640b689bd031600041c5407b800e01a45708b0f0fba26fc5eb80090d962dc49a2873280d300243c0800c8097002437d800c80130034226800716d20024a6e877d07860354107804b168a1f74153809513722ddc61880690da6039c3a988050c8e0ebc21a8d7b045a2d4c044909d18e901a6226902f075e01ea025c77d041e0f0c226809500ca2dda004c00716d200342268b0f00d22b841d887df137e31bc0258b450012026c5b880e704961d4c89c88050f92191c2038289041e1b84269409b800e012c587806915c20ec4369828a8013001c0258b4516d22c3c0348ae107621f7c4dc8c310011012e003800d089a026c0038b0f00d22b841d887df137e2f5c0508b71268a012a050c007001a11340508a9b158d02860038b0f16d201a457083b10fbe26dc61f830f0dfe27044b98ba1137e24a4717800d166a169c02686d506b6149406584b109b2028459186d316ee1d5404a8d8717d202c445440a1814e1b5c5bb80b900c60252034c007001a113403480a10fba26e4618807b168a191c21a840706ee035417085d08143113404dc41b00f720143a980e680d3001c0348b450b5e19241708c0480d3001c5b4800d003e039c3aa804b81262dda01fc2d914a1007e226819e801b001c00f803f0096130403d8039016e0034034407b809600fc0038af9048a1f7c4dc8c31003e01ec5a294f9158e023e1e6897a80f7012c01f8007098200741528af9048a1f7c4df8bd7137221544da8471087a007c10a8b770d962dc45d2873917621d4c12088050d9e0624a0683a4809700fc00f800715f21b2c025807b0fba26e44df8c31193238bc5eb8b4516e209d45148b350d9a169c5bb8ba5030a099c16e87d317623fec59182fd014229440fa8a3480f70f2c366841b030a099c106830d1646025c2fb80ff0915012e0038b35000e2be400f803f0d962dc43ee89b9137e26dc4e08c311c5e2f5c61f897300ea2d4c0258ac7120e3abc03d8d99168901ee0638dcb293e2dda025c5a716e209d451494f906b62d140638b77174a2ec416e87d31ff630a201fc007003e00fc03d808f009613045bb8ae1161e009457c87df137e00345a289c112e626dc5d089291c5e26e464c8c31087a04e419b8a29166a169c5f48c63013620143238dab0d92045405784cb09ae093c53c820f01ca3302057c51d0ba215fc072885881371f7c4df8e2f0b4e318c5f489b7174226e464c843d066e1d4c1cd880118da22a40c581ef02f61e4c0db80d51982418c13b8885071a0724672404b800e00fc5bb8025161e2be4514827501362d143f089b9137e30c47178bd700962dc45d287a51d962cd4050c5a71b4e3fec43982dd118e2944496953e813701ec047803f003e001c00683990c161b2c0c2408f800e00fc5bb8af9161e0cdc0128a29166a1f744dc89bf136e27045eb8ba112e6012c5b88ba511f21e946e88ecb08d216f408a84f880f7001c01f8b77004a2c3c00f8af914521fc45638d0d137226fc4e08c31193238bc646807b011e2b8425e84c102ce2cd42d3804d0196318c265809b168a131c52f84d702de30ec4318d12813710f420d80a1100a17841cd8c570356099420b408f800e2be45638d0d137e2f5c71789b9193230c401f8b0f003e1b7c5148275011e2d1426380e314be0b7c3658b71174a3b2c0b68223113a228c496953f0be1023e13a807b000e2be45638d0d137e2f5c71789b9193200fc5bb8025161e28a420d8b350b4e012c5b88ba50f4a219c6d382dd1ff61d4c5288be71a562c8a03dc007158e001c57c8d0d13722c3c19b803f16ee3f144e08973137e2f5c0128a29166a169c1ad804b16e22e9447c88671d9616f405f404b8d96007a01fc6cd003f001c5b4801f168a2be459a8a290455) (ReplayFast.packedGroup 6 0x26fc5eb8b6904ba309488d8029a2f2555a013c029004e00cc09a85af0ca6336c6088c2f16fe32e472f82e8804f00040148a2504562cca009c0010dfe004c5748b43004e00040098b4315d21f7c4dc8c1100560c843698472802700040098b6715de01040008b6725f61f841ea89b8802700040148013007201060128245006e0b1c19040398002004c0a48058802700040148039004a09141dc8ac505ae004a01cc001006a26e4512802900b2384460885af0c9248bc60282e901ba3fc2019c00102b900a6000914715ed009e1db83ad058e48e2009c0010fba26e45998bf3272a0802006c001169226a45b3400994f21b22002c00106720a72000c009004e208400980010df60954002868702a6095c03b841b23620f9407740058012009c41080130002029c002800c8027002401386fb004e2084000801302e609543c88040804f009c366800110420954002815f002605cc019826b00523fca019c00102e6009c09880091042095401c8163008a00cc04640458c921a1c804889b1b0500e62268c7b094e1eca013c001000a009c01c804504d5003600686d302a101164108255001a05f40af86d302321e5c6d18fe28073009c004803901a20afc1d783d920b208b40448ce8807300240008027089a208412a81310c9216bc092894117aa208412a8687026219240788ce902c60f64804834111e611649a44027904200040b98013020a04c4006817d000a057c0bc800904aa2a740138039048e09ac22f8e891fe64aa42cf85a513b627646b7900f22ea084c0b84039889a00e4107905906e60de4aad8844807335bc37294d10551009e0008131001a05f4004844d0c921a1c6c191191d76276419584dd10aa46e4104400990420024366800900020954013800502be004c0b98a9d0052360c14a8687083500a64ee8e2f1f9e0552004c00104aa009c096800502be00340be8105005200240c9813704d20a842da843d066e225444b875313b60212014c001025a00340be810504aa05cc54e8be302a9009e41080270d9a00040068193000205cc0098255007200a409b4039800a00040af812d004e09540b98337001a05f40128045023200e489140458d96009a01cc1310b6216cc0af8337001a05f40b9808700260464227849904962aa40238985131a119c06087871932211c108884f14be40fa013c82100020414098812d001a05f4002815f02f209540138009026e09a42d686d300b6046412591dd19060bfc2328467130a140c52c87ca804f0004098812d000a057c006802504aa05cc009817d020a087419b8179153a021c7188f4f1ade2a9c3c2880b0b6616c44c089a10d22030446f8b99004e0394458401d946e2f1200dc5bb0b7a20b441d80ab057203ca002c00d000a00743be83c3045e130c000801d1042095400d817300721a1c6c189db128a0014a6e80d50df604dc2da8f91026100e6000801b02e6004c00e882104aa00143be8237045e537406a83c3089a00340be83af0d96130c402811904d21dfc4208387223209f40a3401d90420014000800d04aa006c54e801302e600e409b80450d0e360c4ec8855032646e400e4045800200340c9847101ea099a01cc00104aa006c0b9801300534af40aa401b8d9a00164108001020a003412a8029089a1df41078005153a004c0b98d6f1aca203409b8459035a0204909400580020954014800d0efa083c1e194dd020a1b4c08c8797000a04dc04980990035001606a844d001a05f4346880b13b621fc4a289511b42460c4de8219243a00e454d80770246001483c403982621b946ad8d7a8053000412a8105001a05f40968193003a0a94014813700122a740b98f4f29a22fb2014c001025a0954082800d02fa00a48fa81728053178c00081050da6012a006c00100ae00e40068001026e011409885ad00aa05cc54e8029078a0034000815f04d20acc7c48cb3066e04b2014c00100720f1400080390cb204b402a8a9d02e6004c02281310dbe003409b80290d2e201c1398d330c92076a014c001007219640968055153a003409b8045026216b413480291f0a09aa02ac6cd0071011601c800d000204dc063817302aa4b3c1e240398002015c000805502e6004c02f85c1020a00e408c800d026e011434b8173002604643cb8807020a05e413991d310820adc0308ebb155244644ec89dd03f60c0c168850111e621547178d40808b1704000813704d2474c6b28ebb15522764166804480a3014433386e280bf000401c81190f2e04140068137026216b402a801302e607f40624055801a000408280390097000408c813702aa024c098826904f500e6000800d1042095400fc6d3065d003600687810002208412a801f002605cc54e8039008300040828155008234f412b89a10a52011642a90168083041471981548073000400f882104aa2a7400981050262453c0aa401f801a00e400f80928073000400681310da600040828119089a208412a879707ae0554087914f0ea6201401c902f00be16bc1d74039889a20141eb815f03760ebc199823107d10036410800d000209540048a9d02e6004c09680410d96046402581310072241c0aa826b01520dac0224039800205cc365811904aa2a740098123007209ac19c8f1902aa01160228d3d134626844cf900f112e215460385b31c2e1814222404b8002))) (q (q (ReplayFast.packedGroup 6 0x26dc5eb8c3f001611dc03a8d99095101d609a808d009601d4028408d8c161b4405f80510c8e385434086010bfa207409384f50f6a0232005c7df138225cc4db8ba11372326409a8337017600a40058d9900b1002e001833700e204d413a81390c1601442d380c51c2a0e4c36484510d020514300800b10b1031630583370dbe191c6ac864b0d2a02fc06a81f3216a330420f84ee817f33d434a404f817e0fb401980d9026a02f4012800304ea04e432683670fc226e44df89b7138230bc4948bd7174225cc4a68ee11fde1fe475e83930eda01ac2f985830b02156c48b89391116213c02780c7018a12a2065c68321ca1252063c7e1137223cc61885af245e0d542e481c706de14d2062c3930dbe17042c68b2d021a030657e8705066e11441298708817f00cc06c8135017a04e405d85e31ce6036409a80250c9a0d9c3f08397137226dc4e08c2f11e600ac5d08973129a3fbc75e8afb08a20e4c3b68fc500d6160449c87cb088e14d481985bd01d502f61f18033026a036423e8d1b001a02ec02186e9246d02ee058805700961a0c2258050816302c43ee40b980622c62006c47d02520a6ca64923d15263d040f681e1030e1b3400640b7a9560ed409640a98152336a059c5150e0d02c64dc89b7005630fc08440af9fd600ea016c4710825004e3b38031139a21fc37289c7118a273c717864d170e34f468b8301005900160018061020a04b43b38033026a00c44e68013139e38bc43f89c702f202bc0b980051e9e02d42de85bb042e207c46381551a7a345c3ca832c815f000c0068105025a00cc057873100c204143b3813500622734009880702aa259401889cf1c5e1d9c68b8d3d060227444b9864d065a231c4cc83930f5d02be0308767026a00c44e68013138e23144e789951c5e21fc0bc85c129fa321c3718217015e05cc16a84f2815f04d4030864d0ece00c44e6887f139e38bc4e388c529fa321c3718dc71b42326c3988155005b169c1ac84cf005902ae60683832a31000600081688107000404140a980021122053c001019901e6000807880df000403740438002010a024c0010091008e0008022814b000415540a18002280a04dc0011911026600087e6812f000443e409580020f7a049c00117e50236000949a811300041e8408780020c82042c001079d00d60008034810300040d3407b800246aa03bc001262501ce000932880e30004512406980022dd2033c00116190186000815a80bf000457b405b80022b1202cc0011685015e0008b6e80ab00045be405180022cca025c00116a101160008b668077000456f402980022c82001c00100062d9c0078029026a2bbc5b087df137230bc0158b19001a1704022847700762caa023c49519963db4457403b80022d9c3268d1f083a1f7c4dc8c2f142a2ffc01c894d0b06244c2c089c112e626dc5d089bf125238bc28f85a70d120ae40868be50d92369c0f18a79027a0c9419484ad09262b5c1e58b048053000c577800f16c22da49a18001184a2d9c3ef89b7180e202c0e689b9185e2ffc4df8bd71c5e33244c4803b005101160008ee116cd000e000800f006604d4001804b16dd000e0008055001e1f7c4dc8c11197226dc61f8c2f0066036409a800d0b82000c501849500e601d42da8c130d06041c28088f916fe037c19c83370ed22c845868a17181a390a001c0010b8204d402387310fbe26e460890b31972234c64c805100ce011459083391a5623e47e2800303c9011e00087df137230448598cb9137e38bc42a88f3265221f49898b7529fa35cc6368362808b000409a864f00ce1f7c4dc8c11216627044b989bf17ae23cc64c8731008e2c3419b8549008a23e47e282170b7a258441689330572016485a8191032e015a02cc64f00ce06540c780578d8a3f7c07940518fbe26e460890b3197226fc5eb8e2f026a1704028873100ae0ce447c85bd00b616943b494fd00b1016e3ef89b906723f1447c8c11216627044b989bf17ae234c64c85830b02079448982172882000c37384df05ea11a40f387ca80a3000465c8bd71c5e4ca443e94fd21fa0144382405780022c8460890b3026a1cc40238b0d066e152447c85bd00ae16943b48059a1fa0f6c83287d480af0cdc2c185f112c2230410b82b4808f011c25083f918550156019813500971f7c06989b8808f15443c687b5014a1c12022c337062e3302007c001001e00cc022813516ce193406c8d1f08462c6409586810a3e2caa022c001006604d40078b67003319342e2400f806604d43ef89b9185e00c43ef89b9182232f401980d9001a170402386d3000209d43ef89c112e626dc5d089bf1c5e26e4608813526522dd498986e5008a1ef410b87d70b6a003c5a88ac505ae0064586404780021f7c4dc8c110066036456f8f4f0da62dd2022c001137226dc47c94d3066e0ab2020c00116ce2dd49898fb3202e360c7aa83050af6382c0e68bb280731db432b8de2804f00045b389b7180e26e442a8c1116ea405c6c1862305a50036000800d020a056c0988cdf02a9001600289aa8027087c6b0400d8002004c0068b4311d604d432683d0801b0004009802716ce4bec5778b610fba074c2c989b9186230bc01587f9029e0c841aa8d99026a170c01c800d004a0ee44838abc807300044e0897316ce26e461787f5142a160408689b7180e) (ReplayFast.packedGroup 6 0x11442d386c90016065442c408d800604d465b8037020e008a027c00300be015c0278baf003e00ec025805100ea1f940b08066809f000c02f8057006604d402780a6811719346808393003a32542d3851f01031b243448a78803b2cb457e8a05159e0cfc2c0801c80f72804589814f0019017e00187df137230bc1ec805f006604d400186d10b961074367831080eb06e400140258006172c24a841d004a2cda035c23509c1017e3ef89b9185e00cc09a80b900d6017c02e87df1372304465c89b7185e00cc09a864d0b96340404484250b5e06d4602406b8fbe26dc61f89b9185e00c417d405f8006013e947937f2509011e2c082b8806f30b4001402b88222822012cc372209007e00183d90c16148a006c00522d61ae48b440058696000e00686cb001a000c03081050ece007c09a8001000a15cc012401f800600ac12a801f001900ae001825500c204143b3800d000a009409681550b4e00ac05b817d006e1b4c1358a9d20b900ae0068005004a000c16b890703250036023800300c200ac09a8005025a04143b3803118b60ac44e3834f1342003443c8136801b000c0968105026a018462d821d02fa083c3b38005004a0e9c006815500be0a8a015c0030232013c040400580561b2c002405f864a345a023c003008e0462015c00300c200140158118809f000c023c06100571b3400bc35d02e5005602587e10d0616d44df89b7138238bc5d08c3f12e62f04187885300a2169c65590e309f6002c42c400f8b1a243c48b8709173601aa005c8e1223d000e007800b00be000c00a805b1a1a26e44df89b7138230c44948c3f12e600cc09a94f900b201442d38573009604ec3418495222a32ac09e8647203a149a00ac0030016017c038813900a21f744dc89b71382326461f8973006604d423e857300961a0c24a8cab1f6a438c08381bd14f248dc0148017015d002e005800f804a000c365800e8017002c01980d9000600540158245006e02a2015c7e11382323499887e1137230bc5ff8135129a27044b989b7187e00ac479800f0c9a011c7704015806615cc001400b806603640018139002a00940058015027200cc01287e1137230bc06c8bff026a25344e08973136e2e840158367000619347708ebd0eda160402782f901162a4c53c86c90b4e3e940958b10809f19341c987cb05721b0c28f90e5037e34c457e4015800600cc06c847d002a18541224015800600cc2b9813901b2002e09a87e1137230bc4a689c112e626dc61f800f0c9a3fbc75e91d10d06125463390e48007002c00a805f00ae016c3ee83b9137e000c5eb804f00ce01d405d803a80eb005402f804f00ce0cdc00587dd138225cc64689b7187e2e844df8bd71c5e26e464c805b0772000c0198135061e3f1403a807b05ba169c0284075826a0ee402b807100ea24f41ad81e90d121a142d380d708da02ca03ac13504ea0cdc36f83b900ae01c403a807b1d9602342cc904f1de20fc2046c5f10b06228c058407b8d9a025a027c01500be002c02d83b90006015c03d803b006611f43ee89b919320ee402780291f5a1f744dc8135138225cc4df8bd7125238bc64c8075011a169432586c10d023b443508ffd00a102361dc8d2b067201c446a858314da26f44b0913a80f700543ee89b7187e00cc09a808d00961a0c2da807a811b005402f800b00b60ee404740758d12079c6558050802b029400a807501b22b8c0568af880eb002c00a88a7000600cc09a80bd0016005401981350c9a229c00187df0072378c68f89b9137e26dc4e0876f0eae10ac4798bd7174225cc1b3839300d6160c2c08939021a01d419b8ecb1f8a11444b0808d106102c611181af1061029601981350c9a0364403800b002a229c05887e1160e2afc05289b9137e26dc4e083370ede1d5c3b68c2f1c5e2e844b98989072611441ee8fcd1de2369c59640b1802a0d9c01981350c9a036413a800b114e1f7c01c8de31a3e26fc4db89c10ede10ac7178bd7174225cc1c985810ab6232408680c11b4e070c4394015801600cc06c80150161011e75e876d0ab6221c02391d0817b2afc05e80a481630b9c001804f05ce04d43268de30eae000c3668344802b00cc06c8135001600541dc89f10c9a02c415787dd0d0626e44db89c11916395489e8c3f12e61dbc872847a8163036400580a901570f2c8c7804308fa02ac549924a802b00cc06c81350016193404787e1137230bc3fc841d0162303400a89e8811f00cc23e94c90d9e000a027c6cd0085002e027805f011e019c005824500ae1f7c001803b137e2f5c05dd3450d9a01a2047c00b009e017c122808f0005013e005804f006604d413680030c9a02ec6f180bd8eae410205dc00b009e04e401980d9026a193413687df1bc6347c01c89bf136e27043b7842b17ae30fc4b980bb06ce160408680cb160236b456940bb8016013c13687df138225cc4db8ba1137e2f5c4dc88f3027200cc06c81350c9a347c2158de30ede1d5c01c80030bc60d9c1c9806b0b06160449c810d00ea0cdc7658fc508a2258422e808d8a6a1f2c31880c3206501d63668b08809f002c019804f079a010c4838efb04be1b6c137404f801600cc06c824508fa04d41e6804f0fc226e44db802b187e2c546a4839e809f11f4863400b817a00940018033026a0364027805700ce1f7c19b89b9137e)) (q (ReplayFast.packedGroup 6 0x21e146800281030764001407d890a000a03dd129000501e68828002800b00141a44075833a000a035d2ff0005017e78e800280bb315400140518bce000a026c09d0005012e98580028083001421640378e56000a01ad285000500ae00289e0804f3ce400140259966000a011ccb70005007e1e1800280370de40014019886e000a00ac3d700050036001800d001210dc45f83d929220dd403e820706e50036004800d0066003e00183d9086e04d462a8477225234ec130837b095a03dc0f684aa801b000c00493a1095200340228051001e009409a400f800600249d084a9001a024c02287dd1372304403b800300aa0024028807104ea0f6421b813904f21b4c026400d800600249d084a9006604d4329800907da1f746c28e3913721db43b78a15001730c4617800c8013000c00583a70066003c0048f35002a450c2478b9f0006002c007800900663cd465b8107026a125423d83bb15a50056005800f0012009c019802300510026001800f006604d400580150012010465b8037020e012c24a8899138200d2004c00b001e006400d807900f600cc09a86530b5e0bc409c87dd180a147c2d38d85153e19444e0802f0d121dbc21389730011006e03a8014803300540078033026a002c00f807500f60d7c1d8808d15a50056001800f006604d40058015008232dc08381290115005600c8139002900660018033001604d41d3864d0fba26e461781750ff21074032400f800600ac007801b00ba08d40018033026a002c00c83a71a860a9a02ec00b003600ac9c18033026a00e400780190ca638e200dc0030036002c1d3806a8037003c01981350036011402c8051004b16bc22d401b8272003c00ac033026a021c32687dd1b0a022471c89b913821db43b78a15165630bc4b985a70a3e339c040400f800600ac00786cb175e1b340058039002a009401981350fba26fc00d8e2f07663c92007c00b0056003c9c180330072008e0d08134801f000c019813500160e9c07d800f0fba26dc4e08c3f00ba012c02880230d06041c0ab405d8fba26e46178c11006604d402e805f16920236341851e80bf000c3b38e390c8e2a8c0e8404f80063fa453d8d748057000c019800b074e32dc015804f06a2017a041c003196e041c09a89b7187e008a027c04f00bf000c0198cb7020e04d4041805f01172e7c011405f8066333c3ee89b9136e30bc61f805e8107000c0198ccf228609041318a932a621f743c689b9137e26dc6178bd7187e017c38280568057000c0028033001632dc0838ccf06fa09d409a813902520ef447680830fba26e44db8c31185e30fc0158109004619347708c010ff21db421385808107000c65b8129199e041c09a8baf0fba26e44db8c2f187e017c011407b959e0ec457e4079a8be2b4200ac0150015013e7918002809b025402b404180760ec4033403980ce0ecc02d402980760eec02d402795ae0eec55e4025957e0ecc583401995fe0ecc55b401595660ecc57d400f8006182c04e91170ace4a12005c00f0d96009400c8029001e009c033833f0016005409a400b8006006402880450fbe270464689b7174226fc71789b911a63044014800f004a009c033833f026a01c4005803b11f216bc2de85bb06b20164369806900e6021403b843b0426018c265882d145a4a1402d804d136630ec3c98a370809002e0078019004a0144014802700ce0cfc13a80450fbe27044b989b7174226fc71789b9026a23e42d3846900160454369806900e602146c387d50e120b6465d40278fbe26dc61f85730096000c40a8134804b00e400c80550fbe010401280268083006400787df1372215402a89b7180e304436980408033006401cc6cb001d0066019813500320096369800e803b04d4019401b9372215461789fd16124e6c3c78f0f1c1e3c6c213861f03e1003e019800f0052013c02d87e5138225cc4db8ba1137e2f5c71789b911e604d400e80510b4e0d6c0128067067e002c366833f00ae01c404b806905ba3b2c89d845700350096001805722861b3412080970e09007602b87e5138225cc4db8c3f137e2f5c71789b9182201c409a8045003a01e42de85bb00a2169c17a835908d20d6c0f38a550ed634d47f8401d8006015c09a847d228632dc1208107226e39ec24a80971da213d402586d90bee4f2a007c7df137230bc0198135001e3b840278133138232349988973136e30fc5d089bf125230c4041864d0b960094171807b1a023af41c980390b02023c045801d1b56169c88a8681011a17f427a8525009a1b3456d408f80061f7c4dc8c2f006604d42e58083083a36e2007c5c1009e1f7c4e08c8d266225cc4db8ba1137e24a471789b9185e020c36f8033026a172c20e808f01421b34770876d1d7a193458e92b115b62cbc7d28f251a020cfc026800b08a2003c29240a180064a7c1eb86cf00d9023e00192ff220a08bc7894025800604d41e19143196e123c0838024811b2c0451b83a8810700cc09a87df137226dc6178c3f0172017c02e87df1372304465c89c112e626dc5d08c2f006604d43268d011dc2172c171803900620e4c28f858116c22c1451b8ea10571017e0018cb7020e001409a8ee1092a0dc4050404f80be00a409c8033026a013c02c80350b5e19240418c05137e26dc4e08e2f174230fc4b9839301260234033833f00a2) (q (ReplayFast.packedGroup 5 0x27344e789d10262132c6d08e2f29fa25cc01a8c9b024605542d384d912a60d6c023400b8d9a000c08c810504ea002c019400d800e00c477c830e8017001c00187670e6204d401889cd139e36847178c9b00260552002c6cd0006001c0048033026a193423e802306fa041462d87670062271c4e88b87118a25cc005817d0436084c006813700de16d4457854b0966468451680c9000900360038003026a193409787b503ba2072005c007000604140198135006227344a88023020e11f400f8d1b044a1182004c00302f1001e030800380061b2c0038057001a00240198003004a00ec01486cd0086025c0898066800f006c0018009006600640058015004a04d400683ed1b0a193404894130eda347c00385af1ada00bc015401b8d9a000a00cc00d00060024012803308ee01ec36680431e6a017400c83ed0d9e1b44044805f02ee178400d80370fbe01fc32382051382322c2a38de31a3e477c64682e30d024cc472a8040802b003400480251e6a002e0048019001a0d4c03c40038066003400580090fba000c01480390156020a001c033026a002c022800300b2003402d87dd137230c41d589c112e632344df8e2f10aa30444db85af00e200241f68021002a01a40218073010a01dc816903500ce07e426a803d068620e440f806305b2212c02987cf0f261e543c3864925350056005800300661f744dc8015001223cc02e812b02c61a0402440158016000c3ee89b90066005402b40218b5e038200ac04510aa002400c847708260a9400a878f17d90056006800900ba556c23b801900d23afca2e80808007002400c8021004e11dc00a807b1a76000c00d402780160154010801d1d82026c369806880430024010847700f6002c02b80190fba26fc5eb802d0076009c69d80671b5a022c04b402d80ca0022010c00b003a015404c8ec08017008400580328043002401980210da6010c52b8135001a012c00ac019002a0142010c021005a00240198043026a295c006804b9e6a0e5a016c033005a002e09a800b01d23612016c021001200cc00c84771d7e517411d808a804f00640168d3b00d500860108033001212a4005c1350fba26e461786530fea16bc329800907da1f7454f8c0513720b8c0178559001500860048019002a01f403a8027009601b4043804d026a017423b802100f6027c102404d810e002400c801500fa012c036804d011a361421c840d05821a043ee804f136e2d845b4871116c5019609a8019002a01f4013805d00ca1b740c38020811b295c043c0090db21b6c043804b80960202001c9690005022e17b800280cb0194001406d80da000a044c1c10005) (ReplayFast.packedGroup 3 0x286cb0022001c001801d0016004c003800f0006007408280010262194c0ba89cd10fe40b40aa40018006004c006800700220074004801513a225cc4e78e2f139a21fc3ca8793020a02d437184cb000200d409181551202169c1408d1706b600fa000c011000200ca00ac003000e007401881048027003c00181728023003c003800308e9003e3698004801b1bfc00240018006000409a4005800e000c08c8005002d002e49b8154800b1b3400180330232001400581050022001c0018137020a1d9c0af81350c9a00340518123001e091a008c003000e00243b3815f02fa04d42f1864d18b600c40088b870436))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476769 : (runProg 6 (evenMask 217) (s2476769,get4 s2476769 0) p2476769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h96 h100 h105 h112 h113 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476769 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3198 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z814 u49 49),Z3911,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1445,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 Z285 7),Z3436,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z962,Z3987,Z962,Z962⟩,(R u96 Z1570 96),Z2382⟩,⟨⟨Z469,Z3606,Z469,Z469⟩,⟨(R u7 Z1120 7),Z4067,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1760,Z2613⟩,⟨⟨Z622,Z3783,Z622,Z622⟩,Z1328,(R u7 Z1977 7),Z2797⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u96 Z3294 96) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3933,Z866,Z866⟩,Z1487,Z2283⟩,⟨⟨(R u71 Z312 71),Z3491,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4009,Z1002,Z1002⟩,(R u128 (R u96 Z1626 96) 128),Z2408⟩,⟨⟨Z503,Z3651,Z503,Z503⟩,⟨(R u71 Z1156 71),Z4088,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1822 u52 52),Z2677⟩,⟨⟨Z656,Z3827,Z656,Z656⟩,(R (R Z1372 u89 89) u123 123),(R u48 Z2022 48),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3333,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3949,Z898,Z898⟩,Z1513,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z377 1),Z3524,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z4027,Z1041,Z1041⟩,(R u65 Z1673 65),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z538,Z3707,Z538,Z538⟩,⟨(R u57 Z1231 57),Z4120,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1892,Z2729⟩,⟨⟨(R u7 Z695 7),Z3863,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1400 u32 32),Z2117,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3384,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z928,Z3969,Z928,Z928⟩,Z1549,(R u48 Z2343 48)⟩,⟨⟨Z434,Z3572,Z434,Z434⟩,⟨(R u6 Z1076 6),Z4047,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1716,Z2560⟩,⟨⟨Z579,Z3743,Z579,Z579⟩,⟨Z1290,Z4147,Z1290,Z1290⟩,(R u70 Z1941 70),Z2760⟩,⟨⟨Z735,Z3895,Z735,Z735⟩,Z1417,(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3231,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z830 65),Z3917,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1453 u61 61),Z2252⟩,⟨⟨(R u7 Z294 7),Z3443,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z973 u52 52),Z3993,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1575,(R u48 Z2386 48)⟩,⟨⟨Z477,Z3613,Z477,Z477⟩,⟨(R u7 Z1127 7),Z4072,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1772,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z631 u69 69),Z3789,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1336,(R u71 Z1997 71),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3317,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3937,Z873,Z873⟩,Z1499,(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1009,Z4013,Z1009,Z1009⟩,(R u128 (R u96 Z1632 96) 128),Z2422⟩,⟨⟨Z510,Z3656,Z510,Z510⟩,⟨(R u56 Z1170 56),(R Z4104 u100 100),(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1852,(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u70 Z668 70),Z3831,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1377,(R (R (R Z2062 u100 100) u112 112) u120 120),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3341,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,(R Z3955 u100 100),Z905,Z905⟩,(R u96 Z1518 96),(R u48 Z2330 48)⟩,⟨⟨(R u1 Z385 1),Z3546,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z4032,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u113 (R u65 Z1685 65) 113),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3713,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1237,Z4125,Z1237,Z1237⟩,(R u6 Z1909 6),(R u113 Z2738 113)⟩,⟨⟨(R u7 Z703 7),Z3874,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1405,(R (R Z2138 u44 44) u58 58),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3390,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z935,Z3975,Z935,Z935⟩,(R Z1555 u32 32),Z2354⟩,⟨⟨Z443,Z3579,Z443,Z443⟩,⟨(R u70 Z1089 70),Z4052,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1736,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z590,Z3756,Z590,Z590⟩,⟨(R Z1294 u58 58),Z4152,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1950 70),(R u56 Z2765 56)⟩,⟨⟨(R u48 Z752 48),Z3899,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1421,Z2188,(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3235 u61 61) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3921,Z847,Z847⟩,Z1468,(R (R Z2270 u100 100) u112 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3470,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z981,Z3997,Z981,Z981⟩,Z1586,(R u48 Z2390 48)⟩,⟨⟨Z484,Z3633,Z484,Z484⟩,⟨(R u71 Z1139 71),(R Z4078 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1794 u100 100),(R u113 Z2624 113)⟩,⟨⟨(R u6 Z641 6),Z3803,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1346 u59 59),(R u71 Z2003 71),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3321,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3941,Z882,Z882⟩,(R Z1504 u32 32),(R Z2301 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3509,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),Z4017,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1644 1),(R Z2429 u112 112)⟩,⟨⟨Z521,Z3663,Z521,Z521⟩,⟨(R u96 Z1194 96),(R Z4110 u100 100),(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1869,Z2700⟩,⟨⟨(R u70 Z676 70),Z3839,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1384,(R u57 Z2072 57),Z2843⟩⟩,⟨⟨⟨Z163,Z3357,Z163,Z163⟩,⟨Z913,Z3959,Z913,Z913⟩,(R u96 Z1523 96),Z2334⟩,⟨⟨(R u65 Z405 65),Z3551,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z4037,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1698,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨Z566,Z3719,Z566,Z566⟩,⟨Z1272,Z4130,Z1272,Z1272⟩,(R u6 Z1918 6),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3878,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1409,(R (R Z2143 u44 44) u58 58),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3417,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z948,Z3979,Z948,Z948⟩,(R u96 Z1561 96),Z2363⟩,⟨⟨Z453,Z3589,Z453,Z453⟩,⟨(R u70 Z1100 70),Z4057,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1744,(R u113 Z2573 113)⟩,⟨⟨(R Z601 u5 5),Z3761,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1316 u89 89),Z4157,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1962 7),Z2770⟩,⟨⟨(R Z787 u112 112),Z3903,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1430,(R (R Z2195 u44 44) u59 59),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3246 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3927,Z856,Z856⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2275 u100 100) u112 112)⟩,⟨⟨(R u71 Z308 71),Z3479,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z4003,Z998,Z998⟩,(R u128 (R u96 Z1617 96) 128),Z2396⟩,⟨⟨Z495,Z3642,Z495,Z495⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1803,(R u113 Z2636 113)⟩,⟨⟨(R u6 Z648 6),Z3818,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1365,(R u48 Z2013 48),(R u56 Z2812 56)⟩⟩,⟨⟨⟨Z88,Z3326,Z88,Z88⟩,⟨Z892,Z3945,Z892,Z892⟩,(R u96 Z1509 96),Z2311⟩,⟨⟨Z368,Z3517,Z368,Z368⟩,⟨Z1034,Z4022,Z1034,Z1034⟩,(R u1 Z1655 1),(R Z2433 u112 112)⟩,⟨⟨Z527,Z3670,Z527,Z527⟩,⟨(R u57 Z1223 57),Z4114,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z686,Z3859,Z686,Z686⟩,Z1391,(R u57 Z2080 57),Z2849⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3376,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z922,Z3965,Z922,Z922⟩,Z1534,Z2339⟩,⟨⟨Z425,Z3566,Z425,Z425⟩,⟨(R u6 Z1069 6),Z4042,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1705,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨Z575,Z3735,Z575,Z575⟩,⟨Z1280,Z4135,Z1280,Z1280⟩,(R u6 Z1924 6),(R u56 Z2756 56)⟩,⟨⟨(R u71 Z727 71),Z3882,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1413 96),Z2161,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3427,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z953,Z3983,Z953,Z953⟩,(R u96 Z1565 96),(R Z2376 u112 112)⟩,⟨⟨Z460,Z3596,Z460,Z460⟩,⟨Z1110,Z4062,Z1110,Z1110⟩,Z1749,Z2583⟩,⟨⟨Z613,Z3776,Z613,Z613⟩,⟨(R (R Z1320 u89 89) u122 122),Z4165,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1971 7),Z2785⟩,⟨⟨(R u1 Z800 1),Z3907,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1436,Z2205,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3200 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3912,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1450 u61 61),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 Z286 7),Z3437,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z963,Z3988,Z963,Z963⟩,Z1571,(R u48 Z2383 48)⟩,⟨⟨Z472,Z3608,Z472,Z472⟩,⟨(R u7 Z1122 7),Z4068,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1763,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z625,Z3784,Z625,Z625⟩,Z1330,(R u7 Z1978 7),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 (R u96 Z3297 96) 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3934,Z868,Z868⟩,Z1488,Z2287⟩,⟨⟨(R u71 Z313 71),Z3495,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4010,Z1003,Z1003⟩,(R u128 (R u96 Z1628 96) 128),Z2419⟩,⟨⟨Z504,Z3652,Z504,Z504⟩,⟨Z1158,Z4089,Z1158,Z1158⟩,(R (R Z1823 u44 44) u52 52),Z2682⟩,⟨⟨(R u70 Z661 70),Z3828,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1373 u123 123),(R u56 Z2023 56),Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z900,Z3950,Z900,Z900⟩,Z1514,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3531,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z4029,Z1045,Z1045⟩,(R u113 (R u65 Z1676 65) 113),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R Z549 u44 44),Z3708,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1232 57),Z4121,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1895,(R u113 Z2732 113)⟩,⟨⟨(R u7 Z697 7),Z3866,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1402 96),Z2122,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3385,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z929,Z3970,Z929,Z929⟩,Z1550,(R u48 Z2345 48)⟩,⟨⟨Z437,Z3574,Z437,Z437⟩,⟨(R u6 Z1077 6),Z4048,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1718,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z580,Z3746,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4148,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1944 70),Z2761⟩,⟨⟨Z739,Z3896,Z739,Z739⟩,(R u96 Z1418 96),Z2170,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z834 65) 113),Z3918,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R Z1454 u61 61),Z2253⟩,⟨⟨(R u7 Z295 7),Z3446,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z975 u52 52),Z3994,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1576,(R u48 Z2387 48)⟩,⟨⟨Z478,Z3620,Z478,Z478⟩,⟨(R u7 Z1129 7),Z4074,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1783,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z633,Z3791,Z633,Z633⟩,Z1339,(R u71 Z1999 71),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3318,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3938,Z875,Z875⟩,Z1500,Z2298⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3503,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z4014,Z1013,Z1013⟩,(R u128 (R u96 Z1633 96) 128),Z2424⟩,⟨⟨Z513,Z3658,Z513,Z513⟩,⟨(R u56 Z1176 56),(R Z4106 u100 100),(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1858,(R Z2697 u100 100)⟩,⟨⟨(R u70 Z670 70),Z3833,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1378,(R (R (R Z2063 u100 100) u112 112) u120 120),Z2823⟩⟩,⟨⟨⟨Z141,Z3351,Z141,Z141⟩,⟨Z907,(R Z3956 u100 100),Z907,Z907⟩,(R u96 Z1519 96),(R u48 Z2331 48)⟩,⟨⟨(R u1 Z386 1),Z3547,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1055 u69 69),Z4033,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1693,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨(R Z553 u44 44),Z3715,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1269,Z4126,Z1269,Z1269⟩,(R u6 Z1912 6),(R u113 Z2739 113)⟩,⟨⟨(R u7 Z704 7),Z3875,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1406 96),(R Z2139 u44 44),(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3412,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z939,Z3976,Z939,Z939⟩,(R Z1557 u32 32),Z2360⟩,⟨⟨Z448,Z3581,Z448,Z448⟩,⟨(R u70 Z1091 70),Z4053,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1741 u100 100),(R u113 Z2568 113)⟩,⟨⟨Z592,Z3758,Z592,Z592⟩,⟨(R Z1295 u58 58),Z4153,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),(R u56 Z2766 56)⟩,⟨⟨(R Z760 u32 32),Z3900,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1425,(R (R Z2191 u44 44) u59 59),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3236 u59 59) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3922,Z849,Z849⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2271 u100 100) u112 112)⟩,⟨⟨(R u71 Z301 71),Z3471,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z984,Z3998,Z984,Z984⟩,(R u96 Z1614 96),(R u48 Z2392 48)⟩,⟨⟨Z487,Z3635,Z487,Z487⟩,⟨(R u71 Z1142 71),Z4079,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1795 u100 100),Z2626⟩,⟨⟨(R u6 Z642 6),Z3805,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1347 u59 59),(R u71 Z2004 71),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3322,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3942,Z884,Z884⟩,(R Z1505 u32 32),(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3512,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1027 u5 5),Z4018,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1647 1),(R Z2430 u112 112)⟩,⟨⟨Z522,Z3665,Z522,Z522⟩,⟨(R u96 Z1200 96),(R Z4111 u100 100),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1874 u5 5),Z2704⟩,⟨⟨(R u70 Z677 70),Z3840,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1385,(R u57 Z2074 57),Z2844⟩⟩,⟨⟨⟨Z164,Z3372,Z164,Z164⟩,⟨Z916,Z3960,Z916,Z916⟩,Z1525,Z2335⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3559,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1063 6),Z4038,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1699,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨Z568,Z3721,Z568,Z568⟩,⟨Z1274,Z4131,Z1274,Z1274⟩,(R u6 Z1920 6),Z2753⟩,⟨⟨(R u71 Z721 71),Z3879,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1410,Z2154,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3422,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z950,Z3980,Z950,Z950⟩,(R u96 Z1562 96),Z2365⟩,⟨⟨Z454,Z3591,Z454,Z454⟩,⟨(R u70 Z1102 70),Z4058,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1745 u100 100),(R u113 Z2577 113)⟩,⟨⟨(R Z602 u5 5),Z3762,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4159,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1965 7),Z2771⟩,⟨⟨Z792,Z3904,Z792,Z792⟩,Z1431,(R Z2196 u59 59),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3247 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3928,Z858,Z858⟩,(R (R Z1480 u89 89) u125 125),Z2276⟩,⟨⟨(R u71 Z309 71),Z3483,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z4004,Z999,Z999⟩,(R u128 (R u96 Z1620 96) 128),Z2398⟩,⟨⟨Z496,Z3644,Z496,Z496⟩,⟨(R u71 Z1152 71),Z4084,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1812,Z2639⟩,⟨⟨(R u6 Z650 6),Z3823,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1369 u89 89),(R u48 Z2016 48),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z3946,Z894,Z894⟩,(R u96 Z1510 96),Z2317⟩,⟨⟨(R u1 Z370 1),Z3519,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z4023,Z1035,Z1035⟩,(R u1 Z1658 1),(R u48 Z2437 48)⟩,⟨⟨Z528,Z3680,Z528,Z528⟩,⟨(R u57 Z1225 57),Z4116,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1883,(R Z2724 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3860,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1395,(R u57 Z2081 57),Z2850⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3378,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z924,Z3966,Z924,Z924⟩,Z1545,(R u48 Z2340 48)⟩,⟨⟨Z428,Z3568,Z428,Z428⟩,⟨(R u6 Z1071 6),Z4043,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1707,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨Z576,Z3737,Z576,Z576⟩,⟨Z1281,Z4137,Z1281,Z1281⟩,(R u6 Z1925 6),(R u56 Z2757 56)⟩,⟨⟨(R u71 Z729 71),Z3883,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1414 96),(R (R Z2164 u105 105) u122 122),Z3052⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3432,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z954,Z3984,Z954,Z954⟩,(R u96 Z1566 96),(R Z2378 u112 112)⟩,⟨⟨Z463,Z3598,Z463,Z463⟩,⟨(R u7 Z1113 7),Z4063,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1751,Z2586⟩,⟨⟨Z616,Z3778,Z616,Z616⟩,⟨(R Z1321 u122 122),Z4166,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1973 7),Z2787⟩,⟨⟨(R u1 Z804 1),Z3908,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1439,Z2214,(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3209 u122 122) u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z824 65),(R Z3915 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1451 u61 61),(R Z2221 u123 123)⟩,⟨⟨(R u7 Z287 7),Z3439,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z965,(R Z3991 u100 100),Z965,Z965⟩,Z1572,(R u48 Z2384 48)⟩,⟨⟨Z473,Z3610,Z473,Z473⟩,⟨(R u7 Z1124 7),Z4070,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1768,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1333,Z1979,(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 (R u96 Z3303 96) 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z870,Z3935,Z870,Z870⟩,Z1490,Z2289⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3498,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4011,Z1004,Z1004⟩,(R u128 (R u96 Z1629 96) 128),Z2420⟩,⟨⟨Z506,Z3653,Z506,Z506⟩,⟨Z1163,(R Z4102 u100 100),Z1163,Z1163⟩,(R (R Z1824 u44 44) u52 52),Z2688⟩,⟨⟨(R u70 Z664 70),Z3829,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1374 u89 89) u123 123),(R u56 (R u48 Z2025 48) 56),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3337,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z3951,Z902,Z902⟩,Z1516,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z382 1),Z3536,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1048,Z4030,Z1048,Z1048⟩,(R u65 Z1679 65),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3710,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1234 57),Z4122,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1901 u69 69),(R u113 Z2733 113)⟩,⟨⟨(R u7 Z700 7),Z3868,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1403,Z2124,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3386,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z931,Z3973,Z931,Z931⟩,Z1552,Z2346⟩,⟨⟨Z440,Z3575,Z440,Z440⟩,⟨Z1079,Z4049,Z1079,Z1079⟩,Z1724,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z583,Z3749,Z583,Z583⟩,⟨(R Z1292 u58 58),Z4150,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1946 70),Z2762⟩,⟨⟨(R u48 Z743 48),Z3897,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u96 Z1419 96),Z2181,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z837 65) 113),Z3919,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1457,Z2259⟩,⟨⟨(R u7 Z296 7),Z3454,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z976 u52 52),Z3995,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1578,(R u48 Z2388 48)⟩,⟨⟨Z480,Z3629,Z480,Z480⟩,⟨(R u7 Z1130 7),Z4075,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,(R u113 Z2621 113)⟩,⟨⟨(R u6 Z635 6),Z3792,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1344 u59 59),(R u71 Z2000 71),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3319,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3939,Z876,Z876⟩,(R Z1502 u32 32),(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3505,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1019,Z4015,Z1019,Z1019⟩,(R u96 Z1634 96),Z2425⟩,⟨⟨Z516,Z3660,Z516,Z516⟩,⟨(R Z1184 u32 32),(R Z4107 u100 100),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1860,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u70 Z673 70),Z3835,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1379,(R u57 Z2067 57),Z2824⟩⟩,⟨⟨⟨Z161,Z3352,Z161,Z161⟩,⟨Z909,Z3957,Z909,Z909⟩,(R u96 Z1520 96),(R u48 Z2332 48)⟩,⟨⟨(R u65 Z396 65),Z3548,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z4034,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1695,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z557,Z3716,Z557,Z557⟩,⟨Z1270,Z4127,Z1270,Z1270⟩,(R u6 Z1914 6),Z2742⟩,⟨⟨(R u7 Z706 7),Z3876,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1407 96),(R (R Z2140 u44 44) u58 58),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3413,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z942,Z3977,Z942,Z942⟩,(R Z1558 u32 32),Z2361⟩,⟨⟨Z450,Z3582,Z450,Z450⟩,⟨(R u70 Z1093 70),Z4054,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1742 u100 100),(R u113 Z2570 113)⟩,⟨⟨Z596,Z3759,Z596,Z596⟩,⟨Z1307,Z4155,Z1307,Z1307⟩,Z1952,(R u56 Z2767 56)⟩,⟨⟨(R u96 Z771 96),Z3901,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1428,(R (R Z2193 u44 44) u59 59),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3237 u59 59) u61 61),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z852,Z3925,Z852,Z852⟩,(R (R Z1477 u89 89) u125 125),(R Z2273 u100 100)⟩,⟨⟨(R u71 Z302 71),Z3472,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z990,Z4001,Z990,Z990⟩,(R u96 Z1615 96),Z2393⟩,⟨⟨Z490,Z3639,Z490,Z490⟩,⟨(R u71 Z1146 71),Z4080,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1796 u100 100),Z2627⟩,⟨⟨(R u6 Z644 6),Z3806,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1348 u59 59),Z2005,(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3323,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z3943,Z886,Z886⟩,(R Z1507 u32 32),Z2304⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3514,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1028 u5 5),(R Z4020 u100 100),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1649 1),(R Z2431 u112 112)⟩,⟨⟨Z525,Z3666,Z525,Z525⟩,⟨(R Z1212 u120 120),(R Z4112 u100 100),(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R Z1875 u5 5),Z2710⟩,⟨⟨(R u70 Z679 70),Z3854,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1389,(R u57 Z2076 57),Z2846⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3373,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z919,Z3961,Z919,Z919⟩,Z1526,Z2336⟩,⟨⟨Z421,Z3563,Z421,Z421⟩,⟨(R u6 Z1065 6),Z4039,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1701,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨Z569,Z3722,Z569,Z569⟩,⟨Z1275,Z4133,Z1275,Z1275⟩,(R u6 Z1921 6),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z723 71),Z3880,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1411,Z2156,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3424,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z3981,Z951,Z951⟩,(R u96 Z1563 96),Z2372⟩,⟨⟨Z457,Z3593,Z457,Z457⟩,⟨(R u70 Z1103 70),Z4060,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2579⟩,⟨⟨Z610,Z3763,Z610,Z610⟩,⟨(R (R Z1318 u89 89) u122 122),Z4160,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1967 7),Z2778⟩,⟨⟨(R u1 Z795 1),Z3905,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1433,Z2201,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3263 u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3929,Z860,Z860⟩,Z1481,Z2277⟩,⟨⟨(R u71 Z310 71),Z3488,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z4005,Z1000,Z1000⟩,(R u128 (R u96 Z1622 96) 128),Z2399⟩,⟨⟨Z498,Z3645,Z498,Z498⟩,⟨(R u71 Z1153 71),Z4085,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1820 u44 44) u52 52),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z651 6),Z3825,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1370 u89 89) u123 123),(R u56 Z2017 56),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z3947,Z895,Z895⟩,(R u96 Z1511 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3521,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z4025,Z1037,Z1037⟩,(R Z1661 u49 49),(R u48 Z2439 48)⟩,⟨⟨Z532,Z3697,Z532,Z532⟩,⟨(R u57 Z1226 57),Z4117,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1886,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u7 Z691 7),Z3861,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1396 u32 32),(R u57 Z2083 57),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3380,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z3967,Z925,Z925⟩,Z1546,(R u48 Z2341 48)⟩,⟨⟨Z431,Z3569,Z431,Z431⟩,⟨(R u6 Z1073 6),Z4045,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1710,(R u113 Z2537 113)⟩,⟨⟨Z577,Z3739,Z577,Z577⟩,⟨Z1283,Z4138,Z1283,Z1283⟩,(R u70 Z1938 70),Z2758⟩,⟨⟨(R u71 Z730 71),Z3884,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1415,(R (R Z2166 u105 105) u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3433,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z956,Z3985,Z956,Z956⟩,(R u96 Z1567 96),(R Z2379 u112 112)⟩,⟨⟨Z466,Z3602,Z466,Z466⟩,⟨(R u7 Z1116 7),(R Z4065 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1752,(R Z2593 u122 122)⟩,⟨⟨Z618,Z3780,Z618,Z618⟩,⟨Z1322,Z4167,Z1322,Z1322⟩,(R u7 Z1974 7),Z2788⟩,⟨⟨(R u1 Z806 1),Z3909,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1440,(R (R Z2217 u105 105) u123 123),(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3211,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z828 65) 113),(R Z3916 u100 100),(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R Z1452 u61 61),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u7 Z293 7),Z3441,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z972,(R Z3992 u100 100),Z972,Z972⟩,Z1573,(R u48 Z2385 48)⟩,⟨⟨Z474,Z3611,Z474,Z474⟩,⟨(R u7 Z1126 7),Z4071,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1769,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1334,(R u71 Z1993 71),(R Z2802 u120 120)⟩⟩,⟨⟨⟨Z35,(R u128 (R (R Z3311 u112 112) u120 120) 128),Z35,Z35⟩,⟨Z872,Z3936,Z872,Z872⟩,Z1491,Z2294⟩,⟨⟨Z315,Z3500,Z315,Z315⟩,⟨Z1005,Z4012,Z1005,Z1005⟩,(R u128 (R u96 Z1631 96) 128),Z2421⟩,⟨⟨Z507,Z3654,Z507,Z507⟩,⟨(R u56 Z1167 56),(R Z4103 u100 100),(R u56 Z1167 56),(R u56 Z1167 56)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u70 Z667 70),Z3830,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,(R u56 (R u48 Z2028 48) 56),Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3339,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z903,Z3952,Z903,Z903⟩,Z1517,Z2329⟩,⟨⟨(R u1 Z383 1),Z3545,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z4031,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u113 (R u65 Z1682 65) 113),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3712,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1235 57),Z4123,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1905,Z2736⟩,⟨⟨(R u7 Z701 7),Z3873,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1404,Z2126,(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3388,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z933,Z3974,Z933,Z933⟩,Z1553,Z2348⟩,⟨⟨Z442,Z3577,Z442,Z442⟩,⟨(R u70 Z1086 70),(R Z4051 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1727,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z584,Z3750,Z584,Z584⟩,⟨(R Z1293 u58 58),Z4151,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1949 70),(R u56 Z2764 56)⟩,⟨⟨(R u48 Z746 48),Z3898,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u96 Z1420 96),Z2185,(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3920,Z845,Z845⟩,Z1462,Z2265⟩,⟨⟨(R u7 Z297 7),Z3469,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z977 u52 52),Z3996,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1579,(R u48 Z2389 48)⟩,⟨⟨Z481,Z3632,Z481,Z481⟩,⟨Z1132,Z4076,Z1132,Z1132⟩,Z1789,(R u113 Z2623 113)⟩,⟨⟨(R u6 Z638 6),Z3801,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1345 u59 59),(R u71 Z2002 71),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3320,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3940,Z880,Z880⟩,(R Z1503 u32 32),(R Z2300 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3508,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1022,Z4016,Z1022,Z1022⟩,Z1640,Z2427⟩,⟨⟨Z519,Z3661,Z519,Z519⟩,⟨(R u96 Z1191 96),(R Z4108 u100 100),(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1866,(R (R Z2699 u100 100) u120 120)⟩,⟨⟨(R u70 Z674 70),Z3837,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1383,(R u57 Z2070 57),Z2832⟩⟩,⟨⟨⟨Z162,Z3353,Z162,Z162⟩,⟨Z911,Z3958,Z911,Z911⟩,(R u96 Z1522 96),(R u48 Z2333 48)⟩,⟨⟨(R u65 Z399 65),Z3550,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,(R Z4036 u100 100),Z1057,Z1057⟩,Z1696,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z562,Z3718,Z562,Z562⟩,⟨Z1271,Z4129,Z1271,Z1271⟩,(R u6 Z1915 6),(R u113 Z2745 113)⟩,⟨⟨(R u71 Z714 71),Z3877,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1408 96),(R (R Z2141 u44 44) u58 58),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3415,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z947,Z3978,Z947,Z947⟩,(R Z1559 u32 32),Z2362⟩,⟨⟨Z451,Z3586,Z451,Z451⟩,⟨(R u70 Z1095 70),Z4056,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1743 u100 100),(R u113 Z2571 113)⟩,⟨⟨Z599,Z3760,Z599,Z599⟩,⟨Z1312,Z4156,Z1312,Z1312⟩,Z1958,(R u56 Z2768 56)⟩,⟨⟨(R u96 Z777 96),Z3902,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1429,(R (R Z2194 u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3245 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3926,Z854,Z854⟩,(R Z1478 u125 125),(R (R Z2274 u100 100) u112 112)⟩,⟨⟨(R u71 Z303 71),Z3477,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z993,Z4002,Z993,Z993⟩,(R u96 Z1616 96),Z2394⟩,⟨⟨Z493,Z3641,Z493,Z493⟩,⟨(R u71 Z1148 71),Z4081,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1800,Z2630⟩,⟨⟨(R u6 Z647 6),Z3816,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1356,Z2011,(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3324,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3944,Z889,Z889⟩,(R u96 Z1508 96),Z2306⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3515,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z4021,Z1032,Z1032⟩,(R u1 Z1653 1),(R Z2432 u112 112)⟩,⟨⟨Z526,Z3668,Z526,Z526⟩,⟨(R u57 Z1220 57),Z4113,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1877 u5 5),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z682,Z3858,Z682,Z682⟩,Z1390,(R u57 Z2078 57),Z2847⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3375,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z921,Z3962,Z921,Z921⟩,Z1532,Z2337⟩,⟨⟨Z424,Z3564,Z424,Z424⟩,⟨(R u6 Z1067 6),Z4041,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1704,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨Z574,Z3733,Z574,Z574⟩,⟨Z1277,Z4134,Z1277,Z1277⟩,(R u6 Z1923 6),(R u56 Z2755 56)⟩,⟨⟨(R u71 Z726 71),Z3881,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1412 96),Z2158,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3425,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z952,Z3982,Z952,Z952⟩,(R u96 Z1564 96),Z2374⟩,⟨⟨Z459,Z3595,Z459,Z459⟩,⟨Z1105,Z4061,Z1105,Z1105⟩,Z1748,Z2580⟩,⟨⟨Z612,Z3775,Z612,Z612⟩,⟨(R (R Z1319 u89 89) u122 122),Z4161,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1968 7),Z2784⟩,⟨⟨(R u1 Z798 1),Z3906,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1434,Z2203,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z3291 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3930,Z863,Z863⟩,Z1486,Z2281⟩,⟨⟨(R u71 Z311 71),Z3489,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4006,Z1001,Z1001⟩,(R u128 (R u96 Z1623 96) 128),Z2401⟩,⟨⟨Z500,Z3647,Z500,Z500⟩,⟨(R u71 Z1155 71),Z4087,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1821 u44 44),Z2675⟩,⟨⟨(R u6 Z653 6),Z3826,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1371 u89 89) u123 123),(R u56 (R u48 Z2019 48) 56),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3948,Z896,Z896⟩,Z1512,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),Z3522,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,Z4026,Z1039,Z1039⟩,(R u65 Z1670 65),(R u48 Z2444 48)⟩,⟨⟨Z533,Z3699,Z533,Z533⟩,⟨(R u57 Z1229 57),Z4118,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1889,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u7 Z694 7),Z3862,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1398 u32 32),Z2086,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3382,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z926,Z3968,Z926,Z926⟩,Z1547,(R u48 Z2342 48)⟩,⟨⟨Z433,Z3570,Z433,Z433⟩,⟨(R u6 Z1074 6),Z4046,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1715,Z2541⟩,⟨⟨Z578,Z3742,Z578,Z578⟩,⟨Z1286,Z4139,Z1286,Z1286⟩,(R u70 Z1940 70),Z2759⟩,⟨⟨(R u71 Z732 71),Z3885,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1416,(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3434,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z957,Z3986,Z957,Z957⟩,(R u96 Z1569 96),(R Z2381 u112 112)⟩,⟨⟨Z468,Z3603,Z468,Z468⟩,⟨(R u7 Z1118 7),Z4066,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1754,Z2594⟩,⟨⟨Z619,Z3782,Z619,Z619⟩,Z1327,(R u7 Z1976 7),Z2796⟩,⟨⟨(R u1 Z809 1),Z3910,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1442,(R Z2218 u105 105),(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476769 ok2476769)
