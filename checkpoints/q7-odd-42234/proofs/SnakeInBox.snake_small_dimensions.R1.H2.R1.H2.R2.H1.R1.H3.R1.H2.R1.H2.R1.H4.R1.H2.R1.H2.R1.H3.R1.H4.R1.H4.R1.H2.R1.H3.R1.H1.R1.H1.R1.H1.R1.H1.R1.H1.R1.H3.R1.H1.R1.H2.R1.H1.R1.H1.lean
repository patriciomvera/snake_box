import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2449879 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3375461) (lf 548869) (lf 548869)) (lf 128105521160359) (lf 8412670172895966150788) (lf 131407411765419)) (node (node (lf 1319057) (lf 14228168788) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 14027448519) (lf 131407411994831)) (node (node (lf 7969822190145161576596) (lf 10201137176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396146674166186006) (lf 16711884953) (lf 1121531562716496056)) (node (node (lf 2886000675) (lf 15301640264) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 1603340847750594596) (lf 3162407))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (lf 129204361732267) (lf 1035945575395639430) (lf 68727060930661)) (node (node (lf 46731190509587) (lf 16912523388) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849705) (lf 132505178595533) (lf 1657386792662171696)) (node (node (lf 837756402579759250) (lf 117659019165736) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184565) (lf 17114587355) (lf 140204310257855)) (node (node (lf 55528894275619) (lf 14631485526) (lf 55528894275619) (lf 55528894275619)) (lf 1432179320012783646) (lf 1062977070777794724) (lf 3506485))) (node (node (node (lf 79790579942186610048679940) (lf 3424633) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234859) (lf 120410416439491) (lf 139104127639725)) (node (node (lf 6641530511650192507012) (lf 15301927012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 417827) (lf 1531270608053633044) (lf 8892402629997261095088)) (node (node (lf 6375612447) (lf 126455917625396) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 14966988961) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 128658162139236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691323553) (lf 135805726941383) (lf 3342663))) (node (node (node (lf 9961593105864873607174) (lf 1089543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486564) (lf 13758980293) (lf 62129856929871)) (node (node (lf 711652314142883974) (lf 14227767313) (lf 711652314142883974) (lf 711652314142883974)) (lf 11363446580124630417428) (lf 135804653084887) (lf 17114783959)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 7181459523) (lf 3293455)) (node (node (lf 127005338443943) (lf 17047617648) (lf 127005338443943) (lf 127005338443943)) (lf 1017924579749298371) (lf 136904835899561) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (lf 128105521160329) (lf 56629748359235) (lf 1071986469458493610)) (node (node (lf 5570256915) (lf 1785989) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 14966972619) (lf 140203773452495)) (node (node (lf 32437539397651) (lf 125354526933016) (lf 32437539397651) (lf 32437539397651)) (lf 3825639465) (lf 14899962010) (lf 208915598770268)) (node (node (lf 11476967587) (lf 16643981384) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 128108474425541) (lf 3457321))) (node (node (node (lf 1351813) (lf 3441009) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 1477224663142154308) (lf 68727060930605)) (node (node (lf 46732801155093) (lf 1187975) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 5839167571) (lf 132507192107241)) (node (node (lf 6241361941) (lf 128654135607336) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 14967038111) (lf 140204243140798)) (node (node (lf 55528894341157) (lf 131955757547606) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 1612349146651181126) (lf 3473719))) (node (node (node (lf 630789) (lf 3539321) (lf 630789) (lf 630789)) (lf 7315234853) (lf 981897982156300482) (lf 139104396091597)) (node (node (lf 7822230220957885309060) (lf 15704580202) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550840499) (lf 118761551593620) (lf 811091)) (node (node (lf 6375596055) (lf 138550545711156) (lf 6375596055) (lf 6375596055)) (lf 103916399648923) (lf 14899937440) (lf 3178761)) (node (node (lf 8412526040113757855876) (lf 17047519332) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 869299194305118384) (lf 8781695141208057757862) (lf 3457353))) (node (node (node (lf 1302663) (lf 10200743941) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 15906480325) (lf 61030076833839)) (node (node (lf 1253401) (lf 1786001) (lf 1253401) (lf 1253401)) (lf 103916265447573) (lf 1108007568621101206) (lf 3080313)) (node (node (lf 106113677910169) (lf 14362869846) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860061) (lf 15369789635) (lf 3227927)) (node (lf 1035923583082487942) (lf 55531042021443) (lf 1080992019110461608) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 56630687948871) (lf 62129722712165)) (node (node (lf 12013707411) (lf 15436128358) (lf 12013707411) (lf 12013707411)) (lf 62125695688745) (lf 16040845519) (lf 8855513644349823500462)) (node (node (lf 120407194837147) (lf 136349643374616) (lf 120407194837147) (lf 120407194837147)) (lf 8120639529) (lf 68725718556749) (lf 2072812)) (node (node (lf 12013854883) (lf 14631469140) (lf 12013854883) (lf 12013854883)) (lf 139100905971869) (lf 130307766132933) (lf 3309867))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (lf 837765199746654370) (lf 1477224663142137864) (lf 132507057873125)) (node (node (lf 117108257235091) (lf 12483354682) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827497320592) (lf 5839151123) (lf 132507192074417)) (node (node (lf 12684861595) (lf 17047027752) (lf 12684861595) (lf 12684861595)) (lf 864792845361676440) (lf 140202699612375) (lf 3187075)) (node (node (lf 99517145063587) (lf 15302606948) (lf 99517145063587) (lf 99517145063587)) (lf 864796144299262110) (lf 131407277777123) (lf 3440955))) (node (node (node (lf 1286277) (lf 3391869) (lf 1286277) (lf 1286277)) (lf 12684992683) (lf 6241755211) (lf 9298240007368016167116)) (node (node (lf 2080579607) (lf 16912449543) (lf 2080579607) (lf 2080579607)) (lf 12550824083) (lf 118761551593620) (lf 2023651)) (node (node (lf 14966595743) (lf 116560715481146) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 1859683) (lf 3244301)) (node (node (lf 3154452519) (lf 138553901154406) (lf 3154452519) (lf 3154452519)) (lf 869298094524989600) (lf 132506789404901) (lf 3178833))) (node (node (node (lf 1695903) (lf 12080021509) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 6376005711) (lf 132507192090831)) (node (node (lf 10330428900450345582600) (lf 16643981329) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846777897163571348) (lf 136903762043093) (lf 25233924152)) (node (node (lf 10805813401) (lf 15705047146) (lf 10805813401) (lf 10805813401)) (lf 11658900734477227884572) (lf 15504007331) (lf 3162395)) (node (lf 26940786647049) (lf 55531042086981) (lf 1925227) (lf 3277149)))) (node (node (node (node (lf 873787397950718084) (lf 3441003) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831861283) (lf 127008023044291) (lf 59930565189709)) (node (node (lf 801725406134829203) (lf 16107217008) (lf 801725406134829203) (lf 801725406134829203)) (lf 97318524526761) (lf 62127843418185) (lf 1974385)) (node (node (lf 102815008776339) (lf 102265856147496) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 1826911) (lf 16980476092)) (node (node (lf 1351717) (lf 131955623329876) (lf 1351717) (lf 1351717)) (lf 9298023808193998979228) (lf 1062977070778040516) (lf 3375413))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 129206509478091) (lf 139104127639781)) (node (node (lf 99516339658901) (lf 14228185172) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 46734814781461) (lf 132507057660081)) (node (node (lf 846764701413228692) (lf 116560312827956) (lf 846764701413228692) (lf 846764701413228692)) (lf 1116998273120665752) (lf 140202699579551) (lf 3326211)) (node (node (lf 99517413531813) (lf 16644784248) (lf 99517413531813) (lf 99517413531813)) (lf 1144019321196232862) (lf 131407277777063) (lf 3162431))) (node (node (node (lf 1679517) (lf 3506557) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 6241755205) (lf 9298226494919463764140)) (node (node (lf 5838725143) (lf 10201735192) (lf 5838725143) (lf 5838725143)) (lf 29140480991253) (lf 1540282755446358038) (lf 17114800375)) (node (node (lf 12819095703) (lf 126456320278586) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 6778806307) (lf 3162383)) (node (node (lf 6912598055) (lf 138554169589866) (lf 6912598055) (lf 6912598055)) (lf 13624713411) (lf 132506789404841) (lf 3375445))) (node (node (node (lf 270353) (lf 1572997) (lf 270353) (lf 270353)) (lf 11879702699) (lf 6375989319) (lf 132507192058031)) (node (node (lf 119307280490633) (lf 92369177608216) (lf 119307280490633) (lf 119307280490633)) (lf 3422871575) (lf 136903762043033) (lf 136904835801273)) (node (node (lf 1335331) (lf 2080960) (lf 1335331) (lf 1335331)) (lf 139101174472891) (lf 1876069) (lf 3359011)) (node (lf 10920724719606218129416) (lf 125908377247941) (lf 13355929156955920744490) (lf 3244383))))) (node (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (lf 128104447402121) (lf 1026937276964839556) (lf 129207851638955)) (node (node (lf 1450129) (lf 14362001413) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 14966989007) (lf 131407411994799)) (node (node (lf 7969822190145161576584) (lf 116558433779736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396149973103722518) (lf 1117012018962530456) (lf 136904768684216)) (node (node (lf 6644129827) (lf 15435874376) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 1603336999258325028) (lf 3375401))) (node (node (node (lf 565253) (lf 3309935) (lf 565253) (lf 565253)) (lf 102815948431523) (lf 1035945575865442438) (lf 62129722662989)) (node (node (lf 46732801122323) (lf 2080773) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607919) (lf 16174948559) (lf 13577312605488510795824)) (node (node (lf 1286173) (lf 14631108648) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 14967070879) (lf 140203773386943)) (node (node (lf 29140078370853) (lf 125358687682646) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 1892455) (lf 3522869))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703013) (lf 129206509461699) (lf 139104396091621)) (node (node (lf 7822122132367603810436) (lf 15435874311) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 417811) (lf 1531274456545656852) (lf 1085498367919390896)) (node (node (lf 4228112411) (lf 128654940913716) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 14564335777) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 131956697071716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557171377) (lf 131407143297191) (lf 3375433))) (node (node (node (lf 1302673) (lf 1106053) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 15906480331) (lf 62129856897103)) (node (node (lf 963853893275631750) (lf 14228267092) (lf 963853893275631750) (lf 963853893275631750)) (lf 101716973740197) (lf 122609976533143) (lf 16577781975)) (node (node (lf 1297054836638056464) (lf 17047175226) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 33539064504349) (lf 7181459491) (lf 3326223)) (node (node (lf 127005338427555) (lf 138555109113976) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 136905372803241) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 56630151028807) (lf 1062978719843958954)) (node (node (lf 82814444134824463330082835) (lf 15301640197) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 16040714443) (lf 140203773452463)) (node (node (lf 32437673615379) (lf 126454038577176) (lf 32437673615379) (lf 32437673615379)) (lf 3825639449) (lf 122060489179290) (lf 208915598770236)) (node (node (lf 12013838499) (lf 16912449608) (lf 12013838499) (lf 12013838499)) (lf 139101174472877) (lf 128108474425509) (lf 3522857))) (node (node (node (lf 1613957) (lf 3457393) (lf 1613957) (lf 1613957)) (lf 129204361715875) (lf 12101424440460528091144) (lf 68726792429645)) (node (node (lf 46732801187861) (lf 10201653272) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 5704933443) (lf 132507192107217)) (node (node (lf 6241624093) (lf 131952670539816) (lf 6241624093) (lf 6241624093)) (lf 136902151184553) (lf 17114587343) (lf 140203706269886)) (node (node (lf 88253503491431971867082756) (lf 136353804124246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117023) (lf 1612349146651181094) (lf 3506487))) (node (node (node (lf 630813) (lf 3187075) (lf 630813) (lf 630813)) (lf 7315365933) (lf 1053955576194228418) (lf 139104396091565)) (node (node (lf 1237015) (lf 16107233392) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 14497259668) (lf 811059)) (node (node (lf 6375858207) (lf 17047126068) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 14899871904) (lf 3211529)) (node (node (lf 1368103) (lf 128658296356966) (lf 1368103) (lf 1368103)) (lf 869299194305118368) (lf 9076843046387410583718) (lf 3490121))) (node (node (node (lf 1433735) (lf 10201636888) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 1062963875027697860) (lf 13503516619794991923246)) (node (node (lf 10330428900450345598996) (lf 15301640209) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101716973625493) (lf 1108004270018969750) (lf 25233924152)) (node (node (lf 10805829785) (lf 1786048) (lf 10805829785) (lf 10805829785)) (lf 68723570810925) (lf 15369789603) (lf 3375385)) (node (lf 1035923583015338118) (lf 46734412161093) (lf 1117020816129425576) (lf 3473751)))) (node (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 98531217785703672605851654) (lf 68727060930667)) (node (node (lf 10403111059) (lf 15704342533) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 8781650092566125297862) (lf 9372026984762365821102)) (node (node (lf 102814874558611) (lf 138548666662936) (lf 102814874558611) (lf 102814874558611)) (lf 8120639513) (lf 68725718556701) (lf 16980476092)) (node (node (lf 15235080355) (lf 125358553464916) (lf 15235080355) (lf 15235080355)) (lf 7084401006900703232156) (lf 130307766132901) (lf 3178801))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 1663051) (lf 139104396091627)) (node (node (lf 99516339626131) (lf 1572871) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827363070096) (lf 1744981) (lf 132507191877809)) (node (node (lf 10805813397) (lf 102266661453876) (lf 10805813397) (lf 10805813397)) (lf 1116998273120764072) (lf 140202699612367) (lf 3195139)) (node (node (lf 125905424130211) (lf 15436824678) (lf 125905424130211) (lf 125905424130211)) (lf 1144019871287689390) (lf 128108608643271) (lf 3522875))) (node (node (node (lf 1417349) (lf 3416479) (lf 1417349) (lf 1417349)) (lf 15906218155) (lf 5436448837) (lf 9298240007368016167084)) (node (node (lf 47830836387863) (lf 16912539772) (lf 47830836387863) (lf 47830836387863)) (lf 837768498751226002) (lf 1761367) (lf 2023603)) (node (node (lf 10671579287) (lf 117660227125306) (lf 10671579287) (lf 10671579287)) (lf 102816351084699) (lf 6913040483) (lf 3260685)) (node (node (lf 56628003282983) (lf 17047535718) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 136904835916005) (lf 3211601))) (node (node (node (lf 1695919) (lf 12080685108) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 7449747535) (lf 132507192090799)) (node (node (lf 84122774184073) (lf 16912449553) (lf 84122774184073) (lf 84122774184073)) (lf 828761849185206420) (lf 119311441764505) (lf 136905775456473)) (node (node (lf 12953329821) (lf 16107700336) (lf 12953329821) (lf 12953329821)) (lf 106115557187765) (lf 15772442819) (lf 3277083)) (node (lf 10920724719606218145828) (lf 117111747289283) (lf 59930565173291) (lf 3342685)))) (node (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (lf 10994520702001000833058) (lf 127008023109831) (lf 59930565189677)) (node (node (lf 1220629) (lf 16643981317) (lf 1220629) (lf 1220629)) (lf 106114751783085) (lf 12396576851988690042896) (lf 62129856946257)) (node (node (lf 120407194820755) (lf 12886278184) (lf 120407194820755) (lf 120407194820755)) (lf 66524279021593) (lf 192420910841886) (lf 16980476092)) (node (node (lf 24741763391523) (lf 136353669906516) (lf 24741763391523) (lf 24741763391523)) (lf 1564735) (lf 1062977070778040484) (lf 3391797))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 120410282221763) (lf 130307900350669)) (node (node (lf 117108525703317) (lf 14362402902) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 51132995510293) (lf 132506789224625)) (node (node (lf 1302559) (lf 117659824472116) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 9371950412022486253726) (lf 3350935)) (node (node (lf 125905692598437) (lf 16913219708) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421881) (lf 135805324288199) (lf 3277119))) (node (node (node (lf 1679533) (lf 3539325) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 7315497029) (lf 9298240007367613317292)) (node (node (lf 84023517438318590189256710) (lf 12080783412) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661720085) (lf 1540278906820018198) (lf 16712130791)) (node (node (lf 14966579351) (lf 128655343566906) (lf 14966579351) (lf 14966579351)) (lf 846779546229620890) (lf 7181492323) (lf 3211535)) (node (node (lf 88859811084653856798556166) (lf 17047568490) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15235326147) (lf 136904835915945) (lf 3391829))) (node (node (node (lf 401425) (lf 589829) (lf 401425) (lf 401425)) (lf 11879702695) (lf 7449731143) (lf 140203907735759)) (node (node (lf 119309428007061) (lf 98966247473176) (lf 119309428007061) (lf 119309428007061)) (lf 4228177943) (lf 16711885013) (lf 136905708339416)) (node (node (lf 2617548835) (lf 14227767368) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 59930162520101) (lf 3178789)) (node (lf 97318121824421) (lf 954875284410613892) (lf 131407546245323) (lf 3318163))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121808009) (lf 1630279) (lf 1071986469458690250)) (node (node (lf 1712273) (lf 14362386518) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 16040730831) (lf 140203773485263)) (node (node (lf 7969822190145161560200) (lf 117657945423896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396149972701069334) (lf 122610245001371) (lf 2072701)) (node (node (lf 87650737709102135901454371) (lf 15704342600) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138605) (lf 1603340847750348836) (lf 3408169))) (node (node (node (lf 1122437) (lf 3342703) (lf 1122437) (lf 1122437)) (lf 129204227498147) (lf 44535120453701) (lf 62129722662957)) (node (node (lf 29139004497941) (lf 2080901) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 16174948557) (lf 1657386792661942320)) (node (node (lf 6241361947) (lf 125355600674856) (lf 6241361947) (lf 6241361947)) (lf 136901614280873) (lf 14967038159) (lf 140204243271902)) (node (node (lf 55528357437477) (lf 126458199326806) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 56631493189671) (lf 3359031))) (node (node (node (lf 684626317392527492) (lf 3473785) (lf 684626317392527492) (lf 684626317392527492)) (lf 4094042157) (lf 129207314800843) (lf 132507057823949)) (node (node (lf 7822230218758660702340) (lf 15436144742) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959840803) (lf 119311307415701) (lf 1085498367650955440)) (node (node (lf 6375596059) (lf 131953475846196) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 14899937488) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 136354743648356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557171361) (lf 9076870068535266394310) (lf 3408201))) (node (node (node (lf 1433745) (lf 1089553) (lf 1433745) (lf 1433745)) (lf 3288719403) (lf 14027432133) (lf 62129856897071)) (node (node (lf 963857191877664902) (lf 14362001425) (lf 963857191877664902) (lf 963857191877664902)) (lf 103915996995733) (lf 1108007568621101254) (lf 1144050661371723990)) (node (node (lf 106113677910173) (lf 1572936) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860085) (lf 15504023779) (lf 3490067)) (node (node (lf 783718705347707014) (lf 17047683192) (lf 783718705347707014) (lf 783718705347707014)) (lf 55530236715075) (lf 1117024664621465828) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 56630687899719) (lf 1071985919098699946)) (node (node (lf 10134659219) (lf 15301910628) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 14966972615) (lf 9372026984762366017742)) (node (node (lf 1270031589472165906) (lf 128653061865496) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 8120639541) (lf 14698496154) (lf 208915598639164)) (node (node (lf 15235063971) (lf 2080840) (lf 15235063971) (lf 15235063971)) (lf 139101174472861) (lf 130307497681093) (lf 3162411))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 1477220814650114056) (lf 68726792429613)) (node (node (lf 86321931657363) (lf 11275395112) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 5704933395) (lf 132507192107185)) (node (node (lf 10805813403) (lf 136350717116456) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 17114587295) (lf 1148553160883421374)) (node (node (lf 88255274378863047984037892) (lf 138552827412566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866543) (lf 1612345298024710182) (lf 3522871))) (node (node (node (lf 630829) (lf 3219847) (lf 630829) (lf 630829)) (lf 11879686315) (lf 1053962173398221003) (lf 139104127590605)) (node (node (lf 1677910035) (lf 16643981319) (lf 1677910035) (lf 1677910035)) (lf 12148170899) (lf 118761551593620) (lf 679987)) (node (node (lf 10805829787) (lf 12886425658) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 122060287901856) (lf 3178765)) (node (node (lf 2751782947) (lf 131956831289446) (lf 2751782947) (lf 2751782947)) (lf 869299194305052832) (lf 9076870068535266164902) (lf 3162443))) (node (node (node (lf 1695879) (lf 11274616837) (lf 1695879) (lf 1695879)) (lf 3154468903) (lf 1695823) (lf 132507192090855)) (node (node (lf 10330428896601853558792) (lf 15435874321) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103915996881045) (lf 1108007568553853078) (lf 25233924152)) (node (node (lf 12953329823) (lf 15302393956) (lf 12953329823) (lf 12953329823)) (lf 68723570810909) (lf 15772475619) (lf 3490073)) (node (lf 1384489) (lf 55530505183301) (lf 1117024664621465768) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3539303) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 118211393151171) (lf 62129722712141)) (node (node (lf 12013723795) (lf 15704563818) (lf 12013723795) (lf 12013723795)) (lf 11215841098488869093392) (lf 1712209) (lf 9372026984762097385646)) (node (node (lf 120407060603027) (lf 17046896664) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 1567303803253391388) (lf 2072764)) (node (node (lf 12013887651) (lf 126458065109076) (lf 12013887651) (lf 12013887651)) (lf 9298023808194401632412) (lf 128108474179749) (lf 3211569))) (node (node (node (lf 581639) (lf 3473779) (lf 581639) (lf 581639)) (lf 1053944579064430763) (lf 1486230763086635074) (lf 132507057873101)) (node (node (lf 117108525670547) (lf 1572999) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 51132995625029) (lf 132507057856721)) (node (node (lf 12684894365) (lf 12886376500) (lf 12684894365) (lf 12684894365)) (lf 1116998273120764056) (lf 140202699612319) (lf 3219847)) (node (node (lf 125905692565667) (lf 15705260138) (lf 125905692565667) (lf 125905692565667)) (lf 1144019871287689374) (lf 135805726957799) (lf 3178813))) (node (node (node (lf 1679493) (lf 3441021) (lf 1679493) (lf 1679493)) (lf 11879686309) (lf 6241787981) (lf 8855504637150434525356)) (node (node (lf 5838675991) (lf 2080775) (lf 5838675991) (lf 5838675991)) (lf 1482805) (lf 47834326425623) (lf 1859763)) (node (node (lf 12819095707) (lf 14631256122) (lf 12819095707) (lf 12819095707)) (lf 855787295844221098) (lf 7181475939) (lf 3293453)) (node (node (lf 6912548903) (lf 131957099724906) (lf 6912548903) (lf 6912548903)) (lf 5033746499) (lf 128108608659625) (lf 3244369))) (node (node (node (lf 927837191354318982) (lf 12483338298) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 5302214727) (lf 140203907735783)) (node (node (lf 88520954912905) (lf 2080785) (lf 88520954912905) (lf 88520954912905)) (lf 846776247694688404) (lf 16711885015) (lf 136905775456441)) (node (node (lf 12953329817) (lf 16644571256) (lf 12953329817) (lf 12953329817)) (lf 106115557187757) (lf 15772442787) (lf 3211553)) (node (lf 10920724715757726105608) (lf 125907840311491) (lf 13355938164705535475786) (lf 3162463)))) (node (node (node (node (lf 73733) (lf 3309933) (lf 73733) (lf 73733)) (lf 10994736874783114616866) (lf 963883583311200390) (lf 68726792478797)) (node (node (lf 29138736029715) (lf 16644087928) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849709) (lf 12396716465226540220432) (lf 62129722499121)) (node (node (lf 120409073901723) (lf 11274879016) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703145) (lf 14967070935) (lf 140204310388959)) (node (node (lf 29139809902627) (lf 138552693194836) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 1044961022799544484) (lf 3424565))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (lf 3020251173) (lf 129206375243971) (lf 130307900350637)) (node (node (lf 117110136316053) (lf 1785863) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 1531274456545771588) (lf 1085498367919587536)) (node (node (lf 2214846487) (lf 14631206964) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051498) (lf 14967054545) (lf 3416479)) (node (node (lf 125906229469349) (lf 2080986) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421857) (lf 135805324288167) (lf 3350935))) (node (node (node (lf 918828892453732484) (lf 3383707) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 7315628109) (lf 1957999)) (node (node (lf 118207768879251) (lf 1572881) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608782372) (lf 1540282755446259734) (lf 16712130775)) (node (node (lf 14966841503) (lf 131953878499386) (lf 14966841503) (lf 14966841503)) (lf 855786745484361882) (lf 6913024067) (lf 3244303)) (node (node (lf 96218610196643) (lf 136355548954736) (lf 96218610196643) (lf 96218610196643)) (lf 13624729795) (lf 136905372803301) (lf 3424597))) (node (node (node (lf 663569) (lf 1089608) (lf 663569) (lf 663569)) (lf 12819243183) (lf 7449862223) (lf 140203907735727)) (node (node (lf 119309428072601) (lf 102264782405656) (lf 119309428072601) (lf 119309428072601)) (lf 1396149973103820838) (lf 14564368537) (lf 136905708339384)) (node (node (lf 2885984291) (lf 14362001480) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 55531981545509) (lf 3227941)) (node (lf 101716168335525) (lf 1026932878448541828) (lf 130307900137643) (lf 3342687))))) (node (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 47833655337027) (lf 1071986469458690218)) (node (node (lf 5570224147) (lf 1785861) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 13893198023) (lf 140203773485231)) (node (node (lf 1269787) (lf 14630977560) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 14899962058) (lf 68726792364093)) (node (node (lf 11208532131) (lf 16107044936) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 130307766132963) (lf 3424553))) (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (lf 129205167038635) (lf 40136939708425) (lf 68727060930637)) (node (node (lf 46731190542357) (lf 1105937) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833321) (lf 1080978823360118928) (lf 1657386792527724592)) (node (node (lf 4093878293) (lf 126455112319016) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 17114587351) (lf 140204243271870)) (node (node (lf 55528894308389) (lf 128657222615126) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117051) (lf 61029808136231) (lf 3408183))) (node (node (node (lf 756683911430455428) (lf 3506553) (lf 756683911430455428) (lf 756683911430455428)) (lf 4094009381) (lf 129207314768067) (lf 132507057823917)) (node (node (lf 7822230220957683957892) (lf 15704342535) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840787) (lf 14497259716) (lf 1085497268139327664)) (node (node (lf 4228112407) (lf 136351522422836) (lf 4228112407) (lf 4228112407)) (lf 103916399648939) (lf 122060287901856) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 138553766936676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7121298999747529801888) (lf 9076870068535266394278) (lf 3424585))) (node (node (node (lf 1695889) (lf 1187973) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 15906513101) (lf 61030076833871)) (node (node (lf 963857191810515078) (lf 1785873) (lf 963857191810515078) (lf 963857191810515078)) (lf 99517816152213) (lf 999917878962077846) (lf 2039929)) (node (node (lf 10805829789) (lf 14228652116) (lf 10805829789) (lf 10805829789)) (lf 68723570860077) (lf 15772459235) (lf 3522835)) (node (node (lf 1035920284480454790) (lf 17047715964) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 55530505150531) (lf 9150666052579048063144) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 56630687883331) (lf 1941613)) (node (node (lf 10403094675) (lf 15435874309) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 16040714439) (lf 9372026984762366017710)) (node (node (lf 102815008792731) (lf 131951596797976) (lf 102815008792731) (lf 102815008792731)) (lf 3825541145) (lf 122060489179290) (lf 1711436585126035516)) (node (node (lf 11476983971) (lf 117661971955796) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 125909316706469) (lf 3244331))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 1477224663142154248) (lf 110016382146554406048989228)) (node (node (lf 99516071190675) (lf 12080701492) (lf 99516071190675) (lf 99516071190675)) (lf 8855234388183685070992) (lf 5839151171) (lf 132507192074449)) (node (node (lf 10537361557) (lf 138549740404776) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 122610245099727) (lf 3162371)) (node (node (lf 95119098552483) (lf 17047404630) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 1612349146650951718) (lf 3391803))) (node (node (node (lf 9887797121271134814212) (lf 3375485) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11611234469) (lf 5167996997) (lf 139104127590573)) (node (node (lf 47830433718291) (lf 16644104312) (lf 47830433718291) (lf 47830433718291)) (lf 12550824099) (lf 14295793812) (lf 203416228479026)) (node (node (lf 12819112095) (lf 12482838586) (lf 12819112095) (lf 12819112095)) (lf 105015911276699) (lf 14497218720) (lf 3195149)) (node (node (lf 56627600613411) (lf 136354877866086) (lf 56627600613411) (lf 56627600613411)) (lf 869299194036617376) (lf 9076870067985174806694) (lf 3293515))) (node (node (node (lf 1433759) (lf 11275378728) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 5436465223) (lf 140203907735787)) (node (node (lf 10330428900450345598984) (lf 15704342545) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 846777897163571364) (lf 14564384981) (lf 25233924152)) (node (node (lf 106113677893785) (lf 15436611686) (lf 106113677893785) (lf 106113677893785)) (lf 11658617006051033448476) (lf 15504007363) (lf 3522841)) (node (lf 26940786663461) (lf 55531042054213) (lf 1117024664621449384) (lf 3539287)))) (node (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 127007486173379) (lf 68726792478821)) (node (node (lf 12013756563) (lf 16107044869) (lf 12013756563) (lf 12013756563)) (lf 11216124826914795126800) (lf 62127843434569) (lf 9372022478413690945710)) (node (node (lf 120409073885339) (lf 98967321215016) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 1567320846287601692) (lf 16980476092)) (node (node (lf 8338730055520019054755) (lf 128657088397396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298010295745849426076) (lf 130307497435301) (lf 3309873))) (node (node (node (lf 1122439) (lf 3506547) (lf 1122439) (lf 1122439)) (lf 1053944578930204834) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 117110136283283) (lf 1105992) (lf 117110136283283) (lf 117110136283283)) (lf 434227) (lf 51132995624981) (lf 132507057856689)) (node (node (lf 12684861589) (lf 12080185396) (lf 12684861589) (lf 12684861589)) (lf 1116994424494424216) (lf 140202699579599) (lf 3227907)) (node (node (lf 125906229436579) (lf 16107913328) (lf 125906229436579) (lf 125906229436579)) (lf 1144019871287591070) (lf 131407277777095) (lf 3277117))) (node (node (node (lf 1417373) (lf 3473789) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 7315529805) (lf 9298240007368015970476)) (node (node (lf 5838659603) (lf 2080903) (lf 5838659603) (lf 5838659603)) (lf 33538661834789) (lf 1540282755446358086) (lf 16510632114)) (node (node (lf 14966579355) (lf 125356808634426) (lf 14966579355) (lf 14966579355)) (lf 855787295844221082) (lf 6778806339) (lf 3326221)) (node (node (lf 6912532515) (lf 136355146301546) (lf 6912532515) (lf 6912532515)) (lf 13356277955) (lf 136905372803303) (lf 3342673))) (node (node (node (lf 139273) (lf 1572869) (lf 139273) (lf 139273)) (lf 7449600047) (lf 7449731147) (lf 132507192058063)) (node (node (lf 119307817394325) (lf 2080913) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163456660) (lf 14564384921) (lf 136905775325369)) (node (node (lf 7084274890716363292816) (lf 16913006716) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 8634112179769926238370) (lf 3277089)) (node (lf 10920724719606218145800) (lf 125908377182403) (lf 13355938164705535475754) (lf 3211615)))) (node (node (node (node (lf 172037) (lf 3342701) (lf 172037) (lf 172037)) (lf 102816082665643) (lf 1035941177349128326) (lf 68726792478765)) (node (node (lf 46730922074131) (lf 16912449541) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 14027448525) (lf 1657386792662171728)) (node (node (lf 120409073868947) (lf 116559507521576) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703129) (lf 14967070927) (lf 140204310388927)) (node (node (lf 55528088969251) (lf 17047388244) (lf 55528088969251) (lf 55528088969251)) (lf 4228341791) (lf 1062975421309026468) (lf 3473717))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (lf 4094009387) (lf 129207314784459) (lf 139104127639757)) (node (node (lf 117110136348821) (lf 1785991) (lf 117110136348821) (lf 117110136348821)) (lf 483379) (lf 1531274456545771540) (lf 1085498367919587504)) (node (node (lf 4228128799) (lf 125356405981236) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051482) (lf 14967054497) (lf 3449251)) (node (node (lf 125906229502117) (lf 126459138850916) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389089) (lf 128108608413863) (lf 3547567))) (node (node (node (lf 385055) (lf 1105925) (lf 385055) (lf 385055)) (lf 15906349229) (lf 14027432139) (lf 62129856929895)) (node (node (lf 118208171548823) (lf 589841) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608782356) (lf 122610110881991) (lf 17114783975)) (node (node (lf 8191210140627843104918) (lf 136351925076026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 6913024035) (lf 3260687)) (node (node (lf 127004935774371) (lf 138554572243056) (lf 127004935774371) (lf 127004935774371)) (lf 15235375299) (lf 132506789388457) (lf 3473749))) (node (node (node (lf 1187977) (lf 14227767301) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 14027448523) (lf 140203773485287)) (node (node (lf 6789122479188201341064) (lf 12886147096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149973103820822) (lf 136903762026649) (lf 136905708208312)) (node (node (lf 6644080675) (lf 1785928) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 1603340847750594628) (lf 3309861)) (node (lf 128104984289447) (lf 1026937276495052932) (lf 131407411962027) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2449879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f419c4b95834e29a25c9c60f0afd2e4605482e0971f075436785ab15632ac4418480f9086203a5c6c1a705ba2a5c5354807900e1bba5c5c56d0c092e263f6882f8ffe1eaa3a3c747105e1b3a5c3c7e710a620c23a1c7430fc212fa5c2cb1510792dfe5bf82de970714842a54b81895212f25bfcb150f312df63a387e516f7035426c4b798cba1c925bbcb2f14d52dd619286fc897f12a425f4b73965e16025b8c6f1148616025b7c4a913e31b3c4f886ee96db15542c04a898dc22a225acc747105e2d625b5c9f316b92da60ea85aa93e727cc4024b67881a16b25b2c3ed0afd2d8e257872e96c307542d64b5f895612b450a46198aaa18641f8857e8ed71e9442e876a96bb185c3854b5b8db21b5a5acc2bf0d9d21362aa86110afd109e26d842701d91cce42687328eb71d6c0304b5781aa136a563c0a505bd28260548ac690172824405474d8e9a013a4facad70e1921064fa884096ab0fbc2bf4b5387de2cbc2bf4b5186321bb2398c7df0afd1cbe398872e969f103426b4b4d93ea1f72403c847100e12fa56bcad710a92d2e05482de9693184c5a3c7090e7b1cf442847cd90961f325a2c3d908c21002578c4a515e1025604a80e087170e341c54b4388ce11942cc4b418cf2078c2e34b3d967a2cfe3268710967b2afc3884b2588362c9259bc6790d89193e388864d0c9e2cda59dc5650b392ce6388864b0c922cde02e838d0e292cd618a80f1807e03c2599c38905e12cc60ba8100965f290c374476d861a1db2596c2a504292cae0ee82108fb713043ed873d8e7a2ca641f86e8964f1cfc37447c9905a1f22592c6770b892c8e1eb84c696432a6c41f4b1f864e1bfa58ec7470fca135a58dc66f149d2c6639e879b14e11fa642187e8962f07540fa4b1590ba1f92589c0bd09952c4627c86fe8f7729b4400442b81aa10aa3afc75f10421eea587c4950a952c362ad8aad881a16a254ac5670dad1db6010801f056e2a82215c88308561b84451442b81962a5444d88a30626220c00f801d0eda03c40b0842b0dd91d0618e8ace8857149c011801d108a1d043e4842a90f70c7455647f590961fd2215c87b09da152c202849508552c2e1648a2496130b241b982ee8ec70c7415583c68e77018439d8762952b035454a4b0786ca0cfa582c6d50c0d2c0e4478af311152a5644184f515292c0636684c0952b220c06586dd15292bfe1eb841e95fb0adc1704afb86fe1c6257cc11f06b92bde322805c8f170e2438a47458e8a1e2a3c3c8430f0d2bd63ef8a6a95e7008c0108a8495e319143634adf8c922b7a577c9f30f392bb62a985a88f0b2b843c24aeb8d121c92574c28700e91ed62eb86fa8edb1db43a188470dd90dc63da837095cf0c8437f4ae590a61e6a571c51d09d11f163e28ae190a6200a56fc64b00b92b764238adb8ffe1db2531c6dd14c52b6629387288e7f1cfc420477190961dc256bc73f10821baa56ac15d076d2b4e164835695a318845344acf85560f3a566c023003e2b1a565c67b09461b0a564c845147616aa563c4a909812b163cf81f50f131d043c44ac3888a143a560c3f3098d2afe327805c955f1b845574abd8bb62aee19586fc957319d43934ab7907e2ad6429885095671b7455347838f4a1d1c3c14ab18e7a2032557c4ef0a4e13a253dca7b03e91e0e3c181f4955b0aac1e84aab94e60b723d1c7450f452aa61558212954f13d437d4aa58fb61cf4551c83f0dd90e2e1c5805c95431bbc41f88530f360b82403c7430fc11f7e2608807105a1f7a54fc7e1153b1ffc3d04a9b90a61f6a54cc3250e012a5e518879e952b13a428e888695270c740de820c952318844454a8f94da20f2546ca430ddd2a2e420884310512a2629884ec950f102c2d44a858aa6160a541c7c9105a211253dca7b0f112a06010801f05c129fe2e986fa94fb1d0c3e54a7b8e8229e642286f08e2718e43894a778822135c23e85a894eb0c8437e4a738dde2906520879a94e30ae41b282dc94df157425786ce94db21744054a6b87de160a534c5530b01299e36c85010dfd29961fc84c505ea0e1c1c2805c94c713c42744a618b3a166c234864700b9297e2ce859b08d20fea528c48f14a12976345848f00e9296e117860c94b3077c2ed85ca94af19b43064a558db61b5a529c5550c2e17d2528c28b00e9293e36c8724949b118c2864a4b88c61c42524c3490a11291e2b886d6948b15ac36b4a4390062906429883e947f036406b8a38947b1ea451dc82d102128e60eb81d913f327e40024a378332167a51ac6e1075e14e43964a33823e1422518c741100d28be06a82fe945b075417e4a2b8a6a14cc03a4a298e7a1e6c16f4a278dbe28962b686d69447167c2cc85e10381284e00281a914252886303860d04be118c02e4a1f850e065a50ec6870d0a01d23adc75b0e9f013c39ac7350e9d286e32f85aa8e5f1cbc0024a198ae6111c3054a17814602ac50ac0051427013c397884b0e99284637782fd107a283e42e87a4940b28143ac4a0d8db21c9a505c7e514131d1c503c83d0dd1281642587d09407190431f805c940311144ffc5330a0d27f6164837306ad27ee22083e093f30184399884d0eb527de3ad806093eb1c244f9c73f10a927c6417885d107927be1ed83d90c0927b64f589ed062206f448d49ed860e0bbc4f5c30d126927a6090800700b9) (ReplayFast.packedGroup 6 0x6163bc818481171d9c04547538eca022a030c76100c1013e3ab804e8ea31d4402747398ea6013a002c73900091cde39b800494b715d452d4a65805629923ddc5530f7528fe0188a3e947300cc51c4bd380222f4a602c55318092d0632f8b0c95731b7c55c4abb8bc22aea52ec5711681295e01e8a5c81b700c406d429780f60a5a0b1c56d14ad01e603c8162852b01ec14a41ab804206aa0d6c0210359076e01981da882700d4209449b80fa126a52cc57114b1010e00e804280830074020449d80fa127260ec32116112bfe18e8c1c894f00f457f40958072025220ec03d0839108601e8420884700f4211441f807a107a1ffc02b07fd011e01b8046855f021425340c1804e0302062c0270189030e01380c2818f009c063408381060aba156c08305590ace04182b282ef02040bb4045806e0112528c03d14a1038601c80e081cb00e407240e38072038a0f4c03b03d1079601d81e481cf00e407343fb80560fea064c02701910ac604182b0839300a40e441e78076079a0f5c03b03d51006015840087fb00ac1fe44038056100a0e3c029038d070e01481c2838b00a40e241c1805207025f3c46117cd2d160158b4498a717843804c518836173a627c54b0a8a05d42814c4d86e605d443d4c138656304a61ec4450c0930ce35f84850d8d1a9635283a7133d30a60e58a10983f11142834b25888a15b43408604957b02b409c482d861628ba40dc82d1035200e40186ec94571b8c592479d90861e7250ec6e30dad205e429881691c704b41e548518db62af2415c6df0e4d204610f828c9007214441f47e582ae0d5a3d2c4a50a951e6e30784a50d851e5631a863700b91d663ac80608d4b267c61e899b12f61a941838329063a240c49c8b51056e211441e8795105a217440887e515b2263c06a89910a421ca436f89950e2f103457b46a5987a266c4018939061a1bac41f8845107a214c416885d0f3620ac3d28ad9131e30a4147829f054a307c15b8a2b0d4a1a8424a860f0e2e183c45c88e3110218843098993132e30cc0b68075143a14ac3954c3387960d7c1bb82dd00ba06646198a1d0a5a152a614c2b71172238c44083c9079e0d7c0ba82dd120601140cc80d51852082a56cc6e115b130ce2b3860508c2167a401cc3d133622e4471888106e60b2460e89fd07920f2c4c9814d05560a7c4cc807502ea14ac02287290da21b7c61985e51005312e13b827505f90296052836d05bd312609482de988f2dec36683008eab013c3fd8754988b184c3854c438a861b1a620c6bf08ce1b1261fc3e3085130f64cf86d90e5214844c84c3b856e035418583011712137261cc2c90dad30de1bc871496231b7458847338e6600123cac65d0e4e1cac37086df0a32263c4ca80d50dde20f442e87a50fca0c042d384dc8e6b0a5402787350f292c165828354986b09a413382fc982f026c16f4803932a22e447188810dd2305c41f865d0cbe214c4cb8803144229a4117819903d60842515c8b911c61974515872a9867183c3108717933a0de438b4c3185a21b5a617c4730d4d30b60c8818f06a928ae515899090a3214c428870a985719fc3964c2983960c02613c1d70abe16aa3afc6630cca01843af83a0984b10fc2834a05940a0182611c22f06a930861648354983f0aac4cc4c1d837a2c2260dc35f0791305e2a9883f108a214c4168803105620442c086a10b56066460b4c198a621cb260bc28f0396082a60ac16d023a057a57bcaf70b51304e2f186fc95ef1b2426d48278d421c2c55a882694430d741aa81311441194e3238af68ca3194402d86529823016402b8654981f1c541dac5090a0e097c0988a4b00b90ece1da806f0765303620686e9170a1372605c2850465302623784d6980f016402d8392980b1bac54785ac98070bcc17781370185297e52f802b0b3920c641886ce980306cc2cd47c58f8a10b2574c03b15d12ffe33e8bfd875a1c9a5fdc2a10cfa1b125fcc027005613325fbc8bf00e92fd62ee85a097e713c42654be98612069c5f48b9497e3233c03a4bef82b213b25f6c5530aaa272a5f5c1310a191e163c281f4956310343678ab10b511d66425875897d32a5c16e4be787b2112a3ddc5a90f7615fa5f2c027026e2b7a5c3c6cf170e135a5f1c0270056133a5f0c2b905b92f7e36c86fa97bb185c3844ba98aa62ea242cc1d50b5d1d0e054874310b12d363108b4c8fbb210c3ee4b4d87de2d3425e4bdb8cfe1c92402c843100920be15a86d68f9720bc3e547c790861f1a5ecc0b705e11eb63df87ac8c07180c1ae4bd7837a082a5eac09702412f4e3718015083203842764bd18aa618845aa4bcf87de130a5e6c329078d2ebe33a8bae9797135c2d48bc994761faa3dac6db0f692f1e0ef85c6978b0b2454a458b8b161b5a5e1cb850de12f06416882a96431ba459084bc977f1b842724bbd859a1b5a54ec565037a17542ce47e18fc22a7416f4bbb8dc21c925dcc40d15d92ede3088b6c85f70bec2d74a6f8dde20fc41e885310ba20c43d28a6f05fe28fc17e475d8eba01825dac0d51767103426d4bb18ba216625d7c6df0e492eb6309870897570c1c1e389ec975318842bf4ba789f61bfa5d2c3650e192106375862110812e8e2a98b6097431a543024b9f817a04125cec8410dd52e6e32f855b0b512e661cd8726972f02dc17a43338666)) (q (ReplayFast.packedGroup 6 0x171a6a8c4eb091a129a6a7c3e3098d2ec61fc8bb099c701f403b8ce29a9b12942a74d4b811a03026a4c09b14e5351e15486c29a8b02a45a88a4105bd08f60be823d043905fe0bf81ac978712a45e184d89a8702a40764d418c421a7a58ec6eb09522c7242dc77910b534fe0ba85489a7b097c1c94d3b87ae0ff253fc6db14fd34e61ee8487083934de2548b7a976f069c5db4a9f953e130269ac09b098134ce5188756957f02a459a464d8c9a2afa698c3ef109934be0ba84fd0a911c4e38988950c9d34b609e80789a570fac21447138e26159c31c80290056167a694c6e309c9349e01a803109b5010e3a48042967b156c3d947138e260e3459e4d25862e2a8a691c16d0799348664686ea9a3f16a436484d69a3b0da43864d1b86ce3466314870a84eb09ac13a81f69a2f075464341cf8abe073c2d54d15898e344e1ec8d1188c20ff2686ccf9099d17ce2b08736880f101c6864183830617ca687c3fb0b3d2d2e18a8b4a9a1b12bc26b4d0b852618a43504d098952135a1b0c315158e0d843a74cfb99f6141a683c6310b313416444860a9a0704f417f46158932185434f4d018aea1b5a67fc217067933f601f842c99f7055c2864cf9825e023c060436385720d8c6244cf7833a0b82563c2b906c62b1a67ac0b5027128460ea8a1091b7236c0068011001e20da679c6ed137133c601f80ee84d309a40fb4cef8a2a1ce43f84ced825229ce53982de99d7003c4104ce9801e212a673c9f30e1533962b3859e8be717cc10e442b803e007421580ec99c710c446f4ce1833a285266fc3f7098d337651d875699b711ec26b4beb8e221c545f583b499b31b6c2e74cd78aaa250a66ac5590aae1cca255c4ab095a1cca669c18f0461334625489ae999f0fbc25e8ccd8d9229aa3d8c26b04ea07ca39fc73f0f61332e1f7858496230cb45884cc98aea08943034cc789521362662c2b906c602ac16f4cc38022003401d4cc1807e07da651c59d0b32061c6514cb98aca18c465c4cbf8ace18f42cf4cbd807e10c265dc565197317442cd4cb7834e32ce5398be0981f069c2c24beb871a0e2c52584690a1a32cc26743b58e2a0ed43884be38e2a1c4412f8be3181e2fac31c864d00ba04c409b850d099e32d62448be697d71c54388825f17c6303c5f5813700ba292c2868cb3811e317a5f5c25f17c6133c23483fd00ba0f645f54cb18abe27e2657c66d0b8932b618b836185720d8225cc2e10d9212e42c14cab895612b43974ca989e21b7437d4ca78dd226e2652c59d0b32328e12e81c086c30d840d182dc99430cb44bc4b1d963a20f264fc1e5193b005c0c38a5e99370cb43814c99891e107264bc5650ba61b6c2e24c9587ee0f823e0c4ff0f812fde45288f713b6104c4bc48e991d22fda649c5530aaa26cc33f89b499230ae43d947c1865a1bfa23ac6d90e51104e3888715071a280a002c03508ea104c00287c0991f0fc425e4c8d92360c5c49a4c8b8dd63226188830d122d321e15f82fc990b08843044c83845e2882640c0bf070e0bc263fc0d509b931f6189831111f131ee18d803f03f131e6329805d07f2167a63bc2850512065a63ac1e30b9d31ce11787950c0d31c63ca860498df01cc2448c6d8c1a22441184c6b891a12241f04c69807a00e42754c6782b6039262ecc5d18cb276c30b89c898c7276c4f089d318c3197c2fa4c5f82ae048262ec9db18ae272262dcbed0c2e15fa62cc83b1062315e2aa857e9197232c4ea861713852e8e4e489311746274a62ac029004e0bca577c57514b30b2c36b48d78ae61b5a469cb890601233e2b785c480ff0bc417b82cb0385011e03f80469197184c31089c09193048428648c581aa241a460c9550e160d9449e48bf8106096445dc24d0c0d22e61ec83f3115522de1b28621115222d6577870a9163016409048af807a00ec2e748ad8f6616b426ac4d5060122ae30288910cb522260c488889153069c53848a785e60bc412d81c29143159c1fb8899888e0f82448c60504a61832444c24f0381006644c801891032214453485f9102217a42ec87910b9214e4508852909722744254843914a210a41dc895107520e643e8838906f21cc41b483590d620d2419c891106520c64468830904321bc41047ff90ea1ffa3fdc8890ff5218e36d8a5880eb219c03a47ed90ce1fb23e7c8650f9d00de0128036805b218401647bd80361ef2023c025008d01160128044808701dc021404180ee0102021c02f00850106017804080eb218c03a4011802201d2007c00f00e9003600680748033232c00c48a79176006242fc8b90031217645a801890a7234c00c484b919e0062421c8d7003120ee4648018907322dc00c4837915e006241ac8ab003120ce46280189063230400c4821915a00623ffc8b100311fee45f80188fdb22a400c47cf914e0062035c06b003101a60348018807b00f400c403b8076006201bc037003100b601680188f7b217c00c406d80da006201cc0390031013e3de804e800b1ef400240618ff601823dfc7fb0f9d1ce641087388e6f20ec39b477d90761df23b4c83b0ed11ee642587b88f1b212c3c6478190961e023b0c8430ec11ece42988308f5f214c3d7418590ba0612045c7bf01151de63df87b28edf1efc3b747538ffe1d4a3b3c7ff0fd91b3e41c86ce8ecb20dc367476190661b3a3abc8350d9d) (ReplayFast.packedGroup 6 0x12b43d9487d88de127234ec69d086121e61f78da516a921d61bf82f4800f001c43c48738bb2171a435c77d0359219e14583b68fe308b41d6835c8fc3036417f41a38346338228bc7390fe2145a3d0c5db0e01109e05484a90fc20b7c3cc87a1162a2b6c213476b81da1dac180486583aa103461d486183ca173a3fdc4870b9d1ede3158c0f0ea7116438446a389fa132223bc36b1a3110d606882fe87a71bb403acb8509b5001e00388a480a71444384402785e60eec17a402588ee006e1e98434800f36f4003400b8f5a0c02004c3bd0e29001e0128009000e002c013883700360c34185889d005221aa00dc72b0012001c0058027106e0ea41d5807508da0e6c15b886510c2006c39286d90dbe1b84425883314de2212015c3bf0a9100a61968a66804f1fec013802905e60bd41dd872a804b00ac012887300160024003805310960eac35188851b3e1fec013800b0012001c01486df18aa0bcc17a8833063a0c7c1b98821106a21d437681d501aa0afc41e8a0f06011a8e1d586a286df1ce43db836e804b002c004800700560eac01288810d471b8429c8728884b107c27640558a6a141a028c11d0a110096015805100160024003805310960c341d5865d0a5a1ca436f88330dde20f458a802510be2fe427e8835176a21f2012c30d0dde211451d8c27107a2c54507884702da134c15b813b10ca218400580090036001c012883501c60354054815f04e6136c083875307210096013802510fa103426d85af019607546e580fe80a70eac0058009000e1b646cf405180560eac6d8865d02761ca436488650016002400d80070db21b7c370884b1066221462a84b1095e1bb44228a3b0b5216ac2088a388057014c039867d050a1a1c34584251b66002c02a844b00a200ac013800b0012001c4f48dba8aef1d1c41e442580a619f414283a90d160a240058687112a00242bb86a310ce1974446800b000e002441980191ba2109444e46a38ff61a8c36b49e98016002400384a91b1d1c760ea831115921baa351c71d13d1014e029800900ea19ec248848b0d0a08cc02886a29b67002c0048007003220cc44a88671b6531563fd8307061a31544394a3d947a321a6d9c55b00160024003886f113a1b6455d8dce90df1d1c50348678016002400382bf1baa0e9c3ff40518ff6014c028802b00aa001c0148db302420e9c39483550da20de432b859e8d4701d4003848b09220144433889d0db21ca46d983a702411096308855b004a00a45c787610f6634cc4378829101a0cac2d4820b10fa0a3c21286a290cf01d4342889500160024003867b00322234344883300a608cc0f584910cba219c4f48dd69bab1fec0058009000e37526ebc7fb001600240038dd11bab0afc15b87ff10e6374e1b9835493d300ac013800b0012001c39486e1110a12a46dd486780ea0154029848b0922219c02883a713d236ce0058009000e36ca6e8c6110ab6009401487610e8e2e3c414883d10de1a84375828f060e082a6e7c821171f197c2ad8b8e9b9b0c646a24dcb865221ba6e2c45308aa2e0225fc12b024e12fa6c7cd8f11011fee003800b001237143ff885d0ff637244524d5d9aba136a6e4c6d3074e371e29087289b8b0cec0058009000e1b4c028885d0ff6229429087290a120eac0904dc386ca200a6e0c73d0e1536fe11686069b7b002c00480070a421fea6cfcd9f0e5136ee267885e9b7305d41e84db7834e2dc26dac15d02ae0d626d9c50f0ff536c60058009000e367a6d7c4f515cd36b62e28dab8b9619e40f24da98aae15643974a9f834e0fbc53582e10d922a7a6d3c32f0dfd369636484c09b47155c2ac8a14966b103401f80a909521e7c3cc87a10f922c5456d842f169e2cd424a851902c2152a45ac8b505bd36863b2876716ad2dfe25480a916fe2dea6cfc5350ff536763698d9b874e1ca26ccc1550a1d365e31080189b2b0fc41f48a149b2712242864d9182aa0ec21c4c38906f20b4a6c7c5310ff5363627784ca96db06a45b64d8b8c7a18ec02e4d8983aa157418080d70e6d361e05e82f09b0b016402b86589b0706641af82f49b03136c5e485ac8723103c20889f8871f0e3c1c8805c9aff20342d64d7d8f5a1b3a6bdcbe30e2a32863888381070611a402e47cb822e1432266c98d12f21b744d786db13a6103426683e3056e0c1c196832b122a24c406a81d5007e0c043e5842c8fc312a405487e10981133665084cc9aeb035448a4a2994521e9a266c6f7122a133436e89af01aa0adc36d89d3060e35d43cc8a0f060207544988d79865625e26bbc6d306ae0d7412883989aeb0adc37a86d1060e0b840cc859d12f2272419581a7126135ce1ab825106b9133604d80a9099a267a545c2b70aa62e540ea880114da283c2d5830105fa051c3af426d8d3e2a2c375418184da060410d4d71837a166a6b7c6cb05b90f16388871504be35b402e84670a8a153c1e2815182a205da6b6c137099534ce699857e9ad706f431e863b05de0bcc09b805c942706845094caf8ada32ba6b4c36b0c5a1c2a6b3c55905761eca6aec0351ab9359636e84f109c935763a78d5c9ac70c7c5844d6182a603826afc56f0ae220ea6aec479029627da139c2ff04e60c026adc09d057a0b7a50dc55b143535662c9859508d531b636a8c6c9aaf003c00880389aab0c5c65b4d538cda))) (q (q (ReplayFast.packedGroup 6 0x3ab62068b4117921372224c48707ba1122084c017088608ca050c063087e0174088850881171d3c39980a10212022a755c2d1059e20da754c68b0e5939de0a98e769d4f04cc0bb4ea582ba3a62751c5d10b8d3a861f784289d3f04b42a54e9d822e0d6a74dc2270c0d3a660aa8508868707540eb81aa828b05141a14e9782ea153274ac1810f1a1d32749c67b0e493a462aa89f09d1f0eac1d488da9d1b12a42bbc2bf0aed3a2e30784950d793a2615785449d0f018c2a081730f2a1b0a742c1df04213a0e27a84e49d030fbc3dd421b8e9a1e3410d4e7f87de39f620687ba9cf70afc4994e7992ba18844ab4e77812604826fdc0630e5237ec3924cc380c600346614e758aa615fa5cdccdd173539ce29b8e718d0a1c92737c6870e4d388e1458690945328a45174e0780c6003c008800d10a537ee0ac8a5098e70a2462dc06318e52dfe15b8b7e96db17c462d468f8c362db22e6c063025e01722e4c5cd0b911a3634680730d1d28560108a14942700845094391806a0e425d8c3171b6d2dfe1858b7e91730f6c45c43d58c8a2ec2002c3d5000931be2488c6e9bc719e46f14c758ae231d26d2c5751bf52e9e36c8ba6899b19fc6d242418db213320c1c241030532562b48c9499a70a046694dbd890e388a2c6c58d1c0d06260c48dbc9ac3024c6b04d5f8ada357a736c063001e003400888329cd7018c007800d00222172734c063001a004400788ae95d3018c5744c73801e31ca3f1c76f0fc5399e15f83009ccb0afc59e4e63802606dc56f4e61859e1b5a72fc09d05c139760cc8db09cb72f9c2834e5985ce1b5a72bc01301812b1601f8ac5172139561b288b49ca702a418582de9ca30c2c5c84e4f86460bca726c3650e15392e0de8e49863a0bba723c6df0dad20560c881e48017002c40a4e458db21f025a6c4a91699390e66581f183e210c2720c309034e303c54b8be09c7f06240e14e3d8332130c71dc09b05ed38e611786068fdb18843f64e3783221b5a3c0c2b70601076e0ed87810f260a52412c8250cd538d609085089c6706645b94e31907e154c570857e8f071e0c180482d856e20b2717c7c115ce0302716c4a90e8d38ae2a985aa9c53185c2aa8b5d0b02389e1af819905dd38960c381c29c470f7420f4e218c661c4245cc3f71171387e34a86069c3b051c26c4e1b8a261c321f5c51107d612f270cc4a91641385e2e986fc8ffb1cec3fe851a9c2b18a438582450d41336e23e8cda9c2706dc17a4b478c422d1a708c0c305e9383e238847d0d3d3516223850696030c646a280a9160123de3748a430b05020608f835a80cf185c2c0406581f60322031c8f700ca018c03380809c1b047c2864e0b87b60ff2704cae10fcd381e1ed8dd49c0b1ecc3d38a2e99ef0aec67b4b23964610722e6c6d10b99380e0818105011a039a700c5830d960b826ffc2ab0d7d37662ea8dd89a230e344054c558dbe315226ac6cd09a927be4f78d109bfb00540614dfb845e182a6fac2f305de04dc6fa4df985920bbc1bec37b06fa01726fbc2cb0ad60bcc177859b0b3a04dc2348df584be0172412c73b1049287e2ba85fb04ba287c5104df3875a08b4343872d1be31b443034def845a0d5414586069533176c54c4ded8e121c3431383690e99347e5368b151a3d37ae14583b900e21a4a6f4c56b0b3d379e27884c69bcb1c5438883831515378e2ec8de183c2171a5b2c62b16c9377e1d587289b5f1b746d74ddd85561b1a6edc2cd0ada1b4c16588af059231b423183d907ba17142e781e5153a37662ec865a9baf008c01085849b271bac521884c9b17364c28448d991b2003c008800d106935ee09b80c09ad724dc4a2893b081a2f2c32f89429aaf345c17e82ff03aa03544854d17934a345c4a94007800e35ea650c00719410e3e003838e9987001c6ab464d800e1932641c0071b1531e60038d6a878b001c1e243b5800e0ed2639c00719852fae0038bea98e3001c63c4c69800e31ca601c007190501ae003806a9707001c6384069800e01a201cc007007101b6003806c8077001c01d4b39800e31a201ec007007922be00388ae8ca7001c3294a21800e28823cac0070f292b7e0038c029517001c56f464f800e193a1c5c007071529860038b389447001c5304a03800e288a02ec00700b9202e0038a02810b154c3a3408191d202140408b828fdb0c24545438990162d02172c7151bae1fb41c484fd1baa133c09b82e49baf1fb41c484c71bab11a41fe47ed8fda375c27d884a8fdb001c1c487ed0c9a37542654dd7800e20e41c48643003218e441d86d30daa00ec01e86e9108a28ec6eb84cf0b22172c4198b411b1a22026ebc00707121fb43268dd5826e1c526e8c3fd099d0b9617280c09b9f118422443898e320e2442e4dcb826204826dec24f046136ee2b68a1c9b6704cc1e64db1861a0adc5554bd7863a2f5a6d2c56d0dbe173a209c0070825284e1f883e91425367e2b6866d0b9111e626d847909b11ec60e987b10b5528560d2819f1429363e0d082bb05c11f7e05487de9a33178c3814ce18ada1a0c6df4c558cfe1c9a61dc03f197a21f42164bf98d56152a3efc3ef0fbe2a7a452c03f11492e163378726959305b41e74a9f834e2a7c3658a6a94df0f942ab858293d3128c35e48a5881210b244ec507112b1244302488d8d0a14cc39648858586) (ReplayFast.packedGroup 6 0xff26ccc201002e36647b4856b0b2a3e6c007811d02ba142c5f3843f07f53e6e16782871f3308a40cb4f97875a0ebc0074f9593b218444ef4f939dba1baa7c8c93113ce274c4ed89e118ba07544008a6d14353e3e14582830c0d3e3649889e512960c5c49889d3142227927c5c6eb13c93e2615f8d329b33005c1fd805908c223264648b6782ba3662464c013119129160978120840301c4522807304020ee211ac9af13a62d9c4c64201948a01cc03880130a6628042838d8b086e121c245812100ae04c4096823504013e0e4e38f8313bd3e1615c8b069f0721344ec4e4186ca3902100c01707fa15ac2ca8f851c6e293c2f68f8304013e1e4a0893b12862d0449b4201832e08040ff83d1076138de36f8e370b9d3e162b585df0ba207a47c1c6d30e493e062ad85aa9eff266425489a89efb265c2ad89949ef70e2c38c4f7992a612a44a84f598a66142a522c073059e29146c583511eb215ac2ca85df0ba207a27bbc98d1262276c4f389c9135e274c48a840d16da075406a830f1d7620022c1c58316da250c0d389289eeb0c7c6c34f7393ca279c3748a4318b93dc603981e89edf279c4f28931139231945d8894a948b0b3c0398a451b160d447b68f590ad61654468c5e103d10dc64e388d111e627444978949056e0dc27b6c57114a93d364e6840d130d2fb65f689c10ab626fa0f4c1e9032d291652282cf00e23d642b585951eda362c1fc8351068a045c36b819700ba16f47a68261054a17b27b6cf590b2a15ac52282cf1eda14bc2448f670ad60b3c36b850d0b7a0d440cb4f6d802e141c21b83fa9eb3005c7ac8f6b8a3e141a7b4c01707fd3d9e37286d69eb7155447b4a45859e3d6c36c8a450a663d6c36c82cf0a0e1b5c21b8e0a9ecb2d142834f63868a1c627adc2cf1eb615ac2ca8f631b160fe41a88345022e391c2f6819700ba07fc1304f638a66005c1fd84610a0d3d8615b840d17353d7e4b4897312ca25bc1c489709ebb0adc5084aeb8dbe2baa7adc5330a0e005c7acc43707f93d5e23283fa9eab1b8c2754f53822e04dc1ad4f51874e39aa7a7ca3905f92e0e02e843f17053a761be8e9c9e9b0a1c1db40e782a6024c0734f4b8c223d262aa8d3294fb1034254842914fa1d927a3ca8f1c553d16168835c9e870e741cf89f69e8306f418e82f69e7f205c4064f3d85960b3c4a5836512c53cee0e986690b553ce60078f0c9e6f11942a74b9b8ab62e6a79ac2ab0bb2084a43ac2c910e93cce6c58be70a1935266a484ce9e63362c2868be7099d3cbe36186bd04f209342ef82ac9dc701747708ee29d0b06c47424a8f951e1bba163c2c70e8d3cb636b82cb059a00f2795c6d505e53c5e2b281df1e2d3ca62b285c50b9e17540f24f278366297a279c4f316253c960dc82f69e47173c2e485650bdd3c862b285d50b8d3c7e29c853718b5216e1b28e4d10b60cfa78ec36518893c6e022820a90e719d44394f0f883200f2785cf0b1e1d3c6663985ca9e2f17542e54f158832173a789c2af0a9d3c4613e86c29e1f0574248828b1e1b003400888429e1712440ae828b001d3c26341868119853c1e36286bd04b20ab2782c77d0ea13c0e33a872a9e03106420d800d00793bfe008800d001e220277ecec51cd216cc2764efb9d4e152a43ec42d10fa10c277cc05d07f2131a77bc05902663bd615785469de715c42b7803895bb0c6c01f86f115ba03b253dc31b007e29ea778c25501053bbe240841c9ddb13f42654eeb836e0bca774c1bf1bea167a050c52301412cc61948b309dcf06440c5820e9dcb0b3416588429b8b12a45c34d2b9b8a34aa6eec5d91bb901d625480750dd13b8e05c82f09dc30e1c1c2805c9dbf14242838117087e017276ec31311fd05462a781510a893b6e5db8a9711513b660d882ee9daf1c543888649071d32662e38c990b953b56115800e9da710742e74ed18d161c9a767c37706ea0172766c38307020172199c2ef06660bd2765c40d170d3b2611183549a2319c4339800c80c7018c6884a1f80c6287a6fac0631be937e60318df89bcb018c6f24df780c637da003c063000d32860318ca0871f018c1c7464d80c61932389c0630e25320e0318c8298f3018c63c43c580c60f121dac06307692f8e0318be297d7018c5f54c7180c631c2634c06318d1300e0318c029707018c5c1400f80c6003a006c0630019004603180108ca7018c3294a2180c628823cac0630f292f960318be49517018c545464f80c6193a1c5c063071529860318a6094cb018c5324a5780c6295a511c06314450116031804494a3018c528405d80c60172405c06310153b1e0d48a6904960b72762c06318b60034008800f007a1722033c55500cd3b0e12d81c69d8315a42b5884a99d3018c0088ce897e3018c299853517e13afe23484ce9d7b018c0de8d710b3a11a46fa4ebb94da283c5b086cb06010df6031837c99d7097c12e82f680ff02e418f807e9013018c0088cea8fcb122c28347b1811a03823c2c15d0fc91d163c28a8486e30c240ea8553034e160c400880914da283c3a287a31c5616b417e83010f6207cc16e82e108f6051c12281270eb20dc275cc28903c93ade3058605050a08c23ffc063001e003400887fe9d67181475986089d6b1b4438f86049d6715d4758c2830461104e03184128f431b6c3d04eaf8db21bfa68cc32b1a31)) (q (ReplayFast.packedGroup 6 0x173a7fbcfe907613fd61888a109fe324c44a58b4b12293f467f88fd10e113fce4ce84a913593fc65d28945175a250a752c0711d493e1e7c389449fdf3b847a04fed877e15327f5c19700d52a965528b809fd32ef457780689fcf0d9449a4fe5813201a27f0cee105e13c461458f109f8f381c5f88011001e003441d88310c2e2cbc62b4ea580e60ee2637c2bf16dd10064ce89ad1c32278a11cc4a91f110806100823908023f842c485951f1e31bc1fb8ea51e1a3f1c7dc806d1d653f1e7868f8f14663b7c284806d044e0d141a7860704c22a5435885b50d293c3678687230e42181c1a686d69e1b3b7c2848227069e181c38f8a9498df3f5c0ae840104723f842c48f8f1f8e08047ea8c6f09223c327e3cfe10b12100411c8fc70e461c84303834d15293f8e1be82f49fc33f842008fa90472344c7858c6e9fc33a942008fa91fc20e9c2998e6a9fc3100411c828b1a2631ba7e3c201047210045198d45074e2172637c60906a21432200c4011d4a08e42c48f8f18de0ee2759c00d108531be6378ea5047210042c4820107f214847c7850913de048402b812d1d62181c1dc8507088a19bc642c2af0a9531be11c84010b123e3c1008c8502ba31bc0088868990b08e420085890402351443449ef983e0032434cfd510d20fea200c4011d4a0ee411c8ea5080228040088fa90e4627bc64283fc880308e414589ef080133f61898908990b016c759486980b63ada200c28b190a3aca11cc2010802165411c8cfd16ce21a47dd8fb91eca210a7ddca33109a141a434c3a710d133f6039828304fa2f9c706850d00d60d1408b83f519f93ee600684891c1921a629083ad16ce28cc4268fba84731c445b382391f7221a278ec95f13ae278c4ee8f1d128d3e9e4f28fc10dd52e5e4ed898d13c2274c1c489ae90b7258c4f3893112963f3c18b8dc287673b841668b96847308e41d98b67080216542c4820107360ee40398be710d217742e985e11f4e1b4c2868107148a009c42d4fa79f863e9c28e8bd69f4f14645b383b900e62f9c1908fe51dc20fd403582cd004e02bc28e8bcb1f452f5e4b189db133e2784498894b13a626bc15c8fa690b7258c4f3894b1f9e0ae442d486984722d9c1dc807317ce0ecc2008595073621a436985070a1a29140138bd71f8e3f742ea8fdf8a3a1b927eecc8b13c93f1e41f8ab51b33258c7e389e690d308e4200839b10d23f745ebc5df0ba23f7a434c20108020ecc11c8fe116ce0ee40398be7050e0a2c7f1886904fa0a1c2ca85ed063a2f5c7f280451dc20fd403582cd015e009a434c23916ce0ee40398be7076610042ca83e30bbe36647f28307063e14744344fe585ee29142864fe38b12173c1eb84df083a138c5714fe18b123f0a7efc963057e3e327eec9e51fb3279c7ec86e89fb71a4c7344fd9907e2ad44b18fc793b6278478e894a84730ecc200859504020ea411c8fd907f23ccc7e386df0e3e1b64390850717ce11fc426811500ba351c2f682a504c20ef42a54fc7880216241008fc69fb316247e387211faf141c7eac46107b20fea68bcd1712413f4e77082f49f8f14847e143b39f8e0eca67ec26100b92f2e4ed898d13c226bc4e9840d0952156c32f8bca90d3279437588450f9226344988915135e274c2068cfc885710ac4344fd192b6184c4ae4fcf93b6184c4f04fcd80d60ec27e3c5211f8d3e8e4cb898f12f626544818fa313313f2e378884514763f264b8896912ca25bc5a0897296cf01c45f38b669f8f1424283815517ce3f1603983b09f871b5c2848507012e2132200c2011d4a1004799811f109a141c7e183a3074e147c79c4fc388020804799811f109a3a944bc83ad1f7727fc7354fb387c63dca426cbe707b201b2200c4011d4a3ebc7d98fb907c621327d9c4011d4a3ebc1dc828b1f6609f47dd4fc1861a252a7dfc9c913ce26bc4c68c651f7b39f44e94fb989f63ee27ddcfb71f733ccc52284ca9f6f14f43614fb5948a3cca7d9c0731cb53ec61eb841c9f5f14847d4cd130a0d3d9628f801090c3176c36d88609193003400c440188022d145b38f650a3e00441ff440191921002458c9db13c23e944d789d3131a20045368b4088033ea45a28b6707722d144ff850d0022003445884009f5b372c38c484d93ca2cbc4264fab826239da426c9c913b621344f04fa980de2d147cdcf9b0a193e7e4f28f9f129529160478a449f4f12a45c741058126358452281049197232c3854fa598ba279a7cdc3ff080600544584f6988ca100a6ccc27d05163b84583c4650d85219602c805b0729080643282011d4a003c464c3ad074625e2432c2011b323a94007827d05060a2c574801707363da42b585950c0e065c7cd8be7056a1b4c1658f330a0e23240838131025a146438c84df18ea2c1c2ee85e109fe1be427883d110ca262c4ec89d1135a277c7d1891290cb24d443289710c26216c4a64865939a24ac4c3890f10ca26a2583cae9001e0a0c2b581970da60a2c00b84df18ea0b2c15a860704fa0e6c29085190a3a13f429e86c31f4a2c1c4f34fa593ba273c4c489d7135624447d1c0d51d592c1e374883f0f5e258c583894a89bf137c20e4fa1931627644e889ad0712277a7cfc9c913b627847cec30d1b253e6e00984cb148a3cca7cac8cb1f2a271a7b4cf690aea3e3a7b4c06f002e004c799812100b2) (ReplayFast.packedGroup 6 0x200c7708ee5200621141b383691eea1f24677891508aa32f2814cfdd13ca16541f189e7133e24c47e783b310b60c4440187db1dca0d7c04d82f49fbb17545cb4faf885641fa7d5ca3b04690a66110829899a3056c6684f23908a24543e48cbc972f2e5c4f24cd182a6142a1d9ccd1133d0a660388be719f5088602a8d110b2a1624100829907660fe444e8f231f563f74303901304423ebc2844fdd8ce63ce27d5cf231a2216241d982990b2a3eaa791cd1107660fe479182989f5f3ebc6a3825105523ede2a083cc9f5f08c481482a31f6e132a7d5c89d1f5e181c80982210a1231c426590451cd531c629e8faa8443415c638822120293ebe3398e6a9f573cbc3034f238a461424664814d10d31abc2a543b39a220a642c48fd510d21814305867119f63b5214cc0551a2216542c48fab05321754592905507f23ebc1d985d5164a25e43698fdd0c0e404c7348281206a4114791850909be132a7eec6831e710ece592897909661b5c2da86072026085c1d98e7b1fba279c4f2883f19122ad457287af20ca39ec47a8963129640b41b28ba5024a421281ad05700ba420c80a43b38766210a7d7cd110b12015414c85d5164a41541fc83e30966148c2848cc9023616d403486d71fd23f744f389e5107e21146448ab515ca1f2467182b520ca258c4a5906b06c62e92539c5230a1605342a5429980aa3eac68885950b1208041f185ed208e0fe444e90351f5e41dc284851d0dca1b5c844851d0dca1b5c44e8ee505a6404c007827f210601740b98299078e026c18389e5056a29cc79e89e6a0ef22742598a451b1a3fbc26586e509fa1b5c022809717aa0b4c09181912026003c13f820b060e279473d86e9107e211455a8ae50f924194671906b93ce3cf484250359f5e3dac15790350a3a1b9436b907720d64226048800d099614fc14c506b85a639ac0ca8191202609fc130906b00ba421e05d8eeca06b40d427e8544913b111444e50838442420614d8260a0f33b547f54895888a225214cd0430a0a04e402e82210532098281ac5090a9604b481a4fab80aa34442c490791f56175459283e320aa12cc1fc8ee11cf63f744f389e5107e21146448ab515ca1f248329080872f095c1cb508186be1c3473d8ce3210a04a453950559faa33ec82a4faba0f20154688858904020f8c2f6904707f23eaa539ca7312953eae77084b31ed63ebc20f8fab0dca1b5c83e85090a32420c048800d09960a7c29f83cf060e279473d835f0dd220fc422883d156a2b943e4906519c6420432e860704a2017409189e7210b1c2c386845d19de18a41248db11289420e83e85091ed60b4c809865d13ca1464374883d2103274c4d7898d081a347a83fc36319dd3eae28e84ef1f55411e7ea83fb10d21814305904300b2004c82380710d2941f60988bd4a0f7162436b507980aa25e283bc6d305960b347f4806b1cd53eae2848fab09cd41d636b8aef059a21727d7cf6b0a463ebc2844f6b888a3daa7f5c60718e63fac34a50738ab621ba838c5090a1a14cc5f3506f867a41b60a1810ca0d7011419a820a9faf26945bd890a9d3f0d0419f826f0439015674f85351fae01c402a850908c205346424fd78a6a01c402a850908c22f9c3378cc89d3f34442c482011fae0fe429085090a0e41a48358a01055e410474f8120a083003408a904100b941ae29090530a0d41a6290905320cf19bc3955065950221c2831c40d1a3e20f2471c13111c541863458e6aa0bf184c6e1505d908a28ec5b0505b881a2d827ebc5211fad4166206855b057e2e1a6d9c1371b65415e02b811500d608c282acfd510d2410c007505397ce40c4299872a83573c140d54b218fb604a45905051857e1eca827ce6918ea22ba826c0d70721412e6899026a09326bc4cf8d371229023604680389a231c44688504782423b54248850aa08b410c21f90130c0e088481450438c0a0a143054b2f965e2ea281ec1dd032d2ea60068e071cda003c4188ba9003106be0d781969f5f01bc34a8cc89a2334447d7903d0bc9410634382210c0d40fe08d8068a07b2c942b68d1307fa3ea4302850d00b21a0c0ab901498571b7c615503b8e5a40c42834faf9f5e3eca81cc1b905dd40de28e84e4a06b152c0a68176a0673ea47999021099540c62458be6a05f344c67d502d92c6279c4a5902b86ca0d02809c5751daa181a688d0132056401402c805b08c20ffc7d4850d204e33ec62f80131a22182411884cb05423eda664c1110236332402e502b9716404a521ca43150940a602e8231016a01aa813c507204214325c5cd130bd619b45c54cc9999201a2812ca4505e939ee15b8e7aa043055c5225013a042404c811ca6112f140868098fb2a03f19e480b501d93ca3e9448a8a7994620c4c53c501b89de2b8a80cc1a71291405e15186c29f8f14cc29a8fc6a02b0034090501384022ae468983fd0bd60164232850d13fe0154090800d0cfa0a84361500fa01e25c2808c1a71eb5403e7f38b5d12d9403628f84929fff0b247ff500b8bba0ff2804c5b50dad401e1d68533002140162ef83fca007276c4f089e51692279a59cc6e30dae0b441678b389f1b252c15b8f8ca00335842734fff859e07125dfc531177e29445dd4bbf8a622efa7f1c2c91fc53ff64b88bad12e53fee0ae83b89ff3162436f8b250baa289c33f8fb1102a)))) (q (q (q (ReplayFast.packedGroup 6 0x211441e87c91476283c7c38781056e36c401882fd035a051c3bd8ce30eb209dc4b78f8112e109464eb89dd168a278a07cc0551f7632d470680f88393015410081c9164a338412882cf045e003c7f2c11d06b916d602a901f1dbd09460e485b504a2393e02a8afb9a263fe22dac20118a909460e4856d00aa080412882cf0b6a300a128c1c900aa338457d8b250402393c7fc84610a0a40ec369835706ba094402e8377026e39ac0ad8fe4a0772a54808c2d110853fe670688429c9f072402a8ce115f62e2e519884295f7080436f867f18323fe20e4ce4f00aa2bec7d48d1319f603dc2ec8e0d17160ff402d81c9059e147c7ce5009861200fc06a878297170f8c5c54afb9c9e015407b82011e66047408f8afb108617bc7d481df0ae20b3c28f800f1f3a08a4103900895f70f8c36f903b0a6214cc7d88afb0ae2003c345904e9f3b15c47cc81e3001d393e02a82010b1216542e88f9d1e660fe408e811f022e01748088eeb0dae16f480c8e4ea03f0e0438c50198446065a727ceeb00da393a808c6df0a4240ea7cec0550b1217442ca8fd51c1a33ec28385211dd6147c7274eeb8da60b3c1744e4f8dae16f48254b8b909620dc4188821202220ea57dc84b106e20c400c8f9d1075282680c892e85d301ac03680691fb50ac6504891481fb08bc1ae40f781ee03f427d84cb016e02fc1008cbd1fba01541588d1307fa3ea467d84650a3e210c164800f04520d541b9815085630b242c4859507f21b5c37a8df884430b241b98f7481fb03dc07e8055098a393c7d483fd08ca016c6898cfb1c1a2bec164820107c63f7428f8eeb0a420ba42ec8b8b0442070c45382f506e60ce2110c51f0ae2003c158901f045206641aa835f12ea31f411089c71eb62762110c803044225b2174c2e90bdd3bae07b805501fa131472784ef1fba344c7068fa915f60f8c5e5884d1b4a3dca426c5191099393e2ca83f91fc52b7e4848981124a393c4d14a73930a269c4868e4f1251088630b897081fb03dc26580b7017e026c5898055040203f41108a730bb2344c1fe8fa919f6400c2328adf109620e441a88211102393e06a8adc95bf147c832800f05460542539c20100aa03dc11084cb01fa02dc68985ef1f5233ec290851f05d3210c16485710362077c7cc4221899603f405b8b130442344c2f580451f5233ec80185190a3e0ba4426c84b107220d4419888101aa3032174c2c90362003c11481dd05420d54174820a8443179407ec0b7017e0b241fc837d00ba0d5411382231f7603e6290884281ef080402a884d059238345398f5707fe0fec2c4859500b2016c708822101f2174c2e885d50a060acc82b885d059203dc2a5851f20c903de07b80fd1dd50886110850681f329cc1ff859500aa08044268e0d059203e437c850115bd03e61008055109a383453983ff07f601642ca805b0b123d5c07c8bcb10860b2482b85070563147c82e40f9a006140c2108e0d1c220b242f683231c9e03e41589075109620e4419801911020e2441d5075a0ae2f2c346900d001e07747cc42b19b4a410c01d82b1041529ce53983fea0d72ad44655065859215c400781e304524026804828c96d72dac5b6505d801e3e6463b827b0d852cbe425806b00da01a45975057823a148c285505581361f6a539c055040216545398c1d1ecf32f44bc4a738b2a0154100884d1c1a0b247b383fb00b211947088a728b6b16d454a4a738b2a162402a8e0d0a8a29cc28f86d70b7a21747cccf99001d412e4218f991e713d9e02a82c9040221345e5858920063d9a708c2c906e6358c70850478a4215125c1c66f170540a66d2806d17af18148218694979714842834b45988a21544078a1b12dd21361648461168a0df42ca835515a63f8c08f85cd044e088c426441fa04e132a02ac055179613ec265841f20952f2e1ff841f8e22107a244cbcb133d107e5eb83f900aa17842e985dd0b1240a42449047083e13ec7e184ca883f13ec265889d083e415436e9036a0ab227404d82af0a9e05d473d89af13a624c44c6894b122a075401f830901aa1daa823d02912f13f0e8138f3317ce01c4522448997ae0fe402a859509120c8477082f705de13143698ae689132f5c02a85d30bba16248148489174216547998cfb204e415483e84cb0df20bda5d0d043113a2e82244c0550b1217745eb83f9208e2f9c03884891f8641562c48f330dae291437984caa08f111415790750de6132c58980bf02a12f5e02a85d30bba16542c490291a1e411c02c8fd50bc2174c2ee85950b12344482a8bd71faa34442ca8321204e0bca82ac0591a2217842e985dd10ca41545ebc6d70dba2f5a82acd11204e0bd2720c6211c8140a602a820119793ed636b8d118a1a33ec5ea4cbd8db2371a14cc9d1135a262c58689d88443138436b40558e2201546888221053232f42e885df20523ed4822c9e513b6274c498898d135e156c188840d20a940a68149044a0ab417437750458442344465e85d10bbe01547d5c96313b6274c49883b3057e07542ad8fab0ead40d635d83ce9fbb13f45894cbd8532088402a8d111fba3ed481a4a838dd22a0c65e4fb59f6a363281acfdd20533f54801c51d0a0d0f0e17983c305e93f768148fdd12f227941fc83e320053f0e36982cb1f85400e25988f51146258c4f38931131a3f3c42d83110dd6) (ReplayFast.packedGroup 6 0x14745cb48d1802a0f642868c5f025a33ec6e5851f002225e444ec2a307990636388818c87ff24e40d3891e831b14840c6434986921b5a0c6c03107b20f6c07b850d19f606341ff485386fa0d521ffc3e3022e0ffc7b9484d863a0f221ffc2010b2a0fd402e884d05920df41ff8354909b27944f38fc11f9e147c401801106be25e438cc21f2101179e4b489671a6e23fa2c4c1e705190ffe10f8f6484ef12a45a741dd8622246a0c9c2790325072624184910d85063601883d90a1a33ec0c6803107b20f6c07b8fb2835f338c1aa4193843e0a14583805c831b045c2ca85d107ea017428f8011043e0a7413083491fbe41ea07bccfb113a410c0084055853e0772018c03100aa06bc0e480f70a0e14247dd827714922f9c1a58f6d04b601cc7d4858911a103de3888055039206bc65a850d0692045c67d835f006203dc10085e71eda1c6436c8533001e41ec5ad818d03261eec1ff83fd0bd2016c1cc8e45053e0cac78d47bb8db22ffa38cc055006207240d78cb50a1a0d2410080f706be179c7b6834b07c61c645b5851906be16242ca85d30bc21b5c0cb81e90dba1bd413d89e11296279c4bc8ecf079e0fe40ba8fa30f76311415b88550f3a3fc23ddc9a716fe243238cc1af006207241af83e30bba175c5b546b189f6132a2f3ccb51c1a0f8c41d806d10a6179c29888810d62006438c88cb0c2627cc62c41c9835e00c402a820103923eec13b82cf1d91072665e81c88e3301ac2e9869114191ac62ee85d7106220e44198a0d0c2e17fe206865d0f75179e65a8ff8839332d467d8ff9059e3dc20d7c03100aa08040e481af1466141c2848edf1492047412d847508c2402c2228055108615d47ce9078835f1c441008055168a06bc0e48031197a080402a8b451ff2344c1008055168a00c407b85890ba622743588fd5151a11842828a951d9e1bcc6b68d76835f072401880550bba344c286834b0c1219bc0d741c9806201541008b250392179c51985071dbe01ac036822706aa2c142ff8d9d10b917fe34a85d31a25179e1008031197a080402a8b2515f607241008055164a00c42c485d30bc222745d08fd508c214141ab835905a2089c116806900ba020c73584fb1b66132a0e4c20100aa2c9401881af0db22e120d7c0310bba393a018c0310392015407b820107c606bc2f38b450bfe1c6442686031c1a33ec425883700d601b418686eb107e2b843888ba8909b0f8c35884611d9a2d142da8223165d1c660e485e70bfe080402a8031035e2d141f187191c1a1c6c5974719806207242f385ff040201540d78b4507c6141438c835705a22cba2ffc20100aa00c40d78b450bfe213480284611c1a14341a586090cde210a5a2cda50a0a03f2301c6d50a0a180a2ffc03100aa0804592884d200a016402d846108ca383467d806b00da2d1436a83550bfe217415586c2968b2e0c79c4b25859e308a426c1c90bd6179e0d780310392015410085890b2a22742f385df109a1ac423085210b6b1ac428280fd113a2a341ae8227045a017409b88430b6a3ee2546c2d1068e290e0358e1e909b290c290860197ae141480883568bcf16542c481af0062072402a82010c02179c4268a43859e08bc6168196909b22745218ff908c214147ea835706b20b44113805d0a3a421c4264a438a3219bc29a85310446404c440884b1066208441c840d0dd2211441e8a3b162a2d843648b4e8c0316240d7803100aa08042f385210d6211842828fd501fa4044358850506ba089c300805d06ee04dc63884ca8d6314341a5860a8bcf07242f640fd859e03f22dac15b0131088e29a82d1023e1fc47dc41af8062072402a80f704020f8c51985070a123b7c2da8461088a047411381af044640143588355059e3aac425806b061a179a358c227023a28cc524837504b61ac47f5857510851ac608e8df319d227ac2f3ca8d1751088e0d780f70062015476f82270a1204742838445039208041f185e704460d545828fff0d620982111ca3314920dd412d82230aea300c63b800e8447212c41b88311066208469081a7148506be01880551dbe089c51982010b12165411181af06aa098416782a510b906be28384450a12047476f82270c0e31cc5198a4906ea06bc42e422380aa00c476f82270b12181c2ca81c90446098435885ec844700c402a8507088a142408e8edf044e16243038c730b2a28cc524837520322172018c223164a408c01841dd83ba0a3207ccc0d080e28fa018c055168a32d467d80f9059e08040188f7186aa08a428f800e806300c459281c907c6338e1af8b6b9392276c5b589e6968b00c47d44b2581f200c402a820120e204741118b251a2627fc007867d04520774150828c964b00c40e485ea84a319f480b4223806207242f24031839216242ca80f90062177c1288055059e1b5c1118cb520061b921c0c2b71b99094602a852104470b3c283827717ce088c7b8403180aa03e40e482010062162416786d70b2a17b41288277196a33ec1c0851f1f310e060ee86e50a5e316a13bc5070a12118408b805c84a30b3c111835506ea25e2018c0550b1203e41678595039203dc1009071023a00c428385331f32003c0ee85ec806341c408b8589059e1b5c37081790b2a15e41f1846117ce0174039846d0476088c80c81e906aa072c0f6835f07020dd412889eb0dd6)) (q (ReplayFast.packedGroup 6 0x45c0b7815d074614346c58011089505be1e483cd02de0cda250c1170a110d2e3688dc6868b10345a785ad09522cba159cc8d0dde22544228941122e24ec51d83451421072606980310b3e07240db82b3075a0e9c1d7834b1f7228ca1a5c9ff1cd50ace018859f039206dc0df82c901a60acc1be837301a60d2c1ae883308be14321a5c11f023a0d2c4ff85df03ce39ac33e806b051a10ec35d8d5885670b241b88355023e045c11989ff00ba01ac36b843b07c21b8421141c98062167c2ef80d3111207240e082b309410d1615b893720b6245a159c1c10026222415983ad074e0d1430082ad1eb219ec23f86c28567061c167835d022e04746388c0b001e14cc1594c0b8cfa0a8c14641c98bbe2224069825504b606d404089ff039218061cd83ad075e18024ffcc0b13fd18067368ce9101230b446d41c99112020461183550c02055c3698519039214c45ff87271cda33a440480111dfe197418886ef20c620e244ac96f1eba246a414c5331d251286167835b06aa045c1d683a71f2e0174156867b09421b0a300c3550da61ca2069c71101a5020616880808b6b0df41ab40d39052159c0698ce5112a2f5c22385b51f1e05740078eb28b6b22545eb84470a0a10fc07e85b50c01339601880d3105233942b38a331c3206d476f4e198062342c036806b0d2a384630382271dbd342e22383e10c0a123c5eb4c639b4a08bc0cb84450c0e0a2434a482981a627944f388290ad215ac4218b2913a6276c2ad8fcf102e318c2198e0c90530cec4f28265129600c42cf81bd12621ba44ed89d313c2197c2ad8fcf114623d441f8845156a205c5e08a3b175a311463185f71a1616ac09584511d2909964ed89d313c2197c2ad8fcf114623d45948ab5102e2eb4622847718c617dc09584510eaa1e443cb8181143628ec407884510521bac350831704ca0a526f9cdbf0be9372e2848507022e10ec02e4dbf8866141a069c0d30ace317c6908f390a46159c62f8d2100a23ce2611c889184607026cec31f1dc535de0068ce89adb12a45d94d218ce636fa671c4f71d2d31de6de84ec884b0044661842498bf1114338860481a7177c069851d208928161d1889c846f1d643c9829681a708dc2ef8699006214245198507098e133c27e84ef013633e462f88f511aa274c4ed8931131a26bc48a855b081a0c6c01f86ef108a211c3e48a3b15b610bc21685a91e7603b4239845301a6281424e4c5f9d82167c0df81b70b9a10ec4254c0b888201b2562c441002120ce6058f2e8b17274c62f89e486e32b4c1ad8283046508de51985df106608dc62784a50a12045c02e8371037e384211bc8331466177c01890030a12045c08e8c1b158a0b2411b858b1c212b168018dbd0a122b146b084ec958b1b442cf8199158a274c62fc931131a24540ea8a7a958b273c4cd892d1312251c4888309056e07545624c1b89ee34fa419c5df208a28cc2ef8031200614246de8117023a317c164823709da306c36b42378da2167c0cc81bf036e017421b843b00d6212c11b88331072208427b81d514f6236262fc509023a045c8018dbd1466177c0188c5f09da139427b80e098bf1b44369859f111231c462f835498e3096c1cc437186e2317e1cd8f8c98b320dc419884b104230b61888f5c9847096c1ac4c1b8ad215ac01c4c0d802204742874b858cfa1caa5bec6dd09d92dae379854896b707547c04afb95f6269a5a2c6dd1d052cbe0ea891e95f7275c70c89968b133e042d7840d1309139e251900c86e30aa476783cd079205d419b42b38cf61caa11bc03d0072139a100c5dd080506be7678358831b03d41e3403180620f64388818d0a0d064e27d8548831b06341008cbd06e2064c01883d907b603dc0c6820115f620bc1ec81af00de3e6a0d7c82f07b2005c00a83f500e60abc2f085d3035e1a342868c5f00ae08dc1598588835f06bc2864b0786420bba0d7cc5f035e04b437c854e95f70fdc27d9032951b1244349482f8a3e148c008471985920dcc190871886e300c41ec8cfb0a3e00441ed80f70402063465e851d0a1a045c0c983711ecd20464088c571285160e13f827b19b10dc61f1858306e2176c195829f18362daa1b8c3710b060f6c1f183b313ce317451889c913b615547c887570db620ba408cc57181e24a238cc35504f20f222c1c59507ea3b3c38c805c86e3005427d83f309962a3410f805c835f238c62f41938e2200c40c6819307b2148c2ee8f9b09f6107a0c9c0310a46147c008818d07b2143408b8193040232f41ed90430bae177428e85e307c620442a08b070806016c57d8371059206ba1b8c39906aa0cec5f682b506e225b42c1896712d238b44004afb85462bea583c3e307e6017414e8afb8d8619747df4a8d9d9e38bc506c6d306a920461ec850d022e32f42eb851d0a46147c00885e30bba0f8c4088f690a9e14047bb48118bae178c00b84fb07e6153c02e81e70d761abc408418d80620f640c6850690b7372c812418d80620f6400a818d10b6143467d8fac90b7148442d48d18dbe3b4242dc03107b214340c683db01ee33ec100885b11a225e400a8c5f025a372c1f185ef0a3e004414f83c7063a3e7a468c20100620634468485b802a0f642868cfb1b9614642ca83f711a228342ea8979204e400c4f289af0766216c37482f7063e20f45be8914941b) (ReplayFast.packedGroup 6 0x26bc505899f046a258c4bc84dd0dde29e67e08fdd1c3d13764c689d30a3a26bc2068519107e20f45728b15169e137436680cb14f2252c7e0836517260b7c48a809b09fa2cc211acdb513de147c2918f390542279428e851900c227244e9855312f20e8c11a86ef060e0f3c1e4817506e6245418c894a846b0e8c4c689d3135e103445188f5108a20f451d8b151a3e08d420384dd0cba072c146822d13b6199c51f4a0b941609da53cc9af1fba35d24f7c97914c227bc5a9896313ce25e403089c913ca17ac4c68a7912962e4c697891497270ae41b289d30aa6235445188f506321bbc41f8ae115ca1ecc5c98b651d8e356c5638a7105be1d340d0809b0e5e132425784ef135d29e653c8ee1070e12942a5816d1c6a3ea43eb4a799fba2454749887b02e629e44e489d30aa62e4c3eb8e3493df267c5a9896313ce25e403089c913a6154c4f2898d07de27bc4a582b91c5e306c4d78f67189d38be4b1894b05720d944cf8dcd122927be4cf8061139225e42f5898d07de27944e9855313de28c442286ef1c5e3b843a984a50a9605d480e4e2f92f20aac4f28e951c3f0c4c48a49ef933e27244c683ef16aa3e94307875313de3b8470f805c858f32ac163872e96a7279c4bc80611392274c2a989e51f3e252c7178c6513b63dbc5a98f9d06be3dcc4018175063224527cec98d055627244f989d30aa6279445188f51d2a24545a88319107e200c5708ab506da2d946778bdc9c5f28cc7ce8d451d9e210c31a8e2e96a7279c4e489e518ca2d4a7cfc9e712f2018416483731f3a31944e489d30aa627942f5831d1c660bba5a9cb5313193e765198d45108608bc1678b2506b6055408b87951d552c9e59389e49f370b3c1ad4e3f8d6a38fc5454f91897220327c6c28306ad3dde15c87469ee71e947674493886e124c2354f71854619cc74344938d52124a181c7ad06053da610f835496bf0aac3a98b5f10f63a4c5748173146e0172798c7151c421c445458be502623cc27b3c49514f93a5e76783a3079912e65708ae509721eca51bc31d0372082a3a5c74b1d2d239616c87da80fb400c6898a3680ef01f403b88e5081a10ba63fc40d18fd3d967678ce49ebb2d9436483ea9eb30b642604b5f8ea63cba153c2a716bd3cbe155831d1dc20f225afc31d070a0f223a9c63500621d4a4f9c68f13e635a225ec4c3097a02ac5af4efb86f606e416482ee9dd3250c1b2895a9dc7372c41d48e191c233ba580c6170c561c1c4778893130a265c1f7851316021d3c3a587d3008221f2768c06d08953b2635a87951d83152c096850884d31424283843f04d13aae2ba8c5f1d56003a71dc1991c753ace0b885029d5719cc8094e9d9af6133a4f7c1b9054e015c02d831d1dc23a4c74a908305ee27bc0614e97808210c274ac3291b713a4e0b6887a9c9f18dc76f4e45938e27444c5899d07de39d271fc1350a9538be21f8da49c5b38a421f860a9c530b2474e805c9c3f05cc43d4753894a1d4a70dcb3d101938660288d76980715d41678c029b8f3694592843f1d9d36d603085ea9b17003440445a988de16a268ec5131a3936261be82c919cb0d5c1aa811719c922662b9889887e326741f8840119d311742bf4ce5844e01723a9c635087e11aa01acab515c218ac3a98e74806700d401985ac991b116c3844c7986da386a5c9c3e3172600c2127c24f1c7d12fe28984bf0e1930b61f8862b0afd308e5708ab51c51302e0a6812d02ed2aae40b8dbf14a528de27784c68f070c5c3c186ea912b016c7744833894a0172030c0610c9e25e23ebc0b7099d1da632789748c870c1c2298c7c8b0f148c28440d38c861c42030c06113ce034c4b189e502de25e42c387690ace1f5c0de831d0b3e138431d8ee51fde111c81347d793ca252c7e08fa70f070bec41f476992f2279c4f089d313b63f3c32f855b1fb206f418e873b0bea10cc39e8c4506be409c17b473b964e20622c8c5130a221d322c3c0610bd913860de856718f2167a24ec5930c7637d2229c0b905ed10b62ae85a885f72b9455a8e4d14e2183c51b4297881a0bec38b42698b9a133a132c30d12710186069816f0bbe01842b3863112c624c44c682650b3e06640df81b71d6e10fc223805d1dca210c08a80b30dae026406589e513a61b9415f81d5062203743c1803f122909964f389630bbe18c42b3816f12960ae41b2859f13ca24c44a5831703322aaa129c0bf099d036e39d87d701b505060a4814084330d9415c833c83a7157c6c4419b88ba3eba0c2c1d304d105060a080ee81b710b421784530939018606985df0d32258c4e989db0ab6263449889e511aa228c47a904509a60afc18881d514221bac1cf839d107e211441e8b3d0f1228ec5078f8116c20c043338409010e3d0c030875d0e661e5c3b48219030a066c06d8297198106be188891882df164401840d381a605bc641863d0c76045c4bc8ecf1dbe14342fe8445088e06bc1ad8db507460b3c759416f84ca05bc06985930b22161c2f682530cae118c8018b9684a72bfc164805b00ae3ba41bd82531fc60c8c040835506b6030c08e83b70dae01cc37282af1df61384263460188c6141a132c26513c914be27e80c084cb279c0b7833b04ca252a0b7c0d30c62177c32386450ca61adc08b89791d9e12840b782c913fa0dc43c283a3001e14bc822416f9d9e))) (q (q (ReplayFast.packedGroup 6 0xce159816f11d631dc1cd85df0dd2211441e87c91476283c58a896516da01dc60c87250da21b4c28481550762098c4b78033060e27b444a8131072900ce1f8855b14222c3401983451ada199c0a487fc856705bc4758c770736177c3748845107a28ec50782b307560ea473d8c8916da1e0c58042b38bbe05bc63b839b11d60aca3c1c6d118be249c4a0878312b1317e41e8a0f107e0fc450884a916793066357867d0a96053c1d842b392de0acc2ad897097d310dc02e4a1192a22cbc64343f187e224a43658a1096db345c1888920960320a43928eff001a39b400780110cba20ec586883895f7236c1b287fe91d719bc318820891bf009c0b788ad8a12133c0aa8a448413159c7c780f98c0e06242cf4027804e3794030852101f2278c01389c5139e018445683a718ee08244d5402595c22ad440b8024846b111411a4401886e141a013c02714c222b2013c0f9139e27142a9806113c622b463b89ab11d6266c254840112be278c1d583a91aee2fc415f88290ec21d1c36886d310aa20042518eab11be275c30b80671c9a06644a38509148a009a475c0f900c231dc4d589e3138a273c47584018a4208262a9872b041219bc200880c91d7018445680f907560ea45f8860291c30afc1b28be891bf1e5462f48ad81f225d2200c8df13ad0826395865d155a26220b5c6e1183103e6030816b01f231dc1048521189e1abc25284a31c5e1cac28383a91b050fc64cb89a70dd23a344ad40f980c205ac63b820917da0fc420089bf1346148428389811a2603e41d383ab0e4103e6374883d162a211451d88eb111603e230dc83d141e211451d883f0622075415f88ac88030fc4030816b1e6231dc29085090a0e344c20083a7023a1cac33e867b1d66381c46f880c880301847988c770dd220fc422861b147627444c589ad08022c3246fcaab0cba1caa07ccb0d081a197433385ad0e56146407c461b9556100632e8e2f0e410fc6030816b18ee08244e089cb134e148428389851a261ba44228a3b17721974717872b074e1c8210dc317115105ae4b688e100c205ac30d8de504360b5463b833b04122fb4374883f156a100442287c915c201dc46f889f133a0fc44c548df956a2b845ae861700ce2db46eb8afa80ef23b403b88de95f71164123812b06dd238610489708f9b003c00888308c37086c0308c7702d608245f686990bd607b43e68de50dd2186c422883d14763dca30dc9650dd220fc55a840115c2238444f88f3133a0fc672289ad07e20fbc254861b1642145a470cb6512de2db45ae806715e60fbc095824711c11f365f689c11396250c4778893132e26144d386e916ee0fbc254840d107e21140d48afb16422b8454d87c916aa34ac58085168437018479882090a4225c4374897702d608245f6896f12da20fc55a8ae117ba2db4579821a804b2f745b68b5d0c2e019c011845906be04ac12383550e9a085c3e685f7004a17e2138c0150895086e22c8ab517ba2d745708067048e04ac30b881706762aac28384330bf205f4138821a9ee72c544df89811326268c20684a91ada16b417c87468437237410d440197ba26744c583ef080105ae030816b1edf14841da4f6792f625f449b84a91eed3ace32e867d1cda003c00680111dfe20e45dc88309c6726fc4c08aad1345360e562844a82d725dc03085210a1201841048bed0a4238cc63b86e91ece20fc7598d830e561abc33e867b208e152c281812d02d640526c1c155148a25c44b686d3156a2b840338d8316b93ace29088290e4a1ca4357867d02aa411c2a5800d1d6604827b3c83f156a39ec3d9900f1ef138ce03085210a12141c68984cf148a05540a688690e5531de29886e11c6620a4394867d16b310941a8c53102b205541a8850e8d6b12a45ac43518dc231da104c06106a21ad43ca82091d57148471ac1730a95388619483ce84130d4431b80610412148476f4d21875a300c035420986a218cc30782090dd225dc41f8ab519ff253439fcfe70e15180e7d4872086a3018433783510a421cfa1a8c0610cde0d44717860300621484390c7210a111cfe76f8725044e37c2390ca45099d180e10480610bd6180c1a882ab1c421c8439f86e88e4319bc717852115961c943958e7b0da20e6c1d48e8f0c0e1ffc703836519fd0d46030866f0a421d4c1a840f78ae6111c07b460380c219bc30183a70a421caa301c0610cde1ba441e8b150c061c9c39586d10a6614d46908e6a8c0719bc1d683af1d56180c71a87211dbd180e33782270c0e182422286031d930eb41d78e6a9d8f181c36a835c8c071b4430187289d6b1b4c1784e35875e38cc39288290a32401c0068eff1cda217c13b88389c6714c45dd4e2f875614d43954e2b875e3e5c008800d10bd2d7e06e80388413018433785210ea61cac39286d10da63b2462f8f8f0c0e38ac1d38ee1031217ac177820916bd38ae337852106a31c94368872b1d6a3e3c30384470a1233241a883b09b6b28ec5e086651c56099c3504beb986e2faa1bfc7150e220dfc1c7846908c61efe81384ce8f2f1efc3cb4d758aa629a4509857e9ab733e47994c1b8502063c0f54b93823e01b25a9c44700d52cc63078e32846b224476f4061846a01842f24a0b8626243a4f7c22f032d1376099813505e108d68118db5131a279c4f7851900c227244f289d30a3a) (ReplayFast.packedGroup 6 0x276a3ecc4fb098d025604a80550db2064c802809500aa1b643ec85e102de159c7f58cbd0e4a1a1c342842311323fdc65e839b0db200a46ef800f001a3bfc40488d910be20e420684a90607075418148c9801e232204ac09500aa2f266d7897889bb3b8426e83ca812b025402a87d90bc23eaa5bec6f30a0e13e62a280f988fe117c157409580aa1f6407c85670dba30646a28fe90dae13e4796809516f903e602a81930fb205bc07c8d0b1a8a25e47728321093922564a98f79123223f420681d516ae2f242d746f58596398a07cc0550ace1784023816f0da61bd43798d45112a12742cf81b71d6e111421f80f900ba01bc03584dd0166045470180e50131342e2b3859f1a1606fc0db8eb7088a03e45de806a81f31a5407c50099fd601521a8c4751a562eec1a88e73051610923ecc0551fd61f627c4c3ef13191f660c980550fb2227c47989df138e26744d689e70db21c9432e898b14db12a41f78bb91cfa2034312862314d91f660c987d9200e3e244e4500780aa1b64802ccbd0e4a1f947114f898fb2064c458c99f131a0fbc45847d980aa1f6471d89c88fb301540c98553068a0c943ec86d9197a299c392865d0d0e1a1462f890f12ce3d364b2862107de39f44b4490f92ba26a47bf8f4d121e2d5c35a87e698bf377c62f8011001e0034400801910722f4442f47d992f2064c4b180550aa61f64310899f076626341f78f888fb3154c4cc8f7f130e30943ec4fff8db211d43928685099138ee4b68b818db211d439283a907561a143e6c00d0f990d162f4819380aa064c1a28b1b13a5064e02a819300aa17741a28b1b1392154c4b1898d0bc624c44cf87531fd60ecc71d8b81129538ee1d9899f1392154c3ec8978962713fc5894b4b966a2d2a181cb5701aa0c3c18187ee9b430afc6d047d986423b843ec4b2f923e2cbc49c83ff2012240a6cbc5e3008e0cb40ba850102061534701815920692e0615c81a70e8e20045354af582ea14040818e0302b20f2a3ecc3ef15ea0ad43a388010fb229ac71d84c095eb0fbc17882ef0136066457a46a98d523592536ca9b1b2e2e021caca6d17450d161ca80550bc63fac7d581938a1213ec0c983450995365e6cb84c09fd71b7463bc4f518331394354cdbd0a0d0e5602a86d90e4a1aa4018839500aa1b64392867d0cba20a463b84750bba3f7c60c4fe1857e253211ccbed12b2272c11c89d09fbf0eac2648e6d1dfe003c0068011107220c441d885f1d03103430b8e809fb31a147e54fa584aa096c1e64395872a3e7a159c7831c5e0aca7cfc8ad0e55365e0948516847326fc4ca89a51306185c1f782389097129462745ed894a3b82138cf9f1c5d0156030802704e201544ee89d70bda26244258d2b8dc23e94392484b93c6184c4e7865f0ab626ac586880d102e37ca3b4c0d5061e0c022f6c2710ed234aa02ac0270bda0184283843f0a1228046a28fd904e234ac0b780550d0e35dc0888d9700b9015621f85671fbe320c2fe8111022a35dc42583a900a93f7e6648d7f1aed3f6613889749f970ea41d58d769f8b06fc2cf4271876a09c27dfcedd1f953ee6245844a9f6727ac7e54fad934a197c4d44fa780e2005422081210a1d3a3612d813100b939161c98df582621422674c45919d1360e2a98b6e84e3009c2f68d2b1c8a05bc01380611b063e7c6fa86d10da61b847bb8fa104e23a327d2c7e51c462b627cfc07100de1a426fac0271c8a01846c185070916388c3944d839c8a009c0308df513be27444c589d90e4a1b846c14df59a5639140b7802700c23e7c36886d30dc23ddc74681bd0b3e141c2318df5060e0c747e54271837a167c28384630a123e94138885a9d1b1ba441f884514763a347c34fa5837a167c2838509086e291432b825f05e93e7e39280609f3b01c47e24f7792b225744a789530712256a760cc830bf63b02722c0271c8a17b261ec68518793dce05085069d8304442854e8d861a0bea722cd2b02de365c0138f6b0a0e10fc1578ec100b9386e3438e6a9c23024c284426984d2365e0dd8cbe9b070e244d640f98ace03e26bfd013208201aa270c31d09c131862ad8c609a57009c2f241c98dd2072441e4c5f85160eac042c7ff1cda00440078eff001a217c41882bf095202125b6c4c912ed2c060a7815902051e5e3cb8294942300340078d97106123ae18e81b105ed237e18e8fe08d6b3dfc82844c987520eac703434b854a0f1a0e4c961133a1ad44d64033948a1322013c0610a420184013803301a60722019c0610a4200cc1a5899b12be009c4c485df125a273c0b7806118ee26ac20684a911be0afc0ea89750f0635dc717865d0cde162470d89d691bf257c33d872b11d6275c15f81d50ab62cf46bf434b80660184013816f069625d43c18d771c5e0e5635783948f0719f41d4872a8697009c0b780710e4100ce0308521004e0d2c01944a1946601a21a5c4a10e2201840e4c4a10f0607241a588df13db0e9c76444a18942194a46fc5690ad628cc03647838ace19bc3188e1080670184290802701a60184019872b0d5e1cac33d867d07e314242a5814d829a04b480a43958a12133c2a58345829a2912019c0270bbe05bc0308c7711d600cc4e8896113b224bc3748345135900ce030802702de23ac46f8c7700660eac1d482b2868b156c30d42b3989e141c25284a31b05)) (q (ReplayFast.packedGroup 6 0x30c02a836109920c8439f8a750da21b4c4c38ee10a0e3f542318598930f0bc40478508926712c45b1479f836e37da3a1c743174913261b080c31cf61e7c4e8899d135a12a44f384c91266277a3cfc0550e7e39ec3cf898f12a624ec482836501520c2c16f8799141e26bc36c8cbd15760e6c68b479f8f3e258c4a58055133e39ec1b2873f122a0c2c06a842713191e7e3cf80550e7e39ec36c8cbd1bbe1c9437e839b07520efc4c386851d1e003c0068afb00222364514885e930f388c242854a8f3f01544328055130e1cfc3cf4a3d96c223e2514c0a9061628a23cfc79f12c5261e39f8e7b0db232f46ef87830dfa20a4007800d15f600441838e8f1dfe236442f8e63107124ce36c8fff157627645c7892e89931b6423a882909912196432890e91e71404479436186c225e23cfc9d313b6156c3cf49198a020c9c38143618db232f4392828b06c20ec2487c5670c6216642cd8fd51a0923ce1978702916f159c31885990b363f540df81b71d6d21962b386310b32166c7ea81bb03663ada413cfd50b311f0e0db8a5e8c03410c0c4860a87273e7439643619d3211d2061c0551566030c4ce89d100aa26b4254836113ce271c2a986d90e4a29d432e898b1cf62ac21b0c0c312ed08e625485530725064e36e812f89ea13a46fd8e8281873fac061812f032626fc4d18981081a270c4c984a912ae0afc5878b9b170227020c9c0c3047225640c9895084730d84097860104711cfe2808c9a8c03274c36c8cbd0e4a377c1d486851cd90d862a9812f018601541b0870306420cb473d890f161e1b6465e872507523fb42428c5e86c3154c28088270f3d04be4b68967018604bc4ac81939cf2258c4a986d91fed04be4b78967018601540c98501025d064e2a9890f0f3e1b64392865d1e9904be381832f064e25cc4bc86d90e4a197439f40c380aa04bc18388b710ca0c84195832d156639ec0618957134624fc484898101aa0d9421340c39cf6261c0618f791266246447e87df129d030e2a980c312fa24ec0c989208187154c25487470f66180440087990f861f9c40688f3185a2bcc03b8d2714ee030c7a1891d06c224da4c3c9a51282249c48588211305219602a8ab3129a25bc4b6812f10ca25a42a988b700aa12a44c383271cf61ecc40680c312c9261e2a9805517be1e7a432c12f116e01544b4850110ca154c3cf8307197a0e6c15f88f38952154c70248b7932a264c4b3832106560cb473d897b165e3fac4c7412f80aa1c0c27a8501008a04bc4ac895711fa254c7bc894f0aa610344a68959112a246406a81d51b01208625487df862a1f7a097c821025d061e1558213042a061c76181c707a20974621482180aa1c0c41089d300aa1c0c41088b713910c0e2068302916f0154381850109ea20842a9879e912b0aac1098215030e07ac14482870d8a150c1e74865857e1802410c4f50db232f458d8a4f10521e0c32e8fde8f3f0ecc4c689af122a10346d046018aa6240448284a907273374061412f92da01544b3896f0e0614041c986fd0da604bc28443938e06140427a8e7b126a0e4c18588fe87273f9c2a988ff01520b7c3cf879914763d9c0618968825f023c17882f310ca3a32061c4a90aa61d5c51883ef177229f42bf865d1d15023e047812f0185064e1b28b8c80ab01540c987150e2237d4326419380aa064c38a87111c7e097c1a88c070726195409881350a16152c22282ae86a31c541c58a4b0a0d064e02a80958e2a1c44300838e80ab01541a88095032632f480386d90e4a0a2c3428e6d075625ba1a8c9d3012b015445b816f0fb2064c02a88b711e60d4436c85e1012a32f41cd87250cba20844b0898b125e26b44a4840d0612075451e85ae9043064c02a88b711e6025465e86d90e4a0a2c41087e50d21208602a8351197a1b64392828b0cba17840b7868508462264410894f0ffe22540a785010a9120862f08cbd0db21c9434289870ace39ec145836510420ec4760814f0b3e2224305843f1909208636c8ddf00523bfc007800d104223624c3ce8f1269208642f883916962082479d00900aa22dc0b787d913ce025402a88b70bc223cc4c3897891e739ec4a58963133e23cc4d749878a0234fa479c3651fe226344988b35122922de45b80550fb240bc30148b7832622dc479835180aa1b641a848f3916e015436c8193130e227c47989df138e26744c589ad16f229b24c3c193012a39ec45b8055130e270c4c98981134610342548b9b1c762702731c0d5084d261e45b80550db202540c98fab130e1884731895312a23fde4a783ef16f239f2731ce6312cd261e36c8b79130d3eae0c988b700aa209e36c872508ea0ea43f28c5e8e7f25a42548fe70c42154c39f882710aa2014407876115a216ac15c81ef122d3dfe0068830930f154c4ae89a91efe261c4a28bb905723372731c6210aa61cfc42a884f100a2f447b348b7812a064c02a8feb13ce39ec58788b712f12c3e4e485530c42267c4c683b307de34ca45bc9a91332270c4c3855307de243c53e8175161d22c64a58309116d0d1645889c885370a1c0f5428d85360a3204ac055012a0d1452cc16f0fb11aa62b58a58868b02541a286a900aa0c945d346a980aa02540c986a90ca2342e01887d88d533ea402a86a904a6342c3eb884315de1bcc2634d0b91323e9c21148098cbe) (q (ReplayFast.packedGroup 6 0x1114157854b0a8a290c0b986f31d060172285cd451466159c8148e3b0a15287e1c180511d1a2df41a286d30da228cc2838f6b1dbe3aa40078a1f1bde096c6314b7d94660e0c0288e8d0da21b4c6878ec116fa274c4d783b3131a27844ed8f6112952df600b86d1036e2df452f4ec187063a3402886d10da6343c42e86d11f76372c5be8e829a1f343c1db8f8f1d7718f476f4d0f9bea28cc6728d891a8a217407e8117190631c46874e8d87063a341a28d0114663aa66a288429d1f274c4d7898d1cfe2722746ce610a12045c2838a3300a22174220843b055e152c0bb85010a893a2e2fe8a029487351451985671ed6142476f8e61152a0d4c31e8a429d07167412e85989cf339cc08e8a3301fa01a2739c06f00e23032233c32f18a50e0e38a8711186e0e0c76684671496152c2a290570a0205da144c2890c190196168811f001a0264731813700c92e8e49889c917460c240d382b71f2139be01e803909d939862b58e609cc73e341ad42ad8d8e1af413f82ac9cab0a841094d01859e34020e3c1c714d92dfe2f0832516fd032609b80c8949b097c5264e4588d2100a5d0c567174238ec28648d3856e234a71fc4450a1938ee08b8c829b9f1b646e74e3794663b8a715c2c30e6d341e69f8d071cd534fe3f8800f1f2e34fa714c24f0386096c0404a4d949a196a702c5350941195e02c80570cad37de02b81bf144537d62b3863b087e2e826f6c63b1c51377e2cf80310b35373e3dd88291b423bfa6b9c7f1111a34fc735442d9ae608ca207c40f085937162ee8a289b4314d46cbc3af0e5135d638a8b3f1d9922de36c87bb105222dc1a8853508e935767038d27875e34fa5b1cd271a7e1f343f8cb6305a2047c3f84d3f823a03f46834d27875a3e5c1d780111efd341e0378535094230362238c0c96c71a1c1168b630ae6111c30648b7875a38aa26ec0950a46147c19085210bba1c0c45b853f0a7a137415183cf05161b1226ec6970772137261ec0d9209922d604a852113a60254290899f012a14844d780950a42146425489c9131a154c45a4bf1812a14844a5495392a602525c3c7291fb21c92389cb8710522fc47e58712970f1ca44148fca96ff06f43cf8a6d842a084413d81ea9453159c68348d3926224543a181d5061e035446944dd8bba0c8453a86bd0da6191426e8652916b0afc76547f9859601aa085c10b0f8e14844f247c78216148445a89630a42147c291851912a6274c16a87c7133e156c2a989af13ce3ce44e489db06ca1fe44c682770fce2b94514863b19060abc0b9854f0a022dfc48a4a298d96154416a904301ee10fc7ea8d0f0b3206642f08d6f008e3fc418389c582ea140470149538a4225e23fcc9c90ff2276a45ac10b0a42274c0858519116a25444a982d5129e103473d8dc490b3216437d48b5916a042a478c0d5120122d6290851911692336726862113c122d64cf82b9135e12a45c3840d1319219639f8175065a14042f180471c05061e19581871a31216612087028ff3177443247e98312181a3e3c64f08262fb23bcc3a91cdd1d0e5bd891486a3003400883508e2719f4393447d801a0044007883886a3003c42f42b3802a005c169410b812a01544e78a6d02160acc2a989c50ab61c4c4f189d70abe15742a889e513ba257c1b289ab133612a4466889b06a203a40ba877910aa1f1c3f4880f0a9612544c4840d04ee136c217814901ae1cdc39787f90e92146c020847d10b10d461b282b91356266c25488f1113624440548e530e8603541858b7f14521e642888513116a0e7458a86291ab90ace2a989c50ab6275c16a8864821729b404a810b138a193c04a810b138a29b44af82b91356266c25489e30e8e213c159835113ca159c4af82b909521d1c3cc884f06ca394c488877982ea1c2c3078c3d0a963094157435185aa3c72159c0950216271415985671a422792159c09513ca29b404a899b12be0ae44d584a90eae28ec3a3879906ca273c729891102ea26ac2a5898905661214359840d1f960f3c5b083291259042e536809512be01541a882b91356266c25489cf119a23c444d89e306ca1d1c36787570f66200442787ad0ef228ec3f38d2713ba18846168d170e1e144c3a78d7514ee3d0c06b830503b23e1408589f69a4f266c4d5823913113486318866f0e5618147ea82089a2f18940d48a689a0b346c6f64a29856e28a2642c2d11909317e3718c5e80ff0e1c03f4a1f859e287a67bc6e11ce5112633f86d90e4a14842b6852b0e4e05745748cd91cd20a0c3068f8f08c6112266ec2ff01b2035c7a7408b8956022a5d4c0111751326e2b38f0c878b13ec1e242379b2e1cfa03dc07b046d321636a8eea86e30b241b8410582a60412634c5711c6d317e6618efc980f075475d407f80ae01fa50fc22f143d28460088a108e330e8c38c46438c8632225cdc2cf1f312e362ad8f3a97030ae472a4b638d0e34825a5c52d1bbd28de1528a368447088c5194b35857240aa587c4ef206d21ce36f887295f71b7c7544af3862e33da26fc57518d1064e28e8192889f123426f410980e6042200dc44f00350f562b283d495631c8c7854a7d87b2373a536c09512e9261e33189f68cd319a40ec8f8089932fb43d940c388c6195204ac0c3012a1c54388825f06a23912061cfeb01850d863cf81bd042a084414f81ea8187) (ReplayFast.packedGroup 6 0x128629e86fa83cf2154402899f13c2276c4e48d311319040614082850b8d031e04a80c70ae215bc5c540c7812a1b6c06381e70bae04021c1c9af129620b448a41e7812a031c60f83830db612842e98651006220840f3458387de069c48e44a1812a031c36d8101891e141a063c0950db6031c2eb810114ba01440074101812a031c2eb810086a73b7c130c2270c6e181a063c7df018d071603386f4818f0e0c04a86db018e28cc17484a10bb6174c24981c50ca2196444a8509023a0d4c7ed8dcb0a0e09841ee85828cb3292444a44a1812a040636d8a331051031e3ef80950cb2174c2ed83830db6139c76f849300ae128451980c7115622dc34185b71e122d140808718916f22ac3418e6a915722bc22388aa894339cc25046598706025436d84e71dbe22dc4318a330cb2210c31e844700221a0c45548b7812a1b6c7398c3100d1225652a809490cb0fbc2aa873090c717dc5748a510b8d210e01d803d0b9520a62838509023a17dc1ee803c9043105c4fd47df859e3db404a47c7859e3db23b5c011001e39ba37acccb13091b9e15b893e8d73267c4c6894b126224543ef89c88cb328cc73c8ce10022003c01e86588d6f1b6c2ed81e10b951a566018683001d196678c904e8c8b171c0f1818f1fca3b122fbc5cb18e617120c9c5db0db61074431819289270b2452a448f8916121c2e2434f8b8e123c2e541e7990a1b5a0c9c41d0076172a04ac4930a4202541c186d90e4a197465e83af075a064c0f3834f116e20a458d8dcf08fa3e5c00887cd001a39b47038e8110750d3e2498521012a0e0c0f386d9197a366c0c985210e4a197476486851f2a2082193c32714cd079e2498521012a32f436c8d9b0e4a3b24245850f023e0d3c0f386d689cf016c76f44938926019226ec9e117a22722249c6dd0a3a31da244c14f0a9910864338695076d08de2ad85f68103398c04082cf00d503260648e6283cf15a42b5806c81c70b4457c40658dce079c03287c712a62fc426e848880cb079c4bc8065059230741b9832105e2038c11b8045011e0d6c12785e3112908de39f88430bc6011a071c32101c60e941b98c1d138a06dc0df808f06e214347ea8dc481c70dcc4fe83cb02ea023a032c97903ce01941d283a301c6061c02382370e320d1424986450ce2393c21083c081c717744e28045112a038c28f87e50781038e07183508783128c28f86c504030f042a540e391b23bfc23e8e6d11b6362c06a80a9061600fc15b81d50ed501960f3897901c601bc4328065030e124c10086730c8908060f3897901c601940c3807300de2194249842309ce0804322cbed13a626bc4c6894b081a2e8a273c2a318821b147678e970a86150437d821f1419019615185dd00ca2bc41428ecf1d2e0d540b986d30ca6310c37d449392720adc27340e383ce038c4bc8493030e011c11b83450dea1f9438c4587934626044df905b1249124e2ee873f008a225448786970a3e1f92071c1e712f201940c380470b0e08dc1a28a3301c6305438c84a308421adc2498ecf07921be42a244e7931e26544bd8b2f1325124e02d84e68843128c6a380311b96152c21081730926017211bc2370a46234a2c3c065030e379439f83451466161c0718c150e32128c36286bd05521964273cdcb086e139a2c3c3451cf21c642518e4f0d790d1628f85230e31061e2f1818711e60112032c5dd0e7e011444a8065094a3b3c2c386bf068a0aa444481c1059e0d522c3c4a51d9e194c35c8173022e36cc09c43458bba2fd41a2859a80cb1af432286531d9e05cc08b81390a96153c1e58587018a1ec428f8064912b0cac44a8d188ea71b4c368822d14410806116875314060804763811f117d280e31a87950806045c7a288bf9806226403548b5829e152a273c42109cd20864b3896f12d2259473f896c8e3323646c587cd1dfe11f41a8882111b51bd60388e790d2d0906120894a8d2b09f43624229802e329210fca330452087c6e5806a868b0f6c1fd41e783ce0d14244c8b512c50d1637387c712a62fc419080950a46147c28c89c5008a1bd45bf84890ace0d1434a871904fa3e3c1e8817319051c662b383cb079205cc13f82791906181a34ac3b90d2a22fc1e443458ace3b841c2843f0c763ada0f3c1e712f2146461b834503ce146438c8488938b1cfc19681750a02380c2f0804691a70cb44e2471992f237d476788d3059230741908aff0e3206fc77882f100ba04cc1e848d392f237d476781e70a32280c55d804713a626bc1d9894b1086234a501cdf51d9e159c291851f0da62e847b28fd50a0a0e8c1ad800f044e3a2a421c32d15e9142e2b382271906182a27cc5011b4e17a437d4345933e279c4e989af076626344f089c9169e38245e841e78706079c285834483cf13e40f346f3808a085227cc6d10a12141c08b8fd50d1a1bcc27c468d9d061664231805c82030cb40ba85010201079e50f81e7074a0e8c5198e610a0e2b1442141e79466287c55d850b0d1a39840f3856910850a3679f85f483cf28cc73086d70a12141c7dd81e70592047408b835314060174768828d1589280e02d84631405142e285899f143e28cc6a288430aea318c1d283a31e7211148148b7d14b5318e5198d45108608bc2ba82cf133e371c5108b7d8c1e19747474a43856e394a285ca1f0ace37d46a283fb0a16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344c4568728818315bc2b88068812f10840b786df0aca1b5c2e8852105a6001c25985070a12025c4568721099e131c39681110cba119c034843b00ba08ec1da8b4b09fa03040df859f0c1e25d476e86e9107e21144238ab517822b6c21589770a5e1c2c4b8812b11ba25cc4b2861519dd14be7fe897688cf005c0c58fb908c6167a210c5210dbe108433a87248843001c29082d30a0e14241da84670bde1b7c48787250e5216c40aa800d0841119e037860285a71b7c169856d0cfe1fc4233823518560ebc73444678dbe14cc29a8e6885a71b7c16986750a421c921c9c56f10420042169c6df0a420b4c2b28e610dbe1b5c16482d11f76142426784c7022e14ba169c2d3000e17bc29080e30dbe14242838a33023a2b141c984210b621c92210cac508661b7c233842103be1a243fd44678dbe27fc41d88af0cba1cea1c9c6df0726391c2b885b11da21cb42318f6287270b3c172434586da33ba169c6df05a60e4c1a28fa8872715941fb8e6107261b5a1a2c2d307c61b7c00385330a6a32d41a28fb10bee15bc2b2858d1c1a01ac3888fc685a7148436f846701c61b7c00385090a0e28cc08e8433158a0b4c1a28ec5089620ec32e8a4b0e771f346bb8e070e76294a169c6df05a5119e2b28e611d061b5c6e5839385a2210a169c48f0ae227fa104c169179907f60f08f2080633b3c1aa40078db2001c2988a631bf63592015c5070896142402c8e76800f082401586d9000e15b433f803105a614cc29a81fd1cd23ec44148c971406181a169c67f0ada1b6461583931a8a107426685c518d20a1c43041fd800e00c41048a270cfe15b436c85330a6a108473484cf204e02445a940318412289c33f856d0db234043f882d10f5622bc3eb8c0c800f082401586d9174e001c2b285d30dae00c40fe83f705a60e4c2848fb10dea025c2e5806f03262052169c5330a6a1bd20fec59d05c6062c267809105a500c636c82090aca1b5c2e987c71aea124c168884307ee16742cc8ca503fa119c26788730cae0302003c20900561b6401888a10fb23ea43ec80070062344c104802b0db214cc29a8fb10bee382c799841f00b2405434588368063082444087b50fb2001c4408bde800f00c40038650910308245d3802b0db21be44878da120c22202450c5d70cea2f7c41bc90f0e4a1c9c29a83b1050e20dc431488197fa3b1242fc3dd119d0e4e3448392906f17242b7844e8faf14cc29a801088cf13fc23347ab8a661a1422282350a1e15cc5c947a9801a004401b44258fe2381441b88db023e217a104c8a10db2268c0158d730db2268c68087f11b4208244fe802b07361f5c3928edf0cba1a144fd8e6d001a236423e8011084a236c44080d5105a1ea43d58a3b0ece1c5a450c6d90a420154446c4fb0df5082636c89a3041200ac6b9888d0fae1c92446c6851d911f5e2998ec88413268c01586d9111a1b6401587d71142015450689a30e460822450c6fb0dfa13fc1984209841213fc37d85e902de131a104cbe3126a25dc19886fd0bd205bc26782090136183c4a688ff12360c3c5c047d7805622844d186d90fae2232450c6d90a6213c460c488d8e521c9c44685351c351f5e0158f9d13461b6457784230fae159c4508bbd1fd23f323ebc9a30fae3ea445647d78db22bbc01585350e460ec414187d7143f344c50186088faf22643eb806a941b268c2908b1a9407344c2c6860c93471b644d185330fca1c924fec4ff1b4d27ee1928efa938b25bc47f896912ca002c48d49a38fb2148472d4953800e131a1bfc37f0e2a001c74e490f8a662baa45fc3a911a100ae27d8521197a00ac5d348b79b66030242fc533158520e6005840d0d922d5a005c40d03aa0c3c06a800b16c120d629a83ab08e920c61668a548fbf1a0c6f046f5883a17da0e0ca5f194a070402d83fa8c8b123c1ee85f68a0b1a0c30640c98192031c1d38cbc8843005c007841d0d1631d21a4c41d0b910d162b882cf001e3e5c345864483cf0eb446840e3875a2bea064c0c7012a148465e8aeb1d91031e04a80c7069215bc2b8856d019204740ae86f48193025406485d70692159406386db0a3a1bec28080e3182629d4282834481c7025436d80c70192175c250851f0842079c00680e304f22cda0f3c0950fbe0d22064c1e7012a0d242b285710daa031c28c851d0a3e214402388d301ca20c408f8e29001a026460e80c8906315942b8856f1abe0064440885f107220c441a84a916f6382469841e7818e147c04a83490daa1f7c08f800d1cc602541a485650ada0d7c45b8f9503cd22de766885d949638323efc5710ade217238cc3b708590d261a48523018d1bd6037806905a210b234aca5d001d0d264bc80950692175c36d80c7112a141400786f48a0b19e41518b371882150474b4349818e148c4bc8349018e025424984130db6147428f86950bb6174c282804711a61c6234ac51f10c617dc34a851f0fbe1bd21a4c979012a031c28e84930692174c2ed804711a622ae1d986b8869302543e380950db6031c44a88631fb6040407186590bee25e401e83dd06920f3429f86fa8693025436d83490a19225624684910b8914166708683045a18342828447149a02020f3c97703ce1c2a414c281050a3362216c42d06b91f7e341822d0c1a038c223803c8deb148c417800d1085196613f827b0b8d) (ReplayFast.packedGroup 6 0xafc613840f1266180c39781d9073a035c1824085810a281a0c7c18f03c91ef6155831d15261e7c0f545a1800e24e413286ed1b8620fc30d860f15ca247c6ff8a710332141c81885a08f5707244e8473b8c260afc25486ed16de200c41f883d0ac2158c1b48367156a283c58a8bad0a221c4c1cf87e08e5b15544374721861a24ea38fc5550aef0c342bb47138ea21d3439b860301ae09ca35ac571114d190608b8be88c071d6439780d708f116c62b881df069d16361f787da8aef0adc5b745358aca3a8a299cd4500d514c63c18974839327642ad81c88a5f3af449344cd948a142223eca230376017217cc2f90b5911c64a6897108cf1ba42ad8576884b257437489d5139a156c00386b5107d0f7e2b28ed286a715b42ed87de854f1ba4134c4a9107e20f43d98b150abe342461e8cc684af1ad44ae4223880a1722049c71501261c4210fc11519e9083e1d38dc91ec9048602c843b00d204820a6c1b71bd1025e1d68f6880fb1b44394407793b215544e3402b8ade15c40354007812e01f43378077005614840038509184a28046a283410e4a3e7c6bb86d11f5218c46bf411b87521a1c395407d8a42025c03b8c2514020abc03e806f07e101f604b8521184a28041578007005614246a28d770d0e01f42b38d7f19063aac4ba407d8a4201dc7d48f9e80ef00ac04b80070fe2087c016cd271aed00ae29080970056001c2848a011a8a141c21f802d0cde009c1a087250da20d4c30186311afe0a9a016c0970a423514284802b005a01dc03e8055023601f404b85210a0e10fc6a28a010a121c8410786870299083e04b8a010a42066e283843f055e0fc20a6c5671afe320c2cb81150ff2216a03ec0970a42141c21f8edf1b1218f464d4077805a025c2908d450a1200ac03e805500ee046e7b9811b0c7a133403440778056148403e8055012e00b42b3850714020ed42848a45099613f403b86870bf6381c3ff88db11b2166c5a8831903322c6441f40778a42141c03e8509148a132c27e802d1b1a00ac1da8097140210fc1578d4509660534374883f108a211c55a8ae50f922b6c03b820f001a003c3ff88db11b2006468d8ba51c9a0c640cd420f8dd220fc55a8567055e35fc3078c831d5633fa0a6c5671c0e35fc6418eab12ed01f60038521012e00b42b38d45140214240158edf0fe2088c08e8d3f044e18f46618e6d08fa236c3e787bd061a181c55786eb0cba3bfc422883d081a1f2451d8b151a3e2bdc2d7840f052e28fc62c8471187e09a2016c09714021484283843f055e00b40378d2707e100b629080970a0e10fc500802d0c0627b46c4402d8a42180c003802b0bca01f404b85211a8a28041da833b1dbe1fc40a682231a7e10945b1822718b639b423e87a91dfe28443e787bd005a006415b85530dd20c343f68b71107e211441e8d8b03322b8451d8a0f041e2ea45dc825704b20f9432e8663160a0e6c66e43419a8a141c284843f02221e5466442a78fd2166a14cc78312ed0a360df8cbe829b148404b8edf0fe2087c0a68d5c843f1a142228a5b0f55054e49987b2829b190480f40fba0da0d0204bc5210056141c6de80970dc22c3a04bc5210a0e10cc1da85090056001c04b8d2f029a24444c489d7139e278c4d5855b02a6277401387130f0614bc4af8299057e19ec818871f00160fc426780fb125a129415385cc829b025c2908507076a14240158007043e009c3c1828d053219ec818814d07e21c8425286b302220eac02e83cd070a03ea14cc5071f3e1cac1e08be6851b1e0c1d3811f023a045c834872b0e522b14233421f8a42025c28383b50a1200ac2598271043e14d452284fd051a1c84230905320622f9c770872508fe3ad41df854a851b3e847bb828d11de27544a186e9061a0d946d88dc3107e211c1248627156a2b9456d8faf1fa10a367d08f770dd220fc4228ab515ca1f2451d8fd100ee3e1c18683651b62370c3b6836304921874677427f82d6273210fc5070a120e9c08f8dc90e56414c2458691098e133c10f827f09fa0d541b988b6812f001c04b897482a7156c32f8613051a2d0204bc5210a0e10cc1da802b0a62015404b8fdd1ebe14cc25284a317ce112c1298f9f07be017432e8df717da3e4c41f8845102e28ec14c8e3314a6054c4e540978a6214842838509012e14cc2518be71f3e19f40a6854909fa343229ac4cb1f86131a298c02b0a4214d42988fdd1f7d14d6284811d0a0e14cc25284a308962b141d68b848a671424823854b09fa302a298c02b1f6514be0038783074e1cac33d8e1882a7269c4c28bb9138103ee79885090e5619ec0a68721099e131c0888cf901f6054a233c4670da21a32266c56b036a166a233c65d0cf63acc00787cd1c0e2034555883a872f02f417b42d39c621ba211ac3231d7905ae4a089d1061a417a0a9c3cb072e0f3a04bc02b1ebd024e6088d3c807b41ac41f403399421c52015c097005600f42988033185615b436f8a010a1222b40aa816f10c500ce01580970a6230ac01e86df1f52406c28484ef02b200ca01ec67f0ada14c40718235146a317a015c0970a621b7c80d8509161e024c0a9841b0832295c01e802b1f2e05aa04bc0970a4214245008d451856055420e8ae90999025e36f8521012e0b4c5d783b50a0e10862b2848f17ce166432b868c85a7148416986df0a0e)) (q (ReplayFast.packedGroup 6 0x243c01389dd0cf61cac012805507823e72013c01900e214840138ad9028a2eea013c007001a266c4d584a90032243c4eb8f6f13c6184c4e7865f0ab600944af82bf0ec220642984025801a0064290864112e9006600680970a4235dc00c8e9915b1006600680971aee01444af82bf000e275c4cd89ab095200644e7810b0ab62cf44a3880d004a25d47e5816d1c5e1d0432e8b691259009600680971aee006413889748033003404b8d770dbe2d2c4ba400d8a42006400687e51775003600685210032243c02a846d01c6001c0128997134e256c4e5802702d20afc25488ef118e224c4ea86e9107e20f44248ab50f66283c2c88d1b00a615742af872f01ae01d404580378b4a3d0c1824025801a148400c890f00aa05ac0b480370a4205ac00c890f134a156c003800d0802038c4d48fad04ca1c747708921063a00920b5c969006f00342908019121e0154013803702d319ec1e0872a806f038c003800d0032009c48780370a4210040b48307061a05ac770802580e214840128725099a3ad20b5c265128905a62ad80070dda20fc0e48256806f148402a84010e0a001c44788ed132a230c4ac89cd09520afc13f873b0e5a0c1c1888313137e249c485879f1fde0d8405780b91f4e00da013c00d0032243c0038470804b122c5e54019812e148400c86e115b23a64301401981c6003404b8019134e10944b88b4b075605b471786df0d2200941838311079e0aac4944025884a25c45a586df139638bc32e802512520754377884514761622012c42516961b7c717869102da0eac4ad82bf000e265c155874102d23ba44a1890d01aa109c4c24019812e009400c8eff134a25a42ad83ab04e205b4717865d004e05ac4908a8f16d105ae77f816d0756001c4c782ab0e8205a41e6893b120a0d7c1c040278e420c443a0892080330034012809701c6001c290805500320484368802704d20eac138816d1c5e05ac0d7855b18de0c1c1e786b307e106be090816d04e20eac0d7830706220f3c1558926835f04841d5827102da05ac15f852100aa2dbc5f685070a122f9c088868c82d725640b58307159e06ba0b5c16b0dd90486290812084d3148402a800712a20d441388e2f0cba1ba400389951efa148441f861b1556247c4c987bd0b41009e4a6896712de0afc254907280331c9400c86910e520e6c0138b4b0ffe316c0078e6d057e1ea42ad8b6f1fea0c1c5548d8a804f12a44a6846712dd009604b86df004a3bfc5a58968804b001c04b86df0032148439480e30e4a19d4006802516960482012ce6b129a25cc46e88b310ee1fa439d89eb03ba2d9c54e401986a22d2c4b3400d812e1484028800d0dc22b641348bba801b014404b8521001a10943208970801b025c071852f0936148400687ab0c8225ca006cb290a42025c0288e6b074e1cac32e87290da2038c003849b002214bc006800f0032009c6e487cf1cda156c40b80250a621f34307859910960fea3d5c521004e128c33d86bd0d8a09642a585070a1204b45f4473d8c3a187c3a845318a4237ca297c49b0a42014419d80070a5e14c4320c3a70fca1caa298c61312ce23744b4887712de12a432f86e9107e2ad440b8b3d175a31140298237056e04ac11f836e8a5f1a643488e6b074e1caa24dc0510a421b7c4878f510e511096008800d001e20ea17cc49b0d3d0a4614887588533383c604869e80a7189c02940e3812e148407186e115b22eec74c82698c060516528848b177e2a2428784f71ac1038e7b7800701c61eac04b8f6f01c614840a2802700a2381c251867b0d8a1af412c85070c821422028c52100a10516071852112ee0e9c138872b0fca381a071c5210dbe243c5b68728812f14843fc821d000e038c04b81451336275c4d589cf0216257c254855b128e0afc3a3884f04d214c44ee4269857e2e3c622892d06be25d414f831d07520f2210ecad905162eea0a2c0070a42025c3fc814508e21e0c212416b8952156c41f8845107a2cf451d8b15057e253c20682f91ad905160718097000e14843fc826308e20ea4395865d02d6265c44988c711de256c4d389cb057e12a4374883f108a20f41348ab50f5e1ecc51d8a0f162a346c2c8855f0f1a076410e839f028905ae29087f901c6001c04b847107521ca436986d100aa05ac59481c98c26148440b81c884cb184c73d826516522ad459e8c4509523de41b2893a84cb254449c82651b8505ae382888f11da26544d288c312b212a415f816b0e761cb418383110a5e26fa04bc0e30a421fe41d687290e561b4c33e828506aa0d7c04b89d713ba273c3098c4510ae206c0e4cdbf18c1025e29083ad0e560a1439486d306aa2b6400380971d9e141c22f8c4e812f14841d6872b0cfa038c4b98521075a1cac14287290da60d741aa813106be19f438281c90dd220fc55a870b0c1e3e5412d809718e206dc71b41c986be1cf462240e38a421fe40718f6f13c60a644e88521000e34ac0e447f98dbe1a2c39240e38a420eb43958ad91ede278c29080e30cfa3e823f6c5651e5911c64b4896712de12a4238425b8da2377a04bc25b012d1fa62548fe112e21cb44b6416982d238823f0c5db16e91f5e1ee841c8243004400785090a0e0034090844a8f8f25a44b88a2f0aaa35f2323c6470d811dae2b285d10b89180e006876a8b23346c2c88d0483b3) (ReplayFast.packedGroup 6 0x1afc3ca86c50946183c24a8631139218cc4f38253099a059c31b8c41002e16b62d6897884a726342b681e11bc6139c3718405083a3ec41ee86e902c620fc422822d156a1f244b18ea11c9a267c129894a8b5b01bc11885ab9d9e0e941e645a58152069c18482b717222a5c54f45a18cf219dc26645898a0615222b1c56d1aa5158600389a08a77001c4db4497800e26e2126c24d01050f6e1ed801700b611a475b4435857e1a7c3508497186a3d0c21a89f68a67149c395453186522b3a297c6d90a432d2c3bc8391899a14ac73841f987de24020fac32112ca23fc4b38325123600fc18385e712d21f9c3f587ef01aa2b843c487c90ede03b404d8391059221d40cc81f51bca25ca0fac96503f207d40ea896f0a4225b41f7869d1995148636d85650dad0e462f387ef0f5a23fc4b480d5129a0afc517830112f20e6c0ea86d90e4e11d44b786890d1614b4735421d93a6073e00389b2830b149c10e4043907a283c0ea8311108a28ec2d586cb06020bf40a3855d0b5e073c58a8789052e035406b83910e5e010c0c244e78bb2367a266c4cd1e71138e0ea8309056e035441c8b890f01133600388e8894f0c84381449b8c7a3a6a008c4af0021124e06b8a3f0b5e16b43328cb0892311942a5403981be037434a803882b71b8c271815b0bed11c636d8565192e119e75c85ca88971b4c368831d1d7910b639f817516d5109e36985b487db0c7477d40f781ee3fe21e0c8e7000e23d21d9c46907150e060ad810285c725fc1f789b0818315c4060802b00da3b12143c00712d509ee76b86db0bae2dd413d80170ade36b41ee82870cda171c0f281010c190a1e36d85d7154e2dd413d80170ade0a1c37d84fb05c6124c21342878bae1b6c33a85c703ca0a1c1e184a10e550ab61d98007033509ee36d85d705c62dd453a8aa707020ab413d867512f10ec61ad835502aa219a13dc5c50b9215c40f28e2504f6097435f4381883a3bbc0398380855b175c36d86fb09f62dd4553891905c629d465783c11b5a1b5476b83b10192112c23386770cf20ab4216871902b201a41f68098855b023c60582ad17f2055c29d44678b92079413d828705023104429444b8bae19d43dd81e50b910ec636d85d71dae29d42258675149e1c9c2e4852d050e0ec2225c2e30db6175c55386fb09f632bc213c00d0766276c4b189c908160afc7a443ed813610041f6440b98ca279a200c9b11376185c4da43fb918a26821f8c98b07de271a1f6c19b136226444da886512fd0ab617a8fe306f6129415643c185963db2171c5d70db615941718017036e1bec27d8a5e870319dc783419b83362642171c3810aca175c36d8b750dfa0f041eb8b3b05c629521e1c659166d0f062b28dab0ed50e062eb85650db620c4421436b85ba129c03887b086a3075420586630b5d0d1681c805c85bb13c436e8d5114c5027648a830b056e0b543ce8787100a24c419b81a705ba0b8404e8127068a27845db81a711ea23544518bf713ce0dac310898d181e16041f68da2868b26343da803f162e274a0c3c187164d09fe36d8270830f0d144cf89c905aa201413f897913a6061c2eb89310e7e069c66686b8868b00344cf89c90fba201447a88d5114627841a289e71eba18842bf85850d9215642ab81a9142e13021a2c805133e27246988bf68513104c4bc427f8b4609c604a89bc84d3274c0ea878084cf102420589f884cb36a42b0862e84af359c15d862f0427158c3d9420f891e112a0f4ccd30511076e4cf83b30981072636a83e0835f28dc02e4061800e01820cdc4a913410646770834b00b905ae0f0829f042505a67708f2500b9051618c82bd1cbd04fe570868f156a15545ee8b5d19d20d12097c48509221532090c9790642320477283f704a5042e6bc87a10129038e16482f11bf202fc12e805c812f03244de408d82f6099c12181da81171b6c2b285d3069e0f7a042c527025d01d6689841e80ab064436986d5069e171c34185fb00a333ec007402d8aca2872013c13f1a0500462b087b2801b267c7c489c8800f00440068521000e025448787f90892032441a8120803325b447f82bf0f8d0046003800d012a03242908cbd0ff236442908508801b14840068c1f005a0044290800d006e01d400380270032042c4a38c250da61b447e5811b00a235da016c01112e9009e0088521001a2e1c4ba4019802200343f8802c802300342908c1f001a009c290803700ea001c00c811b002219bc83387251c5e0e9c3688d2101090046290811b006e01d40038999135227340088d2716960eac0b6895d0da21b4c15f8c251ee601440458fa5128a096c1868d831385006600680270a4200dc00c8055000e25cc33787250e561b443698d21011a3dcc5c18ae9076214241418f8f022a183c299896f032e1ba40cc883f15c229a44b6408d8c6e22ec35f408b84b2097c1e640518a423dcc0b6811b006e001c77083cd07960a9412a824d04b20f0c18f81e914320234047815e804f00340038f6f0a421a6401b805100ea009c08d819a80eb14843708ad9043a2d62028c5210032139c10740378dbe2f6a008c0111191009e4bb8969129a23744b388b310ee25bc25482bf0dd220fc41e8849156a1ecc5078b151a361644029855d0abe1cbc06b8075011611e401b40258baa35c200cc7f11a0d0036290800d0032))) (q (q (ReplayFast.packedGroup 6 0x97c38a402b8056217c060820e8c8b1064467402b89161a4c7dc806f005619121bfcbe30192254c38a84ff1d9a21741bf464b88ea2bac3fc83af099915160b685290a911216242854482ef05dc2dfc14f0a9105de2a485bf02ed190629b867b177518fe34286870999161e2b58f2680e3161c349807117a5161e78f8a8c878b0b347878466871b13ec1e286fe86630ae43b2406594c2019211ccc8712a9071e005893a826b1b34364897f1246241c00589b280cb25ac03285d71e620252069c5531389019603286fb0a02019409a8ed70dfa1c445458715071a0cc2032c1350e222a2c38a8be5071a3b5c6f286330c1e034c3588e7b0db62fb436c86dd00ca26bc0cd87b30eae2034518896f12ca161c2c0823907fd04d647987110c66379409a86d91dae39ec069864b0e2a2f940e386db17da1b74032819b0d9e1e8c545838d06be259c49e8a4311fd071e36d84cb099e1bdc27f80451baa005c0e3462f813201a209ac71115161c541c6813512f112862aa8970826b1c445458715026a12845fc8a4e894306542508bfa803300644a6461799ae24fa301cc1312d5170e1d583cc8b83264449e89b1120e25fc2d289228b7f016474445bb800e248a2dcc2a307520f3a2dbc3f70b3d07e60fc890288cf119c2e2444d85961132229c32308a516d600389b08b5b1b6c3f045a988321fb229cc0170ad61f0a273c5e116e9125616582cd00d111c60598068832b14ac0ca445f88be267a0e0c565194a11c40e084171f61117e0038990889b0b241668eb707b201a2041c3cb07a209f404141958a5a1332040c0811cc60654168c2d100d10d3e27d885884530d3c2e58c991f6208a2221c6710ce613321f3c0a119f50ede33185a90d3d0e4e39983e70e9d0b9e3408c5082ab0d6c1aa8155076d0b8e29c84cc84bb13ec77c84cb19be02d40344211812a26ca105c2b71ca1081e1178f9a840b0eac1d484cc82b715bc20c8d290a4a3d540ad8d288407166c2cc81bf07f201720ffc0bf0995072612e81c2831b22542fb41698baa084205ecdd7111500ee18e8169015e00ec03482cb1db100ee01d81690136018c3c58209190639142b6841907ba02f4173818d144a1b6c30682e319f6409c1168392831b15b42e086d6817b00ec20b83dd031a19fc34180bd0999063618e8345007605a42b681c90b8e0bbc1ee8417002e15b43c5831d059218344488c6d0506082c14f818c839300ec1ee801703c239241648c6c807705a405780630f1608246418e450ada0c740ff8681040e0d142e781df0076110c0e482ee83ff05a4057809b00c61e2c1048c831c8a15b418e8205040e0d142e285cf0bb607840ef8203007607fc2668b01113213dc171c991033626e417187da868b1b4c177420784ba06c432d806908c60f82102c169015e018c3c58209190639142b6831d0bf61a0c26682050da60f8417781b100d108162b6831d040a0bbc0e48fe8840b15b472c41fb8d021a0c266416982ea0c743c5820902d2118c17b8ceb1d6a15b41a2829f040e07ec10285c7069e03fc33f84cd19a226f21a2c31d078e23ac1a282f085073ac414183fd874a13321a2c56d05923444758860d060b19fc4de420980b2015c1c380b91e82196a0ffc1e103fe082426642e980ba0a9474a42e582ba2fba108c5651d7905ae48a89af133e0c4c06a8bc282cb1b5416582cd05d1018e3c5806280d71764155820c80c701ac1b9835f00c601b4231849502d6183c813816482d71b6c2ed8a7482cb26e4374883f156a1c2c4dd406b80c601b42348463063a0bc417780b7036201a42b783e102ca16ec36b406980d201aa0b2c06300da11a454e831d1b0e118c2b783e1008a05ac20b84cd1d26194451380bd99f626f2036c31d19023b841a24063863a1b5436982cb059a018c42181650f1601b41fb84691b0a05a405e82e708bd01b63c5806302ca0c7454e86510556133c05e82e70de5018e036878b0baa11a41fe85d90ca2376445c80630b7202f40228a3680db17542ec82cd05961b4c36a821100b6118c26780bd05ce01143c58651041607247f4806b80da01ac266420b8baa1764328831d0b7e16dc105829f1bb508462ea85d9059a0b24165831d1dc208443288c110caa0b940b482a5017a011451b85bf0b72072418284e717d61132273cea507910c1636986d5000e1134635872484233b842ed82cd05961b4c18e8063017e02f402e8045054a28dc0e581e10b7e00ec44c81c9088613345a584c709de0ad40b683c7073626e4374883d141e268448a80d50609059603182e705961b4c05f880b017a02dc2b6831d1086117c0b2821088bf11a4108c05d008a2cb20b2c6d30ada1f7c02d84631bb60f842e180450421018e2b6845f092a1b4c3ef80631d7e059224acebf11bd059618e8ceb1fde237c32d866d1bb5018e22f831d0ada18e440580630c7e2ccc17b8eb511d6038c16682e50312133c1eb8a030b961a040fd8c7302ca04e40aa83c688bf104c2ea85d9063a33ac75f865a84a719b42b686350d82117c302416782ce0aac4bc41678bb219b44f286bf0d8a183c31886330f2a125425189c913ce094c26681670c6e19b42b6860d014226f20b3c5d90cda1b1425186bf0c1e1e5424a8631139218cc4f38253099a18dc620856d0b6a059c27385c70dc63bba0b3c16703be16b22dac66d0bb2) (ReplayFast.packedGroup 6 0x22e36c84750e4e1a1c0ca408192de25a447f891b0606259202acbbd11ae01a2028c3d10cee0f2a00ac963133e2454498894b062a02a45c0400f800e004c4f2808b002618e46418081001e0154843804500c2001c307801500d2045405a8509099e132c29f8597043e0d7c028830714da31f2028c80313cd005631e808b1ed60f9c26680150c72320c009800f210e0184003860f00a2062c05040518ace014436b40a1808a028459580b30669028605089e681670a7c77340158102022c02a80150026003c0038567016601a437286a88167001c3728bbc8117004c00389e50116004c00780610c72020431d85670c1e001c4b189e70dd220fc55a8e4d12f2252c1888931037a3fbc2ce8fd5204d022e00a8007133e26bc30786310c72320c09180070102004c007808b13c2279425486ed107e211441e8a9b156a2f0458a8acd12c6279c1e089d300a6346c2c8874f0fea1f4c0628e0f0a36052426d8d6d016503166848277082202ce2d382f88117001c318808b13c1005664190030a3a0054284844701330454034408b8116003c00389d28117001c4cf860f0c72001c040801312c6279c46a89e50782228c37582bf107e21140458ab514760e7c1ce85910eb2198c136846f0b5d022e17e87ad10923e2a028c0150026001c00786e4802b004c00780610c7a02040038c830c7618c42b3851d1ed614242e6812d1b1a005427b8ef4802b005c52f85390b0e066448a89e5133e39ec6448c8b107e2b945c8894a801f18e400380130c1e159c00a8051088a17f42fd808b001e078c04c86e30d5207f42e389e70b26065c4f280a199123cf44014099801e078c00b83df0da6065c2c983488117014431e80a080a300542b3808b1ed60142045c22b0a09005631e80811906159c00a90871ed601540348115016a143428484cf1b1a02840b786f518ce1b4c04c4055888e0fdc3df4015802618f40408c830ace00540348d45088e20bc28c851d204e14340f48683020e04c40968055113205bc2e44055810218f42b384470a0a3ac40038c830c7610141eb8055153a279413c80b302021b4c5d5816b1b3a022a059c59305ee190c0b5831f011725a458e896680ab020431e8567088e141475880070c720acc4f28e7b04f2085c5d586ed107e1ebc81640158c7a3dac64181150a12004c003850d0bf618e431d860f0ace00546ec805513ca001c28e8519022a1bac41f8ab513ce1c2c1af816b02e22af202ac007060e015464489e480ab0b3424e4015822a142429184cd000e147428c80550da60054059809901ca05c46ce823502720d7c4f281dd0a46147428c88030d39005600a841d0b92078465289e5133e26bc64483e309521bb45e1883f01962a6c69a809880ab133400386d70bee07f4166840513ca267c4d78c891639004e31e8c830ace01540098015022a14247b5825d0a3a148c04a86db0ba61bd202ac63d0ace01540348d45088e20bc12e80950db6174c080850480ab320c02a808b018a025405f86b0818b0b2c2b38a5480ab18f431d85670b9a1ac404a86db0ba6015436b408b8c7a320c28685091ed602842fd851d099a022c04a9087018a1ac2045c01703c6022a062cc8302663dac31d8631018a13ec78940818c7a320c08b82d10102032484386b104ba02d46bd820681033aec28c82d11906045c00385670a3a148c28f84cd045a143422385fb059e02045108f5306be2ba44f2894b135e3f0434f80690132032c0728bc30d673bb44cf469f9cba2e6a34ec9ad019603945e18eed13390b4664181170c7a0b442fe850f1906045c31d837d0592398c3c28e3f09990b462b38ded1c590b3e16782d08d271b2438484b50afd1a4678b8f288cef09f477846718622211441e80431476283c58a8c0716c2036436486cb03a6336c625875c8a9f018c012442d8a92153c29582ae87031b74196817511a60e0421646559a2622e46ea86048a7714ec4f041c183823274114464d8db6385a06ec0dd1de5172e19686db0dfd0cbe0ae886281c301c42f180e080e301c401586511a16038603885cb065e0c9407045cb80e216c627d870289430adc69940c780e213ec06343c599ce1612060c6d517b203020c9c5a10b9105964ed80671391031e0388165018e03863588d5b0fb1031e27f832f0f4101c604a8071065e14043d04071812a1b6c0388c13000e25e2038c071018e00ac7ca83c5126a25b44b388ff12ca0fbc4b480a909521284398407180e2025436d84f50a3a384457140c790a20252038c007012a038403880c70bcd01c600b80c10bb61b6c78786450d6e01c42e540e1812a03042ed86db000e01a42d881df0b8e1a4c03780950db6064c27a80e115c5064e04a85db0db6030403485b103250f162d6809486ff1b5416583c4805701941bf80950db6001c063802b0a0229fc37f8b1f065a024a2f3c9db12c60ab415f83b593c227240068f4a83eb14642f341658db62a62015c02b002a0dfc04a86db0e2205942e98565167e1934107865482cb01941bf80950db6001c01580150ce2031c04981650fc21c4438a825f0186409c41886b5076a146480181f48ce30dfc04a80070c9e1c543c5838b1496400c42888aa80570dfc04a80c100561b6c00380c71f6a00ac32ac50d02621c52060c56f0ae201a2015c71100ca0dfc04a86db000e118c01585d30caa)) (q (ReplayFast.packedGroup 6 0x19b4303408b8dbe22fc0e940818ad60a7a02cc02909ea1b7402c8b4509d614a43d88bf280b32fcc36e8ca9010200a46f383d71a760dac02c85b3011502464f389c9129639044f0408b9cae024436b408180521b740a8402980322c444bc401980521b6400c86ff065a0a1a014c019050e0204014852f14fe149c36c82b30a32001c2c989a0810314bc36c801900521bfc53f82b30e4a11d471183bf025d019633289868053006436c802901162b9c193806504f61a2c344819502ee1ca2032c08b0db2006437f832517be0c9c5738081005216d42f4867d0cf61abc0ca84cd0a9a053c25c8065039d022e014801901161a2c34484d3032a16fc266408b805200645ef808b08ea0a2c05a867b0d5e122426640b58db2006437f8bdf0052087c2f4832b090a05da045c6d900321bfc5ef80810052146429681950e461a1c33e821f0bd20cac04580b50a62250205ac21f17da02042da80b51f46031404284a0818b0fbc2cb897c816b006410f8bed0b6a09947ca8d4f0941022e003819b0996131c7538f370859021630787111f29020636c8084805300a436c801915ce0a1a032c303057e168c0694029800e02d44d986d900321bfc1838bdf020e02d406283030b6a001c2a9828700520cac2f480650102022c29981c1026a24844d6840111c104d62a9813506621d5c3a3876714761e640e3891d1152262a0e3c40d16ae28f20e0c93711f6071c48b41078db239ec062c7270e4a0eb40ca40b5816a00645ef85db0b7502d605a8587061200a449a40b5800e24f40f384490db202d40328725032a22fc04940b583ce0c0c22485b50032001c3da89bb136e3b6c4da40b382da1332040c3a9075613340ca801909463fb475740198102127400c83a9032a0eac0e040198db213d427d8501055a12741cd80b30102112408387e1018a02d400c40c58102041c13d80b3093a1b6432685d30aca0c847ce8863065e031445a41c195d61332083c081020e13ec28080070a6e1702083c08109ea13ec280864d0aca0702062cb43055d020627a8007134202cc24e839b09ea13ec15685010db2001c06280810f4e1f9c1d78abb020d0ebe15683af123a23e45da8926875f0c0c15f80071aae0c3c4834081800e26cc06280b3060612741cd84f509f60ab428086d9000e02041d7897e81030afc3d9855b0ac224343f780d50f5a0bfc040830f157624a21d7c40d09ea13ec1568501000e0ebc24e80c509ea13ec15685010a5e0e6c36c80070fde1eb4083c907010320b404084e71269031627a80b3060613ec1568501018a26044df8909081a0afc5ab87e7099214bc4b640c5800e26cc27a84fb055a02cc1818553057e1ecc00384f509f614041568107018a146436c880d12fe2de45dc44d987de10345dc84290d3615fa083c7e701660c0c27a84fb055a001c15f8107099102ce0f384f509f60ab428080070166204c3b389a1136625fc20683af87f6136a059c49d075e0eb426686d9032a1c9433d83a70166079c27a8fc8893b13d4280808b093a13640f384b90b2f11d428c8593800e073c4db83fb136a3ab44bf458786120c3c47d41c1800e1be40e089230a6f21444b541c18db2001c0f681c103da170227ccc9f0451136627c84d90606127404584f509f60ab428080070a6e1584732880d168225fa2b0c985176a243229bc7e71cca26d2298c9430ab635aa27cc4d3039d136600389b70116001c4da8ab9000e26cc24e84f509f6140426c44f1920e02a44c844d98ab60ab436c800709b213c43b287670c0623e45da891c89e30afc18144d98ab6168c18182ad03aa0afc3b287570ece28ec06285190e5619747c044b98f7612e2269c8d10973065423a449d89ea15820f3c64b03ce0652249c6dd09e22b9a246c00713690b8e29b82e2890f19f42f586be876f1b8c1db441b8a5a106a240c0d519e111be24684870a0d115e2928529099910c62d08ae90b91102e35f8c330d2d084e2d089e9042510063828401000e102a20dc3ab1e05084e2d084cd05461afa0c6c2c1042501ae0d8806a81bb1b8c7aa84e501be03740c640398832106c3718038883b351c71a805c880b0aa402e43e7832a1caa1efc2bf06223a42108c6db04210ede277841b09c9065e0b685c2809b013422e8455032e303c3a543b387de1b2447b8b55034e06a40d08cab0e921d3422e8457098610c4054804087271ba455b8c7887230adc186836d189227d21c6c5d91bfd0d260ba853083ff13ec3da416b95de01a20a8c4fb15ce379c0ff815108ca05aa181c955000e258a17cc4950dad033e067809f05a313043f180ec859b14042e542b38bba1bea14fc56900d1099636c838c846b13ec263871507661c4210fc6d909f107760d081dd1acd07a631281a51995029e28980a7100d078e376883f156a14446468aa483bb1b2436684b883a70654394419799aa16042bf81a1072505c632f823682df05b42a540b189fa132c66f80b082d70abc240852509c904ce06c849280030004132412d8d96074a062c4d30189047e2a983b681ef001c07b410b800e042a050c2cb014102de0038c9280d302dc0344113822601a208cc11900d102b60568068816302c403440af815e01a208ac11f00d102460488068820f14bc4b540c59fae13645a788f0816b23fc187891a81671b6404583af075a0e42050c1b7032d) (q (ReplayFast.packedGroup 6 0xd9415c86991c9a1c34307845d050e01f42f8861f0802042c0c38a8105be0d8c39e804f103e05fc0e088bd0572264425b80a3038f17cc3d941c18c3e117412b84b7132105fe55a8e4d0c1e0a1c03e85f10802042c0bf818785aa0c1c64482ab0bbe2b2c35f867d099a0eac564417f956a3934259861f06ca1c3422e83c115ca0ae4540907e8217018424b40c78a7a2c8a04ec7270e4a0ea40ca407d800e01f44da800700c21ebc5728365057219bc04a80c70116419c1f3809d0a560944151830714fa14f424382df098e0ca427840c787360ea410c8195042e37c4392409d8cde419c1f38f710b7101f60308ae506ca0b5403e819917c2027418689d680fb01f41d583a9099a065456584a3040101f6063878320ce1cac33d8425021601f42cd410b82da21a2063cae506ca0ae4293852b032a19f412882a30a7a15041e7830705be026c063859f09a2154415687b2818f001c3d78365057229f404a89b4813b159c33786071112177c6ff40958c12181410b86d117320cf203ac2491e0a05fa030c15100c22ad4003800b00ea0254085809d119a272204ec0070016031c36d83530bb619b4657846f1e7233ec1a08447089d0256003800b00ea176c36d8ae506ca0ae404e81c080eb0184003833b012a027403a84c6813b01844e48ae5156a233427f8915030e002a030c06102a2027427d8094830f0c2c5388199030e25e204ec151000e1b6c04e800a80c321640e385d300c225aa0e3c1c703fe006400541ff8656314a0e3c6d90016178442c41c18e02132c1838c16816b15b405a41b580be04320c3cd190bc60cac15584ff0de505fe2bd817e82ef001c45e413588b6116438740cf80160c941204061800e0184067800a82433a5c26640d399c21332067c5e100c103260058931062e279204bc3111261024e2e8806080b30b143a340338efe06b2014c2cf0dad00560da805c801724c44c6801513c200a40ff89d300662c4c48a800b092625e2019c98d126200544f0802903fe274c023894b00b226bc0198915012625e2019c9e103fe274c4d7840d069e17744e481a7007e00cc3e28a8480b324c44a5801513c200a41a785dd1392069c0ff89d309f6263436e86ff060e016448a84c7007e0f8c0ea874480b300a436e87c112f100a600a89e100521ed4138402984e224c44c68501122a00fc27a82ad135e267c00a89e10db6175c13d894b115602a418a85650452328c1f180d505a100564c680151392016427d8a7f13a600a4498800b122a2c4c10f409389f626341c08092801726bc04b86c90d9a002a049c4fb0f822b9c48a84e3129500a600a89c900b213ec53f802912f2151426382dd0f62363202cc0151392024c27a8058812725e4156898d0126245434c802b002a27242b38931012e274c36d85d314ea08a427c8ca305023f542824097935e035420681d516ae36043f786cb0f5a071a049c0151392140402cca7f04e1005634c802b002a0a244f34015931a24c4310857911ea228c46a8093060601644cf800d002a26bc1568b4d0a26144404b8915007e0afc1878d33019e155c2ac872f142a1d341b383c4812f01644de8095059a25e200ac0291792005202cc6990c421c142bc8059135e1f6404b83e30af200ac4c686d10db619542ff89d2812f25e427d8093060624c457388b08127024c3ec80968127025c1f186990056263431087050af201644d78071012603244e98e75081a0e5440040c98056093436d856d0caa1b5c340834d068e13346918978812700ac2bc8059135e01c468983e3131a287c32e8e7d13a615b4340860b099a11a432d825912f202460b685aa80e30f8c2bc898d045a287c32e86831f7900ce1f187d8805700cc4a5802b10aa203c3ee89db13c201c44d78091133e26340c38b4113a60844049809d957625e2049c5d30aca26bc4a5822912f2328c39f83e3056102464c684fb00e226bc019894b0056215440789db13c22d044e986db12f21f0437f8a7f10a202744e4407180e2276c01588550122203c02c897909ea1b7455d8a7f019224c2038c033005621544de894b012a26340c385d3156500ce0158855100a024c019817713ce25e462e8135001900ce04889db005621544078093006624c44bc80d314e900ce04980710382276c0158855101e278427a85ad0065024e0158855101e276c4f086db0dba00ce4e989af16822632015c02b133e13ec09080330ca208d44bc8093094d08d609080330ca200ac4cf84fb12962164049cd0b137900ce090802b133e099411a87d90066024a132c02b133e1f6438a871108d20e3a090c02b133e13ec090821f9296216452c89bc824300ac4cf84fb02422b9c4bc41c1864a314a090c02b133e048427d86d31df225e41c281bf160d034e2e980c996b6274a015c02b0e0a12cc4de809501921b6c4bc8d9914ea36bc2e985e6812300644bc81c10032276c06986db012219744468a7512960adc15686db076a159464b8abb0b8e328c27c81e780e63ec2015c9bd000e00ac4f3407180e226f20e9c06905e1073e2dd8930838f1da44d741c181222aca0cdc56f0ae201a20bbc02b1379024606985d30122054600c89bc826b13ec57340d38a76041c00380d2820f20244e940d39366197c4da409180561944685800700e224c401580c9001a0c0c2f38bc9012103161f78c56816b) (ReplayFast.packedGroup 6 0x54440189b8869b34b456e41af894612947978ee110f6053c0b98ae9035d0d1e18d8cc0860b06f42258d711d7a167423484951fde0fdc6fe83d907ae023c0228361042a14343c588cf05560c1432b429985323caa1a0c12b04790cfe15186ad07cd0cf6369809c86630adc139432f85563a52196c94301522432195c48f0fad0c9e26684a30a4a338a140c1a70415046608c8356831f0a040c742cb8596384a192c0a3015603da191c31f072d0c864e489db1b26278218bc317064107ae0f58c1b0ce6181a190c1a715410c560a88ca68617158c4d940918d86128c25280910999006600c800a861309340a942fb986a092216ec3dd082a2f5a168c2c91ba501462a18050859b13841fc806c858f0b2c52342b386463c92158c06909950a9e2748ef71a95095602b864704aa288a14fc0bf01023f1402e429b892a299214cc5690ad602ba007c1b1001d0a461be8e628513091c143c12b038d09fe200870884f72d7c27441b7836e358a096c6cb107a283c1888043025a312c0ce41bb844a017207bc1bb02a5038607b80e080e303dc1e0807084e303dc1e083b2809b03dc1e0804c80cb03dc1e0806484df03dc1e0867083470f0407b81a284cf03dc1e0826684cb0f0407b8434808703dc1e0804284c70f0407b882482670f0407b813284bb03dc1e08d94827f0f0409f41ab878206aa0ecc0f70782076212dc0f707821c4a12cc0f707821ff212bc3c10b21093607b893284930f0439a424181ee0b1a11ec3c10a2d08d61e0836e80f703dc03d40db878203dc06d422f878203dc25e4229878203dc7a1421f81ee36a210dc0f70782285210cc0f70782284a096c0f70259084607b84aa83ff03dc65541c7878233ba0e0c0f70e6d06ee07b872e836b03dc1e089f6833b03dc1e0875c830f0f0407b8758830b0f0439c418387821d520bec3c10ea105de1e0874e82a70f043a6414381ee0f043af4135878228e208dc00b0dc9044e13c824c821b308413c83c681070f4412c8082821714941db40f5837a0c7415585df0f3e085410680fb1e820a6c02280f50ec503ee18e85df037a0aac10a879f070e288c2b48f2b015e011207bc17711a903861608e2a819f08bc1138119021e10f402e40c98b3a0f5c52f402f8a22323a00ec3c1003a00bc3ad40b58cbe09b204ac11300b9024e27e8eed01763be2044c4a50b7206542a5407d8bbe2bc203ac631016901c63508299052101860008d2480bf1254036402b88861b0a009c31f1b71003e18e8b088017002c6bc800b0026176c37e800f04fd004e138800f937a13ec005800f1392178402f801300560acc06785b080bf002c02f84fb030e096c159802a80bf06cc0dd825c801f1f6427d800b0af203846898f6b083e33ec80184cd135e01c43078da501ed000e843865280030d9415c8ae500fa000c06482df013600045638cc50d662452000cae506ca0ae403e800301920b7c04d806113ca24c410d89c9012a278408d8199156a26f40008135001e1c3c2888455133e132c4c684fd1e461bba007c61d030a276a000c07d15ca01844f280031262086c4e4809513c226f404983650572032416f809b0236067465688d5004206641e08ab50e9a003c387860f0002267c26584ef0b3626bc2a88152800300843aa881d0e9a067465580a30f6600040d1400f82360084572807d00c227940018931195a0f0439c87730eaa1e443a6821b139202544f089bd0126017c1b282b901920b7c0ce88d50f5e33bc65580a30f66068c0c1855d13b63a7c4e9800f021a04ec109405f80fa25e2001c10b03da046c01083c10f5e2ad41b282b91c9a1c34124845d0e7201d43b987b30112017c001817d01f5042e03e806113ca2b9455a836505aa1c347e083628113046c3d7821902fa017e08d8ab51c9a09241b2870d08ba0f0401087550f221d443be87390ee61ebc15c81ad16ba3a7c044810d00be050c08541858c62061a0c1c01f0a2212dc0e38750823701f4030818313c9025608d84b3156a0d943868e4d08ba11dc1e08ae5030a060c0108095062e41fa04ac18503062ad4726862106ca1c3423b8c450f5e02520c3c5671bbd061603081848237018408d818580fa279208dc07d0236267a04ac185024a2cd404a817d10d61e3a0c2c021156a393431083650e1a117423b8c4507821ebc15c87390eaa01d43b9877f0f221ecc0d680950112061208dc18300422ad4726862106ca1c3422e8477188a0f043d78ae5057231e42c887550ee21e343bf809502360b7c18b81ad000606160be906e82372ad463c83650e1a39343d782b9096e028c3d9810d0286046a0c1c36500fa2b9416a8fc117c1046e10c8f85036a060a03ec00700fa25aa085c23d043102561b282b9067e2cd4137823c80fb001c0308037137101ce293811b0215013e36f867f013900de03e8007061a01cc0ca8095006e042c02789b682ff1a14266410b8dc233dc5a584cc809f2b9415c8a81156a11dc1e083650e1a393422e8363009e1fcc16f8a71000e22f428a89a11366028c2bb855d034601d204ac10b091901ce0858007136a0ea4131807315ca0ae41868a81000e0f043438c5502361de40c285190da202544d982a71341025603e80070f5e2ad41b282b91c9a183c04a8a7d1a920bec4cc86211325042e003807d06ca2ad462289b680fb001c1e08ae5156a))))) (q (q (q (ReplayFast.packedGroup 6 0x13c49e871b06be0de44aa808905720d244838b51107e21145728a3b05be2ab404d84f11b1a2682044c03713761c6c1bc8f7b00120a2c0678095077602247fd40cf806e26ec1de871a816b013c49e815113720c340488037137605444dc89b1009e24f438d8f7b06be0de425289551bba32dc49140958f4a3dea048c03706c501f6155807c806f00dc4da8009012226cc33a89bc8123027c0a889b90dd6002432e804f127a20fc42280011476255458682e3134100de004866f1379002605a89bb032e02440048037136e033c05a89bb009e24f441f800112aa26f439583e704a215045024091801200dc4db80cf0122194c0b983cd067e26f2048c0b5137626c44bf8091022626d2048c04f127a02d44dd8009006e26dc4d88197107e00044aa88450f12033c04f8109160a025411682270946129404884cd00ba0a3c15586bb021e248c1ab81a703e6063c36981d5061502565828b251362054435e86c3051e0aac49185eb034e07cc2b681cb0c0a02541ab86d3059e0f742e74109809e24f40048037136e02d44dd897f032e20fc55a80cf1ad22b84443860f0f2a1c2c3848173079a0aac49181a70f6e332c14340cf816a26ec01b89b7009e24f406784a51d9e0c52067c35f019e183c05a89bb013e0d3a067c037136e002436182a307ce26f205ac0b5019e00dc4db800902a226e4027893d0e36183c3198a8b136a05cc2aa83cb079a0c1c1558db71245033e01b89b702a226e4027893d06be0de41c58955094a192436182ab1aaa248a045c04f072d00de01b89b5001205444dc89bd15b2022c4d0836b136500de01b8413137500de4de8171001205444dc804f127a0f9c29081970ea620fc01b8954812b08b411380cf099a10e4084809482e326d43098009009e26f419e8197107e2ad440b8c4511820d7c41583551366085c0b84197813e09b2004c1511372013c49e830d001226f2096c3a307f902d632789b080130e9c1d583a912aa133405a8009093e0e2c38a400987520654004854a816b05444dc804f127a26ec01b883f04d9013e05a89b7075a027c0a889b9137a04b4491804f13660754375883f108a20f455a8a3b141e2c5410082390a32149c0ca89a10cfa0a8c0cb8013120e0fec62342398e56419c32e8f81136908061cd83a70471013e05a89b7137a19d420d8205009e0a8c0ca820107cd013e05a89b7137a106c102804f136a19d41d686c50ba225fc4d881138aaa044a102c4a3094a1334770878307520a8c7db412d937a04b405a89b7137a25fc15583ad013e05444dc85a301ea1bac4d8883f0aa62ad4089866f05de065c25182050589044e0a889b9013e1bac41f8ae113622d9455a8887136a100413f8b5d0226019a177c15113720eb404f80b5136e26f4375883f156a168c07a89b10aa60c74155866f067a1b0c0cb8b3105dd0b16155884c832f0d7c770879b0e15044e5aa8288816b26f408989b5016a0b341c289a10dbe0dbc4d940b5822626d405a855b025b02744d94027804e01e204ec6df117e2d2c096809c816b0eb408989b5032e26c40a889b9013e221c05a89b30dbe159436b86df067a22fc5a5812d8d12133205ac6130dd602d432f883f108a2e7438e8ab5178228ec22a870b1a361a84334812b0491044e0cb89b10d3204b40898954832f05444dc83ad013e0b54375883f15c20b144da804f13662b442a981511372027c375883f156a2b84310888710821c2c6748247032e0a1a162c1511372027c375883f156a2b8441e8887188a364c2aa806717ba04ac1238ce9038e054c1c4823507d20b1412043ad8f1626ea04fc397013e26440a889b906263f74483439595820ac2174c17509fa35345cf8ee110f6011a04fc397060e05444dc8313062225ac483892302ea027c4db887b1dc202244de409f82a226e44bf86e9107e2b8417489b107de188404f858485d31a640a889b912d60c4c48383970622248c1838705037a0a641ca89b3153a009410484691dc20ba21cac3ad02a226e41898907072e25ac374883f156a014c4aa8d1b108a28ec5e0831112460c1c44389bd025a26d41ca86690c26197c28982490d410eb61cb83af075a26c457f896a875b05444dc83ad072e0ebc0a889b912d625fc0ba837310f61ba44db883f0c42027c5708cca875f05444dc831112450eb61898906872f05444dc830d12790c564aa8001107e0c521cacbad0e1a26dc1af838f855636e2171c2e31379061e068818687132ad45708621110e2eb42aa8ce90f661a4c14342db99d20a1a166c6e10709049e093823484db0544679419782a226e4375883f12fe027e310815113722b8455a86931536066444383eb0e160fbc43c8b5506be091c590809b05b615642ab893d0356086c17b809f12d60c7c483417f907a2c544228bc119b6383c604826c825b001c0a889b9110e01cc290804f13421b4c10e82bf02fe073c1888ff50dd60e7c30d80430cc604b20bfc00702a226e418e84e1037a0b3417983e313220ab482a4113874e2bfc1b982d1045a044c1f3819702fd0e160038955074e2b644d0808b043a14841c0c9b506df001c0a889b906d70e244bf43638c9e26ea17fc0d905fe052c5e143618b4214d2119c10104650c1618e8304829f0aac1e4887b1bfe053c2d04055892a01521a9c6df0a690b8e370864117fe13341718d96869f) (ReplayFast.packedGroup 6 0xf82209c26d06d636f480040c386a6193c061438b927212a449d425f8aaa0adc4f840c38186104c1a940c384be0ae40618434854f1b8c08584ef054d097e3c5835281870d4c61b84130e22193c38a825f01860e2c1bf8ebe84c7312c13142f38ada0dbc36b42d98cda1b8c29a4023892a02bc179402195c200843478a9b0aaa07740ff87b3057a097426082d91eb5008630c8444803f008c00f80211c0221c20cac19510e111265668882888f18643478cc503fe054a222c68f02a511064cb8555132510fe4b3897112da25a438f8934887b0ce4272443b95c22a6c3d98f5914d510e624c845d0d4d10de2a984d884b70cfc26640118022096a21ac00d06410aee3c68152809f0aec02743798dc634a4274841906f22d7a216c32b0012105620a811d088510962678d1300110d4e0038978826f34541364131826e04c41a984ce858f1b8c1634353801232d41b542af86a60aba20fc14b1c39107624a8ed900d1074e36a85750ae6074a17bc60106fe0bda0abc00904da055c5ea441b86e60f14670812d099a04745694415822e104426f809c875705d427b83aa88230ccc2b98604881f15c45e343fd86562f5a1adc6d50ae602741ad43a7878a0cac75b800904da055c1fe427b866e04b2133cc2704ce16ba106c565074e209c13641b38366077c106415b89ee115c0ad86e304f50d2e2b3817507b204b420783750695103e0ba840d06563b3c056805c881b410c266833f04d9057e08e815e881733842b6808b0c0a0cdc199832b025a133476780ce878b15b434083c484c31814130832b00b90e9e1cb83a6835715fc2c28559048e06aa1fec4cd1daa0b4a103c09b0d4502b608b8207027202b41fdc33300110f9e003894a822304441b542b9800e0ae21eec33704d90f6e02e811706d50f6619b82af867a09b2097c547055e11fc097860887af0dd41bb8ef882b713dc0ad43c7865609b21e2c3370c09041e08389e0878304b41ab43bf83821f521d3c3a704fb02741b5424184fa0a2c35f405980b209021dec56f08320f821ddc33f067a13321dbc4a309161072187c5d1042507de01f830f03ed0ed67ea868c8767128c19e854a875f13341d6c11d067e0daa1d5c3390a910ea650284cc870b3b842528ce286b3044412842a18a320daa080c2cf099a1a540808384851f17542b2867903c20a842e486c1051e1662142c5df0d8e102c35f828b050a0d641aa81170daa2d0c18a43a78ad630021cbc56907ee16621c4c09d0c5d0e1604e835c870310cc136437f84da408400443798ae22ce21b0c55b0cce2a1a114c2291fe9043e5748360809b1b240874049809201320a7c5d9029d0b7620c82dc84df1034137436f8da60dfa0fec1fd0d210b9e37182e680af015c28540098a1a00221b5c50900110d8e81f800881330264004435388820022088c1110011045e08b8008823b0474004434f8876002219fc52300110cf628f8008867314740044337888a002219ac43700110cce2238008865710fc00443258ade1b8c00b841908cd043e365810e809b1164026414f863a053a16ec57305b9070e24a81c2818f120c063431b8dc616a218ac5df08f903c618d80f08617007c19241a38042068a0c8c31d03210976011825c835700840d542e9863e0ba2177c5650a9d0b9e2b78f1485c71b5422642df88c20f6a16bc56d0fbd0b4e2b68504859b19d41a940a18ad60282162c6e30c89059e0038166804b159401242b99f82002a0cac76d03290a3e1eb8f5684db141c00442518a1e00220e1c05d08e23f4c46f81c2803300642c54239803216220b3c01902cd085e00c8c4e8403006419941ef80322e5a0cbc0190671065600c889a82e3006419a415580320cda0a8c0190a0504ee00c85e4826b00642f74133803217aa08fc1b1207904661678356822b3394004411386561712087c5570ab2096a084c0191dba25d2071c01913c627644e389df133a0fc46c940e1813604e2067c2cf023102360f7808c816f001c00540b581c205f2003c0070011027e3e58008813b0454004409586fa038a005c00b13c902466f78154811715d471c40898d9215f43ed40738ad216da027c2bd038100de371856d073604b461482e6806b0dcc16482f505e20c740e1401b8c3e091c401400992d6013c49e815113720c3401a89b702a226e401b89b3137a002432e804f127a221c375883f108a28ec04489b1016e3d1c576801b136a01cc31f89a10276103c20882b7026a12c43d9401b8dd620fc5708d17108a28ec5e08817176e18446c985f50d42047c6da87970035022600489bd009e24f40a889b9006a26dc01b89b30dd620fc32789bb00020b344d080890d0a1a1c266813b110e19744228a3b184e0adc207883d162a283c5e08ae5156a11dc1c8897f155a1c5c20686c909ae04cc12d86271c1d02264de8037136600d41c089b6806f02744de4035801205444dc804f127a221c01b860f0d56022c4dd809f011202442a58e3502da1e5432985a10dd626d44d88bed10062dcc4d9883f006a27cc169828705ae12d44374091801226f433e819481171aac356864915160e2c0b983cd1562152a044c09f006e183c0a88b9d137100de4bf804f127a02444d880891246069c0a880371376022c4dc871b06be0de465989548113024401b89bb011626c405a89b30aa605444dc80090cba)) (q (ReplayFast.packedGroup 6 0xc2002c007000a2722099c021026604de13d8008826704cc0108ecf06ae0fec16741338c6a10b2088c02106ae398c0968457066e0942045c4d5180900160038077000a12cc017808b12961bac41f8ae11606274c4f085530dd620fc55a8d6915c2188442082db0e1503de19c836f04da08b41d18333065600c616780308117022c4bc40e98722071a045c02f011601dc00282ab01d204444a5898d011a26bc377883f108a000451d896317720eb4010865d01ed0486316870b048e1602088c0e901160aac017807712821bac41f800112b20eb4010844301ef0dac0048e87067a0cac09040e9805e100403b8bed000a12cc0748b9d0dd620fc5708ab5160629a467482890e1503a60178077000a12cc447894113961bac09f883e811b13bc19c8d2f0825022e4a5808b005e01dc4bc86eb107e2b844e98931034e2b444f08b950c1e00040468962803f110c35e86bf0946007a046c133075a1054221836b0d7e0cf400f408b805e01dc00284b3129610045f686eb176220fc436813f125101de00380c30b4600144a5808b13ce272431088410dd620fc422883d15c22ad40008bc1141e11dc385836d00ee115422c87b719d2350435385850d9609ac04682950f260bf43c087b9028e0e8203bc0c313ce1bac41f8ab508ee20f4507884517822b9457084b3114604fc31085a302a601dc15b80e905f61a82074c1831046312c1248c2f0cd501de45181a7181e2ec41f186cb043e0c5c0a28076819f030c4c5408b8186228c4e489e113ce252c00284b30dd620fc5708ab5000204fc6b4896313b6022c0b3860f12621c2c0678b9c81a70f1406940e1867213bc09b40cf8f6e0a1a045c66d078a1044670808b04b609f205bc3330c1902ae2058ce103f60cfc1ee40a3819e133203bc2071229012e19f8110809305cc0534037825616046748247038d007e15184cc800b001c005801f132624e40028999061a030c4ce893912ce188443f88410dd620fc5708ab5000235a4385895106da1a9448f87b7038d007e00389c90572252c00f802f8186279a00fc6ed107e2a6c5728ab51ad200bc570801f006d00be36586c90ab2155c017830b01120b82002c0b7000a117a020c36d19da27d2002c007000a2722010c1170f2a1052002c699000a252c02480410dd2154c41f8ae11606008415c81dc8083223c4c183ef0dd2010441f86c90ab2155c5708a9b156a16347ae8d69061501260618699113e262c1f889d10aa601063748b77107e21140d381a103522b8454d843b0f921b3413881ff00961d243e8822f10fa04ac6e68040806f1bbc41f81dd00431ba441f8ab51ad22b841c98c2d02a607fc43782bd04ba239447b4005800e002c003899f12960ae40108005006e13dc05186ef107e0124000807712960ae400280370042028c377883f00922b9454d8ae1001a263449881a7181e29ac66787071add01260618ae515362b844e3898b07e2077402440a38dc619b42ec82d7081e056a024c0c3125e282454f8c0f14d6333c5378d6f08ba092c1854037939200dc4a582b9032a1bb441f883d15362ad45078b151ad231e44d782ad005e0adc2bb803985fe013201bc0c312960ae400280e9135a271c7f982b713160fc43768aa5107e21145708a9b15ca359c3d987c90982155c05580a300920c2c0d48d6f04961612010c0210572001401b84f701ee100401c8dc300ef03844ab4039800a008415c803701ee13dc371803900ed03de06180f713b100e62ec80dd00720ce427440f78186271c44f84f7088e2584070c33906f100de4e480370042001403b840110060d7c197843e80ef1004377883f15c207142c18810806f030c01089ad00ee15da010c6e9107e2b840704005800e02dc06182b91296001443f89931206267415b897b0dda20fc5708ab515ca00046b480a512a2259c352891f07fe1edc0a28a7b14de03da002c0c312960ae400280210cda07244e389090dce37344b6836512ae00dc601833903c709b4199827c83930014010866d0ada252c15c86e30392078c376883f000223f447f840b0052391410cc3330779078e2b686e301520ae40ca86ed107e2a6c55a8ae51ad231e46c786d7056a2e4404489f1095a07fc10c81530a22130a0e4c0c30cda1b8c489898b0b4a24bc2ec82d7081e32bc16284571e020d8c1b540219392252c15c81c9080206543768803107e0db45708a9b00420cb20e4c0c3113e276448980a913160d0437640e1926e030c49f89490802185c5aa4005800a002a053c3770391001606182b90b460014336894b014e264c481899d131e0adc3768967107e20f40008a0f12a220b4352840b0736055448f86350f2a238c18b8ecf02e60382053c9c91296168c00282b9122a059c49886f114820a02002c005057227244ed82ad04bd001606182b9129221c449f8617128624e447d893b0716100406a81e3014e200c3768b6f07a620fc15f82c305822b8440b823516aa08fc00285f881870f3406180b6888f1554377883f15c22b940ee844719210f365308352868320fc5708a9b15ca18643478bcf0682290a0e4c12d0799030e00380c283170c8c7ba818b03910c661fb8098839b0c646a140f7839a03da1b7c45707b904d636b813506dd0bce371813505e5066e0cd8a1c87bb0f741b5811d09990cb64e08985065a21e2222c33305ba) (ReplayFast.packedGroup 6 0x1f2419c83ab131a003448a804516ee00ac02189308057000415581af02de00aa021c19f114a0efc61d40418aa61bac41f8ae1185a0102015c60f00561002020c6eb107e2b842a98ab5024220f45ce870b1cea0da414383e902a61a4c02c403380020c740e980330da60d14036832b0c0100ce000831d03a60aac36b8aef092a07ac199860106463c6a018c2d50003001c4bc80070002002a00ec5670c760cac1ec840c800b0ce4001805706660cdc096803080070ce41e383da8003001c01782b90006000400e894b13c2245445189310de220fc4238ab515b600144cf80ad07261dd4025898c800b000c4f0894b003a2454378883f156a11dc5728001126201844b18005131a023425988a300523f3c0748b9c803b252c0ba8001000a010c00189e1114626bc49886eb00c220fc422883d12c62a6c55a8ae517821e243e48a0f162a11dc15b8391131a0104156899f003a0fac05682ff036a1fdc1398c3503a2146c019404193c20e440308963114612cc27e80290996131c7e7809b07c62e7457e81c7087211540f8401d808626bc156800313c21bac41e8b15000a11b423c817f025a032c3078fcf01a60cfc0af40019296010400280770baa010c00189e1122a26bc378883f108a20f44238a9b156a2b940008bc10f92283c58a8adb08ee258c1c1898d056e035405287810662072c03e89af055a267c1f5841f08f200740e6407d93c2228c25980291f9e276c5ce81c708aa185422c865d044610a2020c94b000a010c03b800313c20adc3748041107e20f455a8001141e2c5423b8963153626344d788a300fa027c15686a513b60fac008c2ff002101f619485d5016206cc152809280870ae4021894a809f18a4149870b048e31ea021c00500ee013c02186ed108e2b6c41e8a0f107e2b9455a8195067201f42bc86e3000211dc48a898d133e258c0548a4304160adc1c880ad00a60d7c3ba817d004e012c3be80eb035a032c0bc817b09da0bf420c839b013a0462046c62709322e7422c8a82809f252c00286eb107e0004027896280fb000c4f0404f867213dc1bc404b81520d3455f40438672000c1538d8c800b023415c800507cd00ce20381f301ae068a002c0050439007e1998c94800b028c375883d141e007c03e833b000e001449889af114609a415b804301b2050c7fa4005800e028c375883f156a11dc41e8b15141e211451d8ae5003e01f4002857903da26bc451811b0722012c4cf80530aee1574019404b800e26bc19d8e61016226341c1891518fe0a5c0a581428067060c0be877f009e2dbc2af830b035a0b8200fc007003e274a018c375164a09f200fc33900fa001c375883f003e24c402582b71fea0e6c018401f81461bac41f8ab508ee20f4507884514762b9419c807d000e00142bc81ed11460adc1c8804b013e012448a899f0416014c0568183003e00ca025c0070006041c7e7804b13b502ee7e78c6113b502b623b805318f205da03ec3e7000e01f2053c3ad07b21332051c0030a75027e19481750696320c1bb80ac811b001c017401f83ae309c18080d100c9000e15c800700050056294816d09de1522001c00b01c6007c00a83ad000601142d080a3011a17442b280bb099a029c0b880db01fa03b408b809f0262044c3698e6281b7078472a40bb8ba21594251833d01760dac1ea811704aa0172001c3ad0006036c053c5a10aca174426680a7014602340768117013e044c69c86d30b9210c40c7835c81db17442b286530d7e090432c829d04f21b4c0b3835481b7174419e80bb8aca0dac13681170769029e04685d1014e13340f0828f0326194c69c809e814f0cf42e8820d06d6045c32940a3875a17442d080a302e6029a051c5d10b42028c053c6530d7a1afc252840481470ddc1d983a8811b17442b286e31456023419283ad0ba215940878100811b17442b28a2b0dc6378c1d74015811a00ba001c3d509fa000c2658cbb016202ec00a401f803e002a025c55b102e0e042fa401f814e007c071894b12f2267c4e980a313b6012c2ad893101b626bc15686ef108a20f451d8b15171a29dc4c6827704b205245d940db8146276c451899f0d320eac4c689150dda02a401f883f108a211c57287c914762b6c5798b8d06c22afc076813d01b606d40ce84090422013c59e40a38ace18c41ec812d01460eb422140a7805e002c046c07d1295007e00f8978809313bc19c8412803f002c017808d01c6007c375804900fa21c44a0893b126e09bc48b407d8dd620fc0008962809302341d6807d099a0a8c024812d0ca6046c73080b102aa0f3c1e483d71d9e150c29f83f908d60d3c13e407d89460cf471a826d0ca60cd41db401f81c6007c376883f0096258c000894a80970aac03e8ecf050a194c0b983b3014d007e2ef807d0ace007c0258314803f18c400f40fd80ea222465c4011831a0042051c02101fa181c3028261082208b419b83770145096e010825106660cdc16783c0847f09bc4c640e3800e001400540298ada0eb41ec81fb099a04b43a9822d05a60ccc01440c38186038a104c0c3041108be06183f0843f030c7f94207818610820ffc0c30cad07760618f828393030c44f41a98186244a0d3c0c31339068606189de82cf030c1cc415b8186196a0a3c0c3138d05160618650827f030c497403184da0f74199832b045a))) (q (q (ReplayFast.packedGroup 6 0x402a8007002e007c17780330c1e2e74375883f156a1c2c7ee884715b610ac25980a4806700047ee8017003e015417780070dd6211c56d842b107e2ad402584b30aca080c037803300a205345ce870b07f2017411d807c80df000426784cb0b2a0fdc14d4051803e005c0258055000e01bc7e74033800201a4019807319be0a7c17582ed069e01446ac406f8002159410180a306fe01bc02e8333006608940b585bd014101be000829f099d015600b801f00aa01d4033c6ed107a2c5400085d10a7201bc054804700ce26bc15680930ca60e1c0b98087047214643a140938ba215942cc8fd5012501be00080a90ba2159436f806f0599019e05485d10aca0ce419280670126094404c8652812717442b28599013e0c3c19f816d0126124402e40ad80621bac41f8a9b13ea049c26140a9800217442b28025060a06f407d84530ca501be0f2806f040a0f0a03ac01f002e010e00083d51dc2174404f805d017e0b2c02140558ba2027c3368075197228a4669818905b2079c2e44017800e005a026c4cb098e026c1f18c57130224940788908802f013400b84350966013400b803d0dd620fc5708ab500aa0d9c20080bd173a0a1c22c8320809b005c02680a915461004570897112ca25b406289668153013400b84010dda200c41f897115c22ad413f80bd12da017e259805e810f000418f801302ea0a8c15483b3079613340ac833f01fe085c05c8832809b005c02686eb107e2b8403bc00d18b9019e3718325041e1294231854b02da084a026c077009a005c20086ef107e2b8405e8ab510062e7402a812b06ce27244ed89af039e317403383df08b2067c184404d80020ba4026407795ae000400b840104fe1c2c09584f3009a1bac41f8ae100aa27244c681cf13b6245462e80670aaa0afc1f1845907ca1ecc267821b0136021c56e405f8aaa00da02ac401017a09fc385812b12b6255c2aa8ce900ed01360008045002e007c18e85d9055608540cc86ed107e2b840b24039952202f200bc00712f2001c00b86eb107a2c54507883f156a2b8402680550c1e02f438587090256017c4b1836713c227244cf800d135e014c01c405f8002017c00380170dd620fc55a80550c1e1c2c1af870915c202f4259818b014b0c0c1b3807d850e27844c68931011a245202fc0010062001c00b86eb107e2ad402a860f0e121c2c0958ae1003e07b403189e11392267c0068053035501560268007002e1bac41e8b15141e20fc55a8a9b15c2015402c896313c227244cf800d135e346c02986211a3a00e62bf82bf0071015600f8007002e1bac4228bc1107e2ad457084b300aa02a432e89c913c221043108d411c2a02f43858455050d01560008055003d01360008017003e15b4371805f009a000403182f280bf000400f86e3002e15b402f813480c3000418f84f702ea041403e405f8002007c37180170ada017c03082f880ff00042b686e305f10186003844505be100a02fc00100ab0c742b680a31dc2018402f404d9c8a086417c401786a6001c00f8055002e0294056860f0f2a01fc09186ef107e2a6c02c884715b620f458a8a0f156a2b8438589631392267c4c68931122a26bc1b38f5d16aa00fc69b8141009902b60008055003e005c05286ef107e2a6c33680070ada181430384110656093c24a8ee105ea026c00681da814b000400f831d0bb20aac1298ee1014a18dc19780451e6a3a1466981630666070a052c66d0719005e000866d014a02a431a87950c6e3b8405f83d9099e37440b98a1f002e08c4141889c815300042b680a30c0e104412784951fa602fc0dd8068814b000433680630719015602a801e80ff01fc000405580021b8c336856d15de015417382c5066617640c78162814715b402d83a6813f00042b28df681270cfc1ac408b834a08d200fc007003d00f601e86ea80ef00c44ab802b824208d200fc979005e258c45189d3005601dc4f086eb107e211441e8ab51476283c58a8d1b057e007c4cf8d1d00a6095c0bb808b135e0bfc032c06503b1022e03b896313a62784375883f156a00ac00f899f1a3a228c68d805302ee0afc4228a3b1782205c4c6808112620d4411440818672278445189d303da02041e38fcf13b6041c35086690491020600089e11dc23fbc725849506fe10cc19980ba803f00047ee80490236007c0f740778002258c45189d3005603d44988077135e08fc37740779262075415f86991146263402386ed108a20f43c487c91476283c5168e67073a0e7c065807d122a01dc53d407d800205d418f84f7020501de1a380cd007e090c03d826708f611cc217406180020ccc17b4059889221fa02bc3330929010e000804b0086194c01984cf0102015a019c00107f20fdc2ca803280af00042cf84cf053e01a4252834f1ab1012e0008173070e02fc09c84cf05960c62021c0010ca6080c1cb86d50ad6020415884cf0b1e299200fc0010ace2bbc1ec80550846007a020c05b0ace320c1958eb6806712540348fd2805725e401789c9006200ac4e988a3135e258c2a982bf0dd62dbc41f883d0c36267c5708ab50f5e1ecc5078931024212c4257808b03ae09340e0877b0f1e0d0c534806715a2183c200862b13c200cc0a9835f0e1a049474f402b805e25e44e480e113a6267c45189630aa6010437586210c5620fc42289e1110a) (ReplayFast.packedGroup 6 0x1a4000408181820002031c06300010096012800080db01b4000407f87da000203ec427000101e604a800080eb30e40004031806208d2039ceb5000101c6611800080df0dc4000406584020002030cceb000101661be800080af37e4000405595fe0002028c2f50001012e1648000808f0dec000404586e60002020c1bf000100fe0d8800080770c740004039823600de5e28000805725c401885550e1204ac006833b1bae33a40154033806214446e0812b03561a4c0e283e90976022412380b510dd008605e8993088200da009c0010592008400480a706560a42008c001063e0034164837300220bc40db80af02ea0eb4157812d021a1332008c001001a08840098033000e00440d38147027e0c7c1b9817500de1ba406180cf045e20fc4228ae115362f043e480391c7a333a01cc0cf0342069c0f481c9001a00e411e8129164221e410f860f014e13dc19c83c7045a04ba01cc6230932390c21c4011939200040098033001a08844cf86e9107e2b8401180111319008e01c8896802300c454d8ae11eba0fbc55a800d0676008c28980110802232c01d81c480472d1c011401180622a6c5708f5d07de003419d80110c423704665803b811606aa008c00100622a6c5708f5d001a0cec49580110076273420d860f1b82022c665403b87de2b840ea8553150a301444284090435008e00880228067001c01780070002003411086e9107e2b8403b80010026003411086e9108a28ec3e4883f15c21a94019813b007601144d7403b80020c7c1b984f70672000c0dc82a505660d1410a80f309d100ce00083730076106a011c9f5173a092c006833b0c560fbc056401380020034011831f06e6011c0ba8013140a0f2c1d2832700a9008e0008c4d0019007e000837305920442006c0070019005e0008dc11c4e2dca006c979001a015a008c31112550036019801103da008c028800d002e159400f40178062282c020806119fa1ba43108b47107e3704289851115c206ac18981f8801b014401181ed006605d40258017001a00ba00bc033004601440ba804b002e069c11786e9107e2b8401f81dc809700042b280270baa009454e81bd01921b4c025820908d207f46f58190801b00c401986e9107e2b8454d8ab5135e2724156899f131a00344f084bf0c420fac03840178002014401184f700b215942ea801680b300c402881ed0066258c4e4899f001a278431086e91b822d1c41f83690a222b840d5403f86720f1c01f4023802200bc70f803300a2008c374883f108a20f454d8ab51476283c58a805913a6258c4d782ad133e26344f084bf1ada0fac12b8d1b02ee03640324023806600440288073060e008c4b1899f13c23f3c4ed86e91b822d2441f884506d20d9c2888817178228ec0404023800213dc0de829902ea01d402d863b0b3e11941fa82e30a8e008c22b822b023d01d600081bd1dc2392c2298345092a320c02e819105ba420c17283b880e701440f6803312c6267c4c6802f0dd220fc5708ab51a3a137401886e9107e2ad457089cd137e014c1f7862100e306ac6e0405194f20042022c9d31392263421b89e0807f100c10c807e806725e40088097000200cc01f8011060e17641558071008a06bc36286c70b420144031816d02a23532038c001055617641748349071e3b842528c410b42057410b406f862204fa035c00103be01aa01fc03f12f1018618981a8807f00fc02bc0970021015600082e905460eec04385ed042d01460008ee11e5e21ec752828b016500fe01f8e1f002100fe000803300220c1c1748349071e0e1c77084a5042e146419f83b91e221e544e98963135e2634156905913b500ce0008011060e00cc63e84f702ea011c08180df064e0a8c01f83d080830c4c481403f9a9a3b82019c011060e0ce470f8001070a0e3a013c001063a05a200fc0010baa0c12008c007005e001c4bc80070dd620fc55a8010802f03740de80c88023228c375884715b620f458a8a0f108a1e245e0883f00aa00cc020860f0e12007c00b805103fe1c2c1af806f008e015c4b183670256276c498898d133e095c02982bf030a05dc3bb8027007e24540088175067213dc030854701f20942037c0010baa112c725820702ad015e02a89e080a30104307803300aa005c00f8c8300a21bb441f883d15362ad45078b1500b22784025805712c6267c48a82ad135e095c15f8d3702fe0bfc3fa851a80af00040b98387063e020a025c00119060e1c2b285d500760c12020c8a3000201540198017003e0094375883d141e20fc55a80410e121c2c095804b108a2f044b1836713c2211c56d8b150f1224c44c689db133e144412b82bf030a05dc3bb8027007e245402b8011855a00444d7403f807e099407782750cc2061a025c0010082015400b801f004a1bac41e8b15141e21145e0883f156a2a6c01985a30be201444f0805912c624c44cf82ad135e095c15f817f05fe012a020c0551f9e01544f086270c52010202bc0010dc60c6c27b843c8083000400b801f004a1bac41e8a0f108e2b6c41f8ab51536011c019805100b2258c498898d133e26bc68e82bf05fe06143bb80790082120448a40418002007c02889af133e0c7c0ba804101fe032c07382a117850106000809b0172076c1f1814d051a010402e405180020ce4016805704d9012e13180708067)) (q (ReplayFast.packedGroup 5 0x232c2008ae1004600cc0104015801e004c00b856d001a012c00a8dc106be0dbc34181e1045a024c73182e701390056042800c801f0004374883f15c2027c03b4001802a0044006804b001e31f4375883f0002065c4b6807112e1000600a80130022003c63e803d08022e7400b80010099003e00b80150002004c0a2800d001e007e4b680111f2620fc55a8ae108020424015803c801f012c022803b001e01b401a808101160254262834f08d60f84063826c802b003400b856d0026004400a801f18fa1bac41f8ab50e160d7c014800d0022012c0cb8065049e0ec4048860d065601e200fc017001a012c6dd856d00220eb405381fb01ca08b404980b700d20e2200ac56d00ea183c05080ab19c20474004c3dd00122b54195807c8027004c2008dc1002a00447c9883f156a2b840098401005625b200ac011002a007c02f84011b821ba441f8ab504fe04ac57080bd108a1e24006833b004214440188245048e0714484892518f6260202fc011002e10046e086e9107e2ad413f812b15c202f400680450676176401d86a500d61444018823b00de023c08e809d00e616842b788cf0466171c20b8ae90105007e00a86e9107a2c54006801f0131005600b80a30802018c00a86e91b8220fc55a827f009b0034022804b009a026c02884cf049e344c041826d07460eea026c0110dd220fc57080bd00bd005600b806308020034022801109de00540858c7d099a1bac502883f108e05845708adb1b1a013404d890d125203c44c2405f8112017c56f4089802229ca000c00d0dc6012c03a8001012e15bc04e842480c7003402280630111028e099800c802f001c0518017002231f44e486ef107e2b845818ab517da1004006833b173a37040908ce9025600c2051c04912f1027e07b800c80ff007c0064017800e25e400b800d0d4a01245f68401001a0cec3748dc1107e2b8455a8b0304fe144c288807e8093003402480a681330034008804504b61464824407f806204844e44049874608b40414017800e25e40038049007601fc5f6800d0096005c4e44049801a012c022803b001e00d404a804911ae001c08d40498022012203fc07f0c421a64200860f001a001c04c896c80ff001c04f403580fe00d204fc4010c1e003400989730133012c022803b001e01b403f8035013202541fe8def07ba0fcc635401380260032008c007002225e2042c0070096183c0428003044e011c04f40a18c1e034c042409f812215d41ad40018336000204cc1d30001025e1638000812b10740004093823e0002045c395000100d601a80008113053c000408796160002007c00f0001020e168800080d3) (q (ReplayFast.packedGroup 4 0x144ed8011122a1bac4238adb085621143c4883f156a12cc021898d13c2013c0468c45050e2eb2002c00100060014008800d0012065c009801d00b2017408b80168013012c012863b1906016408b80371cc60022002c003001a0004055863b1906005408b81368007000c00786eb108a28ec5e0883f102e2ad4006833b1146274c7e789db13c2041c5ce870b143608dc6308e150256060422882ba80070004006804b003200040068567009600140018047044e0ec424d401982362a5200ac05900960452009c05b0082015a007c979001a1a64375800100aa004c0078045108a28ec3c48011009626344e9893113b600640ea8b8d06c2066400d81f700a201ec04d80d115b9004e000807f00720032007c01112290006003802f000e00044cf80130dd220fc0078ab504fe232c0958ae10046003419d8014802f012c73183bb06d5003e0078011002e0004374883d162a004c00f8049032e00440fa800d00220dac1ee826d011e3384195806102b5007e00b800d0dc6021a007c013001e008400f400f801a005c014800100221ba40078021107a2c540fa81e2805315b4025803f03be27ba010c01300021ba441f8ae100462ad4006833b0d4a0124465827f025600562888031048e0592007c1ed001e00544b680010dd220fc55a827f0026) (ReplayFast.packedGroup 2 0x3800b000e00bc0018001000a00440844005801a004402a8c7c800725e40018001001a012c016800500221bac4238adb085621143c4883f156a2a6c19d8027122a276c4d789310012267c25f806713c231140298031009e2632004c003001a012c00080271262)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449879 : (runProg 6 (evenMask 217) (s2449879,get4 s2449879 0) p2449879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h63 h64 h91 h100 h105 h110 h112 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449879 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R u1 Z7 1),(R u1 Z7 1)⟩,Z986,Z1744,Z2742⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3918,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),(R u71 Z1991 71),Z2844⟩,⟨⟨Z576,(R Z4020 u100 100),Z576,Z576⟩,(R (R u27 Z1346 27) u59 59),(R u112 Z2268 112),(R Z3102 u122 122)⟩,⟨⟨(R u1 Z804 1),(R Z4106 u100 100),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,(R (R Z2563 u52 52) u58 58),Z3498⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3823,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1034,(R Z1796 u100 100),Z2764⟩,⟨⟨Z428,Z3936,Z428,Z428⟩,Z1196,Z2040,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4038,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1414,(R u112 Z2411 112),Z3256⟩,⟨⟨Z854,(R Z4123 u45 45),Z854,Z854⟩,(R (R Z1558 u32 32) u63 63),(R Z2593 u122 122),Z3569⟩⟩,⟨⟨⟨Z162,Z3860,Z162,Z162⟩,(R u6 Z1067 6),Z1889,Z2788⟩,⟨⟨Z468,Z3966,Z468,Z468⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2141 u44 44) u58 58),Z2908⟩,⟨⟨(R u7 Z695 7),Z4057,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),(R u112 Z2470 112),Z3335⟩,⟨⟨Z892,Z4148,Z892,Z892⟩,Z1621,Z2637,Z3651⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3897,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1105,(R u70 Z1938 70),Z2809⟩,⟨⟨(R Z521 u91 91),Z3993,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1293 u58 58),Z2202,(R u121 Z3037 121)⟩,⟨⟨Z739,Z4088,Z739,Z739⟩,Z1486,(R u57 Z2505 57),Z3388⟩,⟨⟨Z931,(R Z4164 u63 63),Z931,Z931⟩,(R Z1687 u105 105),Z2688,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,Z997,Z1749,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z386 1),(R Z3922 u45 45),(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1155 71),(R u71 Z1999 71),Z2849⟩,⟨⟨Z586,Z4025,Z586,Z586⟩,(R u27 Z1377 27),(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),(R Z4110 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,Z2570,Z3512⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3828,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,(R (R Z1820 u44 44) u52 52),Z2768⟩,⟨⟨Z437,Z3942,Z437,Z437⟩,Z1204,(R u57 Z2067 57),Z2886⟩,⟨⟨(R u6 Z651 6),Z4043,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,(R u112 Z2415 112),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z863,Z4128,Z863,Z863⟩,Z1569,(R (R Z2615 u52 52) u59 59),Z3577⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3864,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u6 Z1076 6),(R Z1900 u69 69),Z2793⟩,⟨⟨Z473,Z3970,Z473,Z473⟩,(R u121 Z1249 121),(R (R Z2165 u105 105) u110 110),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z704 7),Z4061,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1460,(R (R u112 (R Z2484 u110 110) 112) u128 128),Z3351⟩,⟨⟨Z897,(R Z4152 u63 63),Z897,Z897⟩,(R Z1635 u128 128),Z2643,Z3656⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3903,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1118 7),(R u70 Z1950 70),Z2819⟩,⟨⟨Z527,(R Z3998 u45 45),Z527,Z527⟩,Z1307,(R Z2219 u105 105),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z771,(R Z4092 u32 32),Z771,Z771⟩,Z1491,(R u121 Z2522 121),Z3425⟩,⟨(R Z949 u91 91),Z1701,(R Z2696 u100 100),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,Z1763,Z2754⟩,⟨⟨(R u65 Z402 65),Z3928,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1170,(R u71 Z2004 71),Z2855⟩,⟨⟨Z610,Z4029,Z610,Z610⟩,(R u27 Z1384 27),Z2346,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z832 65),(R Z4114 u45 45),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1526,Z2579,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1051 u69 69),(R (R Z1825 u44 44) u52 52),Z2780⟩,⟨⟨Z451,Z3952,Z451,Z451⟩,Z1213,(R u57 Z2080 57),Z2892⟩,⟨⟨(R u70 Z667 70),(R Z4047 u63 63),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1422 u91 91),Z2420,Z3318⟩,⟨⟨Z873,(R Z4133 u45 45),Z873,Z873⟩,(R Z1581 u91 91),Z2621,Z3593⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3874,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1091 70),(R u6 Z1914 6),Z2800⟩,⟨⟨(R u27 Z480 27),Z3975,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u121 Z1261 121),(R (R Z2169 u110 110) u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z721 71),Z4079,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,Z2488,Z3375⟩,⟨⟨(R u27 Z903 27),Z4156,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1639 u128 128),Z2674,Z3689⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3907,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1126 7),(R u7 Z1967 7),Z2835⟩,⟨⟨(R Z553 u44 44),Z4009,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1318 u122 122),Z2252,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u112 Z778 112),(R Z4097 u32 32),(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1505 u32 32),(R u121 Z2529 121),Z3441⟩,⟨Z963,Z1710,Z2700,Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3805,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1022,Z1786,Z2759⟩,⟨⟨(R Z417 u105 105),Z3932,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1190,Z2023,Z2859⟩,⟨⟨Z618,Z4034,Z618,Z618⟩,Z1391,Z2382,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z845,Z4119,Z845,Z845⟩,Z1533,(R Z2588 u122 122),Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3841,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1056 u69 69),Z1881,Z2784⟩,⟨⟨Z459,Z3958,Z459,Z459⟩,(R u57 Z1223 57),Z2126,Z2901⟩,⟨⟨(R Z682 u110 110),Z4052,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1426 u91 91),Z2427,Z3327⟩,⟨⟨Z882,(R Z4137 u45 45),Z882,Z882⟩,(R Z1586 u91 91),Z2627,Z3606⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3878,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),(R u6 Z1923 6),Z2804⟩,⟨⟨(R u27 Z493 27),Z3980,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1277,(R (R Z2193 u44 44) u59 59),(R u121 Z3026 121)⟩,⟨⟨(R u71 Z729 71),Z4084,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),(R u57 Z2497 57),Z3382⟩,⟨⟨(R u27 Z916 27),Z4160,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1673 65),Z2680,Z3707⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3914 u32 32),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1139 71),(R u7 Z1976 7),Z2839⟩,⟨⟨Z568,Z4015,Z568,Z568⟩,(R u27 Z1336 27),Z2259,Z3098⟩,⟨⟨Z792,(R (R Z4101 u32 32) u63 63),Z792,Z792⟩,Z1511,Z2541,Z3477⟩,⟨(R Z977 u52 52),Z1736,(R Z2725 u61 61),Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,Z987,(R Z1745 u100 100),Z2745⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3919,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),(R u71 Z1993 71),Z2845⟩,⟨⟨Z578,Z4021,Z578,Z578⟩,(R (R u27 Z1347 27) u59 59),(R Z2273 u100 100),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u1 Z811 1),(R Z4107 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,(R (R Z2565 u52 52) u58 58),Z3508⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3824,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,(R Z1797 u100 100),Z2765⟩,⟨⟨Z431,(R Z3937 u63 63),Z431,Z431⟩,Z1198,(R u112 Z2045 112),(R Z2882 u52 52)⟩,⟨⟨Z633,(R Z4039 u45 45),Z633,Z633⟩,Z1415,(R u112 Z2412 112),Z3257⟩,⟨⟨Z856,Z4125,Z856,Z856⟩,Z1562,Z2594,Z3570⟩⟩,⟨⟨⟨Z163,Z3861,Z163,Z163⟩,(R u6 Z1069 6),Z1890,Z2790⟩,⟨⟨Z469,Z3967,Z469,Z469⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z2143 u44 44) u58 58),(R Z2909 u128 128)⟩,⟨⟨(R u7 Z700 7),Z4058,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1454 u61 61),(R u112 Z2479 112),Z3337⟩,⟨⟨Z894,Z4149,Z894,Z894⟩,Z1624,Z2639,Z3652⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3898,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1110,(R u70 Z1941 70),Z2812⟩,⟨⟨(R Z524 u91 91),Z3994,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1297,Z2214,(R u121 Z3039 121)⟩,⟨⟨(R (R Z763 u32 32) u48 48),(R Z4089 u63 63),(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1487,(R u57 Z2506 57),Z3390⟩,⟨⟨Z937,Z4165,Z937,Z937⟩,Z1693,Z2691,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,Z998,Z1752,(R Z2751 u125 125)⟩,⟨⟨Z391,Z3925,Z391,Z391⟩,(R u71 Z1156 71),(R u71 Z2000 71),Z2850⟩,⟨⟨Z592,Z4026,Z592,Z592⟩,(R u27 Z1378 27),(R (R Z2326 u110 110) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z826 65),(R Z4111 u100 100),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1522,Z2571,Z3515⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3829,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1043,(R Z1821 u44 44),Z2770⟩,⟨⟨Z440,Z3944,Z440,Z440⟩,Z1207,(R u57 Z2072 57),Z2888⟩,⟨⟨(R u6 Z653 6),Z4044,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1419,(R u112 Z2416 112),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z866,Z4129,Z866,Z866⟩,Z1570,(R (R Z2616 u52 52) u59 59),Z3578⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3866,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),(R Z1901 u69 69),Z2794⟩,⟨⟨Z474,Z3972,Z474,Z474⟩,(R u121 Z1251 121),(R (R (R Z2166 u105 105) u110 110) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z706 7),(R Z4062 u63 63),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,(R (R u112 (R Z2485 u110 110) 112) u128 128),Z3352⟩,⟨⟨Z898,Z4153,Z898,Z898⟩,(R Z1636 u128 128),Z2644,Z3658⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3904,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1120 7),(R Z1952 u110 110),(R Z2832 u63 63)⟩,⟨⟨(R Z550 u44 44),Z4001,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1309,(R Z2220 u105 105),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u112 Z772 112),(R (R Z4093 u32 32) u45 45),(R u112 Z772 112),(R u112 Z772 112)⟩,Z1499,(R u121 Z2523 121),Z3432⟩,⟨(R Z950 u91 91),Z1704,(R Z2697 u100 100),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,Z1769,Z2755⟩,⟨⟨(R u65 Z405 65),Z3929,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1176,Z2005,Z2856⟩,⟨⟨Z612,Z4030,Z612,Z612⟩,(R u27 Z1385 27),Z2348,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z834 65),Z4116,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1528,Z2580,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1053 u69 69),Z1852,Z2781⟩,⟨⟨Z453,(R Z3953 u32 32),Z453,Z453⟩,Z1215,Z2117,Z2895⟩,⟨⟨(R u70 Z670 70),Z4049,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1423 u91 91),Z2422,Z3319⟩,⟨⟨Z875,(R Z4134 u45 45),Z875,Z875⟩,(R Z1582 u91 91),Z2623,Z3596⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3875,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1093 70),(R u6 Z1918 6),Z2801⟩,⟨⟨Z481,Z3976,Z481,Z481⟩,(R Z1263 u91 91),Z2170,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z723 71),Z4080,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1471,(R u57 Z2490 57),Z3376⟩,⟨⟨Z905,(R Z4157 u63 63),Z905,Z905⟩,(R u1 Z1647 1),Z2675,Z3690⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3908,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),(R u7 Z1968 7),Z2836⟩,⟨⟨Z555,Z4011,Z555,Z555⟩,(R Z1319 u122 122),Z2253,Z3086⟩,⟨⟨(R u112 Z781 112),(R Z4098 u32 32),(R u112 Z781 112),(R u112 Z781 112)⟩,Z1508,(R u121 Z2531 121),Z3446⟩,⟨(R Z973 u52 52),Z1724,Z2707,Z3749⟩⟩⟩,⟨⟨⟨⟨Z35,Z3806,Z35,Z35⟩,(R Z1025 u5 5),Z1789,Z2760⟩,⟨⟨Z421,Z3933,Z421,Z421⟩,Z1191,(R Z2033 u48 48),Z2862⟩,⟨⟨Z619,(R Z4035 u32 32),Z619,Z619⟩,Z1395,(R (R (R Z2406 u45 45) u48 48) u63 63),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z846,Z4120,Z846,Z846⟩,Z1534,(R Z2589 u122 122),Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1057,Z1883,Z2785⟩,⟨⟨Z460,Z3960,Z460,Z460⟩,(R u57 Z1225 57),Z2135,Z2904⟩,⟨⟨Z686,Z4053,Z686,Z686⟩,Z1428,Z2434,Z3328⟩,⟨⟨Z884,(R Z4138 u45 45),Z884,Z884⟩,Z1614,Z2628,Z3610⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3879,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),(R u6 Z1924 6),Z2805⟩,⟨⟨Z496,Z3984,Z496,Z496⟩,Z1286,(R (R Z2194 u44 44) u59 59),(R u121 Z3027 121)⟩,⟨⟨(R u71 Z730 71),Z4085,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1479 u125 125),(R u57 Z2499 57),Z3384⟩,⟨⟨Z921,(R Z4161 u63 63),Z921,Z921⟩,(R u65 Z1676 65),Z2682,Z3708⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3915 u100 100),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1142 71),(R u7 Z1977 7),Z2840⟩,⟨⟨Z569,Z4016,Z569,Z569⟩,(R u27 Z1339 27),(R u112 Z2261 112),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u1 Z795 1),(R Z4102 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2548,Z3488⟩,⟨Z978,(R Z1741 u100 100),Z2729,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3778,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,Z1746,(R Z2747 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3920,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),(R u71 Z1994 71),Z2846⟩,⟨⟨Z579,Z4022,Z579,Z579⟩,(R (R u27 Z1348 27) u59 59),Z2317,Z3158⟩,⟨⟨Z814,(R Z4108 u100 100),Z814,Z814⟩,Z1518,(R (R Z2567 u52 52) u58 58),Z3509⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3825,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1037,Z1800,Z2766⟩,⟨⟨Z433,(R Z3938 u63 63),Z433,Z433⟩,Z1200,(R u112 Z2051 112),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z642 6),Z4041,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1416,(R u112 Z2413 112),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z858,Z4126,Z858,Z858⟩,Z1563,Z2610,Z3572⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3862,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u6 Z1071 6),Z1892,Z2791⟩,⟨⟨Z471,Z3968,Z471,Z471⟩,(R u57 Z1234 57),Z2158,(R Z2910 u128 128)⟩,⟨⟨(R u7 Z701 7),Z4059,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3339⟩,⟨⟨Z895,Z4150,Z895,Z895⟩,Z1625,Z2641,Z3653⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3901,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1113 7),(R u70 Z1944 70),Z2813⟩,⟨⟨(R Z525 u91 91),Z3995,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1301,(R Z2217 u105 105),(R Z3050 u91 91)⟩,⟨⟨Z768,(R (R Z4090 u32 32) u100 100),Z768,Z768⟩,Z1488,(R u121 Z2516 121),Z3408⟩,⟨⟨(R Z945 u91 91),(R Z4166 u63 63),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1696,(R Z2694 u100 100),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,Z999,Z1754,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3926,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u71 Z2002 71),Z2853⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4027,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u27 Z1379 27),(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),(R (R Z4112 u63 63) u100 100),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1523,Z2573,Z3517⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z1045,(R (R Z1823 u44 44) u52 52),Z2771⟩,⟨⟨Z448,Z3946,Z448,Z448⟩,Z1210,(R u57 Z2074 57),Z2889⟩,⟨⟨(R u70 Z661 70),Z4045,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,(R u112 Z2418 112),(R Z3263 u125 125)⟩,⟨⟨Z868,Z4130,Z868,Z868⟩,Z1575,(R (R Z2618 u52 52) u59 59),Z3579⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3868,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),(R Z1902 u69 69),Z2796⟩,⟨⟨(R u27 Z477 27),Z3973,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u121 Z1252 121),(R (R Z2167 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z714 71),(R Z4077 u32 32),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,(R (R u112 Z2486 112) u128 128),Z3372⟩,⟨⟨(R u27 Z900 27),Z4154,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1637 u128 128),Z2645,Z3661⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3905,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1122 7),Z1958,Z2833⟩,⟨⟨(R Z551 u44 44),Z4003,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1312,(R Z2222 u105 105),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u112 Z775 112),(R Z4095 u32 32),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1500,(R u121 Z2525 121),Z3437⟩,⟨Z951,Z1705,(R Z2698 u100 100),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3792,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,Z1783,Z2756⟩,⟨⟨(R u65 Z408 65),Z3930,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1184 u32 32),Z2011,Z2857⟩,⟨⟨Z613,(R Z4031 u63 63),Z613,Z613⟩,Z1389,(R (R Z2351 u45 45) u48 48),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z835 65),Z4117,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1531,Z2583,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3839,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1054 u69 69),(R (R Z1874 u5 5) u45 45),Z2782⟩,⟨⟨Z454,(R Z3954 u32 32),Z454,Z454⟩,Z1216,Z2122,Z2897⟩,⟨⟨(R u70 Z673 70),(R Z4050 u32 32),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1424 u91 91),Z2424,Z3320⟩,⟨⟨Z878,(R Z4135 u45 45),Z878,Z878⟩,(R Z1583 u91 91),Z2625,Z3598⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3876,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1095 70),(R u6 Z1920 6),Z2802⟩,⟨⟨(R u27 Z484 27),(R Z3977 u63 63),(R u27 Z484 27),(R u27 Z484 27)⟩,Z1269,Z2185,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z726 71),(R Z4081 u45 45),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1476 u125 125),(R u57 Z2493 57),Z3378⟩,⟨⟨(R u27 Z907 27),Z4158,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1653 1),Z2677,Z3691⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3912,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1129 7),(R u7 Z1971 7),Z2837⟩,⟨⟨Z564,(R Z4013 u63 63),Z564,Z564⟩,(R Z1320 u122 122),(R u112 Z2255 112),Z3087⟩,⟨⟨(R u112 Z784 112),(R Z4099 u32 32),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1509,(R u121 Z2532 121),Z3470⟩,⟨(R Z975 u52 52),Z1725,(R Z2721 u61 61),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3816,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1027 u5 5),(R Z1794 u100 100),Z2761⟩,⟨⟨Z424,Z3934,Z424,Z424⟩,Z1193,(R Z2035 u48 48),Z2875⟩,⟨⟨Z622,(R Z4036 u100 100),Z622,Z622⟩,Z1412,(R u112 Z2409 112),Z3254⟩,⟨⟨Z847,Z4121,Z847,Z847⟩,(R u27 Z1545 27),(R Z2591 u122 122),Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1063 6),Z1884,Z2786⟩,⟨⟨Z463,(R Z3961 u45 45),Z463,Z463⟩,(R u57 Z1226 57),(R (R Z2138 u44 44) u58 58),(R Z2906 u128 128)⟩,⟨⟨(R u7 Z691 7),(R Z4054 u45 45),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1450 u61 61),(R u112 Z2466 112),Z3331⟩,⟨⟨Z886,(R (R Z4139 u45 45) u63 63),Z886,Z886⟩,Z1616,Z2629,Z3613⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3881,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),(R u6 Z1925 6),Z2806⟩,⟨⟨Z504,(R Z3989 u32 32),Z504,Z504⟩,(R Z1291 u58 58),(R (R Z2195 u44 44) u59 59),(R u121 Z3028 121)⟩,⟨⟨(R u71 Z732 71),Z4086,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1480 u125 125),(R u57 Z2502 57),Z3385⟩,⟨⟨Z925,Z4162,Z925,Z925⟩,(R u65 Z1679 65),Z2684,Z3710⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3916 u100 100),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1144 71),(R u7 Z1978 7),Z2841⟩,⟨⟨Z572,Z4018,Z572,Z572⟩,(R (R u27 Z1344 27) u59 59),(R u112 Z2262 112),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u1 Z798 1),(R Z4103 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2551,Z3491⟩,⟨Z979,(R Z1742 u100 100),Z2736,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,Z1748,(R Z2748 u125 125)⟩,⟨⟨(R u1 Z383 1),(R Z3921 u45 45),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u71 Z1997 71),Z2847⟩,⟨⟨Z580,(R Z4023 u45 45),Z580,Z580⟩,Z1375,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3178⟩,⟨⟨(R u65 Z821 65),(R Z4109 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,Z2568,Z3510⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3827,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1039,Z1803,Z2767⟩,⟨⟨Z434,Z3941,Z434,Z434⟩,Z1202,(R Z2060 u100 100),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4042,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R u112 Z2414 112),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z860,Z4127,Z860,Z860⟩,Z1564,Z2613,Z3574⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3863,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u6 Z1074 6),Z1895,Z2792⟩,⟨⟨Z472,Z3969,Z472,Z472⟩,(R u57 Z1235 57),(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z2911 u128 128)⟩,⟨⟨(R u7 Z703 7),Z4060,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1459,(R u112 (R Z2483 u110 110) 112),Z3341⟩,⟨⟨Z896,Z4151,Z896,Z896⟩,Z1634,Z2642,Z3654⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3902,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1116 7),(R u70 Z1947 70),Z2818⟩,⟨⟨(R Z526 u91 91),(R Z3997 u45 45),(R Z526 u91 91),(R Z526 u91 91)⟩,Z1303,(R Z2218 u105 105),Z3052⟩,⟨⟨(R u112 Z769 112),(R Z4091 u32 32),(R u112 Z769 112),(R u112 Z769 112)⟩,Z1490,(R u121 Z2519 121),Z3410⟩,⟨⟨(R Z948 u91 91),(R Z4167 u63 63),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1699,Z2695,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,Z1760,Z2753⟩,⟨⟨(R u65 Z399 65),Z3927,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R u71 Z2003 71),Z2854⟩,⟨⟨Z609,Z4028,Z609,Z609⟩,(R u27 Z1383 27),(R (R Z2328 u105 105) u125 125),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z830 65),Z4113,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,Z2577,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1048,(R (R Z1824 u44 44) u52 52),Z2776⟩,⟨⟨Z450,Z3948,Z450,Z450⟩,Z1212,(R u57 Z2078 57),Z2891⟩,⟨⟨(R u70 Z664 70),Z4046,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2419,Z3317⟩,⟨⟨Z872,(R Z4131 u63 63),Z872,Z872⟩,Z1576,(R (R Z2619 u52 52) u59 59),Z3591⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3873,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1089 70),(R u6 Z1912 6),Z2797⟩,⟨⟨Z478,Z3974,Z478,Z478⟩,(R u121 Z1260 121),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z720 71),(R Z4078 u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1466,(R (R u112 (R Z2487 u110 110) 112) u128 128),Z3373⟩,⟨⟨Z902,Z4155,Z902,Z902⟩,(R Z1638 u128 128),Z2646,Z3668⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3906,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),(R u7 Z1965 7),Z2834⟩,⟨⟨(R Z552 u44 44),Z4005,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1317 u122 122),(R u112 Z2250 112),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z777,(R Z4096 u32 32),Z777,Z777⟩,(R Z1502 u32 32),(R u121 Z2528 121),Z3439⟩,⟨Z952,Z1707,(R Z2699 u100 100),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,Z1784,Z2758⟩,⟨⟨(R u65 Z411 65),Z3931,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1187 u32 32),Z2017,Z2858⟩,⟨⟨Z616,Z4032,Z616,Z616⟩,Z1390,(R (R Z2353 u45 45) u48 48),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨⟨Z840,Z4118,Z840,Z840⟩,Z1532,Z2586,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1055 u69 69),Z1880,Z2783⟩,⟨⟨Z457,(R Z3956 u100 100),Z457,Z457⟩,(R u57 (R u27 Z1220 27) 57),Z2124,Z2898⟩,⟨⟨(R u70 Z676 70),(R Z4051 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1425 u91 91),Z2425,Z3321⟩,⟨⟨Z880,(R Z4136 u45 45),Z880,Z880⟩,(R Z1585 u91 91),Z2626,Z3602⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3877,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),(R u6 Z1921 6),Z2803⟩,⟨⟨(R u27 Z490 27),(R Z3978 u63 63),(R u27 Z490 27),(R u27 Z490 27)⟩,Z1274,(R (R Z2191 u44 44) u59 59),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4083,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1477 u125 125),(R u57 Z2496 57),Z3380⟩,⟨⟨(R u27 Z913 27),Z4159,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1670 65),Z2678,Z3696⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3913 u32 32),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1130 7),(R u7 Z1974 7),Z2838⟩,⟨⟨Z566,(R Z4014 u63 63),Z566,Z566⟩,(R Z1321 u122 122),(R u112 Z2256 112),Z3088⟩,⟨⟨Z786,(R Z4100 u32 32),Z786,Z786⟩,Z1510,Z2537,Z3472⟩,⟨(R Z976 u52 52),Z1727,(R Z2722 u61 61),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3817,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1032,(R Z1795 u100 100),Z2762⟩,⟨⟨Z425,Z3935,Z425,Z425⟩,Z1194,(R u112 Z2039 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z625,Z4037,Z625,Z625⟩,Z1413,(R u112 Z2410 112),Z3255⟩,⟨⟨Z849,(R Z4122 u63 63),Z849,Z849⟩,(R u27 Z1546 27),(R Z2592 u122 122),Z3568⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,(R u6 Z1065 6),Z1886,Z2787⟩,⟨⟨Z466,(R Z3962 u45 45),Z466,Z466⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2140 u44 44) u58 58),(R Z2907 u128 128)⟩,⟨⟨(R u7 Z694 7),Z4056,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1451 u61 61),(R u112 Z2468 112),Z3333⟩,⟨⟨Z889,Z4147,Z889,Z889⟩,Z1619,Z2630,Z3620⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3896,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1103 70),(R u70 Z1935 70),Z2807⟩,⟨⟨Z507,(R Z3991 u100 100),Z507,Z507⟩,(R Z1292 u58 58),Z2201,(R u121 Z3036 121)⟩,⟨⟨Z735,Z4087,Z735,Z735⟩,Z1481,(R u57 Z2503 57),Z3386⟩,⟨⟨Z928,Z4163,Z928,Z928⟩,(R u65 Z1685 65),Z2686,Z3712⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3917,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1146 71),(R u71 Z1988 71),Z2843⟩,⟨⟨Z574,(R Z4019 u32 32),Z574,Z574⟩,(R (R u27 Z1345 27) u59 59),Z2265,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u1 Z802 1),(R (R Z4104 u45 45) u100 100),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,(R (R Z2562 u52 52) u58 58),Z3495⟩,⟨Z984,(R Z1743 u100 100),Z2739,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449879 ok2449879)
