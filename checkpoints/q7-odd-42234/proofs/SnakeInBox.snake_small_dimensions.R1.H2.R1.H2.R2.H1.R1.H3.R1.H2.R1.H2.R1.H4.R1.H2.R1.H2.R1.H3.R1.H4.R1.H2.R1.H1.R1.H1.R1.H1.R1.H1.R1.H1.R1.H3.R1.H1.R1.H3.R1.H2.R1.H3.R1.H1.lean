import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2475784 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153061708313116862) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 16912523388) (lf 2617548835) (lf 2617548835)) (lf 106115557187765) (lf 120410684874907)) (node (node (lf 1433745) (lf 3277083) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 139648178307096) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389105) (lf 8523604047)) (node (node (lf 2080579607) (lf 3195205) (lf 2080579607) (lf 2080579607)) (lf 12819243183) (lf 15638143185) (lf 128108608643239)) (node (node (lf 6241394717) (lf 3285391) (lf 6241394717) (lf 6241394717)) (lf 4228276263) (lf 6510223439) (lf 1859763))) (node (node (node (lf 172037) (lf 1157563659344150720) (lf 172037) (lf 172037)) (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 7084401006900703232156) (lf 53332555767885)) (node (node (lf 1450129) (lf 3375401) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123400) (lf 126455917625396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602263833815416992) (lf 53332690051153)) (node (node (lf 1261025489527685128) (lf 3244369) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4362477609) (lf 120410282221763) (lf 16712016103)) (node (node (lf 1302559) (lf 3424633) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 186923151433748) (lf 136905775456473))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 810742502000967812) (lf 11274616849) (lf 810742502000967812) (lf 810742502000967812)) (lf 4228341807) (lf 139103053766869)) (node (node (lf 14161207443) (lf 3309873) (lf 14161207443) (lf 14161207443)) (node (lf 3288703019) (lf 136352327729216) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 123710025179297)) (node (node (lf 7969822186296669536392) (lf 3391835) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 417827) (lf 14027432133) (lf 909391)) (node (node (lf 10671579287) (lf 3408255) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 188022797156374) (lf 208915598639164))) (node (node (node (lf 1679505) (lf 3293455) (lf 1679505) (lf 1679505)) (node (lf 127005338427555) (lf 16643981329) (lf 127005338427555) (lf 127005338427555)) (lf 1144019871287689390) (lf 9298167940976408625308)) (node (node (lf 117108257235091) (lf 3440955) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 138553498501216) (lf 15906218149) (lf 15906218149)) (lf 13893165251) (lf 15504007363)) (node (node (lf 120409073885339) (lf 3391845) (lf 120409073885339) (lf 120409073885339)) (lf 11363464594523139899412) (lf 7449731143) (lf 139654017630414)) (node (node (lf 87045020344130017658339344) (lf 12080685108) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311931) (lf 1794139) (lf 210015244632126)))) (node (node (node (node (lf 1204357) (lf 141304359002305) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 1105937) (lf 3422871587) (lf 3422871587)) (lf 103916399665325) (lf 990912328639266970)) (node (node (lf 1695879) (lf 3522847) (lf 1695879) (lf 1695879)) (node (lf 128105521160359) (lf 116559507521576) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744817) (lf 140202833862875)) (node (node (lf 188435) (lf 3162439) (lf 188435) (lf 188435)) (lf 16040452267) (lf 972891882010476680) (lf 128108608413863)) (node (node (lf 85837127663781805736280084) (lf 3457393) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 170428463464486) (lf 15101206735) (lf 16712130791))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 3557072931) (lf 15033171975) (lf 3557072931) (lf 3557072931)) (lf 9298010295745849426076) (lf 68725987057693)) (node (node (lf 1812111379) (lf 3506473) (lf 1812111379) (lf 1812111379)) (node (lf 3959791659) (lf 105565599039546) (lf 3959791659) (lf 3959791659)) (lf 5033746499) (lf 1585320401457348688)) (node (node (lf 119307817394327) (lf 3391829) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783081) (lf 119860593516738) (lf 136355080093864)) (node (node (lf 6375612447) (lf 3539321) (lf 6375612447) (lf 6375612447)) (lf 1116998273120764072) (lf 121510330785941) (lf 141303956185273))) (node (node (node (lf 6198790635083801870468) (lf 3227913) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56627600613411) (lf 12482723857) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 123709890928845)) (node (node (lf 1220629) (lf 3424565) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 123159530176596) (lf 4094042157) (lf 4094042157)) (lf 5704884293) (lf 141302345474265)) (node (node (lf 17044376608787) (lf 3277149) (lf 17044376608787) (lf 17044376608787)) (lf 12550840499) (lf 15906480325) (lf 7449927727)) (node (node (lf 14966579351) (lf 3539327) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 188022797156374) (lf 141304224653533))) (node (node (node (lf 1417373) (lf 3522835) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 17046683665) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 69825498701915)) (node (node (lf 117108525703317) (lf 3309885) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 139653412798566) (lf 3288719403) (lf 3288719403)) (lf 1035941177349128326) (lf 2916388)) (node (node (lf 120409073868947) (lf 3539301) (lf 120409073868947) (lf 120409073868947)) (lf 103915996995749) (lf 14027448519) (lf 7449747505)) (node (node (lf 106113677910169) (lf 12885991488) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 1558297154291458122) (lf 1720444884026638398)))) (node (node (node (node (lf 1335431) (lf 141304224751841) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 11274616839) (lf 12013838499) (lf 12013838499)) (lf 139100906021021) (lf 53332555817037)) (node (node (lf 927837191354318982) (lf 3178789) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160357) (lf 136350717116456) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728433) (lf 140202699612367)) (node (node (lf 86871620378758) (lf 3162443) (lf 86871620378758) (lf 86871620378758)) (lf 8781505959783715651750) (lf 1044953874766004360) (lf 131407143297191)) (node (node (lf 14832345243) (lf 3391859) (lf 14832345243) (lf 14832345243)) (lf 1396149972701069334) (lf 14295916739) (lf 3080313))) (node (node (node (lf 73735) (lf 3293443) (lf 73735) (lf 73735)) (node (lf 3557138469) (lf 16643981319) (lf 3557138469) (lf 3557138469)) (lf 35738356244527) (lf 105181121531399715726917660)) (node (node (lf 3422773267) (lf 3244331) (lf 3422773267) (lf 3422773267)) (node (lf 102816082665643) (lf 126456320278586) (lf 102816082665643) (lf 102816082665643)) (lf 14161584323) (lf 1585320401457250336)) (node (node (lf 101715631349909) (lf 3539285) (lf 101715631349909) (lf 101715631349909)) (lf 864788446912512144) (lf 6241755211) (lf 199018987208746)) (node (node (lf 4228112407) (lf 3391869) (lf 4228112407) (lf 4228112407)) (lf 34638710399019) (lf 990910679573217476) (lf 1153058410315186360))) (node (node (node (lf 237573) (lf 3244301) (lf 237573) (lf 237573)) (node (lf 3154436131) (lf 14227767313) (lf 3154436131) (lf 3154436131)) (lf 106115691405487) (lf 139103322218653)) (node (node (lf 46732801122323) (lf 3359031) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 139652204838996) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 141302345441441)) (node (node (lf 50029725442067) (lf 3342687) (lf 50029725442067) (lf 50029725442067)) (lf 12550824083) (lf 5436465227) (lf 7449927759)) (node (node (lf 53328528793629) (lf 1187845) (lf 53328528793629) (lf 53328528793629)) (lf 855787295844221082) (lf 16711885013) (lf 140754468831452))) (node (node (node (lf 253969) (lf 3375385) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 102264782405656) (lf 26940786647049) (lf 26940786647049)) (lf 1441187619047702576) (lf 6510338079)) (node (node (lf 7822122132367603810436) (lf 3408193) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3154468903) (lf 15638077639) (lf 1892455)) (node (node (lf 981886983818403986) (lf 3457383) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916265447573) (lf 14966972619) (lf 202317522141232)) (node (node (lf 123708011454621) (lf 14630821978) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311925) (lf 122610379350227) (lf 141304358887647)))) (node (node (node (node (lf 1597603) (lf 1157564759124410592) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 12482723847) (lf 15235080355) (lf 15235080355)) (lf 139101174472877) (lf 68725718605909)) (node (node (lf 401425) (lf 3326245) (lf 401425) (lf 401425)) (node (lf 6789194545579406164104) (lf 105565196386356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545776) (lf 1144037465621479582)) (node (node (lf 13745439023113) (lf 3342667) (lf 13745439023113) (lf 13745439023113)) (lf 4362477615) (lf 6107521091) (lf 8781695141208057757862)) (node (node (lf 12684861589) (lf 3539315) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 981901281160872082) (lf 3080313))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 99517413499043) (lf 17046683655) (lf 99517413499043) (lf 99517413499043)) (lf 4362592287) (lf 123709890977997)) (node (node (lf 12013707411) (lf 3457325) (lf 12013707411) (lf 12013707411)) (node (lf 102266259734699) (lf 116561118134336) (lf 102266259734699) (lf 102266259734699)) (lf 15235342531) (lf 141302345490653)) (node (node (lf 101715631349897) (lf 3473751) (lf 101715631349897) (lf 101715631349897)) (lf 3959857203) (lf 14027432139) (lf 15906472108)) (node (node (lf 10805829787) (lf 3506557) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051498) (lf 990909030104334484) (lf 1153058409375531192))) (node (node (node (lf 630829) (lf 3162383) (lf 630829) (lf 630829)) (node (lf 88859811084653856798556166) (lf 15033171985) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117023) (lf 8265136760400524181660)) (node (node (lf 46732801187861) (lf 3506487) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 138553095848026) (lf 11879686309) (lf 11879686309)) (lf 5302181955) (lf 9445746397716005191840)) (node (node (lf 50031738707987) (lf 3490145) (lf 50031738707987) (lf 50031738707987)) (lf 29140480991253) (lf 5302214727) (lf 69826438291535)) (node (node (lf 35736342732825) (lf 10201636888) (lf 35736342732825) (lf 35736342732825)) (lf 1548349) (lf 15101272217) (lf 1153060608667254972))) (node (node (node (lf 647199) (lf 3522841) (lf 647199) (lf 647199)) (node (lf 1333091880732491784) (lf 123155503644696) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 106115691421881) (lf 8523604059)) (node (node (lf 1237015) (lf 3522881) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 15638077637) (lf 196819494158374)) (node (node (lf 4093878299) (lf 3391851) (lf 4093878299) (lf 4093878299)) (lf 846777897163571348) (lf 16040845519) (lf 2023651)) (node (node (lf 8265006124671624773776) (lf 15436128358) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570810909) (lf 121510733373595) (lf 140203773386943))))) (node (node (node (node (node (lf 548883) (lf 1148553160883421374) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 17046683653) (lf 2885984291) (lf 2885984291)) (lf 106115557187757) (lf 999920078253867210)) (node (node (lf 1695889) (lf 3490077) (lf 1695889) (lf 1695889)) (node (lf 97318121824393) (lf 98967321215016) (lf 97318121824393) (lf 97318121824393)) (lf 106115691389089) (lf 8523603999)) (node (node (lf 204823) (lf 3227973) (lf 204823) (lf 204823)) (lf 16040468655) (lf 15638077577) (lf 135805726957799)) (node (node (lf 4093878293) (lf 3375473) (lf 4093878293) (lf 4093878293)) (lf 4228276247) (lf 6510223437) (lf 1728691))) (node (node (node (lf 303109) (lf 3162371) (lf 303109) (lf 303109)) (node (lf 29139809902627) (lf 14228185172) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697964) (lf 68725987057749)) (node (node (lf 1712273) (lf 3408169) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034107016) (lf 136351522422836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 53332690051105)) (node (node (lf 1261025489527668744) (lf 3293521) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 91880723694654925561987088) (lf 120410416439491) (lf 136904835915945)) (node (node (lf 2214846491) (lf 3449251) (lf 2214846491) (lf 2214846491)) (lf 136902151184537) (lf 186922681532436) (lf 136905775456441))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 810742502202318980) (lf 11275477032) (lf 810742502202318980) (lf 810742502202318980)) (lf 4228341791) (lf 121510733455517)) (node (node (lf 12013756563) (lf 3326257) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 138551351017536) (lf 3020251173) (lf 3020251173)) (lf 46734412128323) (lf 141302345490641)) (node (node (lf 7969822190145161576584) (lf 3440987) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 417811) (lf 14832771277) (lf 909359)) (node (node (lf 12819095707) (lf 3441023) (lf 12819095707) (lf 12819095707)) (lf 103916399648923) (lf 22952001558) (lf 208915598639164))) (node (node (node (lf 1286277) (lf 3326223) (lf 1286277) (lf 1286277)) (node (lf 783718705347707014) (lf 16644186232) (lf 783718705347707014) (lf 783718705347707014)) (lf 1144019871287689374) (lf 1826911)) (node (node (lf 99516339626131) (lf 3522875) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 139653010145376) (lf 15906349229) (lf 15906349229)) (lf 15503777987) (lf 15504007331)) (node (node (lf 102815008776339) (lf 3424613) (lf 102815008776339) (lf 102815008776339)) (lf 1387141674136010772) (lf 7449862223) (lf 139654017630382)) (node (node (lf 87046200935750735069642768) (lf 12482723845) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504365) (lf 52233044189259) (lf 210015244501054)))) (node (node (node (node (lf 1335429) (lf 141304358969569) (lf 1335429) (lf 1335429)) (node (lf 3422904355) (lf 1187975) (lf 3422904355) (lf 3422904355)) (lf 103916399665309) (lf 999919527894007962)) (node (node (lf 1433759) (lf 3178785) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 119858042454056) (lf 97318121808009) (lf 97318121808009)) (lf 106115557171361) (lf 123710025195679)) (node (node (lf 253975) (lf 3211591) (lf 253975) (lf 253975)) (lf 12819226791) (lf 1044949476048404616) (lf 131407143526599)) (node (node (lf 10805813403) (lf 3482023) (lf 10805813403) (lf 10805813403)) (lf 170428463464470) (lf 15101206733) (lf 17114783975))) (node (node (node (lf 1351813) (lf 3227907) (lf 1351813) (lf 1351813)) (node (lf 29140078370853) (lf 15033491552) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808193998979228) (lf 68725718556749)) (node (node (lf 3422724115) (lf 3522857) (lf 3422724115) (lf 3422724115)) (node (lf 3959808043) (lf 116560715481146) (lf 3959808043) (lf 3959808043)) (lf 1450199766641705027) (lf 12986944728738600452128)) (node (node (lf 101715094462601) (lf 3424597) (lf 101715094462601) (lf 101715094462601)) (lf 106114751766697) (lf 1679437) (lf 24294309962)) (node (node (lf 2080595991) (lf 3187075) (lf 2080595991) (lf 2080595991)) (lf 1116998273120764056) (lf 121510599237829) (lf 141303956054201))) (node (node (node (lf 237585) (lf 3293449) (lf 237585) (lf 237585)) (node (lf 3154452519) (lf 12483436602) (lf 3154452519) (lf 3154452519)) (lf 8523341871) (lf 139103322218709)) (node (node (lf 29138736029715) (lf 3473717) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 126458065109076) (lf 4094009381) (lf 4094009381)) (lf 11953868503918561476612) (lf 123709890961569)) (node (node (lf 32437673631771) (lf 3342685) (lf 32437673631771) (lf 32437673631771)) (lf 12148170915) (lf 15906611405) (lf 8523735119)) (node (node (lf 14966841503) (lf 1105925) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 15101272277) (lf 141304224653501))) (node (node (node (lf 1679517) (lf 3178773) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 17046839422) (lf 26940786663461) (lf 26940786663461)) (lf 35738356260913) (lf 53332690034719)) (node (node (lf 117110136316053) (lf 3277119) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 138555109113976) (lf 3288719399) (lf 3288719399)) (lf 14564253893) (lf 23891312676)) (node (node (lf 837756402579759250) (lf 3359079) (lf 837756402579759250) (lf 837756402579759250)) (lf 103915996995733) (lf 14966989007) (lf 24696963152)) (node (node (lf 123705863954585) (lf 14227767301) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 1558297154291458074) (lf 141304358953199)))) (node (node (node (node (lf 1597575) (lf 141304224751809) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 11275395112) (lf 15235063971) (lf 15235063971)) (lf 106115557138605) (lf 68725987057755)) (node (node (lf 1187857) (lf 3195173) (lf 1187857) (lf 1187857)) (node (lf 101716705222793) (lf 138549740404776) (lf 101716705222793) (lf 101716705222793)) (lf 141300197728417) (lf 140202699612319)) (node (node (lf 86871553228934) (lf 3195211) (lf 86871553228934) (lf 86871553228934)) (lf 1450033) (lf 1663051) (lf 135805189808295)) (node (node (lf 10805813397) (lf 3424627) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 14295916691) (lf 3080313))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 88253503491431971867082756) (lf 16644104312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244511) (lf 105181121517887267174711324)) (node (node (lf 10109040946669330530323) (lf 3309867) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 102815948431523) (lf 136351925076026) (lf 102815948431523) (lf 102815948431523)) (lf 15235326147) (lf 1585320401323032608)) (node (node (lf 119307817394325) (lf 3359063) (lf 119307817394325) (lf 119307817394325)) (lf 864788446778294416) (lf 5436448837) (lf 24294015018)) (node (node (lf 6375596055) (lf 3416479) (lf 6375596055) (lf 6375596055)) (lf 33539064487979) (lf 8117540287063797563540) (lf 1153058410315055288))) (node (node (node (lf 368645) (lf 3260685) (lf 368645) (lf 368645)) (node (lf 56628003266595) (lf 14228267092) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405471) (lf 139103053717709)) (node (node (lf 29139004497941) (lf 3408183) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 123159932829786) (lf 11611234469) (lf 11611234469)) (lf 14295867589) (lf 141302345375905)) (node (node (lf 50031738724379) (lf 3375457) (lf 50031738724379) (lf 50031738724379)) (lf 837768498751226002) (lf 5436465223) (lf 7449927727)) (node (node (lf 35736342749209) (lf 1089553) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844155546) (lf 14564368537) (lf 140754468831420))) (node (node (node (lf 385041) (lf 3408153) (lf 385041) (lf 385041)) (node (lf 1333091880732508196) (lf 105563317338136) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1441187619047702560) (lf 69825498701903)) (node (node (lf 7822230218758660702340) (lf 3440961) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228243499) (lf 14027382921) (lf 61029808136231)) (node (node (lf 981886983952621714) (lf 3506535) (lf 981886983952621714) (lf 981886983952621714)) (lf 101716973625493) (lf 16040714443) (lf 202317522141232)) (node (node (lf 123708011454617) (lf 15033171973) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311917) (lf 122610379350219) (lf 141304358887615)))) (node (node (node (node (lf 873787397950718084) (lf 1157564759124410560) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013887651) (lf 12483354682) (lf 12013887651) (lf 12013887651)) (lf 139101174472861) (lf 51133398294557)) (node (node (lf 663569) (lf 3211559) (lf 663569) (lf 663569)) (node (lf 8560118009301034123428) (lf 116560312827956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545760) (lf 1144037465621381278)) (node (node (lf 10330320810210796666888) (lf 3440975) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737416605737) (lf 12175256455500821782594) (lf 9076843046387410583718)) (node (node (lf 14832345237) (lf 3252619) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 1744981) (lf 141303956300009))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 99517413531813) (lf 17046757502) (lf 99517413531813) (lf 99517413531813)) (lf 8523358271) (lf 139103322218715)) (node (node (lf 14161191059) (lf 3178801) (lf 14161191059) (lf 14161191059)) (node (lf 102266125508770) (lf 119859653066816) (lf 102266125508770) (lf 102266125508770)) (lf 14161633475) (lf 123710025212065)) (node (node (lf 6789122479188201341064) (lf 3490135) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187619) (lf 13758980293) (lf 1957999)) (node (node (lf 10805829783) (lf 3539325) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051482) (lf 990910679573102740) (lf 2072701))) (node (node (node (lf 9887797121271134814212) (lf 3211535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 15033573472) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 9298167940976811344028)) (node (node (lf 83417800140907063963435012) (lf 3522871) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 139652607492186) (lf 12685025453) (lf 12685025453)) (lf 6912794691) (lf 9445746397716005126304)) (node (node (lf 10404224882845128286226) (lf 3514795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387141674136125476) (lf 6375989323) (lf 69826438291503)) (node (node (lf 53328528777241) (lf 11274616837) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026805) (lf 136904298930329) (lf 2089087))) (node (node (node (lf 647215) (lf 3162395) (lf 647215) (lf 647215)) (node (lf 97318121824421) (lf 126454038577176) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421873) (lf 6376087583)) (node (node (lf 1677910035) (lf 3547567) (lf 1677910035) (lf 1677910035)) (lf 7449600047) (lf 15638143173) (lf 1612349146650951718)) (node (node (lf 6241361947) (lf 3441003) (lf 6241361947) (lf 6241361947)) (lf 828761849185206420) (lf 8781650092566125297862) (lf 2023635)) (node (node (lf 8265006124671624741008) (lf 16643981317) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 95507501207548606221221916) (lf 122610245066955) (lf 1153061708850118878))))) (node (node (node (node (node (lf 548899) (lf 141304359002361) (lf 548899) (lf 548899)) (node (lf 3422855203) (lf 17046741118) (lf 3422855203) (lf 3422855203)) (lf 106115557187741) (lf 999920078253867162)) (node (node (lf 1302663) (lf 3440927) (lf 1302663) (lf 1302663)) (node (lf 128104984289447) (lf 102265856147496) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744825) (lf 105785658228184424664121374)) (node (node (lf 2080563219) (lf 3293509) (lf 2080563219) (lf 2080563219)) (lf 11745452199) (lf 15638143113) (lf 131407277777063)) (node (node (lf 6241361941) (lf 3408241) (lf 6241361941) (lf 6241361941)) (lf 3422871575) (lf 12396644407632502292496) (lf 135255098540210))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 2751766563) (lf 14630469639) (lf 2751766563) (lf 2751766563)) (lf 9298023808194401697948) (lf 53332555767837)) (node (node (lf 1204243) (lf 3424553) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 53332689952801)) (node (node (lf 88520954929301) (lf 3342673) (lf 88520954929301) (lf 88520954929301)) (lf 97318524526761) (lf 113263389532354) (lf 15638257833)) (node (node (lf 2214846487) (lf 3473785) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 1531274456545656852) (lf 136905775325369))) (node (node (node (lf 9740061023700435124228) (lf 3178761) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 12080021521) (lf 1368103) (lf 1368103)) (lf 8523341883) (lf 139103053766861)) (node (node (lf 14161240211) (lf 3375413) (lf 14161240211) (lf 14161240211)) (node (lf 4094009387) (lf 139650862661696) (lf 4094009387) (lf 4094009387)) (lf 5167947843) (lf 123710025113761)) (node (node (lf 7969822190145161560200) (lf 3490139) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840803) (lf 15906513101) (lf 8523735143)) (node (node (lf 14966579355) (lf 3473791) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 22951804950) (lf 208915598639164))) (node (node (node (lf 1417349) (lf 3391763) (lf 1417349) (lf 1417349)) (node (lf 1035923583082487942) (lf 16912449553) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1144019871287591070) (lf 6510338139)) (node (node (lf 117110136283283) (lf 3178813) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 136354877866086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503843527) (lf 126459072495778)) (node (node (lf 120407194820755) (lf 3457381) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447603) (lf 100949364644900102929465414) (lf 131407076245678)) (node (node (lf 87046201075363972919820304) (lf 12483338298) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 33539064504349) (lf 52233044189211) (lf 1720444884026638398)))) (node (node (node (node (lf 1597573) (lf 141304358969537) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 10200743943) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 1810525)) (node (node (lf 1695903) (lf 3211553) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 123156577386536) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728441) (lf 140202833862863)) (node (node (lf 87421443301523) (lf 3227975) (lf 87421443301523) (lf 87421443301523)) (lf 16040452263) (lf 1044953874094915720) (lf 127008828350631)) (node (node (lf 10537361557) (lf 3539313) (lf 10537361557) (lf 10537361557)) (lf 170427658059798) (lf 1008921229322190992) (lf 139654621749478))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 3020234789) (lf 15435874311) (lf 3020234789) (lf 3020234789)) (lf 1564735) (lf 68725718556701)) (node (node (lf 1812127763) (lf 3162411) (lf 1812127763) (lf 1812127763)) (node (lf 3959775267) (lf 119859250413626) (lf 3959775267) (lf 3959775267)) (lf 13356277955) (lf 1585320401457348640)) (node (node (lf 119309428007063) (lf 3473749) (lf 119309428007063) (lf 119309428007063)) (lf 797232803100295312) (lf 5436448843) (lf 24294309930)) (node (node (lf 4228112411) (lf 3219847) (lf 4228112411) (lf 4228112411)) (lf 1116998273120665752) (lf 121510599237781) (lf 136904835801273))) (node (node (node (lf 368657) (lf 3178765) (lf 368657) (lf 368657)) (node (lf 56628003282983) (lf 12885426193) (lf 56628003282983) (lf 56628003282983)) (lf 8523341855) (lf 123709890928797)) (node (node (lf 46730922074131) (lf 3506485) (lf 46730922074131) (lf 46730922074131)) (node (lf 11068316686594672508964) (lf 136353669906516) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 13758931139) (lf 141302345474257)) (node (node (lf 50029859676187) (lf 3162463) (lf 50029859676187) (lf 50029859676187)) (lf 12148170899) (lf 8707854109071898132676) (lf 8523735087)) (node (node (lf 8191210140627843104918) (lf 1089543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7010609527555859234970) (lf 136904298930389) (lf 141304224522429))) (node (node (node (lf 1679533) (lf 3227925) (lf 1679533) (lf 1679533)) (node (lf 22542605918217) (lf 92369177608216) (lf 22542605918217) (lf 22542605918217)) (lf 35738356260897) (lf 6510338127)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 139654620758136) (lf 4228259887) (lf 4228259887)) (lf 15637995717) (lf 23891312676)) (node (node (lf 981871590655615122) (lf 3408231) (lf 981871590655615122) (lf 981871590655615122)) (lf 99517816152213) (lf 16040730831) (lf 24696963120)) (node (node (lf 123708011454623) (lf 14228168788) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977645) (lf 1558296054712582170) (lf 141304358953183)))) (node (node (node (node (lf 1335443) (lf 141304224555201) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 12080021511) (lf 11476983971) (lf 11476983971)) (lf 106115557138589) (lf 53332555816989)) (node (node (lf 139273) (lf 3227941) (lf 139273) (lf 139273)) (node (lf 128105521225897) (lf 139649252048936) (lf 128105521225897) (lf 128105521225897)) (lf 141300197630113) (lf 1144037465621479630)) (node (node (lf 1253401) (lf 3244363) (lf 1253401) (lf 1253401)) (lf 35737416622121) (lf 6107537483) (lf 9076870068535266394310)) (node (node (lf 12684894365) (lf 3473779) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 14698569923) (lf 3080313))) (node (node (node (lf 319495) (lf 3326211) (lf 319495) (lf 319495)) (node (lf 95119098552483) (lf 16912449543) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 105181121531399715324264476)) (node (node (lf 10134659219) (lf 3326251) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 138550948364346) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 123710025212121)) (node (node (lf 101715094446217) (lf 3408215) (lf 101715094446217) (lf 101715094446217)) (lf 1466419) (lf 6241787981) (lf 16913375436)) (node (node (lf 6375858207) (lf 3441021) (lf 6375858207) (lf 6375858207)) (lf 34638576115755) (lf 990910679573217428) (lf 1121531562716496056))) (node (node (node (lf 368669) (lf 3293453) (lf 368669) (lf 368669)) (node (lf 6912532515) (lf 14630469649) (lf 6912532515) (lf 6912532515)) (lf 140200686117051) (lf 139103053717661)) (node (node (lf 46731190542357) (lf 3424567) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 126458467762266) (lf 12684992683) (lf 12684992683)) (lf 954875284410613892) (lf 9445746397716005191888)) (node (node (lf 32437673615379) (lf 3408225) (lf 32437673615379) (lf 32437673615379)) (lf 1482805) (lf 6376005711) (lf 8523735119)) (node (node (lf 53328528793625) (lf 1187973) (lf 53328528793625) (lf 53328528793625)) (lf 846779546229620890) (lf 136903762026649) (lf 140754468700348))) (node (node (node (lf 647185) (lf 3424537) (lf 647185) (lf 647185)) (node (lf 1333088032240467976) (lf 116558433779736) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1441187619047604256) (lf 69825498701855)) (node (node (lf 7822230220957683957892) (lf 3473729) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449468971) (lf 15638143175) (lf 196819964190790)) (node (node (lf 1286173) (lf 3539303) (lf 1286173) (lf 1286173)) (lf 103915996881045) (lf 14966972615) (lf 24696717360)) (node (node (lf 7084274890716363292816) (lf 15033475168) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311901) (lf 122610379350171) (lf 141304358756543)))) (node (node (node (node (lf 1089541) (lf 1157564759124213952) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 12885426183) (lf 15235113123) (lf 15235113123)) (lf 139100905971885) (lf 68725718605901)) (node (node (lf 1187977) (lf 3227943) (lf 1187977) (lf 1187977)) (node (lf 8560081976655523119240) (lf 119858847760436) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595480224) (lf 1144036915530023070)) (node (node (lf 1261025489527685140) (lf 3178833) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3288703017) (lf 113813212455107) (lf 9076870068535266164902)) (node (node (lf 14832607389) (lf 3375481) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 51132995510293) (lf 141303956299993))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 774711505958748292) (lf 10200743953) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823350956079) (lf 123709890977949)) (node (node (lf 10403111059) (lf 3211569) (lf 10403111059) (lf 10403111059)) (node (lf 102266259726498) (lf 123158187999296) (lf 102266259726498) (lf 102266259726498)) (lf 15235375299) (lf 123710025179345)) (node (node (lf 7969714099905612644488) (lf 3539287) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187603) (lf 14832738507) (lf 909415)) (node (node (lf 12819112095) (lf 3359103) (lf 12819112095) (lf 12819112095)) (lf 105016045559987) (lf 6375923735) (lf 25502392412))) (node (node (node (lf 1286289) (lf 3244303) (lf 1286289) (lf 1286289)) (node (lf 127004935774371) (lf 15435874321) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866527) (lf 9298167940976811278492)) (node (node (lf 83418980840616371454885892) (lf 3359035) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906250925) (lf 126458870415456) (lf 15906250925) (lf 15906250925)) (lf 6912860231) (lf 9445746397715736690848)) (node (node (lf 10404368998033204142098) (lf 3539297) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674136125460) (lf 7449731147) (lf 140203773452495)) (node (node (lf 53330676293661) (lf 11275378728) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026797) (lf 16711884953) (lf 69826438225983))) (node (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 136349643374616) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421857) (lf 69825364451407)) (node (node (lf 1677910035) (lf 3424579) (lf 1677910035) (lf 1677910035)) (lf 11879702699) (lf 14564237449) (lf 131407277777123)) (node (node (lf 2214830101) (lf 3457387) (lf 2214830101) (lf 2214830101)) (lf 846776247694688404) (lf 1712209) (lf 2023603)) (node (node (lf 8265006124671490523280) (lf 16644087928) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 95509714830349899919622172) (lf 122610245066907) (lf 1153061708850118846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304359002337) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2886000675) (lf 1187847) (lf 2886000675) (lf 2886000675)) (lf 139101174472891) (lf 999920078253801626)) (node (node (lf 1433735) (lf 3490079) (lf 1433735) (lf 1433735)) (node (lf 101716168335497) (lf 105564391079976) (lf 101716168335497) (lf 101716168335497)) (lf 106115691323553) (lf 123710025195727)) (node (node (lf 2080563219) (lf 3342661) (lf 2080563219) (lf 2080563219)) (lf 12819226795) (lf 1044953874766020804) (lf 135805324288167)) (node (node (lf 6241624093) (lf 3441009) (lf 6241624093) (lf 6241624093)) (lf 4228177943) (lf 14027448525) (lf 17114800375))) (node (node (node (lf 1122437) (lf 3195139) (lf 1122437) (lf 1122437)) (node (lf 3020202019) (lf 14630838362) (lf 3020202019) (lf 3020202019)) (lf 9298023808194401632412) (lf 68725987057741)) (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (node (lf 3020251171) (lf 139650057355316) (lf 3020251171) (lf 3020251171)) (lf 5033730115) (lf 53332555735073)) (node (node (lf 119307280507029) (lf 3375445) (lf 119307280507029) (lf 119307280507029)) (lf 106114751783085) (lf 119860593524939) (lf 16712016041)) (node (node (lf 4228128799) (lf 3506553) (lf 4228128799) (lf 4228128799)) (lf 864792845361676440) (lf 119311307530389) (lf 141303956185305))) (node (node (node (lf 11342651529) (lf 3211529) (lf 11342651529) (lf 11342651529)) (node (lf 2751782947) (lf 12080783412) (lf 2751782947) (lf 2751782947)) (lf 69823216705583) (lf 139103053766813)) (node (node (lf 7748434236364146507923) (lf 3391797) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 119860995244116) (lf 3288703013) (lf 3288703013)) (lf 5704818755) (lf 141302345490593)) (node (node (lf 1269787) (lf 3178845) (lf 1269787) (lf 1269787)) (lf 3959840787) (lf 14832738501) (lf 7449927759)) (node (node (lf 12819095703) (lf 3506559) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 188022797156374) (lf 208915598639164))) (node (node (node (lf 1679493) (lf 3490067) (lf 1679493) (lf 1679493)) (node (lf 1035923583015338118) (lf 16912621692) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1144019321196232862) (lf 53332690034767)) (node (node (lf 99516339658901) (lf 3277117) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 2916420)) (node (node (lf 120409073901723) (lf 3506533) (lf 120409073901723) (lf 120409073901723)) (lf 101716973740181) (lf 14027448523) (lf 139654017433774)) (node (node (lf 123705863954589) (lf 12885426181) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 52232909840411) (lf 1720444884026638398)))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 10201653272) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 53332555817045)) (node (node (lf 1695919) (lf 3277089) (lf 1695919) (lf 1695919)) (node (lf 101716168319113) (lf 126455112319016) (lf 101716168319113) (lf 101716168319113)) (lf 106115557105825) (lf 140202833862815)) (node (node (lf 83573018345606) (lf 3342663) (lf 83573018345606) (lf 83573018345606)) (lf 16040583343) (lf 1044953874766020744) (lf 135805726941351)) (node (node (lf 12684861595) (lf 3359091) (lf 12684861595) (lf 12684861595)) (lf 170428463366166) (lf 14698586323) (lf 2039929))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 3557105701) (lf 15436144742) (lf 3557105701) (lf 3557105701)) (lf 4362592315) (lf 105180088500219139439820828)) (node (node (lf 3422740499) (lf 3195179) (lf 3422740499) (lf 3422740499)) (node (lf 10994520702001000833058) (lf 123157785346106) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 12986944728738600452128)) (node (node (lf 88520954912905) (lf 3490133) (lf 88520954912905) (lf 88520954912905)) (lf 864788446912544912) (lf 5167996997) (lf 199018987208746)) (node (node (lf 6375596059) (lf 3375485) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 121510330671253) (lf 1153058410315186392))) (node (node (node (lf 630801) (lf 3195149) (lf 630801) (lf 630801)) (node (lf 6912548903) (lf 12886089792) (lf 6912548903) (lf 6912548903)) (lf 96114251527134608856825886) (lf 139103322218701)) (node (node (lf 46731190509587) (lf 3522869) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318390292645) (lf 138552693194836) (lf 97318390292645) (lf 97318390292645)) (lf 14295802051) (lf 141302345474209)) (node (node (lf 32437539397651) (lf 3318163) (lf 32437539397651) (lf 32437539397651)) (lf 12550824099) (lf 1695823) (lf 8523735143)) (node (node (lf 1318945) (lf 1106053) (lf 1318945) (lf 1318945)) (lf 855787295844221098) (lf 123709622493337) (lf 139104127525053))) (node (node (node (lf 918828892453732484) (lf 3277077) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663433) (lf 98966247473176) (lf 26940786663433) (lf 26940786663433)) (lf 35738356162593) (lf 8523620447)) (node (node (lf 6641530511650192507012) (lf 3375425) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 139654889193596) (lf 7449485359) (lf 7449485359)) (lf 13356277897) (lf 23891312676)) (node (node (lf 981886983952629915) (lf 3424615) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916265447589) (lf 13893198023) (lf 202317522141232)) (node (node (lf 106113677893785) (lf 14630469637) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 1558297154224209946) (lf 141304358953151)))) (node (node (node (node (lf 1597587) (lf 141303956119745) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 12080701492) (lf 12013854883) (lf 12013854883)) (lf 139101174472885) (lf 51133398294605)) (node (node (lf 270353) (lf 3309861) (lf 270353) (lf 270353)) (node (lf 128104984289417) (lf 102266661453876) (lf 128104984289417) (lf 128104984289417)) (lf 7121298999747529801888) (lf 1008928926708908190)) (node (node (lf 18143619768341) (lf 3293515) (lf 18143619768341) (lf 18143619768341)) (lf 3288719401) (lf 6107553867) (lf 9076870068535266394278)) (node (node (lf 14832378013) (lf 3506547) (lf 14832378013) (lf 14832378013)) (lf 136902151184565) (lf 14698569875) (lf 3080313))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 99517145063587) (lf 16912539772) (lf 99517145063587) (lf 99517145063587)) (lf 4362592303) (lf 123709890978005)) (node (node (lf 10403094675) (lf 3391789) (lf 10403094675) (lf 10403094675)) (node (lf 95669055742114) (lf 139650460008506) (lf 95669055742114) (lf 95669055742114)) (lf 14161600707) (lf 123710025212113)) (node (node (lf 119309428007061) (lf 3424599) (lf 119309428007061) (lf 119309428007061)) (lf 434227) (lf 6241755205) (lf 16913375404)) (node (node (lf 86441664369572614550798358) (lf 3473789) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 32439015923739) (lf 972894631594852500) (lf 9445854497302006923448))) (node (node (node (lf 630813) (lf 3326221) (lf 630813) (lf 630813)) (node (lf 6912598055) (lf 14630920282) (lf 6912598055) (lf 6912598055)) (lf 140200686117039) (lf 9298167940976811344076)) (node (node (lf 46732801155093) (lf 3473719) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 136354072559706) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 50031738740763) (lf 3440993) (lf 50031738740763) (lf 50031738740763)) (lf 33538661834789) (lf 7449747535) (lf 8523735087)) (node (node (lf 53330676293663) (lf 10200743941) (lf 53330676293663) (lf 53330676293663)) (lf 855786745484361882) (lf 16711950553) (lf 139104060407996))) (node (node (node (lf 385055) (lf 3490073) (lf 385055) (lf 385055)) (node (lf 1333091880732508168) (lf 119856968712216) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1441187618913386528) (lf 6376087631)) (node (node (lf 7822230220957885309060) (lf 3506497) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4228243495) (lf 14564253833) (lf 196819964190758)) (node (node (lf 1946378261) (lf 3359083) (lf 1946378261) (lf 1946378261)) (lf 846777897163571364) (lf 16040714439) (lf 3031090)) (node (node (lf 8264866511433774596240) (lf 15435874309) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570810925) (lf 121510733439131) (lf 140204310257855)))) (node (node (node (node (lf 73733) (lf 1157564758855778496) (lf 73733) (lf 73733)) (node (lf 8338730055520019054755) (lf 12886007872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971869) (lf 68725718605853)) (node (node (lf 1319057) (lf 3309863) (lf 1319057) (lf 1319057)) (node (lf 8560118005452542083208) (lf 123157382692916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933327044768) (lf 1843297)) (node (node (lf 1261021641035644936) (lf 3211601) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4362477613) (lf 120410416455883) (lf 9076870067985174806694)) (node (node (lf 8117414157133615939732) (lf 3408249) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 186923151433796) (lf 141303956299961))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 810740302977712260) (lf 10201735192) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823350956063) (lf 121510733455565)) (node (node (lf 12013723795) (lf 3244337) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 126456722931776) (lf 1417261) (lf 1417261)) (lf 8338874188302428700867) (lf 141302345490649)) (node (node (lf 7969822190145161576596) (lf 3359067) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 483379) (lf 15906480331) (lf 1040495)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 22952001606) (lf 25502392380))) (node (node (node (lf 1417361) (lf 3260687) (lf 1417361) (lf 1417361)) (node (lf 127005338443943) (lf 15436226662) (lf 127005338443943) (lf 127005338443943)) (lf 864796144299262110) (lf 9298154428528259072156)) (node (node (lf 99516071190675) (lf 3391803) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 136354475212896) (lf 12684992677) (lf 12684992677)) (lf 12027736546106338197510) (lf 9445746396616225063072)) (node (node (lf 10404369013426501156891) (lf 3375461) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1387137825643986964) (lf 6375989319) (lf 140203773452463)) (node (node (lf 53330676293657) (lf 12080021509) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026781) (lf 1117015867454554264) (lf 210015244632158))) (node (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 138548666662936) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744829) (lf 69825364451359)) (node (node (lf 2080579607) (lf 3178821) (lf 2080579607) (lf 2080579607)) (lf 11879702695) (lf 15637979273) (lf 128108608643271)) (node (node (lf 4093911069) (lf 3506539) (lf 4093911069) (lf 4093911069)) (lf 846777897163456660) (lf 5436465229) (lf 1859795)) (node (node (lf 1335331) (lf 16912449541) (lf 1335331) (lf 1335331)) (lf 95509714816837451367415836) (lf 122610245001371) (lf 1153061708849987774))))))
set_option maxRecDepth 524288 in
private def p2475784 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc22c8b6c99b7151c26a4cd988361f5266bc7d10fa61064593c647164d33563e28cd3935e3346421898f0eed333e1cf81f30285333620b83789997139438a4cc993a2272c3af875d0121331e21d8bc6998b20e44aa86ac9987011c0a14cb9997227aa660c6650d5932fe26b871e997b09141c44cbb888a316265cc79517fa32de5e7899e996b011c0a04cb388761f82658c83f12cd32be1ce87b2995b0e743d84cab92be1d1442189bd0fd132a63de8ca7977e26ba594c9fb1652325e4ef802300420cdc1af8c97119532964d988a2994719bc64e4ca197920d8a64fc9bf12bd327621d87e2992731645e2cb9b0b7d2e164d189369653040c4eb839d178a279c5948c9318862e1464dc9eb19332ff44968c97907a25946324c93820617744eb4c918bba1ee2612cb330b7d305e4df893296532f144f3810313ae0e7440b880d13e6280c33785dd184a0e743c48b8513ee27ac3a28bfd16521f7a5e2c10313ae0e7460b8bc514061e1c642c5dd0f652f1608189d7073a10ec64289f30bb62f143d94c85873a316464889bd0f66210c5c28c84982f324c3cd87a7182d324e08189d7073a324c5018787192b17743da4c938206275c1ce843b19221ed45e2c789170a27dc4f58bfd178a249a648c5d50bb627ac4f98bfd16523162612c7b5182f2fc43908c25182d2e163be89d1003a03ac5c28379191f0b7c1bd4c75970e257a60bcc75182d23ae42f898111d532361f087be988b1554622494d93562532604c02500423022431c34908020dda41bc07d106e218a645c74f13ed32263f384750ed21ac2643c3e7077532164938c5c990731b43ef4c818cca17aa63fc843137a31f639f87de98f705a43054c79925226cc4aa4c778cc61ac263acc5718c931ce0b483d698e3105c3ea48ab908222aa637c7590fbd22964d188a498db2efc4af4c6b8e4e1ed2634cc630f81319e33987e698cb009401186ea98c72bd44644c6195ea24aa62fc7450de931765fe89ea98b71d1437b4c598cde1f8a62bcc3b114531563ae87fa98a72efc4a94c518046008400f812306c6313e61f8872989b0c2c0484c4b9076255a624c92f0f8220fc4dc4b29965226f2623cc3f11e131162ab87de91cb23941fe4c178046007c3938c1698870e5c3d94c41934e1e5261fc9b3118d30f65d987de987726cc4b04c398246269c61bc95b10ed2f1e5e38790986b2e643f04c338c9230c626985b0985f2344616c9bf11dd30ae3c88c299076268243dc9ab10f5309e4d089a311e530964fb824f13b5308e3aa87e090fb26b443e4c218cde307e3a787de983b16fc2b087de98371d2c3ef4c19881a0f4260bc27513b53056464883b182726d43df4c118bae1eca607c9a5169a1bda606c3e10f81229e41e88a6981713442d84c098c461692603c72307421ec2167c3970692100424b83cd06ee0b3c17e820f056d30163cc87c11807267c600c9b313612ffe40b87ae97fb009401085a297f70e5c3d84bf9962623125fbc45516092fd64b086f717e720e44b64bf18e4e2f325f7c7270f5d2ed65da88a6961b2c344684be78b1e2f9a5f6c84317d726f43f04be98e4e1ec25f3c6370c09233e42088ce97cb2f844944be3918e2f8641c8bdf933e1e525eec41900dd2f6e41f892e97b3204c3d94bd78b462f564b2898b12592f4e1af892f17a3256c4664bcf936624a25e6c39b0f692f2e3758bc9967a232a5e3c99d178b210c4de8b9697871e643f08bc1933a2efe4df89bc977b1e6437a8b8713392eee3758b5796ae1e5a5dcc9a11346261a5dbc6130f812ed64c589a497672c344de4bb1933622725d7c2f90fc12eb642188dc97570cd43bb4ba990121f425d3c339174b008c010835e974726943cb4ba18ba21eba5cfc4dd0b7e158c37a4b9d8fd22e6e49b8b999346270a486c99b12192e5e3a787e0972b19dc26e85be9727135c37a4b5596aa231a5c8c41709412e3e4048b8d882e1f4a5c5c33907ce0d6a5c4c8c5170f26fc4b54b858efa1dec2da85b706f206745c1c54700dd2e063c3880b0bb61eca5bfc41300dd2d7e29e8b5e96fb0ba41574b7b922226ac47f4b6d8aee2db25bcc75f0aee02425bbc25d0e461c6a5bac92912c2168c37580c904420df25b9c7890f092dc64d78b6f937e25da5b6c30f01212dae371801a96d314fc16b806e96cf091410f4b65856a0f5a5b1c73d15b92d86139896b137e22825afc53f0fa12d763c183c30c092d6e15883d296b3167c26b84c1097d2d5e4b08b559366267a5a9c10b02122d2a5a8c3890dee2d3e46b8b4d931625c25a5c25504ae2bee57d8006969303242d04b47886e01f25a2c3d1039618125a1c1690c092d0622983d0967f135c2bd4b3d907a259259dc10307152ce61278388966f177453c4b358b861684599cb2912652cc61e8877d0ff92cbe349869101212cb641c88c706b92cae41380069653210c4934b15800e08c458a4b278c8a01ba592c34f06a2006a591c787100a1ffa590c85b163f016c58ec829109d2c6e39e86f69633208c0034b17800e2c5602d882313562132589c9bf11a12c1e583885896232c1c4564b0f92662c364218b0b933a1e42584c911160f26ac48e4b05869210041e84b03888a1f82580c3f10f7d2bfe2708afd8a4612fa57dc07d104e26b442d4af990b601f257bc7bd15eb20ec4da4af3846e0dea578c0eb0b6d) (ReplayFast.packedGroup 6 0xeb26a5c3d9045e291c6a883650442352a5bacb751ab6174c51f4d5b88de290c1178a47132208846ad8bab06f9356e6a78a6308de290c3cb89a7107e21dc4ce8843126623445ba80c90206356a6b2c6630c05356e050809f023e047413685cb14b6077c527838f085a170c24e866f0d4629ac4048d599a0e299a6aacb751a9e298c2378a43045e291c1108d5b147e1e5c4ce89a7108620fc46888771aaa0ddc1bf83350192040c1c6826d023d35565ba8d4f14c611bc52189b107b235646b38221045e291c6ad8a3f0f2e268441d88f31aca35526b7c335020635b6217838a9acb10345258417149e0f646b24d5987b211bc5218b751a9e298c4d889611aa235643734d6583be10bc2394d5b813e027403f8a0b01d60dec09d834d02253566306822f148e08842608d5b019203ac6ac8a3e9ab70dec3c185b89ab308bc5238d5b1aab172c52d4b759a9e298c2378a43045e291c112822d136226444b08929044201744ea8a531aba2eac6b28a5b16ea35541bd837701920f642d085d9147e03c405287971ada26844d38a67107620fc20b88f310ee35645274b75925226444d8846f148608b4112822f148e353c4b08a531aba35945d58221140e2744049808300c201744ea8d6d14ce352c51f8d710c1a35bc1be8b7501e2131c00b80a5017602dc003852510462094426805b0c36182452b4d719aba1b9c2d084c71a9935be110892912c226c42378a43045a08941178a471a9e298c4c88a53175635746b28d6d14ce10345258777068e105c52783d91a9628fc3cb89a7107e21dc4d0883b11e61b9c6acc225045a281c4e88093098e16740038823104a213402d81d91ab135b652d8a531aba281c4e8809300ba275437384c70bb228fc6a685a10c5a016c42688251046001c05280f11ad70df46b4c3d90f7d35965298bab04421a7c2ef8d650b4203241bd837d1a960f646b3c7c314cd35965d58a0713a2024c311862514ce016c42688251046352c6aa8377098e10340038a4b068e1dda6a5c1371a960df26b1c6230f79358612786f897d710ec5f54d5b87b2105c6ad8a4e9abf0d2c1a6801a9abb13243734d5b83be1e644d089a7107620fc47988771ab311dc13881229aa701744ea837706fe0d340784d4f88de290c1178a471362264449482211a9e354a6abc8d1137e21c26aacbab0b4603241bd4d538ba2294c2d18bab01920df41ec8d47149610346a8c7bf14cd353e2378a43044a08b44c88929140e274404985d10bae17745298a5b147e13242638d4d0b42189402d884d104a208c00383430eed34ee051809d0f5a34ea6a6ca0713a2024c06680d5162d352e2068d499496351e19f87769a870f641bb4833900a1f42237c221014202744198a5f08de298c391829d054609141cd83a5148e28fc19b8d43098228fc051809d02060e3446c883f127634ea6a2c4d70a15350e49485d11a4a294a6a0c43b1a7f0e2469ecc3511a911be23789610dcd34de0818a3e88df20cc030805f0e7211ba698c1d901a6047268cc9ad104d2cae0ef847688df34dc52f82210142027423782451a3111be11084c10f22267442188d1126634f40818a3f0212042c52d89a11076261c4ab88f312f2281c4e880931a620e242168d3f07320e7c5238a4f045208c421d843714d61e2c6a08d4308de31dc3b5858100fa174c42d8a531052131c5954c778e761da463b88029a871db43ba84770e8214cc0ee8b21964201f26a0c42d07b211ac1f8846d0eda299c39d87d71006183433186ac9a7f028404e8725054534c61348221140e274419f8337070634c45258a4705960b1c1cc886308e2293a69ec0a3013a1c9469dc50b1a73135c2e24d378f222674421893314be1c9426080a3013a17642858a3f1a6b135c699c1030b8934c6102833f068608cc4488825104622b40038cfd894e1cac67e87329a5f0b2c16384769a43040c1c648338e7a20ca68fc5d114a520ce13489610442281c4e880a1013a024c3738d1f14c61e444ce89a1134e210c41d883f12d6261c43b86f70dea1dac3b68245040212942998553058e0a646978a4704660e644488893112e28fc4128829106634844118847120a001c02284cb019a047a68fc4c10de2028c050809d0106020450587271a3d34be1348929118e281c4e880930f2226744d08843107623444b589870dee1bd43b5876d094a14cc2a98d2f1052209c4278901000e016c265833d019e0d740c385a09a5f0bac503809310b622f403e83231a5b10e40858d2b866e0e2a694c1d7087211d2693c0d306b9349606b85a29a470f6c2394d21940e274404980fb01fe2d2a68fc29d0a16099c00c84e89a3b093c37b4d1b8e9e32ca68cc7250539345e39287149a2b135c676cced0dcd344e3cb8d1199a22672687c84d00b5343633186da9a170fc46024d0998061e52683c7951a0b2bdc4d04d0388aa1272680c5dd147e33fe06b85a099fb0bd41574cfb8fc210b41e74cf98bae298a5ebcbd70dcd33de2df85a309ae33b258cc825163133d62ec8a3e99e71e4406b89a717b61682678c3f10f8133be06b835c99db13042854ceb85520ab42f585e902a6056428c8515162d1f9621a87e4922326ac4884425895e14ec26a4423884a01a42114ce98b1e1812673c7c119cb26bc671c843137a2c0a5eec41b17b93386130871a99bf098438b4cdd8ff6)) (q (ReplayFast.packedGroup 6 0x293c08185c3126624e449d8843107a20fc493897111b237643d787890f0e297c535824f08760e3a6edc32104ed3766051809d0e42297c127859f0df2375e2608dd09b8f2cd4331860d14b6371c523839d072e28fc5278dd58206077c2e18dc99266210c4a986ac9b8f294c04f809d1b8228fc09e83a50192290c2d08337125e20fc466822f06bd36ce0ef86ac966b03e43318b351b8a298a59aca530c1a198c6d98a4701f2371c51f80d71669371e52380f90146027c04e807f141601844ea8113066e005400b80b5017a02fc0a283a3149e371c46c883f1276172426b84d50a11371e040805f071610b42178db9149536ce04f809d00fe282c6d98dc714c604441ce81449b8f03e46e2cb0f0b8536ce03f8a0b016a044a6cfc0a3013a020c03f8a0b00c201744ea85f10cbe1a7432c8db3100e1ad46e48d9f1b8e37126e6cc1713393716051809f013a282c4ea8dcd147e04f405d8dc49b9b1e0c33180a1013e373424e83d1149e373c5254dd38b7e374626b85089b9f369c49d8103085e0cfc41f88d9071537363c186630102017c2168dcd127620fc46c810307160cfc15b83d514953736051809d00c227542df84d70a1212c426a4be597ca16826dac0c901ae0de45234d9f8be2018402e86590d6a197c03f80830d3a201c6d98a570ef6294c331860d1b3e36d451f87fd0e76369c4998843124e373467f8a469b9b24d441c8941140e2744049840d149633ac49a8dcb907225e43964dc980fe0174062816c9b730adc1eb4db594a6028c04f809d141627546dc8db5027a371e0608dc5803612dc25885089b73027c04e807f1416371404f809d019236e26cfc77b14a6198c04f809d1b3e28fc6e380c91b6a36e62d08371124e050c42180f91b71371e04f809d00fe282c6e2c13d0182044a6dac05d13aa02ec07a4d9f9b6a298c6cf8dc3948e370606b85a11b7f249c6dec1031b77210c6dcc9330b8536d61ec842d1b6a293c20b8a471b6f040c19b80d70b8636b66d6835c9b6b1e544ce899f1342210c41c883b126624a447985c30b42045c2394db3803200542f885989b3f1ecc23c808100fe103422f4d9b87360e5c5218a4f1af70c843b64d1f9af629ac2378baa8f4311bc3d08a6b0bae296c5d5c66f19051e8623787a11b35259634486da8f4311bc3748d7b0f4e017c03087390fa21a7c68f860d12ca20f4496895f1086263c3d687a10f4e353c041808100c2017c02e89d50b36196439087271a021d9452387fb17560dec2f8823d04261e1267bc46f00c2017c2e885d714a6296c67b87a71b6533de67b8db5100a367a6dac5d114a6175c52d846f00c2017c6d9c6e912ca20f449685a10c1a188c6d8ca671b5f1ce43e84dad982e231267bc5d714b617445298a6b0cde33dc63e4dab8b2e05aa67bc0a3013a26f44e188431076249c49b8cf69b5319043014c838e7e320c3744da78206170a6a7cd4f1b4b28fc2ee8d889b47267c6c7c83912c21ba26a7c0c908de353c5338d731b1e298a6d0c39b0f61363e2eb8a5b1b1e1ef44da883b1256168468f4d9f88de366e2eb8a5b14ce1ba44b1883b136a1ef46c7c6231a3d213602d851b122221326a7cd4f08de363c6cd8d9d9ae6298a6cdc06100be20146c94d998ba2298a6cbc63b0fa9363e6c78d4f1b2b018402f8d938e721f4a4bbc843127e25dc675872c9b1f353c030805f00ba363c6c987390fae16b432c4d9380c2017c3648d909b1f353c030805f1b1e18ec6c8c7390fad363e5358d4f022a020c040806100be01744ea8a5b1b0e298c4098739149e1cfc3eb81df0c1a16b407b80f1002a005c05d834d016e0adc29283d50c16292c33186ad18a61f926c6c46f0dd1362e292860a9a9f353c6c4ca631b0f11bc6b9cb570dd135c637287849a9f353c6bd48f9939211cc420c84111f1353e1ec8d4f022a11bc6b98d711b0b26f44218d8392be1ba26b9c46f1ae61ba44af884312d61c9c3908a4314be35f639e8d1c9ae7028c04e80831416018402e89d50ba203dc0788371002e1ec426a878909d2142a6b8c8051ae1353e0648a670bae296c68f8d498c4634ee62485a088df0884237883910e6234c4b68be114c6353c5278d3b1a92290c1178a471ae60d241bd80c90bba35f451f4d7384423524521822f148e35cc6c0c5dd147d35ce5278a4b1ae603246bec1031af935ce110809f013a0dec19a842f071603e409d8d6f147d34ee6a78a4f17c2298c237883911a635cc523839d147e34ec5258d7f885e35e619f8b3a9a772f84531846f1072234c6a78a4f1ae6291c1ce8a3f126a21cc1108349020635f4064837d1af2130469d4d7d823a077c6bdc5d714b535e61ec840d14ce35de3738d7595ea1efa6b9c7ad0442028404e822f14860e9414e8a3f048a0cdc6904d4f97c2298c6a783a1072e290c1178a469a9f0884237883912da2f845318d49148608bc52388631382353c6aa8817101a296c6b8ca6b1acf1cfc6adc66f0fbd3556050809f010201fc3d8849f0f0e119a6a7c22108de20e44b68be114c635243908d4e9aa30cfc1c54d4f88de20e44c2896d14be290c39e86f71a9709ac3b64d498142027414c82a3048a1c8c58d8a5e95eb2bd44b14be197c211ba5bac42d088a12742038a4a88df26442378a43045e291c5ba8d4b149e10046a44d4b932226c42378a431a9e35545ba8d4b08d2) (ReplayFast.packedGroup 6 0x1e0c3c080830102017c3ca899f107225843b282b707a617e437384c11cab138c25f4e5394ce393e3068d069c57183402f805d0f9a299c715834908562034718cd0714c538ae3e683d91c62202c7158a669c631f34096808300c20174330865d0b1e38c43c388030f0a38f4725c01702d2362a71ec08301022dac3b24e318f9a299c1ec8e2b9c56298a717c103023938ae3068c04994b0adc1e7412d9c5604b471e8a631c6238bc331860d010601fc72586b90fea296c34b85f5149e299c6528e4f12aa20e44d88c0d0f82292c1ec8e229c3b027c04e8e1c9c9f027c04e86ad03be28fc70ec5d1073a3872652ca4f14ce028c04f809d148e0fc419b8ca50f8226bc4d889b5108620e441d893312aa2324356835d03be032451f85d10a1e04f426b80f90b8d392e7158a4f1c5e38f45318787025a198c3068e4f1c961eba727c60d1c62299c71e8a631c56293c6528a470f7a38ac5278e2f1c7a298c3c3812d0cc618344d789b1108620e449989551c9e296c2e68caf1ca3369c51f4e4f8d5a077c51f85d1195d32961f8872714860c843908a5f049e08bc3e38273194a26c26ebcdd70dcd392e2ea85cd147e375452d4e2b9c5e38f4531880d0f0e38c4533812d0c1a38ac216845514960cfc7258e3f0f82291c1ec8e4d872e3902725c9af1086234469b8e458ba21eca69bc3a31a6e0e2a715ce2f1c7a298c40680a1013e127c24e839707420f645238a43066e38ac7224e4990762324723c22f06b539161ec8e3114ce18343e04e43936a38e2720c0a1013e125c3fa84a09c0f381c09e4e3f87ce1f0271ecd091c6238ee5338e398c1a1ef271bc839136233c271ac83913621ef2719cc1712a538c6096808300fe190432586969c5f04b4041807f0d3618dc34e4e2d970e26ba715c22f1376233c1ad4e298ed6389e4de8e25937e260a711c34907a138861e883d31c3f0d3c15b4e1d81d6051270dcca70f8138663de8ca70fbd385e6548c7c9c2b22ac13c4e138d5a1f04708cc0112a9382e39e86f4993f201412783371c16327c6fd4e0f866e0d6a6ffc0c91bfd38362168e099c121db2705c8d112d60e2437b842d1c131cec3fe4e078b5e1422702c4d70a1d380e1d480eb075938060ef8a3e9bff13042db4dfd9bd61e126fdc22f0dd137e664f88d09bef1e546facc7f133937ce1ce8397147e36cc5274ddf81ae0d7a6cfc7271a3a290a680c72714852fce12787770dee2fcc4c84b59887632745a3c389107b270c416c9a311a920a64e18827934625ba412c7210f5d208e4e38bdb0b3d04b6041807f025a377c34d412d80c2017409686610d12197a096cd9f14a6198c306808300fe282c4ea8ddf14b61a5c41e85e10be617d409687790efa1e1c3c587f714c6177c52f88270f2a26744cf8b59108620e449989290b86168407c80c91046031c0ff801a90470d5408a8a0713a226744cf89a1108620e441d89331252255c2e185bf0b3e168405384a5000e208c412886b01b605f43564827822a298c331860d140e27440498a0b13aa291c19b8795133a267c5ac88431072234449989290b8616fc2cf85a101f2029c08584a509ba03245a580c70712006c0ff882d000e292c41383d11052101c42d8b47149d04b603f80831bbe1a5c2f98a53107a367c331812d1a02298c3c086630c1a282c4ea879516b22c946f94b59933a267c4218839126624a45ac85be9be7298c5258de78f2a263e4ce88dd9086263c6a3482d948e281c4e88093133a267c4d08843107220ec46e89331252255c2e185bf0b3e1684053810b094a0364003882310562094416888b10fe05746f3846903c21ab26f3ca47149e10bc6b7c3db077534063068d01100a1e843d84d018bba294c51f8d01148e0d241cb8a4b149e369c41f8d6e9a0336fc680483f9276256c46c412d9b3e1e1403f80831bbe1a5c2fa883d0cc61834096883f1bcd37b66a38389132226cc4694de7907a379c6f687a114c537b66ef883d0f1e177c04f809d1a9e37ac6f6813b072a1e545238df1933a37be19b8cd09bdb01fc50581129bd7005400b86e4907f20243c28b6b1a9e031c07c883f0dfa1ff422a8a4b0b86351c6c3c9351366264241fc80914a6018402f87390fa6105c2038a4714960ce441f8d1314c520fe67b87b101ae0e8c51f412d8f0a01fc5058a4f1b0e298c402883f16d6353c06387a10f6204b4088483f907e296a662ccc5125120fe52985dd1bce28fc3d6872703be290c19086ad12aa256441c883f125223dc2d0847707b236d26f4c5bf1666167a6f3c0a3013a378c6f2c4b90966142a6f1c0a3013a020c505806113aa13a426a850a97c32f843744b6b941627543708b6a9bbf1ad441e4b358982142241eca53107a298c59a86630c1a377c6f0ca3f1b7b1e546de899c9bbf027c04e813d1b8f03245f24c4b83be1e543568c4b134120f6041807f00c2017441e86b90d362014330483d94a6027459a809f107a050c51f87b30cc61834041807f0efa1e1c34d869d1b4e18ec4998a671086249c4d785a11b6a370e1ec87c0907b2cd452986630c1a028c04f809d0106282c02e89d51b8e1ae441e8dc3147e04f407a80171bbe1ebc3c484e90a1d377e051809d0106282c03089d509aa1c842748508984b30942d04dc3907a370a6eec4d70146027428484c11bb308bc375483d873a0e6c1cb8a3f1486))) (q (q (ReplayFast.packedGroup 6 0x32c46ee4df39d4a16fa4dec60d025a1e8471d8cf50c76296c3208ecf14a524ae04f809d138626f44d189bf125624dc4a985a10b861ab46f980c9022e03e409d8a3e9d9f297c04080830eca1cf47658a6b0cde1f7c4e189bd134626fc495893712a6170c35685dd147e3b3608b85a09d9720143c387fa9d8f0cdc59d4e3b8f42297c39e8e3a9d870c843ba4e3b8c1a299c7638e3b1d52130457bc6e715ee258a71dc7a114be1bd44b689b3136238ea754c0a3013a374274ac9a30982258c3734d5f93aa282c6af4d958f7a3606630859e9073268c49547a18e421e843c487af0f121e846c08a6719ea04b43068d9514a618dc52d87b51d5220e44068a4b149e0f843e189b1136623c47618e949d53296c5338a6b1b6b19bc70b4d958f121e846c08a6700c20174306859b0cc21ef44058817135e29ac5278beb937e1cfc5f54d8199ea028c04e863b14b61ebc4028a6b0e7e19bc75447a18f1233d409687a10efe1e046ca8d4f1d8e19045298cf71b0233d43208a53013e02743e687ab027636d451f4ec780ba01847634ec99346258a3d0c0610f420174763c5d70ba21982762c93b12b6271c3ef47a199ea1e8431d8a5b0f1202040418ec5100a29ac3b3866f0e7e1c543ef84d717893b16096878919ea19045298d8180be018467b87390fa63b1452380d71b013b16040807f081a2e4422f87ff1a3d365604180611b2a2daa43ac9a310e93b0e216842f0ffe20345274ec1901a1eca75fc473185e0e2a75ec1df064211d275dc3371d6a33c275ccc5f1c5a1ef275bc74f1a393ad64da882d07153ace47d88da92b311144ac842f14d620245274eb180fe0174757c0c302d53ab61cf84969d572dac743cc5f14bd39ce05e83d09b2b005c05e8d8a99eb04b4051809f00ba018467a8d950cb2197c36e8d991ce620545358a63149e38f621d8e078e7e2f0a6caccf514ae028c04f809d1d0e192c52d8d9514c619943c88e3d133a28fc4df89330b7e170c26b80f91c0d3aa63ef89c3134624dc70285be9d4f16fc37a8ea5969a24e2751c0a3013a282c041850f0a22133c2744ea18dce3a7e26085109d3b2f043ef4e9b97661f8a700c3530f09366e3c989a11346270c60f4d9599ea04b47008d9514d6020404187870ff61ebc3908764993f297c3c387af0f661c9c5218e9b1346261c6cd8c9f148d3a6e4b78d9e9d3339d447a4d959d0e192c52d8e0119ea295c3348d95149e2e445238e990f660cdc5ba87e31386268c46a8d3696eb028404f8b749d332e44523878914be3a5e19b8b998e8a1ddc3ef8b991325365652b86691b2a0f6421d8c9d138626f44d189bf12de23bc74a87b30f721e2452f87451b3d3a56239847103be0c8451f83a514853a4e52187270a1d3a4662f88290fc53806743864b14b6295c4028a6b0cd2204c5278cf51d22270c4de89a3137e24dc477843b1cf2028c04f809d0a12143c2d7872714860c8423a87a9028a3802748ca570cd231f2747c8290fbd3a3639087b49d0f04b40518cf5013e0174030865d0dba295c3068e8710753a2e3de89b5134624dc2df4e8981f204f451f4e8794ce202c5358e858cf2385a741c25d0e2d3a0621d8d2a9cff26fc4de8e7d8e7e1f8273dcb0f0b7d39e626b85be9cef27143b98e7593162622739c8110db939c63c88cb70b3d366640386dc97a324bc5e8835c99f310d43f04cf59b3233d467c4e6f8206369c21d8e67907e0e2a5c8c0a1013e0e5c5c84e57802a00642cc4cf59b321b24096805d00c2183472b8e6714a6197c52b867914d619ec33b8795133e26944ce89b3131626fc494897111a224cc2d08e6f14be1e2c3ff842d19ea017c030838b066e0cfc5238a4b081a364a737ce6f085a200439d8e710b7a0e1c37d4e71940e024c4e885c509b6176451f80cd16961bda737ca070126274467a85c5071e0e2c26d8343169533d60818cf49cdb26cc4c887769cd70e2c5a983889cd3217403e4e678b963662732c0c901f204ea72bcd990f2a1764728c99d137e24cc7284d9994ae017403086590ba6395c6cc4e638f5a127a72bca3f14b6394e3ca8e3d933a26fc4998e318cca369a715cc530d592566050809f085a10bc24f8a4e9087256c4ac48398c1a018402e8a67107219744058e30907320e4405883b9ca6298a41cca671c56115452787ef085a04b43068a0b00c201744ea8a5b0cc2163c4218785066a2c941a483c7148e182c1f884af0f8226c44da8839107623c44cf88c908e60d740ef80c9147e16dc2ea8dd78f2a298a421ce2b08aa0174030866114ce20842c7812d0c1a020c0308e4b16d6297c39e80a3013a1ef44d789b5108620ec4b589630dea17446eb4e2b825a018402e8e2b1cae20143c3880d1016299c4018a4f0cba198473187811c7a0f42731c58f0c1a282c4ea8785066a2c941a48a4707e21f1c4da883b11920d741ad80c908de396e26785b69caf298c715860d0146027404180811416017c72b877d0f160f3c1e88a5f054a396c15b873d003213a472f8a670c82294c3c8899f107224a44b0859f098239865f085089cbf1ef472ecb710e59396e040807f00be017472d4e579c5604b4040807f00be01744018e57079e0f4471e8e5b82da005415b4e3d8bee05a471e87849caf298c1a8834f025a200c715808100fe017c02e8e5702da396615b83d29caf0d3c50589d5164a) (ReplayFast.packedGroup 6 0x11c7868ac91e3e3c927a0c2d3056d3c7e3c58f2915953c4e27e82690f121e1c5658f1315a138162be8e04965f113c37981b50b8d2c1e10b8215079d13f627e8329062629445108f1f159a1e444d289a11316268c4c489c3165e2b4479e869f102a2b3c68387750eda3bac29a8c450b0a1d345834f3d8e7e3ce2597c80f165e2b22792cd6715a13c7e189880d102e2b44564873f1e37356c713876c9e331a9c3ba4e25808e17740a14b2f934a262c4c4899f136626c45118a5310122b3c3b6873b10062cbc63bcac711ab184c3de44fd98ee13f41ec8401080e2a6c567833711aa2b343c8899f133a26cc4df88c711a20d6c78f8221048a0a8c1c680471b47040c53a48d5866e325453a81030f7e26d44d188c911aa0d6c1c68221048a0a6a27ecc77092e073c27e8acd0f22269c4ad88771df20a8c1108da289fb31dc1348a2314a627b44068817192a2b445648f130cde2b2c27e8e24964b2e6c6d344fd9e4e1e043c18b250f6a138c27e871b0e2a12fc12f85730ecd38961518221190531de3938acd0f22267c4d989b11c4a1c9c5668791134e256c43b87251596125c0e78ef918ee3c945684c77892e073c404880f159e31dc5644ef98082011c53a8e738206048263bc99f1366258437482210dce26844d18957134a262c4b88989144629444f58a5305323c64122873b18ee1be4401877509b6198c2c186ad099618a43098903158e266c5978851060a016c1e7823106922a6a710cc7d059f329c3df4297852e0ca4195849114460b3c08981c11c410b3e00a8351017a0adc1e64297852e3be45688f1b159639cc3c482ce9ce72b345118e73159e27b440c8f3d022206ec3c88497133e0f6479fc9b313621efa79ec0470bb207cc0a284971e0b02d47824e73880e125c73981bb02250b3e07c8a2313da204c5678c95021e044400a80bd03760b3c24b8a9b07b2100c19b87bf048226d414d89a3048a23541c64f2f85a60f3a78dc6f1052e09a451187451e262b3478d810f02220054045879104ce269459e8f2e9e37011c78d4f138e8a11a452889eb1026205c5678ac91ab6270c4e089c51e26268c4d9898b1206258c4b789b11312266c3748c5b0f7e1db445f825705960c8a77cc29701f2288c4068acd0f22267c4ce89b3137e258446886e904420a6c1518245008e043c05e838d160a0cdc54d429794461c943938acb1df2124414b8f2515a23cf4739877d022607041e84f259e4a2b3279ecacd144639cc089879103923c6439d88029df31c9c5668725159603e423483af04d2288c5288a211e7a2b444078ac90f22267c4d2899d1366262c4df896113122344374822110c62a6c19b838d0716091412b8299008e04440d0844f1df13cf63938acd0e4a2b2c51187451e7220545678f3d022207240dd87911a0e3c6430685030a0a1b5a79ec727159a1c945658f3b808e3c9279ccacd15923cde3378c3c9e6b095437b48eb8b161b5a227c7470e9201f4475844e9e6708841514f238e8a1e4c4cf89a51366262c4d889891e462b3c20384991e630c4c3b64b07960e01f2797c29b1e5b08843744f2b8cc630f2794c73d1e313c9e1e88f11092d3c963c987451e313c7e1ec84911e3d3c8e3b687bf06263c861ec84989e3f0d6c110829a9ce70d447394f1d842a099a78dc7931e33267c4d289b3131625844c489711e2f1ba43b686f704420c4c78ac24505313c1e26b8f069e271d144e189c51346262c4b1896f13121b9c62f876b0a6612942654f118372062c0fb4f0f83da059c0e64f0d808e07cc2ec81429e170a943964f0989823c1e2be85089c4b0f6420387bf159d25ae712896a9e0b100420280f49e071ff43ff857903920242780c76d1dff1efc77ecc0113093bee4e187de8e6f01f476888448e6b1cd403687369bfb03146fe4ef98ed61db43748581058e0c8c03e8ed1117524264d589089def0cfc22283ba9deb01ac03487389de7163c32087d519d23bc630182e3031e2d7c037446389ca1c6a230c46301161182777c1df1b4e11cc616cc2d12653bb64da89570c521f040bf86ac9dd71134774c6830fc53b9e7148b02986b30d44b74ee586120ada771cb5506b53b8632a865300dd3b7e327865100dd3b7633686b11db7154c2df4ed980d601b42104ed786f60ddc0cc80f09dab0cfc2178388989b00f46264ed3805200b42db4c4f989e0d72767c22f1d9e37ea6c3ca33012112ee3028607097614926a3cd471b0e369a768c9ab10b13b3e5e4835a9d1312bc2924e3b8ba22b5a6eec6f518ea1b9a658c7771b0e16fa64fc029005a16e2495c8030ff61154410483b92521e8441d49298f42298c67a863b0c82294c051809d0c1a1e447388929133a130451f85df137e14244998d34925333d43208a530f42298c051809f013a18343c88e71133e267426089b3137e258449489330b42032464f8509027a135c4954c9f8f422f8453149bd86720d6a497c59f17aa1baa495c0f90b891e863d08a5f137a33d471d864114a618ec52d812d0c1a24bc5238c9f14d619bc4958c7c993f297c402873d193d24be529809f013a01fc02e89d500c224bc53588050f0e1ffc39e8cb11d521bd44b689711366262c49489390b42171406480d71d1132c626a8425002e12cc2ca860b0f0a0f1c0b5492f8146027433787451d4e135c754850f09821c9c2cf8a43125e)) (q (ReplayFast.packedGroup 6 0xe947124c1986923062670c6e319c12de601f8b7883c3025c0f041e5812e07920f1c09703c5037601080dc864702641914233804608ca12cc03504b1137e01b84de899700942654585813616125bbc6e316ed010e00f8042808b007c02240db8042036a7a2c2d31e8938264098e089e230e5c43149b1814226c25c8c8131721336e0168cda89d300fc274458d81461632077c02901dd03ce01480f281e300a407840f5805203d2196c0a106590cc605083308667028419941f5813e07d20fdc09f03f5012601c804883fb027c0fe4b7d85822df20fbc09f03ed2db601f8b6c822300ec088410f8076043a132c03d04c9098e01e8262822700ec08940f7805203da197c0a1065d090e015824283f3027c0fc4267807a099a26ac02d09a909060158240847b00ac11e423f805608fa744c09f1e2124ce29d8e88884b00b421248d182061e544ce89bf11a224cc7abc38f048a34e438e4f55846e08ec15b4f53868208cc37449b185a20cba4b1c1df08e525860ce8661126f01b4215428385062582379c4071b2d0a0e49b878915960a0c22a8ad10e8a10b43f089c31346258c4c986f307423cb443146f38de62a6a49bc93712c1236e46d88fb139239f24c4ce270fc124de49b83a117d124de49b896185061154568842d1c0e2b3249bc81715920a0c22a8ad1090a2584391842d0cde31644e189a3126e1ed42ee896f9b4e29d24b0c28308aa2b442168acb12c22f1c566496195960a0c22a8ad1085a11a41348a5113d6204c56787450fc2270c4e089c5134626cc4c5896312de26c44c4874518b61ba462f82570dce1efc165896092fb262c4be4f5184fa142a7a7c44b0fc13d3602381449e97135c38d4c078f12301a7a4cac90cde37da464c9a311913d1e1ec8f289e7b19e45634979936625e279cc18b093534663378d189e3b1e2c3fe485b8f122fa2427c7870ff91d563aa807d10b626b44278f1c9e531e54793cf3f133d3b46768807c9e4b0b5c15b4f238c520fe43e04f1d8f7e1ef41fc83f70c4e016a78ac2fb05f20e22789c44d0cea1f8a786c0d307f20d72781cc2b130d215602d894f10a93bfe33c85be9df3184c5634d19866e040c1c6883f0b8d3456600893499db0e1c08e4b1d87b23c024c8ceff0ed52586252896092e3346400349618eda1dac19185331182132c482c94f1209240e565874f15a1231e191805b163a22f244ec05b0996214443bc99b1205217617682eb07110a0e14183a1159a0e4c54d88599be21e4a3dbc9b313221bce19b8776889f0f5c14bc08b056d0a0e22782970f6e1bcc53a810310b22b343cb899f1366231c4ce89bf11a2269c4ad887712e20c4c49989a5131626244b0877904d22944510876d0eea1cec676857d0aae2b443c68f230e9a21742e38d1509ae0a0c38c485d8d061f7403e838f071621741a0899b113a0962676c73b1002198c6d3444f852e1edc3798a75020621645668797133e26cc463899d137e23444d3895b10ee25c41898933134a262c4c48469075e1c941468acb0f1a218c54d8337089d24064d6890092e3126424f83d90802073c54d8ef9066e0d6c4b8838c90b31bcc3db877d052e288c52989ed0f121e1c39387b915962b442eb8ac910b20c4c3a28f1a90b3126424f8401080a100c78881f707ae022c7a28f1d05351bce3db8297008e2684566885906261bcc3c88f03133e26944d9898b12c226243ba857d0dd2088414f871319d93c1626086e69a2b34542e34f0395963ca43c846f3852e1edc4d0885906262b3423483af0e4a0a34565878d10c62a6c19b8797134a26744c589bf13122344499844f8eda1f6c5288a210e76200433185c30b7e042c379844f0711382620387d290b30a5c4d08acd008e11a41d78a51144212641ec840115360cdc42c49a18e4e32423dbc2970f6e0c4c4d08acd0f2e26944c589891c122b44597c73f0ed9268614b8be88f6f1edc53a8103052e126424f83d90802073c54d833717d22b343cb899f133a269c4d989bf12b6231c468887706b60e3477c897184423c523dbc29712e20c4c19487b7159a2cbc7868ac90f2226944d0898b134626244e18e091e492cbe14b87b7008e288c52989ed1e062b4479e85d903e60514782849a8f6f1c9c2ee87b692e3011c14b8469075e2944510849907b2100454d833709fa2b3442cc791133e26944ce89b3131626fc463897111a20d6c11082a305321c941228acb0da30e3462d83890216113c37b44fd8e4e325214bc4fd0efa1b4424883cf092a0cac1898f13159a0a5c3c889a712b621dc4ce89bf126623444d2898b13121de423483af14a228844f68f2706f22a6c19b8f4314ea040c1c5838d05ee09145978ad10f1a11343928f45053e010477c811f01a63ce434f81e5111626ac3b688590e9601f279ccacd0f2226744df893315923ce4337873b0b8e135c38c4f45841e0902597c46914a228843ed878b15962cbc3b64f43808e04ea793c4fd0efa1b4424883cf07a20cac19489ed016e063407a8863046e0ada78fc3cf060a0ada368cf13159a1e444d3895b10ee267c4d989b109fa3c7c7a1878d0e4a1df45298f27102a2b3c3df83d9092e073c36886d31df2143c38982a09e4f3c9c20388189e873c7c7898acd0f22267c4d989b109fa1df45298809101e2b3c6b48f269e3f3c4c56682970f2226844d189c309fa) (q (ReplayFast.packedGroup 6 0x8bc6c1ccd11b05416e59e86e8a0b339b449a5057812a026413c42f985de0be413950558f2a267c5e790548b4b3b4457c8d0f203a13242d250559da239a457c8d0f203a130c415905381a22f92261c4c30b3d41461ec87d4a09f3114354504d977e3d82825c745157d33663238cd8a093270c823cec91bf532461d18c90a08b177441250438eda1dac18b8f80a08319bc7d3503f81ae258c623835ca07b0f6c81dc1d708e540e60818a6ca06f3ed43ef503586720f94819c0d906b940c60df849ca05f004c007803ca04f160c3b5441b88362f745af85490c12409c2dc502d820629fa815c66f20553bc63ea87d11de21812815c22f190540a62b889329de719043ea87d105c6163c64f8ef3204a06640378b5f0c12409e05b8f62a04b163c32085d10b69408e39f8b02a0431d1456e501f86261dca80ec6250c422c7a7fdc3391ff5406e1068262a0331d145815017888e40563ab87e0a0272f241af4bd381ae2f4c67f501184d63e1a807c4490fc5403652e8a2d1641402e1179009987630fc3758dff06bd401e126824915f540162be86a8a0070754800ced111fd3ffe7f58a909ffb1e4c5724ffb87c608ae115835a9ff3242447f4ff786422caa7fac9111a1d3fce470894319d60ee27f8c19d0cb13fbe62c89631fdb21044e44feb864211c27f4c3a30f713f9e222838a9fcb2c947af4fe3938231f27f0c22f1ae53f7e224844716413f763ca8aec9fb7045c3564fd99fa23d7a412c78910490b3611683dd06360aa41664fd79bf62a527eacda715013f4e2228c591fa3270c7e7c33f11053f360ac8b169f9717547dc4fc98136025c3584fc797ba1f4a7e2c8e31f5e17aa52bca570026003c00889229f873e4c54f4fc187b63efe19089be9f7b3acc1c44fbb8f2a2b5a7dcc3a30f653ede3f18fb59f4a27027d9c7870ffd3ec67c7815a9f5f170c0d58e6d02b60cec415887e9f5b2d7c25f85490a8e1f427d5c835111d243e01b855909be001c4874fa98e421ec27d3cfa513823d7a7d2c3391cd93e8e31084c90b3d3e8619f8e6c9f3f20ac48a4f9d8cca2a727cdcac91f3319945634f979106270a7cacab7154e3e4e3c883391a21222e44581e09f2333444624f8f90fa2be27c6cbb31ebd3e2e1ed89ce9f133e24337867915a53e26571866515b53e1e19f83889f0b15ac2ba850e9f0710bc1f084709f03160c2c08b209eff1cf43964f7d81da10541bc4f7b8206171a7bcc1c502d93dde0df81f69eeb0c24186821e9ee7098438f4f718aea15c425f4f6f810a022434b4f6d839204427b5c1df0d5d3da62ba84e89ec33d7c7b04f6795d23d9639e872a9ec707140b54f61993a2aa27afc4450fc5358654a8d6115d13d76045869a9eb700ac014837a8d330d2c3c246958d32023434a4f598112021434d4f5389a614227a2c4cf0a11391e0e4811296ef1b8438a4a3b86961e141098376946f0de41bf834b047928ce004800b06a5289e0818a76936326c451387bc945f16dc0cd85b094570d342c98784944f1efc1f38a9f0c262a72511c0eb027d287e49186131315280600a834d1401286e38b84f50e3d285e1f38c151411284e035816a941f00ac014837e941700fc01e871e941308bc5c54a0181ca27c61bd837905be08f24d8c9b10f7927562e88e8c939f0ce472349cb885e11c24dfc33f085e093c1c489b3985e11c24d8caaf0c262ab24d6c24f04ee369c02149ab845a1ba24d1c3371ea5006e4f6801a932b27a44ca49939402264a4c5c9f5131526064fe898092b728144ad494f93c2253a4a2c9d9128925064fc8940927f277449f493b93ca24ea491c9f11245266e3c48b7681232754048491b93aa246a48bc9d3122d00e60138038805f273401748ed803a23b24ccc02b1e89265e17e89b08093009c0244043812a010a022c0950089010e0188042808b00c40224091939e0242009c013012100460088090801f003c048401b9446006a4caca1f0035264e51b801a931728ac00d49819466006a4adca3b0035253e50b801a928b283c00d4941945e006a49fca13003524ee50d801a9247289c00d491b9416006a48bca090035021e043801a810b021400d403f807e006a01ec03d003500e601c801a805f00bc00d48ed9396006a044c089003500ee01d801a80b723b402d400791da001a461c8ed118522d647688b4913323b444c407d929e01f2418c94f1061244e4a7892291fb253c48b484b929e212a429c98110a520d64c08834905f2604417482b933620aa44ac99b112921b64cd886c9093266c42448fb935a244a457c9ad115d224e4d68892915b26ac45648839346220a255c9a30955219e4d98866816726cc05948e39366250246fc9b311bd22e64df893e836f23ec0db485f91f6217a45bc8fb11c521e647d887890cb256c432418992b6062242bc95b10ad22264ad8944910f256c49d42cd93160b323bbc9990eed22164cb87769107264c3bb4869932a1dda2b2c91b0ac912ae47e84aa859b22e41664867916e0b320dbc889036d219644381b690c322140db418991060622059c8650165217e43480b290af219c059407d90c201f2429c85f00f9016e42b805a90a3214402d483590a6016a003c835000d20c64188006905f20bc003482b9056001a5a9c03316a52d2e01a8b4a9bfb030c6fe4e4b8b2e392a66ec03f19b926861d289a09c4b) (ReplayFast.packedGroup 6 0xb54215517f866e0d7c1ae83f1158a0e841178a94a2fb23144668c17186e171408f917b89ae0104286517987a20b541eb5177936a2c028bac0c901ae16dc56846d1866e37ec767824f12be0fc45c38b130da145ce1f08fbe9d6b040c75a4f039e061daa5fac24f17e945c61788207055d45be71183d5060e3c928b6c77f226b44d4373516b88760cdc75a8b00a2bf0c844e089c5180239d48af8774a2d31cfc37391679af6459661d8984a1ff161487f891ea2c70fd40ec8476a2c30e2c8a084391da1457e3df83f307ea0f843de915d0a6a01e42a885530aae15543178d0f1af621ec4c38985170a238c2f7815b015a17228aec7bf0f7a0fd41f985352229389e76486e88fcb1f947138d7aa257192c3e887d505c644ac03785450daa1b7c245915b837e07d2895c195033244aa8acc52f0995455e83586e6a2ab296c008800f1315454e19d8882962b08a458a514f87ee1efa75cc33b1cd9352e3a28d4b0fbe453c37a8ddd1d7225b441380250a6e30ec60089870dd21efc888876b030e0b2c02d8c450d4224942c2514f8e8a352c3f0914f130e209c62d83811105454601b9150a29f1d146a587df0abe00dc3f0914f036a44443b58ed1123a454c3738b3d136e1ef429a86a10b09454e2af85330cde16126a5c745138627044e28ec9104e300473a86e90dce319462d8d4b0f7a1efc888876d0596080429b82eb030e2c7c42a88bd112e0c8c5808232a2a32c7c8a2514f8e8a0bdc1768c5b229b25ac3b6514b87ce18648305149872a218a8a3c75d100545162af9143836a2be28a0c38b05ee0e3289fc0cb067a0d725bfcf7d16fd44f6023850ca2770044009803aa27307cc0a25137805200b42dd5135898216c2899c64b0c6e2b62898c0d721412d565aa835c97db2fb44d7512f81ae047a896c8171f954246010801f16522e9484889d6a1d721e449e4f91a1d63e42893c9af117217a2873c8b713753e468088f9120922a4c87385d7224d44a65ed8884a24f198c40883af2252449c33c8a8aa2530ce439f84450fc2270c416838b1022198c33c8103151629b431d81f30db1439e89490e6a257204432585bb0b6a1b7c3bd84f90f5d44a663e89c3170a44a42ed8da714d944a619c844518fa270c416838b1022040c53683a30f661e245cc8a8ea24f18ec36c87d10faa0654892c2e30841448e2c786370b6941268249022a2431e243d7511f8b9a1eca7c8cf911f262a4288ec91d0b09446e3738c6d18f9444604d80990ee53ffe1179056825b04b488d4fa7805200b44f6864b0b7504b604f80a3025a1b7a7c8cfff22220ce480883af1f4e43345758a6313fa198c33c8ad70c76106c566822f223a17647c8511d845e1b640f98f9194fa035c7c8511b813e028c36e5119806e00cc2e251179bea432a88ac58500b62492844c33907ca4222889c4c91bb13f8e7368fe2a22340448888fff888a1cfc3f089c3139230a44208ffea2232054865899d221f2efc8114fff8f222b041ed8ffea21b11248848d0f2217189c3de51098c52441e1f587c0863b0c743ba51058716040c5375103970a20e476685c29a97316c6a586e89fb720e45c288430b423f6c2e14e119c221ef2880c1df08e9092612486f6a1ff26ac58f50fb87b60c8487d49cb8642272a87dd0fb1f1543f64248850a1f730fc47889caa1f3163c32085b4a1ef110c57c50bfa17e078a87ac8c906b943ae22290eb1cf943ce60088d298c7318c1ae50f18b1e3e22877c31d0ed943b604d8f80a1d72704874cc012131439e5438fb7886a3eda872c6090c0a40a42d850e387463a363c48e8ca1c303e42e14e8d8bba3a3286fc4351cf9437621a90db87b63faa86cc4350fc5435e2b4858c93ab1e244ea50d5a0521822869cf630c11430e86186029807188c3ca8c031c7d43262c186a89f57185486441e18d5a1aa40d281e10b063eaa868c435219f0f6c4b150cd9766408a865c79515d543260a985ea997f091465f50c78e9e2b9a862d0b90c11430e0e28608a183078485fc853111d42f64998608a1771ac429a86aca173063405b80eea16f237c47850b5831a02dc0b590b3895e14ec04685249a4f0ce41f28d26a07f0ce481f444987d21efa223c449088e2be2858c4451af13f9e19f8fe6a15f0f844b150ad948e003c0098011129d3be63118ef8a1573f2482786ad11173b440be888aa153065c0a250a78c2619a471f8ca70fc542960d580ad02b9428e0da866d15f118be3178835129134266849098a1432f8c1ae509f802224fa84ec0111301426e3ca8a30a1330f9c3df50979372425642186aca127008400f8103023d42464668c37023d423e05685c2a11b0ce47fd835d106a02a4440815ca117069c356508981b20d82843c0d10b41421662d9083969a21a260ec681183942062b085bea0cb1a045e28c6ea09f19cc8275011a0ca4044553441b8c821f443ea858f08363bc2808ca9f1506111433787e313863b2441689c51cea404283fc7890e3d41f66bd8a98a0231ba439f90110ed941ee3a28aa0a0f3183482850779da22be480e8be50b3e13242638d0f019e25c283ac0a7071541ce47d8af8a0df19bc2e15065a0ca41ba838c6631bed41be546906d86724172835ccd112bd41a680e8cfea0cf0ce46685065a082418a81fc3db207d3e467c8835ea0c70ce482f506197a2168282fca9520bb))))) (q (q (q (ReplayFast.packedGroup 6 0x24fc47989ca9da71e0c2e68ed29b270cd4081834913ca364c1cb918f13d1474e39089f89b27364c64251c7902e30462eb8c4294671c8c1decd4b12810d96642877d10223044642881114661f541ec8783193e27b419a800d001600241b2894f077a198c6d689d9074a46fe767893ea35f20944fc4dad81ae36b46d34b5d845e0c8471388f308e10ef6004800b190a204451987d506ca0d4c00683bd16ba248a1dec00b00120034642881114661f541b2894f066a0f648df893f045e0d6c4628bbf235e0d4c4f483bd140a19e464e51bf866a00340058009074a0e841a9894513d20ef450286791cdd28ce64288110efa003400580090c1a192c31d89ed124646fc2eb87af104a1c9c4a0893f23a628cc26391c6a3a700b4013800d0d6e42167b485089467474c19a824f146642145024a338efa0cd43ff83bd085a28cc8d5839d13b1474e3be833513a6273400e86770cf228143ff842d22f639aa8e3c59f238b24b459e86e6a37f32144088d938efa3042642c77d0f06018c0168029004e0034005800913ea321430691c7132646fc6c991c50f6616dc40987cd13da27a4507894f234627648e4c145028206ec0fc51c58012002c00691c7132627d4006800b001246fc2ee91c912893d6e006800b00121c8c82e893e9b27364c5028009001600348e38993190a1e0c8e28f5aa3a300b4013806721af143486b8510a347077c6628cfe9eb727d44f691bf0c1a003400580091eb625148d18353066a0e5c73789e8a3930cd48ddce6d237324d46d351a3801a002c00483491b82253a7adc335074646e26c9c9f50012002c00691c7132646fc642860d00c600a40138d931eb60d244a78e47234646ec4f68dc113b20e8c8d091a8a3771e0c8e251a39eb63214004800b001a471c4c98d931c8e20144fa91bf0efa1ecc2e8800b001200341a4894f0c1a1df40318029004e019c4f686591b821a4434985f513b2024409d845b03f21ff4203830907a53d6e004800b001a471c4c98c851b261e0c03180671eb61a4c8e44f5b801a00240058c85238e264c6c988050efa47443fe857913ea46fc34b89e5100a0cd4032800d0016002451991a31eb646ec4a289e9085e46aa8e8cc850012002c00691c71326364c40289f5237e0cd4032842d0396474434b8a331eb646ac4a251d18f06018c03386912391473e39087169b2720140328067077a468c6c951c9a38a19621dec77d100a1ffc0328067077a364a8dfc77d0f06003400580090cc619bc3328a051246201476587ff237e0c3c8e4845d078e02442b9860aa3931df440287ff23923b2c8e6c30f08be472e0468764a393115451991a32375471e642878300c6019c3dd8661238b174476951c38efa470622a880d0ffd46fe3be8783001a019c331866f140a1fec3ff875d0ebe149404881c30c1546f6032806306920e742138a0ea367421c118822901b242ae26484c7162d32164fa8009001600348d98993190a27a43c18c9f13da188c19a8cd3001a002c0048c0d12760d24678894e990b1e0c64f89ed0012002c00691b3132627d431189cd08d232144068a050f7a19bc31189b5135e26e441c8b85177e210c2d08da71dd6356c3a690aa990b1e0c64f89ed0012002c00691b3132627d43118335190a0f6466a4c858c461df40148027001a002c00491bb129e0d4c6428a0508aa1ffc3fe86631c8e15e46e089d9074604ec24c81e9060602428ddc397141d321633786231b8227643be83a3190946ce8d98813235e1f528d9d1b3140a27d419a91b993d23e5c65151b78ae218228dac303093d46ce40287d513ea1e0c64f89ed0efa018c006800b001246bc4f491b523460ef43ff8e47234246dc4a2810303be369c8d9893ca36f00a401391a98bba04f28d1d1af0efa018c006800b001228cc1b291a3235225128dac8050faa46bc3be8783001a002c00486630cca3b2c3ff8923077a0c3c30281c308bd46ce19a800d0016002443c8eb3023a0e2c06b842f13c246c61a4893aa35f002c00491ad882e101c1a951ab82060e2c46c88871b4d46a65198a0f082e27a44f2842f07b21df440287b3066a175c4fa81df1d7f040c75f51a783fa07d436091a5837a1ffa8d1c8050052009c0048b812346391c09d91a1837e07e27adc39d2342107c32287a100de3d6c3be8c84a3473b2c3ff830f08be071c0de813aa343283c3ea87a1164d467e11886e8a33b0e748cdc0eb06f146662e28ea50df1465e26d84dd15f5465620e841f00dd2e0e3e987d1083a107c5c14d619ac20cdc8c85193924e24c45898879071611b408e51918982455a8c6c40f082246328c7c42f22f60e2a8c6cee100de462e2a487d0a3133bcc32087d50fa2103c208854900dd461e3078cfea2ff035c5e885a2a2fb12b4274517b9cda234a6b0c3371ac22bbc8bf83a507462a5456283f11d9d45d64b686f69ac345d43d287a30f1235828bac7a30f3e1e943be877b07420e948ba8ac49ac32ba454a824f045e37ec4af8969170e22ac6b0917b04e945d619b8a81020645d48c38ab7231221cc469838b22fa0474236835ca3132a048ba835514d628145e78c3f06ba0f643e987d50c1a462467f8ad0a31316dc77090b905ae0f528c3c337085e0f6c8c2c38b165b2cb4469517f8ef61e94540917502061e8c577917d22fd460e562842f156d46063be83d107ae) (ReplayFast.packedGroup 6 0x27f2853cc03146627843ca899f180235aa852c62b0f7935ae1b28029005635aa519c00d001600245198d09130128ce1f38a05088a0cfc006800b001228cc2e685db13da2514846c10301ae4612519c81706aa281451983a11f2128ce3dc8355140a003400580091465339e014802722712eb66018a0513ca111419f89d3139a0034005800913ea42344a790a707ce248c8eb8e3f19ce26d44d788c9105a2efc5d68f1318460eec1dc82f515f221f41ae838b02ee42928ebc00d0016002431191d70b1e006a846cc03140a2794222833f06ca274c4e68029001a002c00e8009005648541be898107b21e544cf899d1802237c5df8b130f82442422483b91e26308c1c486271a1e0bc47684c0386ca00a4006800b001200ac84692171326300c216845508ae1164048923113c248e61bd923588f20df2918c009001a002c34889230d1a287c4f2866307ce0cfc4e989cd003a220c7f9520d8aba47be253851a98070024005800d242e264c846920d06ca018c92489812472203c918894f0f26267c6008c03127647bc7bc8a1f1b860f428f7d08d0012002c00692171326483492489812472203c4fa9231129e1e4c4cf8c01180624ec91a899d182e198c1b28029004e17f472383d11b4e124c24691eea46b1e4c4cf8c01246948e6004800b001a483492489810ffa1e5c91c8df1129d492e759838ca3ff47fc4ec52498f0e20343fe5245921a137a90bd20d211a0024723800d0016485c9228980a42f002c004800d2436253c19b88090cc6018c03387870ffa10b422b845901221a4434691ab13b23f2c90b8659248f11f43ea524580160024006921b242721644a7508da41a002c004800d2426253c19b908d0f0e490e6898980a11b42343fd524189061b6291fc3a3170148f63bd87faa4771e1c5f4508d801600240069213129e203c404880d13ea264c4c08793133e26746008c3f11be2c4c84688030ef648d68eb87bca11719c4845522d8216170a601c9f5001a002c0048c031c7e006c3068a1f0b1e327a846c00d001600244048993101e27d419b89d3004e0074015842d08aa121424483890716279412283e71c7e442414c83bb0c4e184c49f81ab2119484e1b2802900560dec1be923108f22002906d20d245a2784006800b0012484c4c08459246a48e43ff866306ca00a4006800b001200ac1bd83951b7a251291cc36500520034005800900561e2c1bd837d12820e4c1ca8401127e25144f28795049e040c19f899d246f2c4c1c65235a4622782919c6231a0d0fee41a88e707f548c61b2802900560dec246837ca45b48b4906522f801a019c292522da42648a2915c5d3027948a6006800b001221644c05227943e341a909c459001a002c0048787101a1ffc33181c9037e485c4a28da7127a3acc0818027001a002c004802b242a253c19b838d048a484c0058009001a48544a79225866e417290bc029004e0e8c09d514b81ae452a90ac365005200ac90b52119b860df28e5c08b23952e8e5a68ba2a41b4834184875f061a4844006800900162504689921513f9488e1279221981e1e425a8c24f16a1487e22a921d880e0f3a90dc365005200ac90cc41706f9485e1cb837aa42300340058009067e484422a893aa41b0244005875d04ce003400489410af248344fe880d0f0e1ffc22a89e5067e4856013802b2416484e4ee83a10e4e0a7a906c00b00ca0adc9068d1324230d94006800b00120cfc19b893b13c2483e20083cea41b11546f389e4a4171cf45f9520986060cb2903c42d240b198c401503d886640f2901c60d0b4148064048cdc98cf1d2c63351ff8052009c0f985d9027947f6081894482ff11d40bf8470a3f7201c3fd51f98a6614d42cf51f7a3ea11cc0c0817d0b4147d60c381830b4147ce33286a8a3e30cd466846738e9619cc3ef51ef827627628f6c3191e2a1db21b2c365133e47ae19a8e6ca3d3274c00e81031b4e0e2c8a091510b89479e1948310a3cb07cc2ec86d8a3c71df422a880f23c31a243ff51df902a1f528eec6650b85476e0848856a3b3112c78a87e0a3af003400580090c1a188c64f801aa3ab10ec1c44365801a002c004836523871e544c051bf839646960e283d29da746848d281f8837700240148027028a05040dd81129ccf03e40e7813a9c93040c7334d93902e310a642c3a50f65283e875811e86cb002c004800d141e253c6428ed313da364c4a280d706ca264c19a8e49182b30541ae4e499c920024005800d06ca264c507894f190a1df41f88995102e46f62eb87ae9c930024005800d141e253c19a8e4923a60024006800b06ca264c507894f07ce24ec64283f1132a205c1ec89d3139a352c3688a0513ba470c22a83a10d1e1a3424c832901213926006800b00121c9c8df4d93801600240068c8506ca264c3be8029004e176c8de87af1b26073c09e8e470226071c3ff8721077a28126c9cd93001600240068a0f129e0d944c983a313d20fc41d2893f066a0c8423b8e4911e546f60058009001a283c4a783651326364c1d189e907e20e9449f8c851016281421d8b5c9b2732142ed80090052009c0a2814103d6044a519ca331f21283e1b28c850052009c50789d90bb646f41ce9138941f0d244f28c850012002c006836513260cd403280630206364c4058817140a27a4213844507c2283c1c5839b105a)) (q (ReplayFast.packedGroup 6 0x273403280630052009c006800b003a00244c9842b07e20d741ad80d91ef204f40e784731a5e10ec21b8439140a36b43c58941173e2be458f862b0f8d3de619b81e513d20d94006800b001203e408981c10716071c2178dbf87a224ea6d6c09113b207944f4836500ca018c006800b0012073c0f58473085a10bc21d893b140a0f441e7816d0d123b944014c9f81222764006800b0012166c2e79249132644dc30681e513d2113e19b844e975b1c8c3da444f99a633c2048cbad13ea02443068009001a002c0f289e9066e113c4c08dbf1326327c6d64ebb898e20aa6dfc009001a002c0f289e9089e26045d689f50122183419b8dbf07b21f544038a0508761e4c90a899c9b7f0cdc006800b001244c46d6c01b0b9644da685c97122890246004800b001a113c4c08091214d327e1f8913081232eb44fa800d0016002401680290122248c2c786370b9616ca048cbad13ea00340058009089e260408a835503ca27a464f843b140a36b433180911a16264a6d6c3372375327e19b91ab0cc6327c33c8a04993f2eb44fa800d0016002408a835503ca27a4048899302063aea048c59b00ca018c3258fa7100e327c3ea877b247a10848d387ff0db6116c22e856d01212eb6004800b001a36b44c9844f13021e544ce8c171b7e2eb44f64dbf801a002c004925b1c62248a6d6c00d00160024227898103ca27a43ca899f18021a7c1f88a33a3ae1f1a227c33703ca27a4006800b001228cc4fa844f13260fdc6d6801a87ef0fc406b862307ed36b62278a3323a1339e7bc809118070c241eb444f83ca27a451989f5066e0d940328063001a002c0048103175a006c92d89230cca39bc2e18a05127a1e1c4028eb3071610b421787ff0ffa24ec2bc8f79089e1a5a5d6c10303ca27a40ef833713a6007406b811d10e621c45e78c3f1626305c67f835d071645042e185c50c4218941f6915094670cdc0818a3310222eb406b8c031b5a2f441ae86630c1a233461b85d7023a073c36c4c0394662eb406b8103066e07944f489f92326480a519c5d703ca27a4004800b001a264c1f8806500c60d542158103066e0d940168029146618345e8801b0b6e448c3bd8ebb085a10bc21d893b140a0f444058f790ffd2f4606b8bd119fd28ce0f289e907e2040c19b802d005216ec4f680d71b5a0d7433188c5119a2c4c61b838b023a10ec0e78a0510161b624fcc00d001600241ec83f1132620443ea43f786ba23244da8cf083cb003400580090056300c5028a3307ee27f4788894f03ca264c20388130faa18344fc8bad1b2e339c491894519db33fc33c8dbe93f328cc004800b001a07944c9840707ee27f440987d50c1a00ac788894f180628144fa8ced243627e44a24ced93ea101c40987d50c1a002c004800d00563c444a7921713f319bc19b8365001a002c004810319da006c92d89230b8624d449e8eb30716238c92941e58016002400683f713fa300c50281e500361eec4fc91d18ba2019e031802d0052019c2db91370b1e19724fcc02d0052173440b85b70ef627e43d743bd8e420ef28bac24f22e933b63378dc083cb0fdc4fe8c03140a079467689d899cf176c6734ced8bba339c8e889f99a96474a0f2c00b001200340158a3307ee27f4788894f180628142348d4b13f2498449f833701ae08bc1af88c5162647a446489b5119a30dc5df89d3139a0074928914f182a1ef412583f90c4618ac41a8b1f111e2be40f28ced1845498606b83a10e464984932c7bd136a498e41c85a0a4c3188c4fa88170bae1ee2928d25111890fde5198365005200ac1fb89e108020df292fc73f0e594976131871e87ef0034005800907ee3f8449f524d8a6e1ef278fc0a902b50fde6018a051e3e0fdc92651e9889a03fc1c543f7801a002c00491d707ee47a439283bca3d300b4013850d09ae47a48ffc7951b9a17128f4c0f9020647fa1fbc337001a002c00485d90b961e544a289ed133a44c4315862d1626305c1fb91e8a3af0034005800913ea475c50f525196263482926cd071e3f28cc6018a05001a002c00489931e3e2514004800b001a264c20383af08d21e4c4ce8c17249a27d4928801b24b6248c3348da6a4b700b401492598c82495e2c785b8a4ab19a43f192538bd610b40a383d0a4a31e4c4cf8c3f179e0cdc06b913106be0b2c928524d8012002c0068993102a4932928c0d713a6007467985a3030e14dc927c3fd11cf20d4473524d8faa183432590a799e627b278fc79300160e7c5198407066e0d940328029004e267458990a702763c7c243832919493c7e0058a33080e0d94032802700560a641228389085a3c7a853c99d16260e7c5198407066e0d940328027001600ac07c838b071a10b412283cf05320bf415b4a3393ca28cc853524980120034005801b0b9e3e9a853c00d001600246f3898094670024005800d1466264c6018a05214e27d492489d90bba486a924c9e52463111419f866f2355486e014802700120e8c0a2814103d2044a90bc5dd13b148565898b3aa14f002c004800d2436253c40989e5088a0cfc5d692150bb6429c4a289230206035c6cb838b07b22cb290ac00b001200346738945227339b44698b3aa14f2794222833f001a002c00485db128a19e48d54ce78746339a5d6c00d0016002400d85cd1f4d28ce4f28c03175a28cc4f090a7242a) (q (ReplayFast.packedGroup 6 0x188c0338ed307b20024005800d003a278419f893b1b721efc4c94ed3803a27841b2802900560df26dcc365005200ac673c40d06f927f600e89e106ca00a40158ce72422019e4fa89b5137630a4420879513fa018c0334ce780120034005801d13c207944f48365005200ac67389b5137630a4420879513fa0dec1be839b073a0f646dc4ce7803a27841b2802900564842013c01d13c207944f483650052003400580090056009c217893b19ce0df41ec840d1326475c3e08ce7003a2784004800d001607944f48365005200ac1be89f507b20dec4da89bb185221043ca89fd07360e746dcc93f1fee25126b5c795133e300400e8d6b13c1339e006800b0012009c921806383ca27a421d8a050f0e202c6734027803a27840f289e906ca00a4006800b001200ac013882d1d6623cc4d4879500c627f2013c00d0016002401388f31852470c1c5801d13c20d94014800d00160024015837b073a47f24ecc6190f81009e1c580f9003a27840f289e906ca00a4013800d00160024015837d07b211cc0e7813d23f9024630c85a080cf00744f081e513d20d94014800d00160024015806386f60df41cd83d91fd624fa016c3d906f900760f289e9003a281421d8063012200b44e4884100cd00b60f289e9003a28140168ca313e9024601689f5003a28140f289e9105a01964e18ca280c700b44fa801d140a07944f4800d001600240318091242d018e4c08795133a2efc651401d805a02444ec835503ca00a4013800d0016002400e893b2452018c032845d1b71019676981e506aa00b4004800d0016007449d922900c602444ec8029004e3d6c09e806502753d6e769808b00120034005801d1276070482840658f0e1eac03287fe9da707941aa802d00120034005801d127648a4031809113b200a40138db9822646a2032c36500ca002c04581c51b71018e3c3836500ca018c0fc81bd03723d6c7694067805a02444ec833703ca018c0148027071603e4033813c84570fb41154dbf88b60f3a6d6c3ed06b6274e16384708377034442f4067839e07e40de81b91b7d007604889d9001a002c004801d0036174c004800d0016007400d806713a62602033c02d012227640f280630052009c004878700ce20147698dac803b003400580090122276400e81bb13a627f41d2893f03ca43ec4f449d383ca0d540328063075e10844f483db085e02444ec8029004e1e54613899d039e2c4c7bc813c803b02444ec801d0f2a17744fe401d812227642ee801c939b188c71f401d83ca27a41ed899f187e26f4217899d16263e1c10082451a5a0cdc64f89a91082305c01689f513a62734013800d00160074004802b130211c418982c710ba09ac82a89dd0cda0a742df872509ba2502828c36500ca002c6dc4dbf83ca27a41b2800d001600242398d2307b236fa7adc3d1100a10aa71bc55f0de92ec671b88f096a3414423949f9976209622ccc30f08c900b604889d9066e003400580090b32176c0dd83a5127e27e450287871016339c5a88337012227642cc800d0012176c4fc8a05101600b401480271c8e04f47ad86c52109339e0f289e906ca018c006800b001210b421787ff0ffa24ec346868f0d12339a5a8c5db10161e1c3fd873b16a246ba4fcc00d0016002404889d90b32176c19b81e506aa019403189f9132610ac8bd809113b207944f4843b07e20cdc01480271ef204f40e78473110623ca819c3f108760cdc4e189c9119220b4420835b071209ac6e949f983ca27a421d800d0016002404889d90b32176c0dd83a5127e0cdc40889f9124619e47ad8941049e0e2441689c30e7e1fa27adc7891eb61eba4fcc59903ca27a421d800d0016002404889d90bb606ec1d2893f0c7627e45ae4fa78cf22d626e9c3f108e136b609e81131c8e071c3ff4599812227642ec8598993f0fbc8194c278f2a309c2394599993e27b4006800b0012260404889d9066e07944f489d3139a00a4013801d1b5a1dec2cc8dd3140a10ec3ca899f133a26a45e78bbf162621041c591f701f2042c09e81cf08e611d41f6885d18462be458f91f91dcb1cfc7814dd386aa07944f4836500ca018c006800b00121a246e9842d085e1ffc401893b100e10ac77283ce9ba702444ec81e513d20d5403280630052009c006800b0012374c4038795132610ac4ce89a907e22c4c42084731ef2073c09e4dd38122276419b81e513d200a4013800d001600243ca899d13522c4c420838b01f204f40e7847307b20fc46cb89929b5b0d540f2809113b206ec1d4800d001600244c08269193e27b404889d9066e274c4e68029004e00740048795133e26744d48c3f177e2c4c60b88411b5a374c09e80f902263de48a0838d0b8617140d083d90abe0d741ad8e6901a208045d8919704b1374e0f289e9001a002c00481cf1a46374c49d4d23885e348a6e9c09113b207ac0e781e513d20d940328063001600247d383d908e610b421d8a05100e429c0b683d71ba63b944004dd3805a009c33186c51ba5429e403863b0d12180c36a88010ada48ba7d3c09113b207ac7d390a71cfa2812853c36500ca018c0058009100e365c0b683d107aa116c15b4fa783ca27a41b28063001210b421d83d1140a05b44038d969b5b07944f48c9f13da1e544d48841133a305c58989a5169a267c61f8c010122276419b835513a6) (ReplayFast.packedGroup 6 0x1c6a94cc4590ffd4a5e404875f08ae1ff294ac80d180d4a4e271803ea523002c1a0882aa51f0394076816ca36f163c8db8ce8a51b03649428c7998f216824a2ca3f0022004c0078944a5170cdc6585289866e0e22943c5830c424842942c1dd0c4a1ab2941c19901dd4a061c4838b049e040c53d527f95062a8454c8fbf152d49f61bd80bb1dad49ee18f8b20a4f316e46a785b0a4ef12942df4b83810201fc041858f0b7e199452b400980122e0a8c4c00923114636004918c96ff00245bf51958012465289dc009227544ae004912a9de300247784cd78012335a817c009205d106e004841a810f00240434f5980123d62042c009010900ee004803a81130024044403d801200f201fc009007d282e0048a0a9dc300247704edf80123b7a76bc0091dad2f760048bdc964f00245934b6980122da2037c00900dd49d606b81df06c6048c83491b3908e01128d6c19d03220f4a7e3d1b30b412f8e5f185d123593dbe0ef8cfb819238ba5f1c0091ede2f8c3c1803f007216d42d884c10a9249dc7e387d524ea143c67d91b1a4e2260267dc0090efa1e04042803b0072204c40288110e4e1ea44ca81f912b6262c49f814319f619bc3f291b101dd49de0048be30f063dbc2d88549098216d401f803901d206644a287d524ea143c3738969167a21044d287911302204c40288110e4e26544ad898b127e0c8421d9100a4eb0024044858d102246b68d68980a48719e43ef521b8a7e14928d6c3351a2541462e980ee9f8f0b8c3c187391dea134c2d885b90ba60dac0774f6f866a490c004864b13162f8c3e486410efa3dbc4918665066a021c04485d10f5e209439389410eca24fc39e8ecb20ba256c4a78c7d0d762714828899497c700247e3898117c6192c4c58791134e210c4ce8c170112194c2c686411246183401d803f0072199435681cf243648ac6d389449f8f00245f18655010a192c48d86531f8e07e44ca898b0112163432089230c1a00ec01f80390cca486c2e8850f0e4e24fc190813d128a077c356895d108211dc88083d908761f4c402895a9f8f00244098fc697c71f443eb91ad17c6201440880090f06021401d891b0ba216d42d8819906d6134c03781f901de103c712901112752f8e3eb878313022f8c2dc9273898249c63c8899f24df30ec373526d85b60cba5f1cbe307b20cd4064836b06ba253a613c1df184d49ae0c7816aa4d32ecc581521b833619642d785ad0a1133ee004921a8d771aec404895b102633ea35dc6bb082e31c43e982dd24a7152c39c52298a86142a67dd22913011aee20b87d50012105c35d84a10c1a494c04287d30a961ce4170837706fe1df40648cfb026603ac621801b17ca260267dc1f70c9603c235dc4170d760e5c67d8980a4cf379c49d52618e8239a2929c6bb082e494c2508397130231c467dc7d319f6256c3c88455133e496e7d0893aa4a7105c92946bb882e126424e8397072a260435d9253832e1f5235dc009010a021c04481f72452256c63886bb10021ffc3c587649d3b1e4c39f86791d3949460c9849ca493065c0fb522f832205b2771c3371dc61e4a8a1c555228548a639f802f122e23b45d98c7d0fc206d43c98f03133e26946228c3b12f239d437486e70e561cb43b68203094e0bcc03e8af9116625c45be83471cd933ee67d8349219a24ea67dc7cf0e7e1e4c4cf899d12f22efc39687e119f624ec1da8e6ca4371cec3a28a0b1281485e1bc837d073608f267dc009010e3c9467d52158d0610fc3f352118cde1aa28fec8070fa12c5626484c7162947a62e2855f0b85474637489ab23a10be612682f90ded475e08085c3035204724fec5c313fa04728e9c22d23a3089458b51c384520cec1af51af8bae20928d5ccb70b45469e2ab8584a3270fcc3df5137900e1ff2898c67918f9429e40891bca12b201c3ff436387da08c41b150858cca16fa82ac31b045a09ca137c12104de11d2828ce751af53de63a78cf89eb719fc3f14f5789ae3b4e2be850a9b7319e42e14d6b83be0472686c62319fd28ce390850a940b0c6487649f58b9a27a640587b293cb19e43f149e18aee20024eec6230b3d23de40987b08f4b188c3e043658ae614920f2c32107e23c02033c4710f7e00b660088f080571cf43b6401d85ee0072013c20904020d6a00ec2eb08e1003641f85c480170d0c7364009801a002c0048027130200746b5899280533d1c1be401d801a002c0048027130207944f4802d003a27841b28029005636e41bd837d13ca1e641ec833f133a26a45898841071611c419089dd073247f2031c245071d00b600e89e106ca00a4015802d001a002c0048027130207944f4801d13c210bc49d8db91e52264a013c027003a27840f289e906ca00a4006800b001200ac1bd837d07360e743d287ab07b224fc4a2832100ce10b4217843b00c624ec50289f51b72077c4c987ff08ee475c331909511ed019e0f289e9001a002c004801d13c20d94014802b06f60e6c49f8321073a25141be83d90206019c4d9838a80cf07944f4800d0016002400e89e106ca00a4015837b073624fc190837d07b211c44788c01001a0024005801d13c20d94014802b06fa0f64013833f127636e42eb806693fb073c68649ed905a2e147ab40679466264a013c0270012002c006801d13c20cfc49d8db9132627f4306913713da)))) (q (q (ReplayFast.packedGroup 6 0xfd493dc62d0f81394648d8a6b1ca23a1e9658a629ca3246c535826f0e1a299c2cd80a3013e1e842ed86d70cc639441ce92ce9ca3020403f8083215a38f41d28a432066327271ec09f013a01740a28143016a03d248dc26f0e1a299c051809f123618347438d598bb21b5a682c31924f5254618f876c9237246c4058a630e1a356248dc26f0bb204b2137c26f1236375a137c70d14ce09bc4cf8c011ca2198c051809f1c721b6a48dce3d04df28fc3868a670b361bfc040807f00ba020c682862d0c3218ac52b895114c6202c40b8a6b149e11945968a4704de0f641f08a4b06920f441e7816901e20df41bc820f0f3e246c97bc5950f0909be79f843b020621cc46988f1126a27041c784711b4e17148f487e1003a0c7c3a2826e965b035c1f88337165a37825d7c5d70f6925463868a671a0a18ac30c862d147e1a7c503809313a21e544cf89a5133a269c4d48e75177e2c4c60b8c371082040c6d385c523d24bdc97c83f300b6343c428895122c24a4426d826f00ee10dc3428baf071d09be0498a0713a2343c8b0834110aa227c58f915115f20e3c0e9826f04b14be608191e90d3e281c0498a4f101e29ac84092f905924bec41b892525fb16143ba52fb8e9a3d3a97cca070126274402d8b1f124a2be42c2874d202a1dc297bc70d1e52299a976c83712a21a12964c3f31e51420608086830b8537a62b19080983b305c5df8c1c9687165c5a14d059a0a37a4535880b1bad37a66828de90f22298c39092ed14bd37a6051809d0f2a298c3d085d72592144428784c109ae37a2682c70d1a0a299a758c6ff0c0a1e141a48eb09a9f353c4cf52f581863ac41a7891aa5e703c41be52f187e611c26f1c5550ac61daa386c70d1022298c4038de29bc310ec59d470d9c7a1c34051809f0db604b42ec8de09c1b38342384de194c6198c6f052db864211da71ec5d70259378e40a8a4f1c7a29aa5e1c43b17851c3631d8cf48dff378c96d8a5f00c21c3497580a3013a144437f8508a5cb075435652db81061bc493c870d00c24bac051809d1bc6142293cc4b909d136c640387d48e1b36c43868a6712521dfc93c5135885a258a749c4d71c151c3641d870c96af05a41ea470d8e1a298c5ab877f1bc63a4c89a8a529d271c345318e93013e028c6f186d72466296a07bc13701ed3aae1f8835c9d2736c4051809d1bc6144428484b90dfe3da2743c08100fe020c311861914b61a2452b4de38e1a36226d8c70d24e6298a6d7c6231b29353e6008d1f8c321ef25b5c8270de91c365b58a5f1a3e299c6a58a6b0e1a028c04e80610ba24bac6a78de30972142a6a7c70d0ba2294c2eb8a5b0c46177451f87790102020c3d687a70e4e290c97291b90cc61d943fd4d1f8f42017c0308daf16d6297c38680a3013a01843d392ed100a296c535866f18fa270c4138c5f09ae1744975850a96d72dac523870d0f421e0402f80610dc61ce46a7921707b2347c6c68b3d136e1efc4198a6699431eac3d382a296d71c342e88a530bba28fc06b8cf68e1b1e843bf80a301420274040807f00be020c7438a530b6a03246d886e316d61c84072850f215a090438692db053a290c6fd822f194136c652f877f0f423a1c52985b1098236c43bc8deb0e7a3a4c535880d100a293c53386e7167a30ec4db8985160235ec5238bf114853a4e39e87a11b62028c04e92c91a9631f453389c3138a204c4138e75149e3aac6bd84d71d254bbe0168472a5db20444058a671a9629aa743c0610b364bac6d887a10146027428885090f521c9c37f84d71486297c7438a6b100a202c5338a5b0c464b944b68e0aa5cb1e0461d8c010dd237ec3e3822125c93a1e9648e87169a271463e52eb89661352743c0a3013a144428486ff09ae3a1a973c1690c114b966a18a469b631e8402f80611b624b945358d4b104a297a972c7790f661ebc9728a470e42297c39e92e8a5cb4b9c9728a670ef21ebc6808a17045e292c3748b3d136e340c5808a4e9a07028404f8d02a5cf4b9453387790f661ebc5038093010201fc02f805d01064b9c3fe873b0dfa297c97490ad085610a41d083af0da2290a974ca5f072e0e6c5278a431af625ac6cf52e794ce04b452d87790f661e843bf805f00ba10b423c8a4f08560e6c1ce8371148628fc2da832114a644043118e3511e14b963d092e380be01846d752e1987624d296fc49f08aa10a296dc05f0dc6020415b883b16d60f6403092db1b22299a96ec465079d4b6e3c083d9010201fc04183f107ce293c52583cf07aa05a4216845514ae29ac96cc33725af3e5c4f252d5960e098a969c13d0b6a030408952d18b1e1e12967c09f013a01fc96352cd87e2305238ec7790e394b2e3c9899d177e20ec63e92c98146027c331866f0dae296a963c143028a02d408952c581d616d2961c50f22fa1442960c43b0fcd4afe20692bd86920f3a95dceb7156d4ae600b80f0a56f0d241bb92b58812102c03752b38cde1f7c958c5bf0ac2137a80ac2ed20294abe3918bcc85ab1df41e883d7033a0b5403752ad970e1bd2955c39b073a0122954c40502c2067a58bc33d162d4a9e024850aa54b0c84951c79117721db2950c54b033a01ba94fc34923354a760c5816c9f63238c2f485eb0fc615740d680a902ee0bec4298e69110220ac0ad83451cd905ee2f785e9035a05ec7d8529b89c6) (ReplayFast.packedGroup 6 0x4b452d808100fe020c3118613260a294a5c1c42d240a1ab24dfc12d14b6077c1a48a4b07c210bc97787be8b4f11543fe44b188de297c69a8a670dce13043748221025a019453586ff014602742588d03149e20843c385a70f0a26fc5218b830e4e14425c1c0a1013a32824dfc22f0642291c1a48a4b07c226fa2d3c46f0106169c25b84e88b4f04b42378a5f1a6a1ba437384b11a06208452784c10442028c04e808100fe020c2d390ad1bf6290c393850a8b4f1e0c08a80a1013a169c521839b05460a641bd87a7048a02ec75486f91dae25cc4438b828b4f04b452d81df022a028c04e83210b4e1ea428545a78f060ddc1bd83d9017611dc76b88f30b4e2e147548b829a0712c469a8a6700ca29ac4068a630f22267c60087bd09620194535880d14c634d453386e7098204b452d808100fe020c30686230c26294c52b858f0b7203240968a5b0f22269c61b899d182e040c08e86a31b4d2fa66818a4a89632fa42588a629a73292c1ec8d0297d31b9c374822100ca29ac040807f01061e1c69d90ad1bf6290c6af8d3917d134ee0328a6b0f0e11bc52f8d3514ce1b9c26086e9044204b452d80a3013a36345278e6114860c844d582251a76093c6a685110a124ba426b873b0df21ff44ba842d108244026a6c4c108de297c051809d0f5a142c08184d7233134ee0328a6b0f0e04540968a5b0f6617445298d530992131c31183d91a9a34ea730c06514d61e1c6fcc39b17d1363611080a1013e0e5c788849f0942292c216833f07b23ad43df4d3580ca29ac49484b114c620146c6883b1a6a293a6c6c06514d6020403f8083215a37ec37486e71486088491d8d391abf028404e8727053934e6260846f01460274040808304ce0a2400c84e90a1534d60968a5b03be01945358929100a1f541ec840d14960cfc2178ebe99ef20b459d483b901231c2258c0a3013a3a842378a5f0f2226945a68e9288df11bc5318793133e267461d8c171a6a3c1453180a3013a3982237c46f107601945358d390f160cd42588cf70e22040c6c64cf78e421bfc051809d010201846af871a89631c8441d86ff0146027403093110a1613542588b7288df0194535872119ee291c981878b014602749868bf1262211bc285810309820e346fc86eca61b34e4390883b01460274040806102064c343888d5f84c6142c00c84d49a7320ec3908cf7148e4c0c0328a6b0f161bfc051809d00c21c5427184d50a224c44390878b0dfe1c542718d5f0e2e04540408263020600541068d391dae24f43d58eb30ffa10b41c7531180ca29ac41d8a5319ee291c390812d14b61e2c1cd87b10206201469c8a67126a3a7e3118e3499ef20ec52980d70146027467b8a631fc2290c3928793133e30ec3738be11d3d33de051809d00c21c8467b9307a60e144241dc12d14b620ec531930300ca29ac3c586ff010201fc04181030f2a26745898c17071a0cd43c2858f23ba295a97ac337071920ee0328a6b0f161c842e887af100a299c051809d0a22133c260883b025a296c37f808100fe020c4998af70c26295c2c7860925ea1e125c1c12d1706296a987c2010dd14c0e0818245014602746c68a630f26267c4ce8c3b182e34e4750cbe12605363637f806514d61e2c051809d0e421c6c26b85c5126a30ec6c68ea0a61b1bfc0328a6b0f161c8438d84d720b21712985c9070995422e7f08a4285ef1d6c3f082f70ded3a8e2c0874b1e050196032899d182e2efc0968a5b0cde170c62c83831a2201960328dd69a6f34dc3eb4d9f844235ca69bc05f00c21ce25c4c90511812dd67e58c4301dd222e00b80ee80cb222c5298065149e2e2452f8d4b0e8a299c4098b7514be17440968a5b1d4619bc6cf8b9190521f9a5c4c88b14a617440328a4f025a296c051809d010201fc04189d50e420e5c1d083a30a22143c33790ad148628fc26084d71ef64b846ec488b80ca04b452d8a0701262e2453386230f7a26d44d789b910722efc421866f18b2356c2d086ad209e422c17d910311152e265c48a5f00ca293c4098c071486020c040807f172242b45ba87891a6e355639088f69a6f08bc1d18a3f066e377c4628b131a6d2e260328a4f010201fc04187451a96299c5c890ad1aaa0e841d18a43147e093c19b822f171135563ed8083010201fc0328a4f1a96299c5c890ad1026028404f84a1080e292c6aa87271f212e266ef8b890ded4c2670d87e0a60f143c25684d49d1719bc3118e8a9a2b34543de53058b1e295a967c7bf0dd2457e1ec822106ed30d621d824f186a1bda4c4c9c3170a170a032c73f00ca290c21d898899131cfc4c4c9891af5246e3348c9c8e1b188c606406580ca298c3c9899d177e04b46518a5a84df10ec49e8b851082255c4e18c8880cb04b452d866f04de28fc6d38b8500c909be1d285dd259d04b6051809f0126274434f870d14ce09bc529891b025a172c36b8663260a298c405881714d6293c6a58a5f0f1232744e0915f1802290c5808bf1148d4c1604f891b014609bc52985cb0dae198c98284d71cf54c16051826f14a6172c04e9303a4e61422980c18108e54bfe064835d01d6291a97cc5e30e553a1e1f88cf5866e0d72096c26f14a6172c096491b84de294c31b8cf484df09bc2ec891a9ca31f8c0d885c292373944527891b14d604b440b8e869ca309bc2ec8e50a597)) (q (ReplayFast.packedGroup 6 0x8bc5e94ea989821432750c04705453a4e02382a09ccb0c345f4c05d17d1393677c87bc9c3b4464732476384d239323b0c7db1c391c7602e818d00dd1c6638e87188cb71d8404787628caf195c035865a9ccb423c7d74e61813643fa0f0cfc903c139363ed8f909c83008c8e94b1580462c5271ec037232d38761aa8f909baf00d48034da58672452a6cec097218136364fb900c921f12a44874d898136450a6b0c0372289357e3718f7293eb1e1c4fa4d53894e45626a8c7871ac134ee28685690a2134de02e8011001e004c4a04d038aea1c8438a4d0180ba004400780131329332e6658ca180ba003c00980111415313602e8c4c97d300448174be1a0de2bba535c11d14cf21e44984a63880e1f5252fc66d0b7d09be08181df0cde09bc8374a5b87e2383a529cbcf0b3d293e00a80ee949726d43de4a47936a3f6c4dc4a43963e450a51fce570f091e861f38c1488df0f844e5412d81d60e641bd409d87260dda041c78b0f09020610b826280ff0cdc032d24b12e9017e3c3880d1f950176040807f010611bc51f805d025a3874856805f136a1e8402e806514d602743c3846f147e02861d28c6a80bf020c040807f08de28fc02e812d1c3a42b40328a6b0142203402f8a4e825b0194535805d013a1e1c2378a3f14860e743da8d0100ba290c0328a6b01422014533812d14b6294c3118a471c6a2612523c05d00ca29ac050880d149e1e1c04e846f147e0e743da8d7b0e421cf452f4a4380ca29ac02e80a1100a299c0968a5b14a6188c04e880d149e11bc51f808100fe020c8568e3d19e20e944da87a1a08e290a050c083010201fc05090ad17d2299c0328a6b00ba1e1c3d0846f147e02745238fcb1a6e293c19b80c92599291e5f48a6700ba0274041808100fe0284856846f147e04b452d8a531c7a188c1d183a5149e290c503ccf113a308bc4acce27136902860328a6b00ba1e1c2378a3f013f1774657409d88de3692030cbc91379017e4028b0114cd0176030806514d601746508809149e017c050809d085a10bc525809f148e103495f834906ee028e107823c813f02845218fe114c502760508a4314c601843c9899d1626267c61f846f147e027c04e808100fe020c05190ad066e08bc1c58e6506bd028e0328a6b00ba32844048a4f14c61e4c4d488410142290c190847107b211d40968a5b00c2269473a899f179e11bc51f805f146e03240758a531d861a9c2d040a19942298c0308793133a2c4c4cf8c3b0146292c050824512b20e2494483350dd2291c110840d06ed25660518a4b00c2328421689d1148e10341a4895906ed2746050824514c601843c9899d1626267c61d846f147e027c04e8337071a03e45f0814292b33284040805f046e24a615b92be91cf10343eb40a1813a0284030829904423672051cca114c601843c9899d1626267c61d80a1013a256419f8389048a024e796829880c3298c0328a6b00ba32844048a4f0f262674589899f187e11bc51f809f013a020403f808300c2292c19f842f07120e2c07c809314860e6485683db06ba03246c4813c812726a442089a51cea293c0968a5b140e024c4e889cb0642092c1ee83df1a523e047614061994224a402f80610146291c2068d9087ff239c1ff40a394c60194535805d194220243c989a5169a267c61d80a3013a0d541d48d031b1234ec3928a5f0dce130439e8d4d9726142269dc0a3013a01849834d0399420cdc5318793133e30fc61d892908de28fc68183d925fe2f8469bc09f013a01fc9694d03994224a469b4ca180ba298c2378a3f025a020403f8083104232848568d03073e422a681c05d025a2084533806514d6028404f8d0308aa125c1ec8f271bad340e041808100fe32848568a6714c634245254ca180ba04b44108a6714c611bc51f806514d6296c040807f01060e543c8899f1802341c3df8d030c1a184c65083d90efa295c7208eb09a73174c2da405d94c611bc51f80a1013e2fa4533805d1a720e547a384a09a73293c3cc899f180232345258349133e300461d812d14b611bc51f86e904423ca43de83d90c46294c69ac0eb06f9340e2378a3f025a296c3df87bd07b2188c8cd8a5280bb299c040807f010642b402e8a4f14130fc4794405d80ca29ac041808100fe42b4533846f147e01741cf8a4314122f7a02ec0a1013e017c02e92df0941282661f8c0100ca29ac5048d390f7d2fa649492e2937f10bc6a846ff8732174c0758f4c8963075c21c847288df340c2378a67025a296c2588b3d134a1e4453189b700ca29ac040807f010634d41ec87bd0c26328452b86ff215a0fc41f38be9149d1bfe3c386ff0f0a1e844df8eb11c9a293a69ac46f14ce35d4258446f9252340c2588b3d134a25a4420812d14b61e4453187d507b234d452781df08e611bc206842f149511be681806514d604b452d84b1167a26943c88a630f0e25a44208d35149e077c49487d507b211cc21687ff0cc611dc17688cf010201fc04190ad1c1e12c44b488cf227e257c60b846f14be281c04989d1045210e48cb8f7a9a6b01945358d0312521f541ec808100fe020c20b90ad066e3b3c52183a12475340e2588b3d134a01945358d03100a375a681c4b1167a26dc4d2806514d6020403f808314ce1e44531880d149e340c58090ac9a07203452787870dfe26fc3c287bd1943) (q (ReplayFast.packedGroup 6 0x142a791c99f134a300473a8f23229e410a8b3d1671bf550261f3909921cf439c1dd5407899e16c2a02c229163128be2db8a2f01dd500e35f86b90b61500639293faa3f71a348fd53ff8e4a0a6a9fec32905314fee3ae938ea7f30fc423953f79eee12729fac00f0026256a9f9c57903960c3c00853f19ac62b8a9f7c89510a14fb678583cea7d70c8478053e9832a07d29f3c41503ed4f9676893e3908a01129f0c19b01e14f7e1ec837ea7bb0a8414f82d9065d4f6e37186e100754f6660088d4a7af0b6419653d58b9e363c2da53d38eba1d7c89d524f869a0d2c4ad51ad9b82040c6ef8db70c46189431091430462493a70fc54b1026387c24e8499032e0e8c03782d707a60f3c74481b906a218ec0b64e1f8a960b740378191235a0f4417e8e1ea7a30e8424c849b0656065c03753cf8c3217b29e6c08f00de0cc439a82e4a7971054209806ea793103c3c187d305ae48bc06283d4a78f16542cb8940a78b11c4623835a9b63192c6d8515b8dbe456c36a53c38fa61f443299194a4a7105c3be83770fa631c417092529aab1e246aa53c19a5243b2747c74f1d1e316a9dfc23706ed4ef640b87b2a777270c4e0897911064ee61d9872ca76f012428453b58c9647f29d9c783047210741be53b18ebe1ff29d7c3d5038605b29d6c61324a94eae3c180ed06f94ea61e783d508ba05b29d3c405080601ba9d2c3d91c1d4e8e3eb93a18822103c037539f8a2a2c82701c3771c060df29ced28f06f9397672e87bea7371dec3bf875d100615d438f51478ef61a348a3539995422b2c54786ff14f5274e16589d2a72f270446f8ef6a72b05b403781c3081e4e4e15983cea723038469c52a195be183c56b405d80ba4a82955c05d25550b5602e82d4a56f017495b52a780ba4a9a900c05d2401002602e8008a31301748c4518d80ba46328cac05d232944ae02e912a9de301747784ef380ba3bca66bc05d19ad106e02e841a80230174008400f80ba003a009c05d00253b8602e8ee09dbf017476f4cdd80ba33725eec05d17b92c9e02e8b2696f301745bc4b6980ba2da2024c05d00912db602e8b6c80df0174037522f87aa0f3c0e1922ea71f139438c538d95b22794577538b80ba2fa40078013002200fc38c538986320bd43b8538780ba190c31f806ea70b1e0c2c8859306f608dc01d538381d606540cb919b0f0616d25bfc0eb16fd4e0616f8240a6ff1b8c3708980a6fb01748ca87d326f70b841be509d80ba004c84e4d8780ba1a443498d86a6f31dfc2a4854b0b714dde1278adca56b017495a4b7f80ba466c1bd8b7f26eb0b7c0ce8426a6e70b8c170837ea6e300b4646536f83ae19c484b536d80ba1c8428585070bba01229b5d3430f294da602e859500de2c9c2908602a13f0174009909e92cb18643118a8b12ca2a329b3cefd0ed523960c893048ac3116c1e7830910050be6127822f0dd6257c4b48b87162622ac46786f70df20e241c682f904e60d6c1af856103620b2423581831da223929b2c77d0f021c6c5bb9101861a098a6c7c05d0c92193403748a38642440453f839d08e20f6451a89ff049e4d9455a834906ee08841398d8f11454d96694847102fe3e1c1ee88d71cea2d3437b874921da1dd29b1c6630d222bbc9b0c74517232e4462d535f80ba0044007801312754d762178e6aa6b70e847608aa7175a2a8439387b910264d3a5d6c78917593b063c38ec0a6b3006415b485f8f121c8c38b414f963e25c4067814f10bd4d5e1a8834f129d4d563af8802a60b07049825353832607d29a8c16107a94d3e6a58aa4a69b093c12a8232a6970fcc18f8470a60326a4420899f18020fd498087c6a693343c4288ed1112a268c8f653479062225a9a2c1f30db94d0e4cf93419802323299fc0470bbd3c7e2f685e9035e3c7a99ec45908ae42b2149c05d0526012299dc3a51e994ce64e08b02a66f043404253358f7a329c64e53339a962a82998c1d721d94cbe67c8ca719194cb612e829ea6571114994ce6d13821fa20c4c6230f7a26dc4be872d0e5626bc45c8e75136a3b244dc8af71aba1ba43b5876d098e080c161858105d243b457c88af11f625c45be851b02b2033c7d583eb0d4a0622993c73f154d479e10691e704854c9619f8cd2a6471d3c61a4ea587460e845378a83049e369c75286f6a64312b466d531f867e4c5a98ec33f152d4c6e55e8ab92633188c98bccd30f794c565428ab1149228643685313845e2a1293fca99152e0f8493f53118c16180c0c8816aa61b12d4274530780d21982982c0bd02d54c0e54c8a6f152e4bfe21790aea2770174007913a9a1b2b2c5508add1a1a29ea977c73d15414ba677c8ac90c322b4a279c4ef09e61532971c22125bf0914189829aa5a714f4292524b856a0f3a91dd1d30c16180c0c892058a8619828e9c5670a7216328cbc4250c16180c0c885470cc145662638e6aa297073c7125145a106382a8a1c0d71ad532d60fc81fb032632d287fc337251621a473684dd09b62d3449a90c18b86422e5a98b1aa05f369c53f500d99621ddc26e84db1d6639aa803c30f0ec93f6e19b810301ae077c59d8d5702393ebe2eb87270a0d3e4626d8e6a93fb0cdc08180d71676234c46c8bcf186e221c2d0860d13f93e0602e80110026003c4c94f7389d23d1e286850f0a82135275fc4571a6d3ad618082a09d63) (ReplayFast.packedGroup 6 0x50fea1f8aeaa93716542cb8086a923120c36f54798e4e5242869cab5154a2b0c7c58a92884f01ac0368426850b51e414290d3292e004422d941b07821f5c2c789330c06198c0b0845106020c1c21684c12936527ca1a8aeea93f50d4a4ecaa7158a1b9c57a8b00a937134c037823905c952663d4879b147551e6142949728f20042a4bc1cb0386525aa3cc08b21a6163c00a94792835525e4998606a91f0d3c1859489856a087a8f2c45b08ba0042869d0d3050a10b4260842509da52240e58011189a114422d948f23ca525639394938cc65246a1a9480a3cb072c008845b085a49c48f2548f856a198c1a787210dc61c9410f8221291e1f8c4e18c290f222a448b48ac0a91f2eec5765489869e10b4303860302ce0f243bf877b00223134187845108b6087c6af8221290e1c9ca449480a91b2e5c4148eb6a9131bac4af8bbf172e5152a40ca9515d21b9c127895f170e2c6aa18cab915964c8c54450d380320054a18877f09aa109403590d30c0550c614284ed09fe13ec00c84c109aa1094a41806b290201b400a801102d60c3c30394310c121dec6af869b29121c9c1218d9308c1522e54a8aef15d22adc8b98ac4a91308842169486a7e32bbc9f88ad0a90f2eec8f2d1e515d950c600a816b0c0e0044187842d08ae1fd43fb86891c8e357c0fc87d1290e03d4121813d0e4e50c2a43c2370e52027c373948512d22aa45428aaf14e2210475e5485867e455aa40d4812907072c0e18606a90300540088c4d02d60c1c3048783043d51fe046808f08cd51b6a36947da0222adc6a58ab0a8f706340b5546da0222ad2142d46d0b1e0a140468015236e51e60b5818d28ef13ec2da4c878672321a6ecd0991bb22a12a3ac78b0e3e085c3c254278642509a8d5d1ab0f2151ce0a08143032603d2a38caeb15262b9ca37c73d24454dde9bb8a8ca8db0a14047808d0032005426a842500d605ac233946b8d22181aa28c39523354f36047808d08c9479657293f3172d47169388aec89032bb454a8fe1154d0a161a793cd238a163ca2991b707821f5c0b083c9050a0ebc00a84c123ca198c27d84ff0e4e134c2da806f0902088411c946528ae514463e5469849e3a3aa33c39b277d518e1cd8376a3cb0d3c9e691c50b1e514c8db83c10fae05841e48285075e023c04680150982180c289851f00de13ec27f87270b6a120410982390f0a03bc3cd846528ca4794a2d9462a8cb28d45328ae715262a9417cc33705f1518ea2b8c7d138225e4a30c73f0e55517e1278b90a8b7516ca2ecaef0cde2b82a2dd4571a9651663378adca8af29a451c8a9515d21b445534481811e023417283310902121c78892c701dd514e3718b72a6c72ba455f8add151e29ec6b38fed1d7947169e68285069e006421684c109aa1094035806d0a8213ec27f84ed0e421c9ca1d86630d0e47143bf9363289e382447387d704860f641df821f048a514c9b09455957e45a45475453952a2a9c5ae8ac4a89f2bbc570944d8dce31b46b353638cc651328e2c6870cc610b430483c1289e088412188e7238a2b9c549824f26c547168e294410fc651464e18ec90ddd513e331834f002a1f5ca2780f106fa51345528acf14fe035c5eb544f811e02342328e471e220e8c07a8140a89b10b48e294352881512e76486e6a893099410f544795de3a3c573544598fa5102a21c7e118b22d8aa20cae313ba2b42a1fcacd1b5e2b7aa1ec6231ce150ee32d857aa8732a947f08a92a86f19bc56f47078e0e1e129e6c285098210b49e686e6965f271473a8b2ea86b1f8c9f9cc6d0dcd4f364af8b3d177e26943c88e7d15d94e8e3eb87d1080e207a9a9c37706fa0e640785165a2362bba4b2d27115bd0a1634893a3050a1e1c22a834f12ca46dc2c783c90782058430187850a3e084c39393cc92cb006434893a3050a1e1c22a834f011e023421684c109aa1094035806d0a82180c303935309f61c84393877f07921fcc9f9826503f2087c1108243013e25945618ae715262b8437391651145259639d8965157229d45648a890dce3af48b2c84112d125966ca862312ca2af46bd91650dd54e8ea14851f274550a630383c10fad1fbe19b920a8e131c2410f42858d220a141e08607236e1092142c69108aa023421687ef18aa1ca427f84f9050a13ec36a942928690a16348834f236e163c26983c902c2180c0378573046a1fec1728779050a087aa1ac019002a130426a806b03f203d4089813d286350aca19943124e22baaa19c8d3133e1e447638a7ca8633004a17cb01285b1ef455c8623157950ae9388aa2a85308dc1a78425232e181c3bf83c906ee0a2410f4c558f1631523f7c69100321fcc3f793538c06163c26a854109da15ea3f7c7ef08aa2084348834f011a130428f8567084a46dc2c785cb22460f243c286d726a61c7407586e304260b94189927115462b945758ac107e2509e39e8f00a7e74fcc36a87f30cb5509629a862ea8472d2c1c45351a56a4d42a10c1c1017a044a87bcae70c322b52214c06b00da10a2220c44121ed507e0ea86ad03660482a0ec7530ded4fd600893f499cf0d24673541b8b1e46dc85e5419a49e0df2a0bc5b901924282a0ac4cd0a1614e425f532d846e4cb2a09c547279550461a38cd0a81f1e041bd533184760dfa7e6d33108e9054e0a98fcca81b0c2c131540b884a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x524c212553785760c42a9ac22f1549549e3208cdaaa3f003c0b554e58c6e336aa49c603216652d2981d303153d32ae1cb8378850b32aca9a859529e212cc257951f050a151c26087270e421654a9394930c1a54dca7255398d0e15eaa9bce09081e11943e995312a4251eaa49c42d00de0584a49860aaa4f1654a9387870c160f1c3c24c7b98f60222a9ac2850a8e547c655860d098213542c785af0c824e1c39387212a6a0d2495a94dd06f208e43d18d70aa6b0ebca99caf728c954861a49520aa630c1c18082e4aa3f547c26782852a5f1834a96c4c12a5753843735529987626143b6552788b61a440094965898247144b2948caa4b021c232552388ca53c60e594f0aa430d3c11f551f850a53d4a8f54dd86925372a8fccdb0509547693f8aa4aa370ddc1bf834d01e154666778a80aa2f404455b551595c62b445538ac523462a02a89c63d00dd5446a1f8791133e2f3c600950f8f7a167c567543d810e50f2a86cacd15662a8c2cf83392251542e0cd819d06f954261a58a0aaa0f040c5385505861e1feaa81c483090a1b72a80caab15a21d8454d5345901e4d12a7fcab3152252a45725239869a48e2a7ec3db29ed53ee1f383e1153153e69e58378a9cf4f2c1bf548d95ee4592655d4e7050a32ac9c386410b5e18dc2a3860d085a1304a7c84cf0e4e1c84a7d8461072e4f2c500837f04725232a7dd01115ee2ad2a7cc285195653d6320860d098253b24b2c66f12c9539e1428cab0c824e1c2d585af0c8618dc2c7860d0982539c0e587f50fee1a44a7694f515ee3e02a7ac7b3060e0c0422b81f9099e130427f87270e4253d4372821305ca0f6457b94f7956a2b0c5738fbf152553d63c294f7145602fca7a54f7810e044c1a594f5827a0e9aa77d2711b0d539e655858f29e20a143208643098253bca7394f30f0e1c8422f880d0ff615cc3058dfd02d553ce30694eca9cf53c4499800f29cd53c604681c31266182aa77c2851956190432186370b1e1834260808f01160c3c22b89330c1605aca7787fb1bfa1c8441054ef8f0e53b693894eb95ee2baa655c2850a8e109466d92eb002e1654a6f8cab0c1653ac0e584670c76072ca5e54eb8b2a006400b87f50fee1f4ca74d1951c0153864b38b3d17b626943c8859f159932ae142854725d6336c21284c129c253a4331860d085a53ac393872129022bdc3738cab15cd53ae331842d290d53a61428cdb0b2a109400b94e7a9be182aa72caf715de1b9c4af8b8729a1538e5678e7115d5512ea2589b4a9c3005ca6f85950c161fdca5254df8322070c0b554dda56a0df2a1ec00f213a004c00d8689287a4552a5ac58f296a1812a56c817295943d687a89c296ab2adc553879106722d52a6dcaed15d6352c572548d92b624fca468940a9b320a45cb54d79686530430154d5801e15c4973c59725cd534e5598aeb21322a8aa68cae71d6e2a4aa67cab7152a2a9c574833924155336a6583370ec22ac49058a84a9972a5c54194a915414aee55892bb150953263b38ca0a48312149204763956a2bbc54987631549531e56e8d7d15195316894859ea9732acc55183390775424e84989d6a86b369c5384d6f867235baa14cf97172d2e9e5d389e28903023c22f4285850a10b4240858f292e50a4a0d81692982180ca5c845108aa50d2a61c23b28c550d633184c1286a530aa5cc48128520a14a0d816929820f043eb83c7292e1304a6294b908c953162c78603085a116ca5786890fee004c7c08d0113161b9c4b48b3d108226944db8b01215a1e1437287991b0e467439189451d7a427aa1ac687286a4fd2a61c4cf1eb1530649984af011152fe27d90f8a97b023c34d54bba6262a5aa26d44d155d52e62678086a92f0234a4b54b7991a2b02a5ad23528ed52ce1f88b5ca92b49c4559547987320de2a14c4812836070c91a858f28ed1206212948309025254a3c94290fa21fd4a59881308c952ce240842528f21304a1487d10fea198ca48d11b238951e6a4a8481050a10b4a59949128f252d292ec7230f124972a3cc663098251e2a5ac4251686180c2ca83bd93260ef44ad5491a96610b42609491084a13045a186030b2a46c2a59c42529061304a57800f0dce257c59e8b87134a1e4484e87210e4e427c6be8d36a92b12042128285085a116ca4d94950c0552c64168d2aa92b1304a488721292952463319486a8f71e6c3c24481884a520c14284812922119c2129483295e284ca3d8606a9231094a418467084a52bc2608a13292152be3488603294f16542cb8088a92351ac3038013001e3e04344801b1b5e4552509c013001e284c26a448189025244a538cd6a95b11f436f54a788fe1f5aa48c425050a526c301848128f61182a43d435238951ee3fa87d089031094142949b0c12180c331842d0982529ca56848128f31c84a3c4481811613fc27d866306020c2c04784f9085a130434d947b09021ca4a438dd984420a62240c08b0e4a13048b2923506160c3c276842d09021c7c3be89f1238a1f8c4e189c11d9230a460087931bb22a8aa3dc485292148d605b947a890310b426087810dc24bac043806d016e08f4240923513e11206a1a8480a95b1094a4d86090c061184a53d49b0d121fdca508721294d52ae54994a9867e482aa53c4c11bfa52942598086a94b1e14a51c33522ad5286260949fa4e2) (ReplayFast.packedGroup 6 0x3d725e5cce308521c04393946d1ab62f2c26987010e4e10a41cb93cb1402571c2d7938706fe08e4ae4c08701120214ab955c7979613ec2c790b50b6957165738a9326462b0aaddc77d0f4656ec16f83789ab710a467187010e4e522c260873f27e6356aae1ca95154e3f045624ce38e022f2c2e6912329ca42d25e5cbcb0e021c84393842909825334a404b47a63a2d1cadf931497971c04390872708522f2c260956920321cfcad087bd2b361b9c671895eab4326d44d788272b4155a65778ad11b5e2b8a5e5c7010e421c9c27d84d500d6109427c8cdb08520a145e5872709f60e5c40b8d932a7a1dec3be954f0c1227c400a8f629797336c21284d500da01ac2138333179608f4107820d002a55ecab4865b0d0e0c44ab955c1956e2ba454a8fbf15892d1e98e8ab515ce2a4caa0824f0e8a2d1aadfc76115422a0c1278745088a2d1e5a38b02ab771df43d1837aaa53347454150b58b1e553c85a941aa373023491a4bcbab5a56bc1be85972a9d10a63808bcb0e4210a25e5c701100a3bcc66d87d088530a143808787098210a42c784fb0e4e2f2c760880d00be0e5c3ff931d0cc654a43068af715262a948dc8a7ea62b4c5454b5559951e285c55051b9845e40248dc4bcb850a1c0421495bb09821c9caac8bcb156955663808285085256ec26095590c1a512cad455bd951e2afc7c58aa0ab77478439395bb156a2b845738a93158656ac217882d11e6228aaddc4c12ab256de3068af6ab631cf46bd555989f654a62c795589b030cc41724d75885e2afa214c2850e0247843c384c119b61354212806b00da13ec3938d75101a310c3ff87fd08521a4c9048499093a0e8c0fb4d759aea54a46c08af7159d36066c08a93154a08bc4974d819b0256a2a94cd75084e01acad6806d2a521e1c3c285972b62088457b892f159d35d68f0959b1aea56dc56595b995122ae47e08a9aab6f56dc3118bcb95262b0c552822f17963e2aadbcae12b6b2a3450b8a9e9aeb109c03595ad00da35d4a94c77f2a9e0df410992169aeb4784acd87870f0a165cad882212a522b3c55c86eb07c235d2a94d5792b6a188c5498ac30dce0c8439e9528ab6b2b845468abd16c64fae1f093eaab6755e456554fda9fa2b0aabcd57915cd56c6036806b0f0e56bc213880d072e310c3fe837b1dae04cc904849eab5f0df41bb839d01e156b63c1860921863aba8f0c78710164782529d5ab14a6234aad5c24f1da956a63e094fb152e33c455455a7a9f6560454b5237a46e249a9a1c7931ce24d0aa68d0d920961f7a80cd4d110524062ad2cadd155e3de455e55a38b9e4b120c0c18108ed02769e5809cab432efc58192baab3f5164aba559d8ef6430aacdcab5155e188c555559583925652accd43715d9565e55b8aef191a2b12acac1c10c0d564e34595930c0d5546abb87de9ab7554467c8d5b155d564e0dc86daab230c9c172558f8cde2abaac6c6050c121a44499558b9b4e29ea7e1cfc3155d562640195610c0d561e53a8a891fee2ae2ac2cac9153e349453c52db957e4b6c54755839536277454f558187e22aa25d2cba513bd3ce60c78f38a6872aac9a18ab8aaff0cfc6585485a90a2aaaaa2cb1b15b953ce3c18f75293549460cc9250a90f3f2452c543d8d2250f44c9548587ce2a6aa26d3ef04651c06a7995270e02165c2c784f9084a135403584fb290e55ec04287830ef61dfc26094850fa21f5c40f8417263a4714a268d13286d5216045806d0572023414284c10d26200c3b28705043e08845dd9484a90f53cc380858f084a549c2cb84d500d605ac30386630982521ca7987010b1e1094a93859709aa01ac0b586070cc61304aa294f30e02163c21295270b2e1354035816b0c0e198c27f84fb0fae13045d481f91db25214abf80f106e24b1aa42d485156555fe3c8899f133a305c2e180f9027a3e84a1a4ca19942357c5054701a9e6549c380808d1266430aabec257021238f205ac0b50075557e2178ab88e0353cca9384c12a76198c38094878d125512509c3ad13e11c06a7995272a76198c260870109f6552426a842500d61824509944da38a5134a434a13942605aaa5fcdb714f9284e3e887ed1bf91c0638094f32a4e130439287d10fae207c8e284172abd1c06a7995272a760a1434889330c12553ca5f84ed0f161354509806b00da1c9494b875f1d5e0ccc6af82bb06221c043c2557b8d1655a2abcc62315b955de3a295759ebe2ac2ab9cf811a6e352c9fa5571959e2a946928a7eaadf08d410f556da45605041cf81f8aad70cac10d8235042e0b942468298a9e71304a79858f0b2e336c26a84f9084a01ac27d949f2ad2198c3449490aad3181c36b81b902d5559e40195610c0555562609554aacb30ac4bd872aaac708ec1bb555d86521262aabd099153d5136222944ca9e7130427d95572aba53cca49d4932836551c2da55618ae624caaaec4c119b61094aae8602aabf4044a26555d8cc65516aa291c4aab71a2c3438010aaaf13ec260955729e65566a49941b0b6a1a4c91a55578982336caaac4250c061a24a4f555388762aa2aa8cac51ab62af2aa7c6032a8e1822aa6d23506f94c7619b931caa9719bc7475549a83643e4aa3c1c5246955169388ab327e63d7aaa1c9b70f7d55062228ab4aa7f2bdc577553d89f613e436a5019956a4064573553b8c06)) (q (ReplayFast.packedGroup 6 0x506c0b381691ffa1c1c3824b2f965e31f28a3c5750af21c7a383c6e3069e506c0b084d300de0acc1e782df0e0e20ca382c4c129ae198c3824ffd89821e2cab3869109da46c437180110ebe3282148c2890e021c0c26084d5084a13b4036872525ce182486186030486198c14887051ffa3b8e1a78ee29ffb1a1c9d1949e9dc71b8ca44826100211c1688d895a85231e2c34887050f020a42382d1b10dc652243828ca090670acc10f47098efa0d3caee429181060f0c1a787d728790a262c784d500da1c0c1448727048613fc27d806b084a1c842cb87830efe1c041d784c105221c243dd8e090fa21ea440888331ffa5654a398ee29ffb03d40fc81451dc737c4710873f1be23b8c1229377043e19bc15287df1e5f372c4e04ee39d1e1bdc337896d179e5612710ca6914722a5417c8aa69be337c457448338b2e253c0178917278e0be449f47098982163c14482911066513c2cb87212b921c0c26a806d0e4e090c276842509f21e0c38082850e12059c1e8860707b2198c71094808e13163c38483d90f7e26d441c8883066e560a419c2910b2e163c14487212b92196c26a806d0e061c9c121806b09da109427c87830e020a14ae795390e1255cc21582b5102e0f5c2fe953c85230a242c7872709aa01b403587210e021c0c14284c110664784121858f0b2e1e0c3bd877f2b3a0a44406842b079e0f4437382a50bfa257c4018b6f0e761cb26f8d5db26c52c763f78a948e131e0c3bf83d1160e17f4a1d948885231ffc42786911eea1d92144c7090e521c0458e858f09da109427c85970e060a1426091b105124e8c32d95cf2a723cbc0088999051a09fc188428989821c0c3bd87830b2e1c243808b1d23621ca43eb840707b2163c26a806b01ea13ec212877f050a47f48a3958903f20a2410f822105223d34a158ee31be10a2639482891e9a50ac9388df1959a29f419b917e9a4b54d45494b1d8e12163c27d84ed084a13e42cb87030e020a142608729163a572432d949f2b9e54e4ab98f2f056a096c1468310963b1dec2c784d500da01ac2609589163a163c3bd8d251e5e1a443ff8df115d650fc551880f1aee0fc45604df18f2637c4a154d258b1e1e0c110899929c20f3c344842b101e1b5258ec59724262602384c58f09aa01b4276842509f21c04381872504862c743eb84071a4a4e8cae785970ef61dfcaee95c70d0e1c22692c58f09aa01b43818725048610942cb877b0efe1c0414295d7129e282c49f89950e76459a58ec58f09aa01b43818725048613ec276842509f21c0414284c1163a165c3c1877b0efe57747fe95c71a4a2a449128aa29a4b163ca4f858f0f061a1c36b86d50e12206c1e781f3054a1e644cf8bcf12f23492aeec08701120214a644b1d8e06163c26a806d0e4a090c21285970e020a142608b1d2bae567258ec7830ef61a2458e880f0ffd576e21d8abe94d7040c5354d258e5a4c9c39f8ad11a4a2a02384d5db0f061dfc303857b078a1c22aedc7830efe1c142bc821f078a181aaebc7830ef61dfcac495d7160e4e6ca4455d78f061dec3bf914707ae087c2fe87051005509e5808abe9e5f1e0c3bf94268e071c0414283490e06575c2a385af270e4ad479794dcabaf13ecaeb87210e06163c2da87012bae239c14280e501da0d2426995db256a01bc3c383cf0f0a0acc37255db8692134c95a806f27265722aebc4fb2bad57661a4840128a1575e38087030b1e0a142da80ed01ca0d2426084d3256a01bc1e782b3236157561a486e3046e0974a44470399b613ec38155d186fa04dc1bb54278022096ca4447038e020a1421292e711ce130426a84f909da01ac03687030e4e1c84a13959d2ba20f6420095d38dce2cf461d89b7130a1efc5498ae72b622b0aae8c349079e083cad7558982ce1a4cac4559d8036264c6d7898aa84f4b9c473834923c2573cae4865b2a7255cc15a83cf07b21004a1383330e7e515418882450dee571479f896c8e071c0447384c10e06527a7fec6e3011a022c0b3959d0ece0f5c10a871e8e073ff439284d500da01ac38088e709f20a1421292e70692573cae8870308020f3cae98087056d574e1a48401079e4b9c10792f28e071c94260833310364714a9e86870e0624fc8b489948e070d24371801104c20ad418883d70e0617f43c255d189aa01b434495550daa203c58e54e18dd62eeca708acd15d6188c56f4ffd9ffa1c0447394a0ab9b17f41eb4ffd8e020a1421295cf09fe1354036806b11ce13b427c92e7069213043948ffd2b9208dc32d95392ae6573415a825b0efe0f3c188860307b20c4c8e286630e7e3c048b255cf82ce1a2c30355cda912096cab94ffd8d12180c30386d70daa1dec0b3880f100607d47fe8237293652bc3b24ffd87321cec3bf94f3065e0a6412286e712be2cf45c389a50dee3ff28a3c3c5056a5624a359146ab972b2cabc8d94a84f2bbc5748a95284e2b12a44d4890021571e3bd8ca129e653228a3c69300212c763c592e70d12451c303880326aa059c39d8011213e3e0468082b706422c741e752f3869210048a492f29ebb1efc4da8bcb904e30a458d8ffc8e032f2ca9387010fae0f643e88813102210a426087210e4e5704a2a8f5d18fa270c4138883067e4aea7aec66f155e2a347df8abc97971c043908bca9ab740445428a9715521cfc8b34ce3811e) (ReplayFast.packedGroup 6 0x51544b689850dee09147988310ab130a241e1952eab072b041f88aa2aaab11148c1554d956e2ac468d8aa8a8b74654ae8524b8f0617dc8bc51b1810e1d926c0d20b1519294e95a83492b5d0f2e1278a888787516c529924b01ea0a242a3945b050a3ecc4068641270e16bc2c7860d09820ebca1584cf0e4e46c40b483c328f61b9415983cf07b25194a2587c6878754841a783c30796021c6c051b1875e1c0c8bc935706a251944a0802f122e46c2a87c8c914b553d611d837aa8b7516c2678700a8b7492c14485470c6e19049c385af0c1a0a1426083af285654fc93787271382516c63e54e985b60c42a15d4dd06920b4ca15524ba9ea0a22904d271213924be5748a95158a2adc2f8cd7d095f2d3cad54429a74e0f4a07ac4af051217c42a380f50f0e24bc59388050fa6103c2148017003212cca7451a195122ae48b38a9a925f0a2430684c1125e1b9c4b38b3d17b626dca87492f895e1c8407a8289270e12bc14285f5125e294e2678428925f0ebc8bc83490e060d44267872726ae00bc48b893f13261b444a040f5895e0a242fa85f10a8e183414284c124962c9c323863b0c8248246718017003212cc27d84ff0e4e1c8407a82bd294646841988d5b001246543d4947b05ca0db411081451be224bc5688ac5152a294c55b492f925e50c26adcd5b2a2d528e4098cd681eb1eec33183af081e45e460c8e090fa60cd407a8e470f5205046f88b991c41523624e87a9092d482614485f5050a4822925c2890cc61834260948ca4131c04381917906a23d62686c6910d264ec400944af851212bca974b5b881e2d6a257c4cf05120a14380854709aa17d426093870c6e1c0c8bc8351095d1c0e1a782b307ad12be04394ef1eb10a2614480170b2a12bc259870324123434301521f8baa4b12904c7d70fa21824861947b078649aa686c289095e1c0c2ca8019002e0a142608d0d243e4784ac686932a9e3d8c9358069031613ec27f84cf0e4e1c8411e9209284204f492594a306f952f66bd8a92a4971b9c4b38bdb2a3a5534ab852098f0e203424e92090ff9487e686866305121c0c14284c1099e487c2578595002e130427c87270e42182492588171ec63ce40c587ad0dbd520611d809c9e4315e43b34d0d9e420a2425785950c1205848618703050a52f48d094810d22004c2678727075e005c26084fb09fe1334390806f2ba60ac437383d9079e259c61d83492a422f6c4c2942101ea5194172813d1a1a0c4c015554da89650baa5ec289095e1654304816121861c0c14294810d22203400993f30e4e527600c823f293952067908289095e16548618703297a5202a4ec4cd2a69520633180130af21c9c25984ad0032130492e9481289f130488d53f3869210041cb92f29e430a242ca84af21861a1c00982850e06478430481611e421c9c2ca91e109661304331924b0f121e141a493f318fa5274577524ba90251547aecd4b2b893c8633184c1102e492c1d083291e423d72925d44f24954bce1e782fd0931492e00c801724960d2420092f3079e0b4c11e524b8cc6006411f84c11eba13341ec924aaa6b4e9c925d24b00dd513e40b80170b9a13442da944f056201ba79ccf391ec52dd69288b74a97f0cdc767544fa74e2dd43be83ce8e070a2425785950e06180a382d26b2a991c0e14484af0b2a005c38287030c12430c93587d6a7631e2c9d854459b4e29e2382c289099a1c12a1eca9b045e2a22382c289095e165430481610e0a1c0aa1dd28510991c0e14485950e06133caaa542ba56a0f3a9e3c4cd00dd4e4e9259521079d4d8e201924b85625642381c663098252421dec43b15810a463a795da85130a441448701075e1c0c26083bd07b24d8c7fe8721081e492a9b1c3bd05220a2438087030cc640a49738609218605849b18e090fa220143d387a910221c84207806f0f760ebc260811309a603d427f8727028237c488d8e20a6c71c041de82910e061c841ec83af0982492e3938d7728c93d7688d8f5c877b0a4414487010e060a143eb83bd29ae3ff41a79392877b130481492e70c12430c0b083bd23c21a449b1834f249600429b1c94f1326262c3738af7167a188c4db801b16022654406805f01de3a242da87ad09350ef6814860902c2430c33184c1077a0d3c1e782b3056a01bc008868709a6487ea2786e712be259c5df8bdb28890ef681492e7077946c6368893ea2cb096c1884f5d9aee2bba148c2911eba1c048d88289050a487c8148609218605848b287d70e020a241428703052246c47ae921f205218240b090c322ca103c03784d3080e0f141ec84ff09f6196c39484c12746005407a86630d0e004412d942106220a54a3981f5278d4596331834f09824594a2587bf07b20f3c15982b500de00442698687293d487e1a784c11ffa0acc1e7840f24e2536a7aec701051256340b0816723620d3c00a82910e060a14260872909f613fc7ae86630d221a2400882b5079e0f649b1840f243e01bc0fc84d301ea4f1ea10942b027a49c4a5f8acca6c70d3cac681671eba1a4400882b5079e0f642609271242735dc5754f5d869e1304ab38ffd0ef20acc11a8833079e09141ec840f24e23d728d8c7010512535c81492e724e626027fec6030c0a14ec0b0806e9ebb3d7457547058e0a01ba383c16707ad1c1620787d685230a2438082850522))) (q (q (ReplayFast.packedGroup 6 0x493c3ea840d2b4a31f2aa6d6590abe18ec3948791133a2efc39f9671081a5532b38c73f0f2226745df87d71dea35cc110954d069259be9a9801502d245bab36c51f0a4213a2b35c5132cd357b44e0566581924df2927c73f0c8a2c9c8ca87d305ae1e4c4ce8bbf1cfa553467dc42d257d206e2c685088abf157c7ee855f15de206c3948cfb249e2a9c4cf966398764f7eb1086e8a49f2b8c5778a0314d2536c1c992330f2235cc4cf82211876300443186e7156e44242248d070f7e189c1ec885106ee21dc92784a3099533ee2af8aef29b62b1467d8a0994122a9a67dc55f10362b8c5778ae929b61ca49ef8a8103be1e444cf89a7187630dc782966315a2341c3068cfb24ad598e3c8899f187630048c9899d182e2c4c4d28b4d1cea28e45018a6904d2188c9658d5d173e312c3389348a7bf157c40d8ae315de536c39483990f2235cc4cf822118762f3c6008f052bf62b4431185a10f8a03249ef494da6e64e1a40dd4db0f26157c577899f18761ba4b32855f15de267c61d86e90dce1a7c51c8a0314d217841aa881b08d230043df87bd0596061c29b8d9b0c5d206e1aa855f15de267c61d86e9140629a43948269158a206cb318ad11aba599a342cd0f163e25344238685008a57d2b33cc010f7e4b2c73683f310a2081444a8232accb2a9cb10cc010f7e0d5c7364d9b98021efc3de82cb0c5a0fecb108d0e8013163cb2b80eb2bf600249c34a43870e1f9a2afc55f29b637dc3c98ae713ee28b452e899f134a26746008e75177e1ef43df873f030e1db43b587e10592405429a8a428abf536c2af8d9aacb359643c9455fa9b6157c3c953fd84b64ff22afcd4b14ca27fc4cf89a5169a317c62d855f2cc9252e02d8631929618c2b32c68309b6002c5a556638b9618dc2c795f3224616c407684f922b53de65618f79156959860c9819506f1597e5388a73181a29fab2ec6390b161b52b2dcd4b159d59664cf8c3b1e0a4d0ab2bc5d3258900269b98008acab50446875653987635743168d0f2c421b9ab28d4c515a15046a088b18ac9f0b2c31683faac43131c7368347068a2c62419c34f1065420e0b086090ae2420a818c1cb2061420eb1083d09d6f0cdc8418eb6860f0c1c1e8564d8a26181a6d5c6031b56181ab25c2b1079d1b0636081f3276d59265b7895eac032dbcb00515580264552b23d3a708a21272b22c01501e1590e1c9823b053159066f5963f86a21e12b1ec58f0b6158ee8b8872cac73051c6b75637955e0ce454f56358136025c3595633952e436454c5631a33e2bd48a7562f881208ec1a48376ac5b0224292562b873e07cc25056298036188c4c5535186924d44037562789ae0a22ac4c3512b1158963ac84dd0de9588e93b84caac431144229909ca8ef4e1c2c795c701da51dab0fc04304f158761a38e3cac37025c04c8474a13f003c84f56198aa61bd2b0bd1950fad0936126875b0ded54be03781f12a5d49366008c3b249a1b9a978c037006a1be218dc31b25e149ee1fc927aa687163c2e59342a0772c7c1ff903b15f1028e16980a2ac2b18b48fa87c0ac27156c8f756118cde2a32b07d2cf0f06581a967cc3b18024b3ab06c1b92c17062c0fa5609a4ae174c85c560792f23004ad0d5a10f794eee4e093bb1e7d58160729256aa9b2c0caa65603811a1a2c25d56018a261caaaffc97d1389569633795a4abfb18b43158d0eabf7174c578c58f15e157e66f1855f130e209c62f55f79562488c54255c78b1e03b4ae355f5836606a409055f38b1e18dcad142918fc60a443ef55f188060b5c1e755ef8a2657b64bc872aabd72d3458d43bd877a2bb2af4d38719d1579e127838ea95f14949735209a41252baaf2c82d2511578e1e385230c1557862078b26abbf093c75b8337169e47525abc35116ad575e65487e0ab8f4e1c2dc4e21869205a47108b42ab435644395559d8b2a181430181610a4201baac8c60d0a26180aac4c169168645e41e8860b270e51540ce853d0cc154fe2c793870b7241442d8552fa8aa538a57fcaff0111544e2018b071065538e36d85010db14276007909ca93b1e0c1eb54558c72544a9a1c6370b614c1e8bc9386a413148c044506b8a46004a80cc06d260d3886305853d256a2c8e71183d5060e0ada380c82b11610f0e16f842a8513317c57240f580121c8407a4285872e27c207ac2890c1a130407a86412a5503d6142800901ea0f0c3c588032ac21d743ff9355051218345918701099e1304a75951129c6203c9a14b238a8e1304725896519b6163c3058167241125962ca801302ce182a1e1c28907861904a9743c3a8aa0a2431b860d12c9002607a82852032562459190192b12528c07a83c30512151c26a85950e4e1094305863b0c8e2c9c00c801725d61304710816b01160cc415e8d5b00124654a3d82e5066a088483586ea9c4303d41e182890a8e13542ca9589203218eca518727084a182c3238b270f7613fc27d92eb0c1a13041d7840f02ce1f4c0fc94210f5251ec0a18335069237c471094c528615156a978288a0330a242a383c309aa165407a82852b1240648f09196a033515414495890e4e1834260953f20321cfcad087bca8ab0f0c14485472b121c9c26a859509f2109427680f50c1a0a1426091970c1618f40b3806f0cb615ec00982b128aa205c9f9949ca8ab196ca9f926f0e7e) (ReplayFast.packedGroup 6 0x3bd45728269103e2b046858acd0faa50dc171911b00de1084260853f25ce54fa685cadf03be29844fd80d72b32307c59789c313820c7c43a8d0b024640748d943639e762b7a144c5551e2e157c31d8d6100a22b943a28f1715461ca413485e1159a0d8c234828922363a3c60f8b2f0992270c4e089c505d63b244bc8e75233e1cac3b583230aa2331e8f788f991fa2302144c55f06c620542aa805114fa3c5c5518acd01ae18ec57287451462178433195f929c6073c5eb84c9051225ec4c389c30e561cb43b6876b0fc247bc1748446851321d441382890b7a04721b1c55500a229f478b8aa3159a157c34f8ae514c228c44fd87bb0bc22b041b183ef03b20ef447c8b968a0b01442aa8a7d1e2e2a8c572855f0e5209a407a8cc715be35942348f3b20d22b343eb963d0fa21234a1b8505012541a656f8a6113f656647478c1f165e270c1758ec91072467c191906911793cee572860d0c822b343378c1f138620e467f4d6580a21ca4134855f0aaa3c5c55180f5198e2b7c5728a7d103e2b043e881df0e8a2984518860d0c822b3406b8d0b10e625544b689851382450c09186ad18b61db482781b3008a0bac39b4d0b979e33fa663cae50e8a18ec66388150fb22f74203858b0a9a2acc28983390e5633ce441897a998f29f49a18acd01ae2b943a28ac1198e2acc19c83db21ea33e2663cac114fa4d0c566863b0d3e2b943a28a61146227ec3dd85e106c60fbc6db87d72742162c2a685130e5625ec43a88271a6216f41444bc78dd22c54373436381ae2f5c264874506c624d44b689852102316c3b682eb063e343cb128ed086c7035c5e78c3f19fe0d8c4a540518bc201445168793133e26944ce8c3b12f239d45df873f0dce3c0c3b6872b18fa1f842998c45202a47bc223c8fb1b11057e3c9899f179e30ec6b986e7046233ca028c7290abe3c5c2aa8bc70bc21cfc6858cc700a2163c6b2879080a31e4439f8269134a26740af80511cea2efc02a876b088e1a8460f4ea3a17216d2663c55f1e2e15543948bc70e7e342c134869f0f2601464cf89a5133a331c61d8e75169a2c4c02a804b00a2015c37486e70eda1dac9788c5f18b608a417585530b0a129448e892516323b44461833d064610e47354d618b96448c9a18d27a172506a0afc745133e26946638c3b1cea2d3463286e90dce44443b6876b204e4bc462f8c5b045208c4175805b10a212948768907105619d426580d102bd331e3a2899f134a30ec73a8b4d18ca1ba437391110ed6317c1188533198d33ce2648631962a016c3189086998f154c88a4bc78bc218343208b270c760afc2238f3b1541111e39f8d61198e33cc5648a75144229444f582830f2a2aac4cf89a51d462f1c2238c3f1cea409c6938b1e9ac31cfc5228a9f15361e444cf89a5133a30ec4bc926f1cea2d345df8d5d0e561db462f8c7d172e19cc8f7901511f63582685cd730f2208844cf89a51aca25e45a6877f0f0616542cb872d18b6253c5b3c2a516cd33ce3c8899f134a267461d8bcf12f239d45a68bbf18ca44449788c5f18b61b9c3968c1f172e421c98784c705e2342a663d67719e6331c55c5677998e29ca79dca7b0c1a19046798aca8aab157c39480470aaa0e7c6a68f3b15ca56640495675964e1f241958498812731f47478b2f138609141898ec90125057e2648337206e30ec3748231162a20d408480b3110241bc0af8b85035a270c3f34f3b8e52157c2aa8d4d1e7651646fb4d65933e26744bc8bbf0e5631f42898d649e771ca42aa839f1e7535361cf80470c7620540f985d929c61a2c96345559e2e15545188a6115ca2a8c560967515be35342e98acd286e446c63e89c3138e2e647648843067a1ba49428b149a9b1554572873f0e52011c6a656758aaa2b9439f8729008e17646a6cd4d077a2e5ab39c5d30b61155639f85550f2626745df95db0fc115562aa8791133a2efc663966b9ace2af22aac73f0bc21a7c93887931e0630f44cf85330aaa25e42c2872b123a24448f74d4d9386271476488271cea353269cc58f1a71589e16f82db05314b0633792c09a9b1dac2be87451e0a3532927c7450dd2257c61d8b87130a1bd4783876a9e2f157c394924f15ca1d1478b9673082e0e4ca8d954d0fae3bd4b1388632cd559ce92783550e5209a42f08ac115ca1d141de8b97138627044e289c91d92209c4bc8e7510821b9c37482891e6a1cac3b5853313a6154c11991ef11fa225a78bd24f15ca1d142af87290732011c78b84172ce255343eb8ef52c4e4524b35c377156656b4b359022ac4f0884374895f177e566463e4f178e52011c1cc924f15ca1d142af8ac12ce6589c2068ab319f2270c4e28ec9104e39d478b5627808e0e6457287d50fae207c77a85d92c4e0ddc1de83352851589e110823b0dd201bc4af858b0a922e1cb138508ace71ca42af839915ca1914593863b232a08eca1b8377066a2e62927c55f0e52493c20b83930e7e59cca8d87d71dea367c3c8886306ee267caf795acace7105caa68393008e59c43eb8ef51b3e45241bb837f069a56b41a580eb0d76474c212853f096a1ce4284832b2c8604cc133830b092d59c61c98417164e08ec195964306ee0d2c133830b060a12643e482e4ab4b1304377551b8726105c3208b270c8e08eca8d554d902a365a927c55f2a9a207c3c8899d177e)) (q (ReplayFast.packedGroup 6 0x181424192351a9a52d698e8cd08b6718dc5f3953d29c606e42d94dd99bb25a529f7d68113393766a5a969f27de5a4c3b28d0701163762b49c051076620043c9899f1876341c7829692a7df02349f754b5a96a1e444cf8c010f7a3e84acd54b580a20ecc3ff87fb296a401ab52c4db16a552d62c785730c16180c6fe94de87671e4cb528ae700a20ecc4078ac3296a2b3c55a8a65146a27fc4cf89a5133a30ec5a68b13182e2e7cb54935d867e4d72b54c4c70dcd5a961d994b500a21ca440796a50f255a9e36992c6ad4b366c34f82690bc223e26cdcabf26d62ac247cc99f134a2d346008c3b18ca1ef497888f8828706f40e3814291f323e437486e7191a426429b8a4d1b362ae247ccc010f7a2aa45808c011876292437487bf2cce1b9a1d9d4b50e5209a42f0882108d20ecc5738ab5159e1e4439e899f134a30ec4bc8e751e761b9c6ae872b0e5a1dac3b6855123de0aa41f4c8f906450ecea5a83b30e525a7c1f487650e7653b43bf949b29e61e4c11b96a3933e5a8698e8e6cad3f1dec3c9899f18025a5cb4ec73d2c0d5a6e1c9823706fd5a6616583faa9f30e4ca7c5697ab661ef21f4c72900a20fa440154b58e6a03d49a194b52d2b379c55a54b58b1e52d439d94ed9c9e358430154b590421cd407a858f0e5201449f7845910061df43c9899f18021efc3de83d90c1a33a492b85b10372174c85c8393092e0a341bb549f8656125a9f7cd071bb3183459fd4b52a190fa6410845708b212242428013001e2fa400880391bb235ca1d9c791133a5a0439483e9167e1e444cf897918021cec34f82690bc21ef43df8e6d0e5a0ecc52483372cf92cfe02883e90b12203c59f8e4f27de1624046857b28d636ac27a818b0dad2cfe57387910e7a267c4d28979169a1cac7058513167d4fbe2898791133e30046e887bf157e0f845584dd192f23d922afc0471ba10fa6a76949f0f2200944cf89a5133a30045a68c172d021ef43df959b2b6614dc1f4818707ce35cc58d855f269a29449f754ed8e6a03d4394808d0b66543430694ed1a0e2b9aa76c82108d2166c134860d270e53b415f8c2b12f6261c4da87bd156a1cf4396876d0e560aac1918b891aa55a4e30696848b67163c31b8be70b9648d42d9569180d6152c6d5568f959e33fc552568d88ba0214ac4c5972b115a2e28f806ead1314f4305568795560f2c7c3568599d2495c0e19234aa1b33a491a9256a7ef1004aec93f6a41b30ec600897924192dae5b589b4a2b32b945668ab3067e39b44b6893511a6298451889fb2a1a2e7c8ac56838ce22d2ab40c8dd156959fe1a29654acfb300461d87bf0dd21b9c63296678a6e0b2c0c383fb2cce18bab3dc10b164148363de86e70f7e1ba4012853707b2061c16583cf1a1e0a94488872d241a1cca983c5f5260d59e63389284acef1be41c28cd0acdf2b0c57095f914fd596600b8019097a3802b29d51f0026362aa16c7bd2b363234a1655f983be38baae3c6890c7a07c436d5477873e127a90dd4fb0f7d2e2e5c59302a36701a4ae35069a8ee01ba6a6c77d06f12d5622c86931001157e88c86232b362964b29414988ba4794009800f003501460288aed15d2157c39482691a9a2b8c0a4846920d22b442c7864123662d5477a95f924e213042dc90b901de46dc3048017243557e62c785d3286f49cc2d84b5580a246cc2af872904d22ba46a68ae3029211a48348ad10c82163c57680f50fae4e8c2dc83d901922d528d9c55f00a21ca41348ae91a9a2b8c0a4846920d22b443208aed082e0e4c3eb8ef51b3e1e441bb8863133e56b44bc85131ecd41a639e8aed1472280c5348791133e26946b98c3b179e39d45a68f3b0dce1db458d84c7058e0c8c10088bb117a2c64449901d210e08ca79dcb4d1cea1d2437b82eb0ed905260288d4d15c62ba45768a3914d2157c3948269158a207c39e8149154e1e449388d731e06267c4d2899d045208c42c18581179e39d45a68b130eda382c18c84a51e76132c78bcf1711fd3cee51c8a0314d234b483b41498e7a2bb451c8a0314d20d541b18ad10f22267c4d289a71ae630ec73a8b4d0dce35743b6876b1636131c18c831f0b0208041198891112e2c6476888550292074421c8671021621926b2c0d1162935360288ae915da28e45018a690abe1eec39485e10d3e18ec6b28d4d102a31c45408aa70f26267c4d2899d134e30ec5e78c3f1cea2d3460b8c371e0a4d0c56880d719fe475c8e1873d1c162c6c0af876d030e0bac89f8e3c9acb1a7c0288ae915da28e4534855f0e522b1439e8d6520d22a9c3c892711e0626944ce85331e7541a6576965915da17848348ab715a22ba45768a39140647143c884c9098e267c4d2899d1ae625e47368b4d182e3d9c1028347173e43d67cf851aa0d33bd420683491ae60884b374d658e7a2b1434f8a3914d203d49a18ad11aca2a9c3c892711e0626944ce84c91e7739d45a68b130eda382c18c85530b0a247478bcd2d1da1359639e863b2c2e162c2a68d618a265592685c1a503c51556531841a8a0b23e428d43638c82163c3ea87d1081a46542a4853f2a9e495a144c82d1bc101462af872904d23c5c2aa805115ca2a8c53e874505120d8c282846920d22b342c794372236307c26089c124ae25e485c872b0a261822282c7290abe014478b8aa30aaa29f4282828906c6) (q (ReplayFast.packedGroup 6 0x3e46a048aaa9b17044406346cb8d96362a257c4af1a39362e55a917507651b2e7c8873501ea362c1d9878723c2202c3fd91cb200e2db4663856d0ae64edc1cd87b309024f2cae3806f1b560cac36584a0a76f027c2eb93b69b170ecc3938f91076652ac0f6c5d7102e0e5c6c9965d0ef61df4a9793cb00d256ec1bb82d909321284a3f81f303da03c491a80171b154d9e9b387bcac9b2a249f58ab8aa37352c55b54ab9a96522a7c8c3b31f222ad48bac72729553e467c889e314922aac50c8aaf2b361cf40c487bd0ce226d44dc8b851086170c0d286ac9f230ecc39383b31a9646c47c8932528593e463c3880d072e1fec39d91752d7a3e44a6351759512583c8ba54e38f7a2bdc98c89b5136e26ec2638343170a209c79d884112e22e7c6948af8a8132a248b98ab8a3632b44b5e8ae2a2b330bcad54fcf841a00f27c8d60f12d93bf62228aaa998f023403586390a3e36aa0a7c33f10d21ddc8ab8b4d0992131c37a86f71e6a137412b8b53029e2be25aac58f0c823bc2472d1cb16a91c1630188e50c150ece1d98ab315ca01442f0872904d23e4438284692396331c57596c50ef6163c5668efd0c1a188c56f880f29c61ffc0f8951a9dfb2bac3de8efd2d5d331e1d98ab30e0a11a47c8873b15ca1ca413480510bc2202420d8acd067e3344441914510d2455c4af898312f6137479d84c90dd21db47b282c7198d1c167c8872904d20ecc5598ae514c228c44fd80510bc22b048e5940920ee2b7c7e7877f0f06163c2cb91b1159a07fc8ac964d0e0a2a8ab26c3392c9a419c8a284310866257c49384dd1c7a2be48cf901d210d45662cb858f0f061dec3bf8ab3164e5b2c11a87ff29e6117a7e7c3b315662b94b6186030a263d947e7897a9f230ecc39480511f225afc404841b247a20042168ef12d6218348ac56bf95662b9457596c50b1e48f4b5f8accad8b2bac234873d156609a42f09607130a1db418996af0c1a181430185130e5625ec4be8ec9136e1ba4a6987bf04420e4c1ec837f246a11640dc8496ad5f1cf43b6876b15d653ac3de8533136a26dc764897d0dd23d9439682c72d5d3e461d98ae50e7a2acc394826900a2178456094092d8a3e443bf87830b2a163c2cb923d13025b2cb268aa3046e0cfc736886912da25f437b8b6796ce1cb2b26c3390eee21a445b897d1ade3d940a3964cad972b345308a310c1a2c9c32387cd2a5608d49a98aa320ce257c49386e92d9316846b2c0d91ac93e4602883b315661784394826915825024afb96c515be2b9439e8a61146227ecb6186030a263d944bd8979105a209c4c2876b0b02382c19f8f90ad8717841d98ab30e5209a4560940915ca1cf43068641164e5b0c56682bf06aa0cfca958883099225ec4c38cd1228a3d94396876b12be154c8f782ad0dd22464b63c89904655b162178ac0ad870ecc2f08ab30e5209a456094090c1a19042179158a8132b9439e8a61146227ec5758c8d07c23c044da89b7242639747e3831f1d9239d44be82ad0dd21dac7b28533094e15448f789191132016c41b8007046610cc0a5833d2811461608480d123095b0647083baad7f203c56f96bd867e4c62b5dc45708b24272873c33f07c2323421790e69f8f0c643a48f00876701441d990771f8d5ae639e9671950a35ec554553b8c82543283bc8070c7657dc8e590770ef6165c6cb87ff24d659c480350778c76201c7784fc78e520ecc028953b0ef641dc4048cd90ff61ffc8e58fc72a37401c2b98daaa0ef165c2c787830efe546c83b91cb2d3e46c4382c2370e0959c62b98606a363165c2ca94a7236141de2c78791133e1dec401842d1f421e444d48841133e30ec5548d730dce274c83b551b964e191cb4f823b083a4d4a7e3c809083611a4134860d164e54ac7e3951b008e59c27e3c2bf0f22267c5e7873b0bc23f1c3c889a51cea267c4bc872b0e5a1db43b5852f2d5f15441558cc7998e0c8aa9dd53b23965abc3018513167e5ae2b5bc18b03f154ee39483b300a25a7cb5896af0c06144c3c8899f134e25e461b953b1f425adab5ccde72d6f1e444cf897918762ac43738d730e7a41dc161872eaa77180c302953b06aa09a42cd8b3f24ae06e406485132d6b1cac7b28b6327332afcafc9398ad672abc55495f914e15ac6404839324a61feab57c3b3164e0afc320860d2a56379c83bc791133a305c4d28b4d133e2f3c0128a19156229245578aab098e1cf479a8f3b16362e7c83b8b530ce2170ab56cef50fad12060468480ad571374705569fa63a344a7e3c025143229245558a971f8e35cab49c08d002e148c0b5860aacff4bbc3b6560985be063c03755f78c76201c91e8ef0aa7b5824b1e52998a6e1b9a716c42f1a013766263967e8e0b1c14a7986070ae61d926e8c5770ae612fc0444d9b901e4a6247cc5df276d16ceafb873d1561120e6e8899e87675a5402883b31bb21ca4241953d0b661e4a46ece2d0ded16ce39d85b304d2267c4ce8c0112f223e446e87ff0ef6568246ec30f08b2237247cc69f0bc223e46cd553d811a15cc3c8899f18021ef430694e328d63afe0c58daa890701441d98dd90b661a7c39482691002120c75f953d0f253afe6cd8b551d7d54f64ce85e111f22d5422b88dd91ba4d7a241c05107661fec400923d1bb20234047845f0f22267c4ce8c010f7e1ef41ec860d29c6) (ReplayFast.packedGroup 6 0x5a5c53d95c19376210497f55b9ab725704a71ca711552286452489e30206077c31187bd15ee4c644da84c706860d0443a897129c6048442383210089570619f93192b732aac55c8a7507c21efc4dd88411572557c85743f787ee56e45588aa12b82285c1d28a8eab7358dcadc931d263156e65558ac915722a6cadc8b01074a26ecaaf96d514e957065588acb15ba2afc55095c114f50fde1fb9637957a58dcb6f8a9e87ef567c3c380092dca2ac45658abf15420ce41fb8c9514f55b96004959f0f0e5bac31195a91372210c4da8827170a20e476496e52dda2a5c37483590b415bb631194fb06720d141a389df142a291454c87b50bba27747e38b9f14de131c0ef89710d5a19c457c56eb95562ae454d96e996025b9e19c8cd2adcb188c1d956e3955253ec3e256e195c22b746a58ae2ab3f5b845739697135e2efcacf8ae88f430ce43d056e1adc22ad4577945d2b763f443ef56e1aa36352c8d856df910645dab6ec33f1cda234c6f05609adb20de41bd84272c115b6e7e890d8adb302dc0c680f0adaf0cd45a48378ab830ce41fb43b399a656a20f6cae3153e3adc5464009876600240f6858f1de619043d385b5216a16c20f6c00903da41dc1d987272b815b5642090ceab8300241d981ed100a5704a454c47988e56f2b69c3392da3417454356cf950a2a5c8b38aa8ad2737f4b62507da0fa2a0aae0c1ed00120ecc4028fb31d961e1ca518cdd19b2116480385730ada570459387cf05ba5b343d683a30092142466d85952d255b363d984a12d9717740fb56c5802e165c1b2860aab8320147d987d11dea5702831c645164e465417087d283db0ecc00481ed20c6204431d96c39b2e1f4417196bf1db21ce2b5fcd970c7633645ee8b5f0a8a564c6d55625894251fc0de8c4ca0c70ecc39381ed167f2cfc55b9063154d2cfe59f9011150a40ac55741ed87661c9c1d9800903da2ac45748a8f088a517c6448abeac1f204431d8d970fa2465429f85452b265a42ae0d4831b5507b61d9800928be07b440885d71b2e59748ca545fa946204c1cb8cd9082e31c49298b27013e4026170937320120dda9e0cab7150a2abc554866f06422cba0f6c1ed156e42265429323155107b60f686cb95c62a349918abc83db07b436593230642280c51c95c12b560f741ef88d7105a39d479d88f319cb4f0476146cb952a1d147e88cf883db2b14543904b088a19bca2f400987661b2c5738ab121121b2c57383b303da589456e8ce515621c9c3c38a8f0ba2453455f93eb191a1cec4dd87fb100621043d4842d1d7a002453d4ce58d962ba455883b32c1e3394550560f87661c9c3658ae715d20ecc5588a8f0e7e4fac55f83972c1e4ce293fc321278907b636581ed15ce2ac41d990898e4e5562804c0b901e107b61d987270d962b9c0f683b30f0e2ac454790091016175c3fd8c430e764fac55f50098d962b9c55895b3263d07b636581ed15421b2c57486cb15620ecc672c7270ec107b61d9872707661b2c5588ae915ce1cfc6728a8f27d607b455f4ce595ce2b2c56e8ce51ac526ce4d99288967f404454b46cb876642242c786cb0ba21c9c59f8ab515262a946928339201225b46be4b3f8d960ecc39390892c4a51b42e8858f263a4c5459f927f243653ec4da8ec91e0a16dc0648c14967f4c741d98787101a017c7d987fb085a2cfc39d860d2d1e0f9c76787c514da26d44168ec6ad1f4c745419529169e4a02b12d343292f1cd407a4b3f8b1e2cfca4b85b0a9fb53f455a50898d964c7484483b30e4e5894549905d154958961d98727262a4c743c396b12c4a3ecc3fd842d0e765afcb47562590162034b1256bf8e4e5afc8ab888319a239b42eb965d004a23844da895f12da54bc37492f1057e54a41f38c871bf61f14520862d029e055458a56bf9cda25b437b931926ed5ac655596af9536285c544568facf22a1455494b3152d59e6a7d921b1e0226d4764882711061ba437b833904d62a0ab12c727243626d44db89b91d92210c63286e90dce35742638f3b104e4bc45c288832c6e0d1c19c834515062a645228971173e3904b3c8af8ab7356e4555508987661c9c84455c3ab86546a844c6cb29993f7e55a89ff146a29945678a9315de3494add83391f4a1ddc668896d1382233c4af824d2c4a42248898fdf1a1e1fa43418ed0ab872d1c54a8a17154d533e3b1951b1a96570aa66d4cd299d589e1858266ab771d1457754f5ad1e29faa4ccad117a22a02927caef1a4a493a365c3b30e4e1b2aa46c0850112021cb294219869628ec3c282192c4d522e3c395ba8f3758141a680e529ea4e1a365c6cb0b1e166c1d985e10ba21e6c3c3873501ea46cc9db95fb0b6216dc024860d0c7e03948a6948b07b252347ae94992b773ecc8e687faa91b5a4c2c6850924f212d43c2860b29be3abc8e58802a91753dc3e189b5136e209c73a897d298e2bdc7058f650e7a409c25385591aa62dec28d514d872e3b027aec03f0112206a3cdc6cb076617442c7873501ea46cc9db95fb0b6218fc9c38f5d072e4f2c8a6877d0f360ddc16c8499094206f40fb4f5d9eba522a8a6c6cb0766163c2e8873501ea16dc07285b10c7e57ec02493b723661ecc40e93cb14765724b49858d0a12135c25a860b1d12537ca4683130e7a453437a53b78b1e18dc8bac5cd0b6145ce54691731579))))) (q (q (q (ReplayFast.packedGroup 6 0x95c37b54c3ab52452e4da90d1a63a220a4e6ccd313993f7eaaa8e6f288651647e4c9c3170a562a737c7451606271c42189c3170a20b4737970714e539be4168fdf170a209c41687450cde41bc7e485bf165213746bf97009be30ce4b328abd0cde40da23ccac503be29a45018ab7230635fc08188d311b220b45e78c3711e63e8c09091f708e63af4b1b43f780120fdc6f88811298611e41ce8e6f1dbb17743da877b0c06474cada447987ee37c4408881308f2178498e8edd21a2178423c8df107ee204c40894cd1db9348e416931d15722a6cb438d6d1a4603e48a54edda63a2b445748ab7140628e45348ac515c6460c55383db201a419c3bb866d0ce2249c47788b723ee348c1dd86a31db95c1e6bf810320de2af2a61c3f71be2204423c88132dfa530c5578a712e0b19bc5928d66a98711e41fb8df11026530cb7e5703957235fc53a56fd956e2a04562945b867e4f068bd8d7ea1a32ac48688aaea42314fc39c4e6f87ee37c4408881308f2002459387cd28b639bc1ce92112dfa2ac455793c10cde2e6411d833506ed5bf690894c38e7e3f445815211873a17743da877d06ee08ec4974ffb8ade143a737d45b1be20fdc23c87cd164e183440888130f1e5bf47fd8e6f27820cd4a614ffb8e7e2c0c4e388431386209c5c2882d1ff619bc83792111f9216fc59485811b4e5c0653d96ffad4a1bdab7ec811164e0afc5688ae9156e280c51c8a6915022b8c39e814f0ce2351ab61cad12c4a2adab32cf9719f158965018a3914d22a045538ac508622b8aa2dc3f7164e0afc6f88811102611e4a2d94cd2c1f278c5248ab1155e2a5c33790fea99b1cfc98e8f971605516e98e8ad115d22adc5018a3914d22b8c8c1873d201a19c40a74df187ee37c431d960f2d8537c66f8945aa9335264553545b87ee0024778877b0f621f443ea82e30b2a3bd439c8b5f0a9215146d5808d09d2516c76c839d07364a9aa2dc3a307424a9a6f8c3f70c8a11e40048df1299a0e7465690630f721df4a2d54cd992226846ad4df187ee2c9c322860d08f20024a669063232a5894a2f8df127825bec39e892f1606270c41c88830b420cd4b3256fba8622b42b12c39b28c61df43d854cd8c1a11e41fb80092df6533459394a305ba0b843228bdd074259d4b12829aadf711e498e8e6f1fda55547368cd11382249ca2185a11502035c55341ed83da2b72737caaf15522adc538866f1cdd522e5648ab9153629d466ed0cf185e3b1a23cc3f700121e1c40287b11f663b2ca4590072396528c1d083a319ba11e42b685732d2201243ea850b2d26537ca9385950c155be61ae906711895bde43d815cadeb20f47f34f91959e3e4455256f3ab562a32b78c787101a1ec2b77ce3f18c233fab05d5710a6e252a69ecd3d1d8d4cee2ee933aa1a319bc5cc4f8f8bb63e3a81fc6db2c16181a7c7c3a50f713b76830847101a23e3a218c3db0672077c06b903f19de41842198431118a233461f8c17108623c476e847715f20c7c80e4f8f82ba0c647c7504da09a26ba7f6cac915722b4454d8a75086a43447f68c58addb2774ac255c3a1da1aca8b9c62322e5567e2408802a9cb10bc5394ffb957a3f7e6bf8a789ef3557c5648ab914ea42bc5a3cc2f1afd0fde5a38ae707ee00247bc94e5102e2ad42eb87b9072e0e84b408aa51fbe2a4c4628ffa9ef32d1c5738ab52b3e2bbc7e88f78ab3f0fdc00494ab8f0e202c8de4b4787ee52acacf8b469fd3205c2ed8fe8968f205c00485d729ca1ee4574839707422d1aacfc3f72956205c00485d70f720e5c1d095c329cb205c2eb87b907460e84024878723c233746cd84572482540c286858900265392a55c3f7001252ac2eb8ab12b72546aa55d4ab157e533e9928c8ca957567c1fb85d70012533c40594ab008e45641d296790f69456636691590a2159e63bd86030c0a1094a1085d7008e38943698510a99f567c1fb85d700121ee41d2839d299e1e1c3fd873b2cf1567eacf8abf14f65bae1f087bf2d5f26d4b47c82d1afd56e63c3880b0f5d567e1fb85d7001256e4b47880b0f3e567c5e694aaad1f0024acf839b0f5e1e1ca5555b987ee175c00487b92b3e1ed4004877b0efa5824302860b0d9a56d62128507096a15bc274559fa63a220c4da921aaab3135c2be8506a2b3143c25694e487ef0024acf878707ee20347d987fb085a1cec8ac8ab515ce2b3c3d887af0bba0cfc1cb83a114fe5a04b478d25118a377a8acd59f07ee20347d9842d22b20e5c1d083a3262a5abcaac86232b69556698a931d0f7a26d4464882d2ab23e1c1278a8314da0f9c6775159ab3e0fdc3c3880d00121ec21fbc3f7156a2b9c5678ae1158656e47c88aa507360e745498a7f085e456475e4f9195862b8455a83db1f2229fc1d294f6ab730fdc5618acf2b3e2ad43c380090f6a177453f95b92dcb10bc19f8ae715c2077c53289ff1676040c46988d9105a2f3c61b88f31f460484451847323ee58de02283dd21f956e655a8aa515c22b3c7c8c42f207d0fde1fb95b9073a3e44558963715b93e461fb95b907363e44b6ad173155d3e461fb95b907360e747c88623263e538a7c8cf91159556e61fb959f0f0e00243da95b9155e2af464689b51d921ba411085dd11060cd4b04837706f63b5c21380e30b2e198430255b9ab3e1e1c00487b50bba56e45589637957e) (ReplayFast.packedGroup 6 0x26e441c8b851106210c5fe89dd0b42446493b8347068a4a143568b1903be21ac06d470d8e1a2b845328a3515862a947c082e70e6e40dc5494737864256ac46b88d9105a229c5a6888711e62e7c4d68d290e6d40de5f885dd2dca29fa386c70d22e64c7a386d03717e2177419f8d4719a229e453989af0e1940de54f8623298532b61fb8155153632b455c8ad1086a198c9b08fdf1a460f2a656cac90f0e40dc56788050e7a2ae465690dd0e4e2a2286ecd7b12d63472656d55f157232b43d88a752e060e6c4168a8911e63af281bcab907c21efc4da89b71d92209c73a86e90442502439e876d0dee0e6c39392de82ab05542188ab3206e437457255198e56357428d50dd8d122bb43319716a06f10c456f8ab3159a2b940aa97190672198c6c382e715ca28c453089fb110a33446588bdb110e257c26e970b0b865c5457c81072b693ce61d087270f7137c64d08a7a8863055421886890cc640dc5588ae91f4a270486e88171be23ce45734df19be22ac286ed0d9157d40de0aa84310d12198c81b90dc9e7318eca51954d05c63ce2a56c9c326370cdc44150dd956e0d54820c7450fbe43444e1503782aa10c43448663206e18ec40887d10faa0b8c8208f3997ba48442a485450d0e175c36f94ad09161ee43d987270ef61b0430484e9002e3ce2820c8110c761f443ea82e307b20d54210819503324102767cecf0f5d4106820833919a21ddc73688c51d66270498d90dd158a56ac54a531b86724ceca8c90ddaaaa1d143f4504195722b4421a87450fd2270c4e4882d10824374544933b2e0540de19c815508621a243318df115de39b44e095bb2a821fa26f8c3391be13ede02492c29f23596c5684ecf9aa21ee2227c83f1d8d10c60aa844f15ba2ac4218904115d110c6218880d15962ac47678f9088632ac43318abf08623edc574443195962b7452e8ab113ee28b455f843114f6273457388051d9f0ce482e89a1151d113e0aa844f1d9e40dc98d5079aa362ad281bcecf0cc640dc1aa8d23202140de19c8e6d126a1cf481b8fd49d9f1a4c3488ecf2c4a4d7c83c96beada72abc55a959b212e1ef2b5fc80d06aa29c4b5f960f19b207dab5fcab52b3658de67f8c610f79589634886931d9e41e47c8c80d0d261a4433183551f2233647bb94f72c1f528c406878708ae1ff4181849f093a0e845ee841900ba090c29f94f30c1237f493554f79fda25127c8cf912123351c53f4f91867239b449a89cd28893b3e4068787155613f419c84570ffa0c0c7c88cd91d9e07dc83cc3a31f8317747604ecf893e12741d083d91d9e2a227c8c339159e37c61f38cd30f7d335e67f8a8089fb003c009960e889f055422786631492278c87f444f82aa335c1aa844f202213f4691c5dd008e1c9c7c2869b039206fc71244fd86aa58943a28df0889f055422786631a4613f4561880513425b4a27ec3db0f0e0d5427e880513420f6c7df8a4113b643fa27ecf9109fa53da691c155089e335c3318d23100a41e419c90911f8228f450694e5201941e65398fed9b6e41e46e04fc187b636da691cae1158627fc5328a35086229fa66bc66306aa2ae466b8ad1086a53447f689c3139221046914cd7889e2b3c66b88051f81583e008801a9f832ae44d08fc115114c6e55b83552c1d335e1aa955f2915113e3dd844f06725ba498d4c878a8a163245bd0ed0d61113e554959b089d1d5e26d8cb082ab1d5cb1b83f71566055440a96bf19ad055619c8acd15ca28c453089fb15d60f9c668877710d239b44af89af1d6622dc5a689351aba467c3e2862d163e2f1c5cf844102120e4412b8c8702aa2be2990c50f26421442b8dc9af160158de1fb8acd15662b7c5728a6113f6419c4af89271f4a25b4b8a9636ae332bb4acc97178e8a40dab8acfa3233e2c7c80e967581b21682b1bca3114c224d4b898b9f299a2be23abc3f715660d54b1b47558eae1d52ab6c34f2ce9524e2c79492a72b011cab651e7802a4e52120d1e7048144ae408912aa11b0cdc846470986a21c22a3ac64128e91f3e3e78e0883770cf40dd54238716042c0849422a69331949a4503bac3640ea7d8c0211f6139866328e60a08744448215675a8a651228aec09b22b9420e2029082a927524c2d84ea5872e3a92ab6c5d32ad955eeae7957a9ebb00e47ae5395a72a05c28f3c99923cd44ae2e6912aa0cb137483249a398ca268a8acc6c922b11b0636286c0aa7b1904a9e554980ba59d2384c7810e114bce22892f296470d245915513869e544aa3ad5492c79387e37194748f9f1f3c70f537d80da4df2946c625251945be1a4916ea7e711449f94affa94e2bfaa15c06d285542d62d790b4a9130d3ca44536580324d928f9c60f23e535b619b8d6cab8f203cae34d9b8d1e366ab21c32b2c855356a6a8b42a8cf0d2ca3353918b264e429aac78b26a955561d79554abef1a24afb563d8c8258f2b09c52f2c2553ce3bf94f2a3df14bc8f752978f164a5a9abc34926ad4a760dc929c80bb0b8c02e4253963e343c57c825316315c4e49a97118ce248b24e6c33913995c3e1cf8ea0ae1b0b1c69786a50ee95c2e06c86250b415c2604b809908ed5c0606c862520c15a1e338966583ae1ab2129c74904a61bdab1bc3f7159a2a8c19c9067118a257c56083db06ba40d406895b594c228c45e3475b887a1d6c3f354cd8ea6)) (q (ReplayFast.packedGroup 6 0x1ffc8e58b6d085a401c1c5856d11b2142c61b8041023d0be669888050fb60be456e89f314522d8c5e38a8d064237ec82e895f18760cec19e8b8716de26147058f650ede137426d852d21e92f1e52c89f304d2268453c8337020633447369157228a257c4628871126a132426e919f193e1a142e1472f907221d4464927485f334c44028787075e4d84479895712f6261c17c872f151e0c848b38ec31c1a1d0c3a0858307b20fb41f787d51b1a1834b43472f900a268453d84b19fb63fb421686631f650be640287bb09620be4a1785810b06026c62886a10c4a1cf48b3876d1d4e276c18f84db00b6215448c88b30a361cbc8b886f712da30ec18c82af00022f1a17cd42f013631443c39687226a0fb41f782f921da0cdc8f68f3b11ad0be601282f913b550be39e876aa26b5c24706831f06320c844ed942e8963314440291350c1a188431287d507b212c2a04c3190ed912c613487871342383418f83190961314601b8033006a4662258d7090962035c0ef896318a22c7c42390a3008a1ac409193e710e204046dd44b193ae12c4a6151358f0e2684b439409124e24b45c38b3d1e764bc4632919f2986077c89a86b2a98728f4a17c73d27ce1daaa04cbfd19fe28f4506873d0eda1dac18f831927cd4d86764883911922e14b8588051bf61b9c88c86e926c218342ce87d507b233d29b0ccff210e2c5452089a1147934c64028787159627ac5108ac915721cf49b091a111e6255c4c3876d0ed60c7c18c89a114ea368c19b91350c1a1f541ec8963087243b40c28c4f1a6144d60ef96870d5a43b433183ef226a1ffa9b7c7d12bc21f4a9b0c827105a21d455c8ac914a227ac39e8e0b1636468426e84db134229d46968b4b03be032c7175287a50e2a6c54f8a99154a188c4ef8a15148a1ef4977936f03114a1e3c78227075e17849438ae115ce2b3c56189ff146a29949b0873d12f6261c8138c758eda1dac18f83190b024f9c338928d1d4e215402d84db1166246428d872f055e45c400086f718ea2f1a9f3c5810e7a2be487688af11f60364946970b17ae584c493872f170e45c458d5361904e232443a88391d922b9c5708a6513fe1b9c6fd8e0b09822a4c93a84d70e4e29fc2ee913ca50f4d8494389b5285d4dde22d845d1a014a1e76488390dd21b9c99e8abd143a293431196c8a42b17740504f178dea454c26e8f168293116c0a451538dea409c26d84ca8eb73a9c26e8957130e270c943875b242a3b444a88d0e962f1f7c4e18ec91072454c441919f1f462c5a9b0d33d15714d664168b851a5a4a241c5957d0b7d4cf619b96dea36b35941ad51b1a63626d28b9c337262d41ce04581670c0a182c29e896120320f549ac8524a0830fdc345868728be0e5c40b86890cc655cc8208ae915ce55d44e189c1170a30046d387bf14f60f640f984a10602126a820cfd9102e0cfc2eb8f3924162a527efc5db258d3ebe23c88170bae3ce4a65447988f22a5c55483f70d122adc55886631fa618ec40887d10faa1d148ca843b21ba15242a28e91150a135c7d74fd3a0f22ac223cc3f70d12198c23c8fd30e7e55547e887e89fa7204449789a12df911e61fb86890cc63f6456294cf15dd089e23c822715da2accacc8fd8844f089c23c815515462acc5728acd15be28c453089fb067e3f4c41d8b27057e1cf40a78e6d2e253f4e19f8acd15d64c6456f46ab8a16073c2be86aa9f830a8c14f82ff04cd094e0ef8d7f1aae38ba113c479159a2b7c1298226935b1cf459e897d1e7641cca8c42538ce22acc5728a3114c227ec19f886912fa1cf439682a9029d089e23c8acd15662b0456f8ae5146229844fd833f110a21a43ab8cb117b6221c4218b3d169a13747d185c3250a042c0848b5304a61bdc3a486e9044e38f223cc155135a11e259bc9c12ae926b64d68add15962ac4550945f2d7a2b9a4d6c9ad28be2cdc83c945f166e0fdc3318fc115c227fc5328aef2b761f7c83289c3170a209c5f096ff0b7d3f0659b945f2dc23f4c8d84cad9a8e29e259bd45f072e0fdc33187870d221a4c4068b3726be115cb6987fd039e46d259bd14d195a3f046a38b369f835af42ee9090995b20348a68787072e13f422b87fd0606127c24c85dd27cd26b61fb8663135a410455349ad87ee2a7c33187870d221a4c406933d215a1ff439d931d135a3364b0781f71d4a3f024d6ca9b26322a9223cc3f70cc6055423c8ab1157e26b4b6d8ae8935b2b2c56e8abf15620fdc33187871542373c4d68a7b15ce201404f447982aa11e454b8aaf155229244f183f70cc632b455b874508761f9c4e18b85104e41bc2df84dd2dfd32b65548cad1cdf2a146c0c73d21b932b65578787155637e45f888050bba538c55a470d93862e14837447982aa32b438683f70cc611e46c08ae3157a4ddc19f8b589b0311e40aa83f7195a1c34aaa8663125e0a4483289c3138e20b45c2884320de16fca438b2909b60cfca1147379afa2a1a23cc15507ee32b4386847915c6348c7ef447982aa0fdc656870d1a4639bc23c8a808e1b0fdc33187870d221a4c38688050e6e2a7c19f8df91b011cde8b98df9013e1cdc96fd4a9150d1cde6e78a3d141a29b44a282e70e6d45ce5228a15153242b417387371506373c4d08a6e8e1b0fdc34986910f0e198c3865037979e30047368dc32dad26b63118c0d136a) (q (ReplayFast.packedGroup 6 0x574c2ce84c720c6314417c87c7136a26dc4dc8b85104e39d44218b9f0e7a1cdc888968713590be639e82f894a71c043c78227049a1b2c3ad834913e2032453583d906ee5b6c051823d14a60f3c036901902ce5b6422d9209002613a42c6803909aa17742844a6b94d63dc4831cabd16c643745464f719a9216844938839170e26d43e38d7d152535263118bc78e7a2b0c86e8a9294d7352456e4701849a2f1c535870128cd2f1e126839b0f1e089c365875b0f0e0d245658ac915722b3c39e872717e24b3c2ee887312da261453a8b1b0eda077c12283130542368c9434a6b849a0e6c3c7822706921c04a31837904765a0c591806b02ce5084b6c81f91c491c063c78227049a1b2c3ad8787075e17841ec92b50a562f1c53589f314522d8c570931715ee397478083430682131c3808b7c94d717843c78227049a1b2c3c3875b07b24ad42958bc70f0e29ac4fb8a2d14ba2afc57395cb0f7a131c4da89b913764c645c2884310820d0c1a08bf10bba562cb43882b14f619b473481df27c529ae1cd87870e4e2fc42ee873d05f21f1c4da89b71d92209c73a86e90dee4b8c3b642f998a232645618a6514fe077c17c80cd06320c7c4ab8a6b0d652f1e1348355075e55e439e8bf10bba32646288bc714b22af457087bf1e0259f43168d77136a0c7c4b684c71106214479a8efb868620aa5e3c6230c4a2b0c5328a7f03be0be40668319063e23cc4c38473178e1daa3adc349081a20143e987d51dea2c9c83182d716ae56ba365c24d0eb63bec3c78227049a0d2420694671ee21b2c76e4f71802a191c59382392b5d1b2e77d824d0f1e089c20694670d9600541a488e71dea56bc110820f257e10b46c28c589df709347b8875badc23e443ad96d30c461ef44d78bbf1df63b76b128ae88eb73e44b70881d0eb63b7477d8ae9158a280c51c8a6915de268439e8a81031219c46ea4efb8cde0a4276ec39b103a270c4e08b85206e268476e475b9f225b8440e95790c461894add8ac313fe2bbca2e8a65146a1d6c4d08efa9ee31e3c113824d069210347b88deb0dca12e4b748a5302ce0584ad780a3047a4afc03682e1085a239c3e9860d2dfe1194365808f0b1a5c4c4f880c90b42249c5df8b8718b22ba46be8a94ae274aac3d587a90a1d5bfe55c8ad119122a22b7ecc8915195ba67b886e50f1e089c126840d06920e6ca31837904762c9c591959d1a465b627b8c78f044e093420683491ee2165c0b48b570f0a2c8c8b782d30fa61e7c1bb4f718f1e089c126840d06923dc4b7d8a5302ce0584ad78221014608f495f82e108ca239c3e980870c1a17e436585f706921e143cf89f101925ba42d0866f124e2ba454a8b871af91b2e3658adcadd31684612892d09ae2cf4ad284be94a70d2459183d500da01a40518a529ee31e3c113840d06920e6ca31837904762c9cb418b2311ce152429f81672db21514b7486031ee23d62b74c5fd18e95b961cd872727b95b6e051823d05be2d5a7c8cf9115955b4eae28aee9ee33dc434d568d8d265a326a4cd4915cd5b263118dd4ad7f0d2471081691eda2c8c1b880c6ad074ad40378161164558965628d811529583e6be8a6cabc319b43388837123255f68f7872aa9c7431c57754cb9ac62b0aa61d179056d4f8e21b831908e941be41388751e6a040c58c93e30241411e26d86f4a05b10dc71e4efb970a3b768168be09d331a4c22e87fe9a630cdc6774b178e020aba17cc76d1d3211da126c2f9162e291450a89df15422a6c54f8a99154e41ec3378ea7049a255c942875a849b136c26e89df148a34c2124cefb0cde3a9c26d84dd1d9220e45c28827233e444cb8a970b20de0934124885115f2041c4154b17962e2afc55e82f9158a412c3378ea709b6137476e904686c30bb41b088c6a8871894990c1db0d590d86118919f059225a446783609dbb29344f38d31970a209c8378b5318b531d63938047074a17749908edc962f34c417c8b1715ba31d4547902b15d131d656e8ae918ea411e4e18d6698eb1c9c134866f14ba27dc5c2872f20de16fc53d80f909ae011c1d285dd1e8e005ca394b1785f22c5c571931b138610eca214b179a620be43c7822718a22c5c64c8c750cde1d14946904712ae521c3ad50479d922294632904724eb3ffc5205047905a19bc3a292751d4d31d61d785e1152a411c63a4b179a620be43c78227075e178458b8c74a28730ec5e79714a1d7450c87585c298eb270c6b389870e7a4444813897b18a2280c63a536194d21cbc5404b17904e1cf437a84d726c219bc58b8099165d2c5e41386f509b620e4b858ec918ca314458b53619d923194393826914d21cbc54086e7008e1774754527589ba136c93a4d3185f22b2c5648ad1157228845288d30a50f01040905275866e10eca114d318e8a19bc6b38b2f1386271418c8ec9105a209c73a8f170dcd0be6943878f044e20143dd83af05f24bbc5508a9b153e2a646989135a1ba2a0a698caa125de277c50a8a45134229bc0ef80cd11e6255c4c3967f204e1dac18f83190b0229ac312903b178f10e48764a6b83be5a1c87680d514d61682066c1031d9221d45c288270dce38bc6d391e90dee131c066968285f34a1c3c782270bc234c417c8abf178e43d65438dfb12be2e1c39b4bc7900a1e1c39389a114e60cdc08180d71fda2f5c33184c11d96) (ReplayFast.packedGroup 6 0xfc483e41e7875e00b4596972b03ce5b4ca2b96cb2d2e1cfc73e89c3138a20b473a8ec720f9079e0168b2d2e563e440f382e70d3e1784134868517a25b2cb4b81031cfa270c4e08839105a2e144418c0100162ff4763908123d2171488c8341284e291457c84db12e12f465618aa5295a32ca342ca0314d22b145778aa715020fc419b917f17a234c46db84c90c5a232c4668b3d1cea30dc8cf8de30d093e3e7c886d32d965a5c8469332965b079c045808f075e00b4596955b1d6f175c39380471f1e0e94b5392c2965b00b4408863b2b9e1f544d0866307b22cb455394bf15292cb688196fa83cf0ebc01691592e563e440f387272da6515cb6596971cfa1cfc4e28eb71cea2cb483e41e7805a4564b9585d70cb6079cab986870b12562436795c9069e4c241e883cf2c1a0acca2a86d6a6130f649f486d70c1a4c245779173154d4c2639f86d32d2e4c22369cac308765bca367c58909c241aca9c41e7ae56175c046868b02ce562408781cd03ce46043d786cf0da6181cb0189332e4d45661d7802d2e3e4564aadd6d328ae5a5c39f8e7d138627144418e75066e41f28acc02d0bae1c9c0238f8f074a45643da93dd2cf2556c133571f9022573c4d086870d1642b4b8f93f4ae57175c408863b0faa10449d0858b22b55ca66d38a72a84f509c5505727acda141a639c35118e55c961528310ae470d2471183cf02c205a405195aeae430b3c3f1571fa13e3404aef8d36ae3b5154ace5719820629caa4ed6cd293a1812b8bc77b05aa1812b89c08b011e0c2473283d7079e0a740b083c2adff354455356f3959e2a948468a7eadd32b445538db715015b365a182b5056256740434327864e591aaaec3a12ab93f7e1d181f31fbd2c7658e8aa6ad97352c53d56979a96576ab3ecd4b157d32ce39f8cb2ac4b0cdc75255cf902218ec6cb936f14c610449d0854516be1b6c36a95cf0bb607d2095c7b502561442ae9c4550ffd41ce0469072a69f2a849a78aa6a88f2b9c549824f288d03de1a88169001e031c183819901ed572e13382a08493204c12455b3907a3d82ac5caaf2de62af2abbc161060f0c1c1ea556d8a1e14342a0858caa97077c5365549955230d45424cef955e2b2455e8a79153e0f6c67747e7aaee3d7caa987e6a9b35a5c573546997d24f72a22cabd15c22c0454f52d38c164b4c30252e3954a2b0c8b38a92a50f1cfc14889c3138a209c73a86f522522afa932c50d09663d1a930ce8f157d46b6a6c8c5ea207440c75d51299af62a3a881c73f0522270400589c9108210ecb0d89c51cea270c4648ec920fa35ec37486e7066e327c5088b149d6f2afc54c8eb7150d0e463b6876b063e154428d8919116a45c45be820b0721418e3eb854d27413f263588c53183d3dc619b8a6e9d772afca348a8685bf0b7c1214e1b9c360a42758c30305413a9663187c09a9344a467f4a5381460f3a0f6cf55014500b6016878f044e07b47888401072e294c40684552de24fcc24c828d27ad294e0f6802d072e1e3c113834908020de4064945f14a633667c896e115ce56cc2d08c611ac5294e01681ed28be3e44b7083970f1e089c1a4840106f20324788822114a6188c63ac5a120b624b2529c02d03da517c1cb878f044e0d2420083791e222bbca2e95bb14a631d40518a93079e2e76127842d1721294eb6c8a7f160a369c2168b9c83db00b43c78227075e07b43c3880d08aa1ffc47287fd0cc61a443b283030f9e33645298add153e28a452c8ae10da20cdc5468e6d134224d4a224cd9875e2b2c5288a2105062a6c56786d11511294e406878708aa1ffc3318a53154229ac5734a53901a1e1c22a87fd0e760ebc66c83a307423a9464c8a5314ca348c53f4cd9901a11547608499093e1014b654a6b866e4c623e7c455101a09263e78a6283db07b4b708f9104924c6453586230f7a26d44d78ec9177e359c55383590dd107b6016878f044e204ca51840714c6336459382dd1a9207b41d095490942114c4d081f69a9300b43c782271a922b2c1418ad10796552a6a4c02d0f1e089c4098a6329462c9c16e860d1a922a9c19b8ebb07420e8c54a8eb115013aee4098a6329462c9c16e840705ae2d5c1708cd909321284229845102264924b6693f50bba26843bc877b0f7251ccab684ff15fd35264098a630c1a19bc75d83a30f9e10b462c8fc907460e843378c591a92270c41391032c1d3aee4098a630c1a101c24c84a1085a073c6a4c66f1c563162124cf912dc200b43c78227075e2b9c55289ff15de51745328a352b76348c53f83a3049231d45494d23866e369c49a893d187e21e48d64c758e4e177469187b518ea1dec91d4a6b8c464992529c6230f7a4c644da8337104e35f454147019312307a365c8391106167c1a183411d750be62639290849b4a4448a402d8e0200b45658ab91b022a22016c7010f1e089c12686cb0eb6178401681ff05f227dc5168a5d15ba2afc5478ae72b66572c6b184c7263226dc4dc83431cea210c4158d7b2d0e1d0c930402d8e021e3c113824d0d961d6c2f08a53073a00b417c89f7145a297456e8abf15ce572c1f983f50992131c687931906860d0458c42f9a0c62f1c6288d490e7a1ef46ca9367136a26dc4dc84c70136160441389ad10865a1c39b402d85f22b7455f8a8f15ce56cc53d87bd064200b459542f994d6)))) (q (q (ReplayFast.packedGroup 6 0x1c8c9d392d520fd100e079877f0dc21b8c78787230d9d090e1fb86c1168603cc3c486c50f061654aee87350e423e3c38387110ece0c0ca798309293a0f3c3008401274e100c279824307420a82362c3f7168603cc3c486030c0a059ca6486c50e12514caee46c5ad9a1b04ace84b508061b141e795210e6a4d8a360c81314c50fde07986c107ee1e0437086e3011205a4ac48b4322f22c9a1fbc6c1011e023407987890e421394665856d18060fdcac48d410032266c66d936c9a83529c8cb8afe87ef300c30680f30d821e24047808d0e42332c39d8463048a10c42728647164e0fdc0fc924b13361e143059421066a0d447128aff098235045688a810b3e040c91b4d419a82531455c4c038d8203cc3c4808f011a1c84665856d0e76118c2728b431f5e0224583899b07b24db426084d50a92300c47395691f6e2ae455e8daf15853ede21d89ad2e423224b084c039f6e300c5624fb7a2ae0cdc54c9169150526ce19089b29f5f023c046859520d6180a601caa722ce2a52360c0f30d8256246018a338efe1b843719197247600fc01c8a3298071b04ac480f30f123ebc3908f8f09c61c24aee87850e0e17dc60187669f5f1b04ac4881d01e61e2439087b11f1e138c38495dd0f0a1c1c3b394f3293a5b340b083cf06de0f0a7c7c71b0e2a0c343b346c58f121c8c12f871a8d8303cc36286c10dc21b8c78786452a4e1634725803f26d93c3e07986e30dc21dfc5a1860329ae00fc8e9936c8d831b1407987890d822c9c92587850e121c8476ec4e326c93a4e3b3925c9a7f1cfc57146c18d8a03cc3c48b430e421b043c185952bba1c1c3b396cd29e60f3c20792bf04851c1e38b8261042a1c1c9c546c581e61c8c362877f0dc21b8c36786452a4e2f462c68e4b007e00e428546cf9686180ca6b803f0072474c28546c581e61c8c3c486c5164e492c3c2870909c61b3c38d825f12c91b16079872304d21e245a186c10f061654aee899b04ba135c38b873b0ece022ca4e96cd060657540b083cf2ade079c03783d90a563b747498d3f17a23c3c19b86c5154d3c3e362949897a32f4469f4edd95722af45628a9914e619bc6db4e9395921b145684d3f95c62a7c53c843b21192f4631286c5140628e453496e9154e19c433686a326c2341447984768d8b19bc3624bc58f6a13dc15046c18f0a180c30286c10e111b3e59384b50bf21c545ad87668d8b2f1496046c1896a059c32dc71b1cca1c5223cc5950032535a218c5730ade1c521fbc64527424b52079c0f3005a1a241fb91e108ba1e1c40587fb16da1cec8e095cf0bae1ebc3d98727064e162436a86dd0e6a18f407a81f502721422193c45d08b64ddc69b90dd213d09361ce8b808293117422d842d215a05249bb8f8117a225120f3c727074a3a4a079c02d0f1e03cc21884791f5e517c8208fd281e700b40f388170bae3ce407983491e2210041cb93f327ae12841bc80a303e65b641ea40f3805a079c40b86f30bae3ce41d780f308a61144ab986870b121b5436e860d03e609349a740f3805a079c40b85d71e72092439a865b0d0e1a2cab980f30efa0c9c36280f50f464bcc9d386390a9a1b7cb3686c08d8b205c2eb8f391fd23eda193c58b0d8a4e9c193957700dd03ce016865b0d16079c40b85d71e72092434395730e6a4d3c1d787af0f6603d41d1824d00921834367834f06a2548407995c91a7e54d40f892a88d9f1a1c3678f6924f24bda367c6c10a12162c9d3964705fa0f3a32dc1e7005a205c2eb82490e6a196cac4965d274e3b743bc877d2e2e0f3c0b38161133201bca8993632b921b3cab94edd83ce00b42eb88172cba4e9c79c82492b121cd49a783af0f5e1ecca9783a3049a043c3068f0f0daa1624ab996cd27253adeb658a7e849b3e44024824d28ae58dcb65424d95ce5194260924e83cf00b40f3824d1d6e10b47c796d31dba1cfc73e967d138a39d46a591289f1f204431d840d0fa93ade12681e72e460f6420696d30f7e26bc5df8edd165b32ccb3e49ad95de2b0c6448a92849b079c1a4802d0bae17843938bf107361ee44088f91049a10b459689ad1d6e2ba45018a6915021cf4967810310e6234c49a896d130a3f5459d838f23d2411c3b68343048a0c4c5a582a1008257d275bc77b2d9639f44e189c1170a300481b8da70f7e183433183d90c0a5b646a649ad95ce2bbc5328a3514fe040c73e9065235a1c044e284db0d0626b2126c1e7069200b42eb872707361ee44088f910d3e093475b8ae914062b1439e92cf12da2614705876b09ae13742be915d0a0e3a544da4eb78e4e175c1cd87b910220d2439a96971cfa270460087bf0f7a0f6430694631c46519c11d81692b925a0c2668d3f8b161b4e290854c849b175c393839b0f7220442f08ae713fe2bbc51a8ac32b7610ec73e91ad1386270426d84dd1d92220c4bc824d2a311a165c28da683cf0ebc01681e7085a1b4c5968eb71a7e1a14a2b4eb7902218ec3ea87d12e3e103c9d083c10a7e090c304877f291e526a369c1e7085a00b434f85e12e561b4c75b8f8f2cfa0fc49994d3f95ce2bbc5528a932b760cdc1278d3e9d6f2b445628aa715022f461f8908c8da727fc5778a6515862a9453f86d31d8e0fbc1f688d3179e582ca7a4b2d8bae011c1d2814308ca023c75b46858e7e4b8c3f089c1138a300473a87bf2cfa) (ReplayFast.packedGroup 6 0xe44a285dd24c9100e0a480f701e61af4330872108052586b3081f88cc303cc07b86bd002a165c0b48b43001e182c3ae851f1d96198235ec45b26a9100e07984030dc603dc3c480110eba332a2fbd5871591100e0a480f701e61e24201877f0dc200fc01c80890d9e336c28584e78a861632201cb0704862f449aa801284871d742738714829303cc39080f723c203cc344880b18aa4ddc22d95cf1f024794009800f0f121fec39d8b070efe1ec43d785db2c0e05244c2839b22fd03de07982430bee1b8437180f702ce072c361428f88062584a5740f781e61c8407b86bd01e617dc37186e10f02090c3c4869b19c63d642ba857902d2535438c8d0304c60e8460388f708fe406414740f781e61c842fb82430d0e1af440b80f30dc61b843bf87891fd24b043d887af17f6044407b803e8d7b03cc39086bca5ef2d7c97346bd84861af497b85750d354bde07985f70dc61b843c082432582023c044816908ca340a960d2c1189a300c38c52c1a5824e2c38c808725ab0c1463952c19e420c2463980868d7b03cc3c482430bee1af435a86870dc61b843c085d70f5e1ed440892c10e1600fc9c5816925ce0c1c81485250a224aac20152c18a1e141c01c842525cd48de6db8a788d87022c04283511a0517de12186c3039603cc2fb808b011a1d9c3c4834f246d1b0e07987210d854aa62ff852108511b0e12180f30f12493ca648bd10d721b0c3c195cc8d8703cc1fb80f30f12090c92786c2a4ff10ec561524f8aea15e438a52378e421c1a5abc72117a117de079872116ae17dc12180f30f123e3c67180f30bee090c3c494c902ce072c27187091a07530c1eb4b5781e61e242fb82430d161b0e5e8865b29921ae463992928d7b1af436187ae8d730c1418487168d6b1ad435c87ae8bef03cc3c482430af2340a147c2b716ad090e12180f3051e1b8c370877f0bee205c60392371366492e04380850ece1c849c5523781e602245a18cdb246d17de079828f0486573c37186e10efe17dc4d98087010a264c4ad89950ece1cfc9c596070e4626148bfcd7b213d17de12195cf01e60a3c37186e1011a023c04484652b110a3e0798243051e1c842fb4a33954e3b1c54045f7902e28cc079428f81e61c84925917f069e00640798243051e023c046878908c6097410a846507ae17dc3c485d709ca16243da8f470dae04e4024524b81e60fdc8bf52378b1236ba8bfd17f237b1c84079517f848603cc14794a7011e1e2423184310c1605a404484e70e2a15b4131878922b3175c28782870f69440e6bd8a9486b33b243768359110541ce66b8ad0851f090c079828f1c97205c8d74a338f1246f2147c0f30e4241cc1a780f30f120a3c5198ee30116059c3b383d5042a1c5a519c34f041a083c38b8c03079d0a3e0798789048641cc2eb87b5002a573c14792b508160dbc95586390b163b8cabd89330a210a3e1ec8789069e0a3c16f8ee301161d9c3838717085a09145198e4b0f7e4c9caf289b4851f0d3c12e885f0ece0c0c7ba8c03051e5c4a839c0f30e4241ca4d6c9ad15dd41ce0798789206e3e3c4d99292935b2b0c21d89ac9c97392c1678aa69c970b3c5628b5d15290b3e16787e094672a4c5528ac31a4a0cdc93f49b382d2392c5a1493792c212ec201c06b126d090e0798403011e26cc3bf86e10dc602240b48b430c1614f41218661a032198415b819d16ad090e20189b30efe03cc37186e1011205a43058b430a7a023c046824327422d5c7928e0908c926ce2018243085a03cc4d9907314661c84079808f011a1e24231825d041a3c442728ccb0e7615b49b684c121c655a43f089c310722e14ab895852dda19bc4b7507393660d3c07987890f0a28cc36085f720e541fe3039073869e191459393a11f6f0acc1ea49b38486100c07987891365350627384be9467090c9e684029367529c6a087852bc60222201c9b31f6e1dfc519840302d2392eb448e4a9f6f03cc39082431f6e0d3c4d9842d01e61e245e8845302ce300c38b825d042a0f544d683d90f7e26bc4dd8bbf108239f4820cac51fd62a527dbc24301e61e247db845308a253227dbc0f30e4226cc12180f30f122f447c78fb7206f16542cb8b069f6f059c07986c520e6182c25a870897a3196c6268b6d0e2d26ce079872101e626cc37186e10806191466d8bd0936703cc390824301e6300c3c48717189a114c0b389b298070c3c3b349b381e6090c601834f085a091412e821507aa0f6420693a10c8a181c2898f0f158a2a9c4d98a949e1f1cfc749c72b2bfe1f82601c7891a82300c2ca95dc98071e246a08c030f0a0f1c30595dd096a3a4c187830b20fd35062cb963e98071e2458385950f0a0f1c30584b51f1d07f608781fd03992c1e01e803f0e350fde1a79452848703cc1fb82492b1228cc3c4824318063504583872108c52c1e00c8cdb160e09749d385431b5f13949b64d41946603cc3c494a72bba465c57ec4e715f928ce51980f29807090c0798c030e420d3c07987890e0e1d9c18483d70bee514a601c0f307ee0924ac487892bba1c843c484e31f1d1b161a48b728ad3204c603424387ee03cc3c48b430d82100c1218faf2bba1cd4362872109ca118c2b4899b1f9e2c1c2608f1107b235dc388ca93244a2a922b4c463160e4e9c2a6856d0ad21c52362c08f0f1215cc218851f0ade)) (q (ReplayFast.packedGroup 6 0x2e42c780651d560f1c2168eb1100538b6716935e9d633ac4036858f23965a4c9889561145d0f1e1e3931d23813ac62c795e9270e3a8a032c0c3100a202c05c80649ccb1e1c401839b2396200c0048e650ae6182c6fe93109ccb51a47328eb0a38329c454b810303be406210cc0090b1e0e6c75a808b03864f74af4821904cd3ad6240845f189a3ad2837c0c3100a02e43c3906f0baa253492891c115522a640509283942e2a1a928c94d0baa2a9405094fc9f7f163c7df51c1929a1754050951d15e34c74b6f494d8baa163c96280eb073a25342ea839d15e203d43da4fbfaa9e16d2731d1c113690f1e2e891a907c2398c53d8fbf14da3aac1e351a9955e5bac53c4f3f9e7e234a837c7870172030c40588050cc61a448d4931d0d26163c03282690ba241bc55f89e7149a2aa45398abd15862a6468094fb0e7a305417389911e0258c40698583118d41be032826923c241bc920cab5240710bc66e506fa63a41bc53d8ab11542040c0ef842f203147865578a792d5e5112837d31d078e278c50c8a71152e1cf40ef83f1182a2c043ab80cb20de26d21e3cc8d136a0f1c8e0cec901923c142db51a980ca3aae2e88bf080cb45647558abf155229cc543833f02061cdc1278064a2b32f1c5734eaba2b23aacb6a515994f62a3c5588b4708dd3aae39e90dd150a29b4731d5c11919391698e89b5137623244208e452605374e6e9930299bb2ad45618ae114fe337455240ef81de2aa43d08a9881df03bc1e3d31d136a26ec46488411d564c0a077d21b19e22a5a061c0b90f0e163c061808d011e1a447d987fb16da15b42b986030c164e1c07783c707820f243c2915922fe398c8c4c5d51909398e85c8e62a2ff0e6cb17515996aa1cd419882e5042608fc372809f009217447a240ef81861a443c380ee81871e1c06187650ff61ff434991590f0e34dc39e80b90ba21ebc3938326a2b302e422f5019871630bc9fc4ea5967630bc857437388be1fe40e1860b2cb24b4a061c37301852dd647989b5260633c4b7143738b1e18dc9db86891266180a061c0b90f0e163c06187fd08b63bcc1b985d5190a32bc5ba931d2a3a032485a94fd0b62183475294fb2b010dce22d8ef301721e1c39a85d10f5e1ecc5ba872729260e9c1b883732a624e1a731c5d116e9030e05c87870e760c3c18487ff018617547318fbda31258f2731c5d516ea03a407087b3026a032465787af190a163c7318785066a1cd497180f50b62183431f85f50b1a142426b8f6900320d4c1e983d90f8e26d4464882706ba1bd45504e63a4f21cd407a953f0a1201b42c64b758f5e163c87c94970b6d030e3c3858f0186282c5ba87850ba21ebc3d9873501ea28bc1b385b69c8b0fc41ad4deba5060f4a5bac0c314161e1c4fa92790b1e012439a85d12ada03d428484e70b61282e2c7864106c61f548c492830b71030e3c380b91bd628ac06189f58ba22fba4a7c58f2b1a495a061c3a71c8902e640680b901861eb63488c548187203405c8195252a406472c805f0f0e163c009800f17d200444a28f81213e00fc08189f514161ff438c8781085a115439a935f01ea285c19f80c3129e0e2c3d692cf11a527d60078011002627d43908b0693eb1bf45d0419588ae4ec2077c009174102e60778deb017103be72c880d0f0e163c0ca8691238203ba0cac0b9203227d472c805f101a1e1c7de8457032a1ff4024830324f21744ab68b751cc53ef60088fbca03320343e7841a9f7b004c37249f58c6e173434491e1248227d2061c05f203102e672c880d0f0e163c3c280b9002a0d3c06180110d2203be3fd85732621030e3c3880d1cb202e42c78785069e3bcc1a5801500be115c8f087fd0606456492880ee81731e1c2c78785101a3ef406180b90d2246dc3fd863f2d8902e62c78787101a39647de878501860d4477980b9002e017c00792d308ae1a243fe830322b32e84731c58f292e16e42db92491cc53ef672c87870b1e3ef434880890a4647049884fbd9f7a0e842e88ec0832b0e84406878708ae557419487ff093e06547bb4fbd8f0e163c3c283351cb220347de808700be133c2e89019a29a28ba7ded09f1a6e1d946be87fd049e25d42168fbc9cb3203434984591f65343692784310c1530b61a68b72965720443d749379afe29fa330c78908c613942c491588bef10c425a865a88071d9c38c428f81e61e2407b828f011a1a4c22e81671d3247048f088052b12100c1a783d1126e102c5e281fc8807059c22e869301160234b468d030b2a0d24302893720323962147c28f01ee03cc3c4880d08aa1f3c8e087fd2762478468686630d224f4c8aa84fd0022003c01c8f810c461ef44da89b910722e1442185a11b4e1ab40648945039e46a2147c0f30e4203dc20186910cc6052407987890e0e198400b859706a205a400783070ebe116c9d883d918e645e440282a505fa0c14147871909ae1d6c5e296bf16562b3c2fb92cf11e12f161ce8e8c965705a41a885970222031c0648bc515862a4c5708a7f06422cac6168f7a978b1efc4da89b7107225f4399851324064b9a3adc39b17891c1e371834f002247943af87068cc303dc20186910cc6052407987891eb2004c27e938b160e00fc01c87f124ca19842ee875b29ee253a7acc75f010e138c5bb46618f12004c8aa84fd1a023e04b648b07007e) (q (ReplayFast.packedGroup 6 0x2a928c0c4d300da01ac2c796412a7d12362468493258d253e0328ba908b6163c41087fd0efa4a0c9e9894f23014f4e0b48161272349cc828c58f0b62414492b528380d601b4269918102d254fa120cba908b61a4c34880650f163c7441092a9048214949d3942e8483208403682411dc6021c1a8816918e60c1c18282fd07b212349ff9282a553163c26784e30dc21c7c25f830525512ea69bc8ba911ce1f5c1ec93a1081e1044269953f24b24e440648795133e269c61f8c3719ea2a7c53795f915314de622d80650b1e166c39a8ef527a60d54b2b834910764afc2068c1906c63a2415882b502d21fb403780870f0a14ac25186e126f203246b9945f044209a4701545f8f32269c61b93990f3226945a68e75133e30ec3738d730996241c44c94458e7a2c6c3b682c726994e669cc8adca7a7116c349869127a6509c29293a1285f4b9c9828086a84f163c269853f2a7a18229e9c017099e54fca9e8b5aa79b2a8484c8ab0a727163c30290b924ad4c0e9818ab0a16f1ef45734b69a97242dc4b143c5878a2da43eb536190122d52999c0eb06fd253e4a793098d2205840cc8609060e030c2925305869e004415a91e5079d4c0e55f936b15cd44963e887d506c63d8e77a91249bfb37f493596ad1ec54b0617192108837202420d518da31a1f52941cf29287149063c58eb0a3331e2c046917ca1cb1b843718084a1a72a44560916715453d765498d7b15853b563de965f1afe2b0a756c58f0c06023c04589332a1939163c5875f26aa1fec22b88209ba7201c5aa4b8b987e30043de90d296eb3b5455e4b47aaae2aba57ec53f0fad28ae07291908feb1b8457e801289df116c8cc808688470d3c5f14243a70e18fc32085f5056210a4410421b8c062d0c08841938f161b84121413daaca4272088c78b08621b8c90440ef83d23ab205fc58f00ca1e2c495875d0e761af44108e99213a53b47c040b99d9230a43748793045e2a8a032c11100ca02e43c380bf1d6202fc032858f0ba21e1c39087af100a044440589d5017203bc26084cf216a4b4c94185b50c1a4e1c10d8165001e064c3af9355085a313438c84ef027a108c75587f515ee2b0a3facaf70cb72b845498ab5168e29fa211c42d0e6a108c66e95310f7a2dd411089bb119239144208b8b1551086e2e8858f0e42275407790b50b6a4e1c30684cf25a64a0c49987351eba4c4437194530436084410b81b9066a0d2c38d842309de0b9409e83130cb64c5c561465ba3c249043de89bb10824c0c6e983f108ee077ca728a70817f01942c785d10f0e1c843d788050222202c4ea80b90d221a4c3f8938b01de133c05f80870dc6514c10b8716817f17442c7872113aa03bc85a85b50bea064c2e885b50c1a130439089d5017e1e040638f6d178a028457b8ac3156a10bc1c840bfa7161e1432d8717145602fc277825f24560e9a077c5d10b1e16c42db860d0c7e03242c68511255604d40779241158504463c385d100ca1c843d7880b13aa163c1fb87f50d7a4394046875d09ca4fec6658b7704c61e04367808901420a1c0b481110a1a16bc06350e58b1e26cc7aecf5d099e00e401f956c9ebb163c2d8863f1eba163427185068feb163c03283f70f0e174439087af0d221a4c3fa87f127163d641a88169260e4392941c7050a4a4b4c0359304a4bb097c38c52519a0245544a2825326bd47060ee8472a3330d4498351918692537420482d307a945f640181c325a6182c8b6c4b516ed41be04587871006070c969860b00321b8425a925c968f2d1c75e4eb18eba567a732c6e10f09398e37080889bff059c0fe4c6383264b1a1c8cac315262ad45528321045e0f6c19c93c4842745f4ab640c38d221a4c0094065818620140328213101602e43c3858f0ba22b9c39e8ac314ca27fcb2091591d5602845528a2f14fe13043738ddd12be259c26d84dd170e2c4c61b86f71a5a59bc0658b4a84330fc4678833718c5084e03280b90f0e163c1098abf149a28742e883af2c82086454c86d1066e2a1c0509191145d08662e883491d561e1439b83c712d9084e03280c3100a202c05c87870ba20ebc2c785e10426253405082191542509c4e88a8e84331cf486e8a8d15060e441f883370431084e2c796410ba20ebc2f08213145e13046ff8aa1284e0fc419b89b506b230526ffca2f09821b9c59e89b7072251126bbc0c912d718342da43918dce30ec4c28b3d136e257c5898b6f170e1cf45808d771c162c6c7b2876d204e1cb488889df08d6136c26e8b530721084e2e8858f06923aac3c2821313ee28b453d8add151e077c19083c711e2261496d93e31a52458c3ba83f321d91b964b58d7a842701242e8858f04261b9425c84b31e8a14342d8857d0f5218fca1792b7130e36061108e26842701241098d81151a29b40ef8103078e21cc4b68985023a382ca1780c909ae15f47a994dc914710e471e9198878f30ec6008e3922d907e600780130071064e0fc8193032e16d210ccdff18290196032906f00121e1c2ea87b5074a030c05c8805129a5474a7e931515e24a0a032d06f0186201440580b90f0e163c0328ab515ce2b0c5708a7f085e077c6bf810319ba23644168c3711e60484451804115260864732406581721e1c2c785d100ca0f1c7558aa91532486c73187a0878f030c40591a90186202c83787870ba2) (ReplayFast.packedGroup 6 0x7ec8d995fb03ee04f40328a7d1b0e0b9c56f8a6113f61a442c796050b62495c06482ff15ca1cf43698ab32a9e144c8e994971eca1ca44be897904d226dc4c290270eda106c5758c8d22121124463441b80ca2acc20d85f28da70194572873d24ae0324afd960514fa46cc6c38a610bc2116c1a488cb15d61cd490689850ed615f436983d7079e17fc2a692b48da70ac415a806f0da62602465c0651b0e116c95f883b054a2b040ef8e2f1b9621ca17fc0c90f161d7c9bf8a1b0f0a313417f834906ce0dac55984970be7094c56041fb80ca04f40fd84c10be61b46306864129d517ce0fd902909a6133c2608065027a2a8c1208ab30672455a277cac114fa0f6c2178b6884831a4c34892e713024c141ec93a1242507ee032813d154607ec306864115d61ef44da89af104e0904192d06715650b563af87250f16097c38c84d7064a1ff4188882105a65c3c7bd8a7c848317cc0328d870b1e116c120930709de1cec3af8781097e2e4c57241fb80ca04f45518adf03f62acc16a96e729a50b560328ab30672198c2c7947524b2106c2e980c92a9e2b0453e851307b6077c1ae88cb119a30fc4be884311e21cac358876908ed07ee032813d15be361c22d81fb15d62dec16a830919c10d8645a890685ab01946c3845b15d62dec56f82d515ca1cf4368846900ca2b946c3845b16f6163c1b046d180ca2bac5bd95831cba0a94670436186c2420c82843618e7a2dec1d78aa314c228c44fd858f066a16c492b905119c2174c0648175054a1b443968979130a50cc3b6902706c10b560328d8708b61a4c348878b1e3a0b54954882096f731cc973835102d20a9428983d10e660f64275c97d2a850b564c084eb260a0b7c77141fb80ca361c22d8aa30b1e58f462592592a7a174c40480c90c122d6c53e8ac12422077c3eb83d9066e313c717413d8d261a44032859b0bc207ec39d82d522aa3c0c09e94ef0e07160425ecd5316f647ba16ad273097a07ec3af82e70fe2312c39d86630b3657ec3c8899f134a269c6008e75169a210ca4387030c1a42dc3de926f05aa4bc45708a7f22a61ab426e90028e0712f433181fb0fe2312c3c889a71086521c4cf91b32bf60c0c3fc873b0b1e178492b80c90e0657bcaa7470386924fdc8c044bd83f61d7c18487f118961fe439d859b0bc237ac83484cf097a13be2fa93870e0613ba834cc4b0b36178425e85f30bea4e1c306858f18e64c1c38183d30f02021c1ec8793097e267c4d284d718022d343e3c7c71f271bd45734deb83f60c243af87f118961fe439d859b0bc237ac63984bc9bd749cc0fd875f0fe2312c39d859b0bc237ac25ec4bd0f2249c44cf89a50a6e30045a693cd0dea129426588ff122257b47b6c55923dd37ae0fd83090ff233862c785b124ae174c85c8dea989719041b187d10faa509c171873883f71a4c34881fb0c1a19046fe8ce103f617d42c78c4b069a03940638f6d24e657ea625d27303f619041738ce1270e0afc2f9860d0cc6163cafd8f930f22267c4d289a71876300473a8b4d10861ef485b94871ae627fc5708a7f0dce1cf458d86ad28ca312c3b681db04d6231a7c9c78b129e120ca84878499c307ec320860d0d261a446708dfd9a0e3e02670c1fb0c8209046704cdf8f16253c66f4ce18c1a12f2275c78b28bd12f63c8899f18021ef455a8f931549120e4a78e5485ab26945a68e0a84871e544cf8c010f7a50e2120c5f50c7e019422d824305aa1ff20fdc6930d22198c2c7859b048207ec8aa8791133e26744d38c3b12f2305c42186e7098249dca3284cb11fe242492b954f0a261cac7b292b083f750140fd92732c090876b0b919526f507ee12094050d2607ec26790b52836021c935834b1b3e0df20fdc1fb0e6a01942c794052cae090434985b124ae46ccaa781f70a26474c2418791133e25e42758457292e1ca41c98329043a1fb424f421d88ae163c25e8329010e45941a5821d0f0913ae7b29302897b01942c784bd0a421e14037836b06da0d9c1929531092e4a9a241c58f0f16253c3c28a1b06960dac1b682ff060a00f47ac82e50a4241a20fdd40504821a4c1b194750fda07ec267941b09f613ac0438ce11bf907ee2c78065280a0d8c3f696570d26090420d81fb24ae553cb2b91d30a2603241aa859b0f32267ca49848304d21ca4a4bc4b51ed1120e3cc89a7186e120c9cc5493929e47ac3c254658a6e14cc354545f8e4a097c7ac86e30e2d50be55a906715494f369e68ae6a80b0904b4f53799ae628d4a028aa4a6133b643eb52a790421ff2394c729254d2ea603584d320a1090634986910cc6163c1208d730f22267c4ce8c3b182e1b9c5d496571b4e25125d4c4c10d261a4400780c30b1e42b4b108f8108464964828806b26110906349869108b609041a48ba9256a4c141e782b12d052ea62c7965706922ea49bc845b0cc61784269960524ae03245988791133e269c421948723022c142ff854d0afa48349ffcae727a71cf478151818f22269c61b899f241a59ba598c083129f1b84371808684832ea422d894f04821fb48c093a727a605a4598518180d601b4269953f24ae05a40648b310f220f644cf8c01187e33d49414241929e09042c791812c824f4e3488693274e4c1404384cf08b6163c82881610f221824214899f0a260a944bc8732a30309048c052838f7e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5415e847f0c1a1e444cf8c010f7a4fba23fc065052a027412195fb027a163c30186052c0a5434b4292570a26474c0468281239620043be88210f22267c600897909de1efc1ec847f261a1ca223fc39308fe0ddc11b816a89df3d94573447fa9021c7215ec065052a027412191b3027a163c3c58e45057a18fc192873b0eba594c6b083318c1605948728e550f0a0d2ca46432580ca39143c591b30b1e1fec401882108b2121423f87f5147652343cd8a00857b1e2c14a809d048657ec09e80650b1e1814b02950d2d0a495c74490e50ffe200c3c288210e760d9c1b5849706264a8a14ac2432bf60d5404e813d00ca163c2cd86410c0a4d84a9d92590c0658147568e890192144c14a82810ef21df43cc899f134e25e461b8d730e66088415296b504d25124701816b23290a562c786410c06144cb42878b10061cecab2424380ca0a5412184c1013a0af4a2594d2857b019404e829515662a8c56f8243216a04f42c786410c0a4d8469c814709dd0a56939824380ca090c55182950c820274a698325135d090e14a86410c1a027409e858f057a002412191d30bf20d4c198850686a715bc25a92d284870af414a86410c1a04f42c7860b048602dc19885b68487163c04e813d0e0a182c03282bd052a1904306931129be472c0dc880104862084198825b145d0cc62cd85d30be50af609e858f0662182c8e98065052a1904722878b013a1cd431f93870c1a106c15e8353002e5b1429287fb100615bc4108243091211fca0087251ea20b9220dc0190a4a0d942b78e1e86a704f42c783310c161e2c04e82950c7e58b43708e008663019414a8641027a39143c5809d0e6a4e1c198801502ca003c15e875d18aa200c410848908fe367c1724331852a17e409e878b013a190439a93870c1a01942c7931121ca537c3c287ff06a62084108821704861c94195956b0e365c3c27b8a2e852b04f405f4281a396070c401425b873e330a0b5c06b0a4202140b540bf8b1e59cc9c9409d817e04f4032809d0502130414a873515d656dc12d429589a613040328adf0b1e0d2432093612cae3ff45608a7d043a0324afc8293a4de21ca140c065013a2b7c5308a3113f6163c05f8355075e04f42cd85e105022bac3698ae50e7a581c4b689850eda1dac81385811196183431486a10d4e180c3028513028e3d942759047163625ec4bf82c905d63b2442890ed07f64c3c415810708d62192140c0652bf629f456f83490b1e19043029361081a239c92c86032c0a1bf40b38ac10a7e0324289906b06ca4274afc89810ade21cc70f89791eca2b9212dc4d3256a133c1a480650b1e180ca6b8ffd0dfa14942b982b3047224ac1e782e5256e1de422a82810661027693980bf069257ec20d873504b64e1c31f8241052602740b48a2a85270d242048941056608e400883cf05ca4adca6e845506620a4c2d682951a75027605f834904b64e1c2048941048218fc3068065083604f436795fb1bfa2bfc044877909721e44495899f134e15b461b872904760274a6e80c90b5a0f1cb37494188b6592a12dc41b0e6a019409e80bf0d9e57ec1a4858f0c061814b0291d302ce1e444cf897904b601b420486fd20d658b41b28525056608e4495856f256e0b943bc872905030a04ab746fdad9a36fa12dc58f0c0a059c30191d30a26495cb0295fb0692019438e851f2cda1ca437e91e500224c1412d82372d9a100410f88210ef21ffa37ed59d1eca250220dc065027a02fc36795fb0b1e0d241aa83af0b3619043029361081a239c92c860302ce3a2490882d705c203242898799057e0f3c701899f134a269c22d826912f230dc8359399083635cc0ff8233112222b439e8f3b055e1cc2367c34900ca163c3c586bd01061b8c370841b12565a343ae86fd1f02393c367441b8b1e190447386032c0a14fcb1640bf827a01942c7859b0bc202fc56f841b15d61b4c572873d2c0e26143b585811196183430186051686144c0b0872b12f63b24782905091971ef457b89b712fa12f439546d380ca2bac2c7878b0d7a24ac39d875d213a059c302860b0c1a144c3de86d196e21caa20dc065154629844fd858f0c821814a9e860316862ea40b084c1099e535c4999561078a4e84211854f0ade0f3c70f842d15ca0cdc373873d12be377458984db2845090622e816722f102fe939841b017e0904320860d0b3617ce68389ff14ca28d45708aa514fe2b9c39e879524423c0c93889a5133a269c12b85810b062d3460b8c371c16129426588ff26f23b4406591d6817f09043068d07027a019412086410f1624ac3ae873b0d7a18fc2c78f810f2211740b3899f017e182c4bc84290a26157e15287308837090409e858f0ba616dc20d82410c82174c7278ae70e7a157c2be8f028abf2e8ca1c8ae70abe382a20dc5d30c8218fc9c380650b1e1e2c495875d0b1a106c22e81671d32182c9698821096a3d1421493a703d204d4168849689d713ac395441b8d7a2de400881f90a1109062c7813d0c0a05845a1939083f751bc84f41d5ac1e29ea09ec065027a075426086d103aa40a426984cf098207ec032813d0cc6163cb2b8a7d0482351c55942ffac2e3bd439c8eaf043907560fd8065027a361c1738adf146227ec33195fb14fa0bfc30693870c820afc57587bd1372210c35486ad03b6075487642ff8d26) (ReplayFast.packedGroup 6 0x2fc41cd8da104be1a6427b829f100a0884374895f167a305c4db94352e523234b404b69a1da3b0a321c75f0cc61c843218b6b16d12dd654c8b719bf62a1a5b4d31d16d210bc658877709ae3acc65e871896d71d7c331931d0d32135c65846438e421d7c3318aaf15522a5c5b59313150a1ba4190895f12d2305c4558273048a190a5b5ca4913c61e1c3318d23242a29c25b4d31d16a75b4454c499980ca090c14780f31556266455c8ac90ebe1e1caaf8721178a29d46d18f7913da2b3c47988051d7a37e454449998f0e1fb655c8a9b07b6557c5ae948b242a2a22121c99916a6090c3318ae500ca2b3439e8ea709ae089c22d847f180230ec56f8d630dce1ba457584c104421fb25b2cb9f09b6422a5a9c99900ca1e444ce8c170cc6090c1aa8a1b0b8616fc26b899f179e2ff44d38843290e26945a68c3b1ae61b9c11084c1098e2d4c7d08b5b96b62ac25a9c9990486178422d8349241a2d943f6c40d08362d4c3f687d496cb2b9c5adcb9f21152d4e22d836b06921a44032840d1832106c673964106ee1f5c0b080f1026e04d4643850894371e444d28b4d1cea267c61d8ac915722b2c6b986e70e7a2c6c8a98d7b0eda4c3c483831f2d8d26660328a1b048626645598acd15822b7c3af866316132984518833f110a33446589157110e210c4af84d728ca131c2e192850dd21a640848e411521286e12189990f22267c50d8fa11551286e121899914361e4433189a71086521c5844b3196ea2aba584c791133a305c2e185bf09ae44644cf8bcf17fa269c42189a51cea30ec3af8a2f250a28ee6f382e71ae61b9c6ae84c70d322a147208ec3045a041c8764a2f9f422aba50dc0650cc62b2455c8aab0f22269c421899d182e2c4c4cf8c3b0dce519493b84cb120e286c6dd899c943728844f5833f085e04241c4930f000d26663af878b08b60d243fe836b104230640b48b3084870194121899915be2a8c5608227075e2b9439e8065159a198c94682e70bc23a9c000847f8e7a3a9c26d84dd14c227ec49a896d21810006572873d14c227ec61d89792b6a467c6ae800100b6215448c88b3055e11fa4ccc5e100ca198c12186a68e532b74394954491972d4c2e148738eda1cb418997248d4f0b9c3fa8791134e210ca4389a5169a39d44cf8c3b133a1a9c54d8a1513be2a7c9778a99152e2a84b3f86f7204e411c942831f261e5952353c791134e210ca43899d162626945a68e750d4e1e444cf8bcf187626746b986e7182e44642e18fc32e1621960848b148feb0b9c3cdc791134e210ca43899d182e26945a68e75133e30ec3cd8a9b142a277c54f92ef15322a84b3f86f7204e411c956928509ba170c18f8d05261e343c0838b188f371e444d38843290e267458989a5169a39d436986a68e5f16fc2e18b1b0e531374b5246d39ae608a43c8899f187631946ae919f0dce0ebc4ce8c17134a2d344bc8bcf223216fc2e18d650d9e5c2c58a8d0f020e22b448885a5055e1d0423f46cf8dce131c6ae8add16c62e7ca8c8f0316121612353ca2115922ae456592710e7a3c5a121c66304861a9c5518ab306721d7c82e8cb11522135c34c46a784865a7a241c99d1ae6419c98942438ebe1e2c331845b0ffa208420d848315be2a8c56086a700ca2b345608aa314c227ec22d875f0f162a44392945f02d20d4463992e7060e0a944cb89990a260f641218a7d0e5e077c479895712f61ac423b87690e611a9e6fd822f0642257c4b48c171156233c13982450b7e135c38f8781129e05a49d283068907116c3c5875f0ffa120c41046998e4a4972321ce790e31120e938845b0f161d7c24145fd89ae1c62241c4c109061e444cf841b12f2116c1b58b3118e64b9c2fcc2a50a261cca2f9c4c71c81120e1b5878106a20d3c04384e309061c7c2ff8521060a4e841e945ad953e37ec54645ab8faa3d8c3e8447f8e623db4373441b964e17d45ad436b8f0617f45b2949a866316845644325893a04c424c42bd808e48aa14ac3530c15094e2e9913c8487097c0c5c047053904f693a8a44822301749bd409d96d61ef2032c58f00ca18dc34485cb17ce374c3018735013a24cc07a808d0b1215bc36a86d70a1e203c0c581f5025e448a04ed34300cb01942c7813d013a090c14a82530982134c08882bd15ca2bac39e8af70dce18344af96010c05094e0328295064a2b9439e809d027a002412195fb14fa2acc56f858f0b3617841298aeb2c0e23c44b6898525fe382c58d8d7d0ed61db45608553048a2a4418988cb0726183414d86052d0a495c1ba8e89092d094e03295fb14fa094c56f43258486019409e82950f1657ec53e91b3013a2acc56f858f08362bac722836b0c1a18fc3de8325136e1cec3ae897d213a1cac289833086d7019456f8ab32bf629f420d8aeb0f16163c30296052d0a495c744937f0ffe200c3c288210e760dac1b39607092e2614798441b80ca094e9b09259158203241294295a4e60a52088c06509a60af4722878b0e6a03d485a84cf0b1e044432185ab08fe474c2fc95611266106c1a988031d624feca60850f247209f4131447f8f16163c305847f02ca439434c808488ff163c305878b2622547c75780151d624feca7c826282231e2c30195672ac224cca78845f0ff604449e5848505ff0d341bc42bda16a163c32086050c0642cc17f4295813a)) (q (ReplayFast.packedGroup 6 0x1fd456f8cdf00022a8a23fcb4f1af90006572873d14c228c44fd83af000219c43368af922862614813876b0eda0c7c68293e72e162f6c4bf400195ca1cf41d78ea7000211fa66fc349081a2c22000cbcf2e1600023facb8908b611a4348806505ce178466f873b06124afc3fa8d238f2226945a6899f18762f3c5fe899d182e44646618b9f0d9e19c43c8899d182e44644d28e75222201f457c88970f22269473a9111169a267c5e78bfd1afa3cd4670c791135221044d28e75133e2f3c61d8d732e2a5c3411946cf8f22267460b89a5169a267c4bc8c3b0d9d330e52e8d5d1985337e3c8899d182e44644cf8bcf17fa26a442089a5169a39d461d845b08d20b9c04780c300ca178440088030ef61df44d98b0907b21f349d0840d0822103ca4e96cd0a564da40a39709010e07fc3fa8cc319be19c41738e0b163616f471e824503760c44189967e99bf37bc54f4cc395ba2a84338866d233e5c2c5904b898d2201941738acd15922b2c5c4836a997b1e644d2899d169a2c4c823935c98e71cf43c8899f134a25e45a68e0b0e5a39b4156961c9753474ca054b8985ce01943488a3a96131bf44a08b2694772b2c39e8acd08d22b245108a510f22286c4d2899d24e239d45a68b131e2d1cbe26d84dd11951a4606186bd252e1a445548de715811a4606193550d7a1a4421682e70e5e28ec338866d161227ec5188a6115662be419f8cd1124e23bc7d183dc961310b41738b0887bb47dc1ee4b098cda19c43ca899f133a26a45e78c1710822ff488c91f72c362c2457c43ddac36341458f83dd08e12c263ca89a91082269473a899f179e3e8c58f970d1ae51a4e00b86e10d261c7a51dc72f0d22030c3af86bd14762c245594b65aafe2aca51dc75f0f2a267c4d38bcf10862ff4a438795133a305c2df84d70b86269c42192852232269473a899f187628ea397cadf0f2a267c06186bd145d1a4e2ca84b526211a4606186bd00ca2b34321cde71555090e190961e8187019433186910d26090c27e80c3001e45540088039007e190c0798b651f0258a43de8d951372130442187210e5d2d96349869104860044061800f0c860194079828f26be2d9468086bb252a42b4836909e96cb190c40282430d261a4403280f3051e4d7c3318dcf208a2512397d0050a15190e12186910d26190c69b8d8701861a4c348800f00221e444d28b4d122e23b4331899d182e1cba321c2431b0e0194348869322aa0044061800f0c863e04b148d068c871a4c3488d870c862d6e6f3935e8c871a4c34880c3001e004401f8d870072190c68088090d7611548568f1d0e763c0c7f092710e5315f484f84c10e4a142a321c6930d22019427e86630f2a267460b85c30216269c42192851626269473a899f1876030c0078011122e00bc321873b1aba3c0c6bd876d0b020c7c9a446438b8604249c58d731aba1b9c93b87251c82427a20dc03715ba137426d935c85ab29444f5955f067e1e644ce8b13182e3e1c1c582550212042c71e85be8487019412182d501e620340ca42d58486198c03282d50c862b94113841b0d332bac5668adf1ac6300423f464385aa090c17386630c861a643c8899f134a26744d38b4d182e210c2e185bf290e2f3c5fe8c010e52358c383cb6515cd1a6612182d50cc60b9c3218791133a305c2e189a71086521c2df899f179e2ff44d28b4d04860b5420d8c171f422ac426d8b5a8837202422b840708361f52321c46900ca2b24565836b8e7a1e446b9899f134a30ec73a8b4d0dce1db458d9153058e09ac5c4832285ab019412192970cc60dac32186991462298456f943f15d6188c3de89b513723b2441c8b8510861684a3286a90d5a16040be87071752005405282d51522313e2638e410dd10b5694b875f08ae0ca412f82d52a6d2ea63af878b19be3d62383ca61146227ec378872515221ba4263822d1c82343c053890909be170234cc36b0f2a090c94b8065133e3004b4a87bd1bce566a321c243252e0dac0328acd15922aac567879500ca29444f58663133e26746148c3b1802305c77684490f7a189c42888772c461b9a1b5c06504864a5c3af878b08ae1a4c348866306d62ea434c8adf287e2bac31187bd136a26e47648839170a210c2d094650d5a03240be86430e0e3d641a8816921c2031a321c4c114c228c43928a911bf61ba42638aa3044239043218ee3014a4a4a34cc7951752090c94b875f0f16115c331899d134e305c42185bf290e135c6af86991eb24b5438c46998cc6267460b85bf09ae1a644cf8bcf17fa300461d83af08d21cd407a86432872358c62746439abe0d2458281690c85313e5708a8d0f7a1efc6b98dfb1aba593a5d4c3af00ca090c94b84690cc62b344f58a5115920a0c5678a890f22267c6148c3b18023bb43de87bf0c4e2e8e6b98dfb2d312e4e76883f31a1d2deeabc87bc96d72aac7bc8ace93332ae45558acf07c22b347948ace8c87526c4a780870e3e12fc18285ff07ad0a7e8d48ae08487090c03280f3051e266432183550cc62f1414f8b6b16f6351c5394b7b85ce10bc19f8dcf110621a453689d7141a29e44798987059a2da61908d2902fe2da25b5caaf13c629245548a85286a29c41908935127a2e140ef96c91baa30ec420895708ee42ec31286e909ef0b2c1ff429f848601940798bc50e421d7c3c3828f0cc6) (ReplayFast.packedGroup 6 0x2e94120832f0e7610440d083a90f2a26743948795135221044d28e75133e30fc61d8c9f0a0636b42fc4729a0ce2aa22fcc99d0bf2269473a85010d273c0c502876c8bf3419c5574503917a120c280c037006647fa241cf03233e1db417690ec88234d7c83390ac865f1e543c580010186200c22f8315065e0ea64c78a96865f120c3ca43158f161c948cc877f1d0640da120c795133a2aac8338a9a8173090422e8001072202e4120845d08220194000842d065e0ea41aa845d085a0ebc3dd850113f628c45308adf213a2b04548854f1af6261c4c68ec9107221046ae86e923ee274c18a450186aa1eec3c8899f135230ec5e788410a02139420683491ae63c0c37382210afa1304673837711f204d409b8508875302e4120845d08220ea48694315a0760ffc18a84708173030c120845d08220194000842d065e1e2c2fc89fb14622b7c84e8ac115221d0c19080b906921034281937f0dc65b6c673837701be0eb2281c40d06920d54272854f075e1eec38f878504c60854106850307aa339c2bd80c90afa161c5eb87750e3a13244c3898d057e20e442091f7207502e65488321146227ec55180b916ba23cc4c383ed07de33922fcc3a906aa090422e841100ca0004216832f0f2226a4420899f179e1eec28084e50a9e10341a48791134a39d44cf897918760ebc3dd85e10e8635cc3738d5d18ca088426084c719ce0ddc06483ad2ba2037c09a85090e5215f40ff877501320b1c5f285f90c4a016c42a89191166146c15787328bf326a4420899f179e2af48fb894a8a03117421683af26ee479400791550026427c47691f7122e3fac7d184f71ae50ea6061824108ba10440328001085a0cbc3c8899f187616b43c883a9133e30ec22e842d0d261e444cf89790f161fec93884c10bf21ca428087ed8dc6332a2fcc59716860d440b487cd0c1617e41ea450189ca267458989a51cea1e2c03281130e520d3c371871f048a085470f85030af614049448a988a07180428f93a107a914062be85010a063b0ca398a831fb629b2394ce6315fd1a4e22e90ad1bf6427a208c78b0002030c03287252716332c0c984e506a61dfc5848c7a865f0ebc3dd8acd13d6294456484fd157235cc3c989a5133a26a473a8b131082274c2088355065e2a241908feb1d8605fc2c183fe88232a6ca1e9289048a50021a9c6e304ba118a197c40d06922b345648ab90f2235cc4d38221186e339c1bb80c9073257e453a424186a6165c2ca87830f16030c401873b00020e440b386c3048241fc60c83d707a20cbc28982a5041e08542088dff0e52062c34947298e4a1a4e8698791133e25e439843538f16030c401875d13661cec03280010722059c87286050c16306496983530c1a2c9c3c284a3057e1a4c58493648d271c94a9591a121a600943c88be5133e26944ce8c3b179e39d460b85ad2222409c88c907d210e03646878b19045235ca1c8c75d0e7642746808b79002207e493892a50e523c0a000c0c300ca0004079935506160e4403280f30ebe1e1c3bf91ce8723023c032800101e61d7c061935506161e1c045828f0d263b2c1808457085a4b4c0a387210e32135c66f8d390fda0e443add6bd15850e46390839121ce33743ad865a8723079c5e290e707211fb65b58bc50fd934e655a959b262e50b498e89b5178a2e146998a7099bf2abc57090e715792c2621291d317524cfc28348bd955e10bc55e400185ce01942f08001117a2c2434c8ae497132bac3118a61146227ec6b19319136a0d0c1a08b850d965c447348e3d14bd1a665758acd15be29845188699287e358c3368671136e20dc4be891923de3d92584cb09117a2e2403280010bc21e444cf8c0129b225e47368cdf0f7e1ef4acd873d2771337e3c8899f133a305c88c897918760b9c5328ae10dce1cf4af08d38971317840618001117a2e245844cc392f230045b18cc30e5a39b41ec82a5066a0f3a661c7bf15c12e261738791133e30045bd86cf171211a46614b898f22267c600845b10421ffc400877d0e760c241e783d929960b9c3c889a5169a411c4ce8c17173e44644cf8bcf17fa26a442097112e1239a49488e6c96f72dec5734b09800222f403285e1109b2b245678acb14a227ac3c8873d133e269460089791cea2d343de87bf1eca1db43b590470c4e18a41648551109922f6032800101864d5435e84570d221e5456f8acd0feb2accb5e8aea8d23267c4ce8c01285a5a02000c69117122c240008065044e1e444cf8bcf17fa26945a682e7145e22f43fa4b0981861a440008b8905ce178466f8b091a762b02584c45b1012101c3ff877d161134ee20d86cf19871e444cf8bcf17fa26945a688bd8e7a2c6c353c791134a39d4888899f179e30ec6b98d5d04021db413582c70646231c45e970b112608ca20dc791133a305c88c899f179e2ff461d8a5d1542330c36943dd97fa0f7457c4001971201943488001044e1e444d28b4d133a305c2f0846912fe2e7c88c899f179e2ff45898e7505ce382c39e911108361a9c1aa8d390ce201f444b94451ae534e63c889a51cea1cf48888b4d1c162c6c4cf8bcf17fa2674639cc170e5d1a9e3c889a51cea1cf48888b4d133a305c5cf9119133e2f3c5fe82e70d4e19c457c8c7322862a5a20dc41b155d25fe3c8899f0feb3e84558400197121a4417380c30bc2))) (q (q (ReplayFast.packedGroup 6 0x411400681a1085a1cec378884d11f224e4306894b8fa21f54960948292730f74495c33f22710f7619f8a7313ae283451e94c509920f7247ccabd28b629e2426caaf155229c40818fdb0b8a2a5c49c8df91cea1fd66bd8a84801b2aac6d1800d2e05027604e8ae48f372b9c71f8aa08ea7562c56e4729956a566c68346d380324b4a34ccbcf187e46d42cf421581923d0a066c4492bfa1ef205cc21504c501ee127827680ef019403b80b915be2b343fa80b900ee01942f0807b15ca2bac5668adf0d32358c79d89b680f701dc061807b08aa02e45758065159a2b7c000878b10061d7484e8167160a29ac55140b98172033403b80650bc2120a367d70f041a099a241c84d0d9e5a52066c06500ee01ec05c85e1109a033422a92330f22330c4cf40cd946a2b8416a8ae6817302e406684830d9f48cc353cde7155d120e06680b9018601ec3c58077000224ac3ae848308020d24348923322a9120e9198859153d033605c807700f60334b4a80c30f160004495840106921d743488f80819b1e544ce942f15c22a943ca899d182e5c444cf8bcf2e162c4c4d28e751876030c3c5892b0e762a9451a89ff14ca49c46b98b150906042469540b980f601dc0328acf01862b2400080b90c86030c3c5800100ca24ac20083490eba1a4427e40b995361e546848aab144229444f5878b08aa0a0c4018a890e761d7427e81a11e4501ee03280b9019a2b3403b8adf0d4e24d4572807b0bc22bac3118a3113f62e246b18753136a26dc41c86cb12fa167c48a957c8173019403b80cd15be2b045758acd0c4602e4559932518191a9e57580651d3e2b32349c6e313e11a460b3845d07a1140e0b0968a819b019403b8791133e300406685e1109a2dec2808791133e2f3c5fe89a5169a39d4600873d1c160b5426e8ae1157a089e8ae876a819b01dc03280b90d221e4a05cc0771042030c3c587fb00023a641c8407780ca000405c80c300ee202447285f9044e1e444d28b4d0a06153c4ce8c17133e11a42f080cd0f2226945a692f1133e28bc16a836b8f2226945a694cd06d503365658add019a2ac22fcc80908aa101c3ff87d30efa57c45938a628a0734dc27e915525e20b52197c17f1f9903364bc8c3b145a29744fb8e6d0dce0d1c1a284c712e2001c415890b1232137ca8c85bf0e8619c473440778186000405c807700ca089c281854f15ca2b0456f8a61146227ec06688d3126a25b44c297111afa2a441978aa3081a0d2439e8e0b299a3cd482385f91c7a05d4052834326a6508c7aa8cfa865f2b9456f8065159a5c4406180010a062b0451889fb066e0cbc49888cf193e17e639e8951299a43b43b5432f8a9e5c2c39e85f8819b153c032822715ca30ec5e787b70d2624e449e8b85169a21044ab83af158201945668adf146227ec3dd80cd299a19c40eb8439250a0cba349cae515be5c44066caa31582019456680cd15bd106e8238b4a819b10341a4873d14c228c44fd90dd0dd22a441108ce706ee03241cc85a114fa18940ef80cd130e106a281c7650d9e427203dc4dd14bd01de05c806500ee01ec3c88501133e28bc4bf82d58f22269473a873d2222267460b8b4d173e2c6c4cf8bcf17fa5c4412b8af9112635cc8a1944480f727ac5288a2115922b2c5558ab90e7a32f403d866d05a90cbe85d8475063e40ea03bc32f06aa02e403285e114361e442818501133e26945e78b4d17fa01dc55f873d1636095c353407780ca0d5450d86930a9e1e444cf8bcf17fa267460b89a5169a39d42f0850300ee1cf48888b1b1c165c446be8f3504ae1cbc3698af880ef1e444cf8bcf17fa267460b85e10a0610341a487bb14ba5c446b98077044210b421b8ce718322be4064818d02d22f949a9901d045a2a3a349c0650f22267c5e78bfd133a305c4d28b4d1cea178428187bb0002030c349873d1c162c6c5cf91110e5e347479a825700ee428c369c89319c11a4e3b286cf1a6d17e6b88841ba2222ff43b6876b23f23412197c0650f2a26945a680b90bc217e41978abf299a34ea197c0650f2a267460b91190bc2140c65c89a51cea267c5e78c3b0f76000406186930a9e01dc1978795134a39d43b683191a461e6a197c2fb0e7a106a03bc79513522104b0d899f179e47dc61d83af1ae6357419789d300ee19c4369903a8d271d9434986cf82ce1174401877b2e2e191430246939a6e42b4b88919f0e7a5c2c34945f995962ae4a668a3a8a071b3c56440b98002030c3c580b910121ffc62a845508b22d6cb5d42418f2a267c5e789a9108247dc5fe961b187626746b992711aba344c4e98dd88173019405c80c30f163ac43788001048227ec5188a6115be42745668ac11566068419f888517b63e8c1eec33f110625ec442888717b61ddc4208eb3085e0e2c28181090e5a1cac15582ad121e297c1ee424180ca02e412086428a070cfc2178f151bd20f72120c2410753379c55442418002030c3c58eb116b6068412083550bc20ea439d8795134a39d44cf89791ae649c478191110a0228bc3b68d7b0b020b1c18c8e69106e225448c823323de080c39843a98002030c3c58eb116b6200c2168795133e06842808a2f065f1e544d488411ae6274c4cf8c3b18ca3574b0d899d182e269473a8bcf23ee1a4c58f87431bd22be2120c06501861e2c7588001263a1e544cf899d187e) (ReplayFast.packedGroup 6 0x44038acf101e2b0c3ca899f134a39d4158873b1af6254436846fd993e057a368cc3b0dce131c51a89ff1a26002c27bc9a306824d1a1eec321049642fc23a42b1821e0004403878b0d12200c22e8f81085a1e544cf82b111a229fc7368337154a1fb40c980010d12529c044821b02d2037c710863923210ac600088070f161a244018065159e203c5618795133e2f3c4d48841085a47dc61d83af13fe299442c872515263fac6b98d5d09ed05560008689079e4e9c20086391546180c19b8513110625ec7b2410f80021a24087856100ca0f7415886d115ca05545598aa3067e33444d7833f24161efc6468a9107b22b04194839308ae1262369c7bb0d3e109a368c10f00021a2434f856107ba1eec03282b1084e115c3ff877b12fe2f7c280c0010d125a72158c3dd00021a24087856108b61ffc400877b0efa0c241e783d905622b943df89b7135e33444be83371eca2a8c28992b50c72180a158c10f07ba0004344845b0ffe1df415843dd87ba1404b4a8aea8ac31e2c3af87fa8a03000434495f70ebe41da1eec10f00021a2422d86bd0ffe200414f947115d609a400086890d7a2b9c51a8065159e1cec173869f0f222ef44cf89a509ba30ec73a83dd1ae64ffc3b684691aba0b1c2c283231186249214fc77b00021a2431d8ef0821f0004403880f053e2bac560810f299e2aca18accd31919043e087829f15ca000439e880715d6203c560868908b6562428087eb0be60c542b089b5136e209c441897d1afa0cdc3958a911546144c95a84090c725c743018087046e53ca2f9c3350692220c8bb8aa28a03116c0878ae500021cf44038aeb14c21a242f088030efa483418a896d130a26dc37b897d048a21ca14fc10f00ca0004403880f0d3e0a7c213c1f92d2a4c0c3ca899f179e2ff43ca899d182e26945a68e75133e3004736833f0e7a2aa43b58b9f22b90a7e00088070d121a7c4078065021e0a7c39d87eb03f214043c8899f133a30041ee91f11ad215821eec791133e2f3c5fe899d182e2c4c4d28b4d187629945738ac327fe3e4c8238b9f1aba1c1c2c2891d12424a448b042b18f2a267c60080010d123ca415887bc862b000434487bd0f7e0ac630683d90df90a7e14f8001100e1a2422d95890f22267c600845b00021a24401877d1ae6088415883051ad20f3a158c45b00021a24401877d0ef2022c0479489010e5c744a082b129d10a7e0008807021e116c5738795133e26944bc8e75169a2c6c1228ae70e7a21ca0fcc9eb159e2b2c55c87930e7a267c4d28f0318022d34b55915c821f01940008807101e1a2435e9355085a043c5598aeb299e2b02087c9992d3e0d54b4a8d1306860cfc1a089e3143229245548d730f2a4c0468392c9292a18ac2f9944c818707a4a3b40778da6340a006d50f1369000603b80011cb20684006878700ca0a3c07980c3021e3ecc3fd842d0e761d6c822829f03f21b445b586231bf2196a0fcc75b208a0a7c39d86f1109a07e432d942d136e26ec73a88410fea42bc1ee41f9909a1c843c3875b208a0a7c3788da1263a24e418a41658e463682087c1650b2e1e0c0fc87f30e76003403b80011cb21e1c032828f01e6030c3ad84270da22f145b5829f021e188cb04839b0cb51b46acd875b0da2485449b92e3117a2a7c54694fb16b91b46acd8b6b23c2188c901442780ca01dc147800d000239643ad81650b2e1e0c0fc87f30e7603cc39080c3109a109c5e2829f021e58243d592ab0736196c3de89b5136e26e441c8e751086167c26085110afa1dc435983212a95196e55a842f0cb5109e0328077051e00340b2884d000239643ad859703f21fcc39d878701864c743688147021e485497187bd136a3b2498c85ac821f023408781fd039a01ac0cb84ba82cb07e439d800d00ee000472c80650f0e0a3c07980c30eb6059430686052186051c2898cdf2bda234c2138937a42a2f148d0862325c5109eacd8b6b0c4624da0b2c07701860194006923b232e07e40008e59011a0a3c079842725a6051c0b2808528a61d6c19a834b0da11d6e3ad8ab88da31cec3c386d1242a4b8c87396ce8da3337c5b5831521ce480a213c73b0e421e1c27186e1097e141c28985dd2bda1e145b588d3066a1d6c14f83150da23b5218ad319156907e603b806501e61c840008e59011a003414787870186200c0fc8315085a070c3bf87830b2a165c38b82451f9e252c306959b097601ac21395af0e2250b48798f86929721344a5875b957a1d6c554494b909a1c844a58bc500923b5c32d87ab0f7a26d441c859f0b421304064851106fa109c2c6494b9716234c7c39289152d2136567931f1555182eb268ace86e7542cad741f98f0e023403280f320de45f2000c37303f201dc3c38065051e03cc00080c318aa004c008816b0efe2d5a1b9c1f900ee01941478001101a117a0b5c00f25a64c44007816b0a4907e603b878700ca0a3c07980010186200c3ae8b7903f10036426800d00ca01dc07980c3100a31547d983730b2a165c042899b12961914a93858d26d90dce0618077100a3ecc42681c31cb2003403280f31d9631543c3828f000253c41b9860b23a637e49b6484d801a019403b80f30186201462a8787051e00040fcc00f17d200440fc872117521c6c3bf9310801b019403b828f09ae1e1c0619201100a3ecc0798ecb16f2)) (q (ReplayFast.packedGroup 6 0x1cb473a89b5104e411ca668951162d0ac637390471f3e47ba14ac1f913f629840328acd00ee00044078ac1100e2bac0878ae504360cfc1a083431462089e3df90a525960fcc68788ad1632136c39e8e0b12da209c4bc89870e5a2df43b6421b8e7a153c000869f1cda220c98b898512f626d4316862b0e5a1efc64682f922ba0fcca5387711a1e07fc4568b7c821f1e2c03b875d011a043c11387ed00ee064c000880f0f161a243ae8803090207e403294a713020f2410d816900da1b2436682951a1a4bac283422783f21e2c000868900ee1d74401842d00ca2b344078ac114c228c43928a910642089c1a18341056226d44dd8ec9108205fc18dcd5d189e1b9a158c1f90002203c5608a91064201dc0328acd100e2bac2a78a61146227ec34f87bf214a4b2c1f988511056131c3738c3b22ba26143ba422783f200044078ac115221e2c34480770eba200c216880715d601942a78acd14c228c44fd88831cda4c5c479898711a618b4315831b071647b4b3d407783f2043c84e80770e0e2acc19f85f9044e220c4da8aeb11ca52da113c1f9021e427403b870715660cfc2fc8aeb00021e2c6cd8315158101de0fc8077156607e4000880f1582201ca678aea80ef089c08781f9213a11740b38001100e2bac4078ac10d121d942f988030ef601da113c1f90002201c575810f213a1a444db897d136a1a2422e81670f16200c39d872d11060a9419a83d683f30ac411381f907521b443d6897f00021a2466380650f2a344c4cf8335263a0cfc280858927961cf49118597294e571c542823726a51b460fc8001044e0ea43d682b100ca1b4a213c56d0ae60234000868928d63afc36d43a983f21b440878227084e0ea2281ca711a622a5a1d4c0010a061dec3ad88e507511d6e0008689002600440b546d1884e0004087878b03f2140e1d48d9b16b5109e08782b100ca07e4000869f0eb50f2600086890a0507e608782b1044e07e217cc0010d1256820fcc2f900021a2438383af0d3e019421383c903f211548f187ff10021dec39d85730c06183431c87bd274e26dc27ec3cf097725f478541f98f7607e452689e7157e1cf43c8899f180225e473687bd0f7e42943968337030e0b141fd43c980021a2438382f9084e1e54234870700021a244cf8c010f7a2c043df860d07b253547d7920926ae12ec91e88010c0a1404301816107922a842b3851f26a21b6c36a82392ba207d225dc0010d1212ea213c7650da2115440042f98e0e000434480650f161eb43fd87ff09fa004c0078011199210b422a8917005e26543ca8d07133e4c0431592c905f22142113c227084e000440783a88fd70c5c7684427844e0004407806505621eec087869f084e1fac000880f0d1249023f5c0010d3e01943adcf290f2a4b241fa83e1133e26944ce8aab13c62864524935f180239d460b81a1214a343c1c887410783378c76d876a87233414768874322ba1dc2113c2b10eb60e442a78001101e019434f85e1044e0f0455f8a4d13ce1cf43c88bbd133e136c60089790f7a1efc7b2872d0c5a18ac28d82c51fe90f06158800107221a243ca8f29133e0f641f88c0112f21ef43068faf26ae0f0403280010d3e0ac440783910a9e1d6c1138795133e30043de862b1e520fd496486890fd610b421b8439100636343bd85008fd70e4415880650f2a267c000869f101e153c3ad8227179e2ff44d48841134a39d41d785e12c362132113c9eb15962ae439e8791133e26946008e75044d1d6e1588e4f07221e544ce8c172232043c158875b0f2a267c5e78bfd180230ec04694d524121b8c3ae80010f160ebc40787bf0f7a47d431587eb149a2e8c6658725150d1fae3ad8795133e30043de862b179e1efc8fa8bfd135221044ce8b130dc61d7400086890f16200c216854f0d3e4b24b0d8b1f111a1faa426cc0116021ef43df8c3b1ae61b9cb3387f5a2ba3b0a3f5d61b0fd6042c0818d0503c611d23f5d1ff197e0e3a17ccc3b0dce0be4689475b8eba0004344878b100610b4407869f00ca17844f58a5115721e5498092c9133e30ec60087bd253218ba368c3af001e004c0088d011a6e23b401787950e7a267c4d28bbd25922d3436843918562043c1c88795133e3004348c16700021a243df87bd07b2183434887830c090e46000880f00ca13f46808795133e4b241c843c18e761fcc9f643919a0e18ac009800f0022245c476862d10a2225461d802f1a26002c3738c4f13450ac615883912d2a043c15883910781140ea2a86030a061812383c0010d1211740b38e992e2e1dec31c860487830f040328acf00021a24383879108aa23948f1899f0ffe2004ac48f81179e1de43bd85730c06183431c94550b3e4e9c26083cf056637421e0c0010d121e2c3d687ff1f021174b4a439180021a241c8907707220004afb810f0eca0a7e0008689053e1ffc31d95f70ae651ac1e08d96897715cc2b6903f0bb21b521c8c5f9000218ec08786890f5a0e440078d9724d6181c5af84ba8bf30004344829f0ffe18ec0e1948316be580a1c8c0010d120a7cafb810f1d3217e41c842b18002203c40382b10e0f2b9c39e8a3513fe29945618bbd09ba1c1c65e8ab48e0f2b9c39e8791134a2d345618e7512a2267c5de8a3513fe0ebc368c6f709b625e47369291116258ea158c2b10002201cb4a42b180ca) (q (ReplayFast.packedGroup 6 0x162c30c8f890d111b461cf8725008e0d343668ccd06f253e457783d90da2097c9fa858709ca143c28585d90ba613045718ad12882188c62446d195de1c94150831306523c049fa873b271d1b3608686c983d23d0a35fc4e328291a464cf899d134e2f3c60b88430b3e421435484c11ead1a265718aed0f2226744d38c171086477473386ac8bff1f442a286de8bf315b42bc86dc828b03b41ce85d5270605122fac24f16c234722f9c41710261f4a2aac8110fa61f4429dc64f23290b5616a8bad01e50b561d082d501ee460c562839b154e2b441d28a81156e0f6c84642d587362a9c6a88ad1074a2a0406b83a1158a2b6c16a8ae316562bbc1f886192c490b565538337158a2a045688a3914061a7c0ef860f230e54545e98931179e19ac467884112aa327c9f18d2f2b850a4e5748a3905262bb416a814b8f76052a149cac503be1a7c081802d0ba258f487c84c101920a4c08e45058a0a1a7cb61450590263bcc6aa80f2888f2adc55383db085e111a0f6cac51502077c081869f14d228e40f68505156e35fc6e788d9105a19b43388c3711e604849f18ebd27c9141654081df081a03dc32083630fae1414296839b0f562a5487c8ebd019223cc43a811c8a5b0d241bc92b701da0b84037450581ee103432087d70b1e0f162a485d10b6107b6216918306924afc60c840d01ee05840b486410b1e282c1e287d70c060b5c671873903da15241bb87ab0b61140634f8adb1f1213de3098dd489df183c6ea449d962a168a12cc2591136227c4b8807d0cda13642df444794662a0441688f312c5109e1f88321176211c21eec46906aa56a21e4c00115590ea66f0882d22ed0ac655690991539057e3f887f30399052e0a5815e848312f4277415f80022bbc39f8a350bc21e44ab28f03133e26742a88c3b12f22efc373872d18fa1f848f782f3088d052e0a580770c82163c30185130e7e55920a5c07716aa1904674858f0c06057c1588001147229a457187931ae6267c4d289a7187639d461b86e7098258f492c80c90296378c2e98a810ce2040c717811f0d4a3c0c3ba874304e24f920afc001103e190400085cb268643e4499853b099e42d40c680b7011a023c9d08423078a4b7203bc0770cc600040af8aed15d631f44e182410c762054638931b154509060008aed0e7e198c63e89c112f21cac4e184690bc22b7c12086f100162e144fd85bf11060d0448742418e7e31f44e089790e5a1cac4e28e751386209c5728b2f204e1dac79d8c5f1afa0b041918581095214120afc6630002057c6fb8aee82bf057c12042d585aa2b4217cc8cb0ded057e03b82b10c762054638869f0cc637dc00085e1140628e45348ad1154e47143c98d7302be0cdc4cf8d65179e47d485042b1902a18ec2aa424180ee090400086630f22267c4ce89a718762f3c5df8c171086521c63e8a3915c62b443738d730b863f54110810905622a9c8a4822685635c2c58a42418cc637dc331814b80021e444cf8c3b0dce1304b1e899d182e174c7ea407780ee198c00085e1048227ec5188a6115da0ef45608ae50e7a0a448d68b91165e3c3c4e089c504ae0c7c2ac84a911be25e473a872d0ed614b428d8919116a20dc02d917102960f7c77b424180ee198c1208bb305210906331800115d2280c53487910e7a2ef44ce8c732441086e2a8872a83f305fc3b9855307b901de331800103f200043318077043609045768fd9156509063318df704810a7e44c8924848300045688a3923062b141208ab6843701dc3318001043627ec5188acd15da0ef45608c7d2236322459789c31382002c73684c7063e3b2427b4295a68e268a10dc077043618ec34586870d3e198c6fb8663000217845688a03147229a4562927127ea1e4c2608d73133a088460b8ee31faa526c14a8aa719ce103447380df22de253c4ad85ff1ca90a563c9899f187e0cdc37e421b8436000433185e1052a27ec5308adf159a2bb41de8ac1156631f439f911b165e3c3c18f8ee7138e13242638551108650ea14ac6631bee0004113cde7156d086e000881f0cc64dbc10d87d5081a207c3ea83d92922089c5768aa3295a31f2113c7931ae6267c4ce89a7187e2efc4218c7d290e2b4451c8aa71aca33d210dc0010bea2c9c02e82d7237e0f4c671846480ef198c000807703f20004a3a821b0d7e207a10dc641224901de03b8663000207e431b858f04360d8c8c687d52c7a49649d085cf16be431210dc68b0d0e18dc2c7800128061afc814941b22464b9c26784d30e124e8438e87d705ae0b841e78ee32a4901de331800100ee07e688b8aee80ef000440f8c4a80cb35cc6418aec8003019400094ab00ed05564958a7280cb01dc03291bc821f0b74171849c80ef07e403b810f0f5a0a545758ae50e7a0004344815515660cfc441931712f626d430682f9084e48f20aac1f900ee043c3d6829515d62b9439e80010d12086c560845523c61ffc400877b0ae6180c0aa860d054a397a10dc1f913f629840328acd00ee043c14a8aeb0f5a2b9410d834106860ebc51883a900ca01dc087829503f22b3457587ad075e2b945308a3113f6089a14ac7ad00021a2414f9076821f07e44fd8a6100ca2b3403b8001101e2b044038aeb021e2b9410d834106861cf42a78a310bc20a544da89b71d92209c4be82b11ec90ea639e89b712fa) (ReplayFast.packedGroup 6 0xdae1b5847b12ca306432b447b8c1a002432b84170b42126c4938bcf10122efc4cf8f8918fa3f721b5cacd05062b243c88009133a2b1c60b91dc85ff071c07781c90dae56542a68735082e20ec24b8f89051a4d4c19a8cb0833f2b34565836b159102d60e380ef01921c9c07c819f016a1334284857d0b16150c2a285392b2a11ec20b87d6833f071c07781c90e4e03e400c8129033e0bfc284857d23a6150caca847b838211ec3c8899f133a2f3c60b848723ba2b1a243c6d30b4111ee5668ad723ba38cc8f942ff8252006407c842519b6565423d83d905fd11ee11b834b26a5070656f870715c1067e2c5850919b61b5a094c2370696105c9a9409d824e00ec023809d011a07a437f812900323dca094c03b073e02740f48f4d01ce032437f8127008e023496181c1038e03e405a819f1f821434110836d04760dd426b84b500de162c2a185452b2a0f443eb87132de23e247c88c252afe566a04ec12700760e7c02381291e9a02742bd8bf108f644ec7c28577022600541a68ccd1f82099c11082a1092a121c40086fc88f700ec2bd8127073e011c194970f054208dc23d419f816a13349e5806f06561afa093c03b073e011c392875b024e44ec272857b0253037c08941278e4a0e7c023932d007604340e381e9010a3d3427180e70a1e14342a080efa796527c037403b873e011c2ee85d90ba603bc392932d0076023438283d9082e1c3c9e5403b808e0e7c07787250eb6067c093809d025217642ee913b09ca00ec9e587a506fe09ec38d878129f11e969e58113069a333440c84a0807703bc3928047007612423adc25f06520a82387c0f9021a02149ed84e3282a165417f4705824e03bc392809d073e011c996812906fe1a2489d810d038e02149ed849709c609ec38d449189ca02f62c3850a8077049c0778725073e011c99685d30bb21774266854700760d3406080bd199a0de421283d901f2182417f419f8ba6049c2ec85dd01f20e7c000819f06fe0f6420b82ff89220bfc865419f8bba174c2ec8221033e0f6420b800101f21c1217fd2e906d226d45c28d0715ae477456f419f81de1c94093809d073e011c99681290d12067c13d82ff092d067e9fd913b021a02149ed929a81df03bc1cf85dd0bb2049c2e98129008e067c387880906fe088400080f905fe125c14687138d224ba46838ad715be1ba497091dc8d232bac5678ae115b21e4430786650d211c3e24d82ff88b20bfc089419f81de00042e985d90bba03e41ec8417033e0884382c4910f222b3456b8aeb0dd22bd44ec419f81de011c1cf8127033e0d341bd4491933e26746008c1706d22b848ee8ad886d34ba43e0419f8226391c0cf84590116099c14c8491239620020cfc34b06f503be1cf81270ba617642ee80f901de0dfc1ec84171f225b84a6d8791133e26746008c170f4a2f82077c39f0bba049c38782210e0a1bf49e58ccd069a044c0e380ef051a0da40cf470f8f02503c66682210df91c1611085dd0dfa08dc382803b024e0e7c0238417199a1e0c08981c701de0a341b494148e0b088409385dd073e0d3466686fd9ae6536a369d2e90c1e2b620cfd4210476177409381290ba6011c9e5806f033e1834369952d0a151b4e2ec858d011a044c368c34d29f11afeae58689811e022c19482a1189a125a2bdc39f008e3d34287850d03de1504249d3cb266201ba1b4c39f008e0da4150970f041a11ee133808f01161d6a1b4c4d701f20e7c1b48491092a0dfcb4d933b1e9a088423d85d90f060d341a48e47007e12d43828f891ae62bb43808ae486d303e404e839f008e368423d834d06963f040898369038e07a424d447b873e333420ad1ff29b502761cf80471a9a105415084911342124c3c68047073e353420a82a1091e04ec194877d199a53e41bd823708f612444d086ff1e9a124c04e913b0226005c3698f6913c102762ec80f90ef61de408681c90f1a00ec0008801282a1cec26b809d15ce2ef4575409da5d247fc04e4493873e353402384150542123c7a685d902761bfc24889a106521df41bd823729f233343bc877b092644ec08686bf0075124e27285872942142a20ac39f0efa0dec11b8d4d080253e466687790ef6011c13d841526763d342ec84930f16097c38994150da21b342338819093d124e1cf877d06f608dc37e4415873e1df41bd82371a9a07cc0f4847d0926268420a8267011e0c343c680010d2e200220ac047073e1df4a7c837b046e07cc0f48d4d09261eb420a9395199a268420083d90f16097c38787130d122fa458485870af6142c3318695098201dca1f9721088a1ca23d6c04702521eb412f871317d2161c28747ad84ce023cab6875b89d21c2600b81128dfb0e7c6a684010efa333499d86ff1e9a17643c6826700020b9c37e96950e0f4ba468346fd959a2b945c48ade8da70e7c3668d4d08021df4666804706521244247800f13421bfc7a685870bb2142c3c684c1000250fca8892e92d291b461cf804700763f3c7a1848f05411a261cf80470e4a4cb4368868912b61de43bd877d09c65054a7c4689873e011c392932d0da2256c37084e30e2a1c6c18686d3199a1a2457746d3873e011c3c18349282a4f2c1bf823b04f601bc0f7813b092e071c2334689873e011c392932d0da2256c27186e1178a53e43c284cd0b2216542858ad115b6))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc0b88329092e0c2c22b8093053105c606f81290d7604cc0868417073e099c12d836d0d2a0a344318377053205c43c08783039a12247d6428d821a0db4049cf89044235cc572809315d9096e06f81290d7604cc0368417073e004c0b6851d079a5744146825b092d0f363c08783097d096e20b839f051a12844048b2308cd01460928417064a00242e985dd073e011c028832b065201bc0f380df026604a435d836b099a379405e850b096e096c1b6878d0f090db640484590935096e1b68fc083cf105c01d839f008e33347a1969b069a07a405e86ba80a3049420b83250012174c2ec85dd00760e7c02382a12e1e088411b83cd199a3d0c6a681e7069a07a412d808719c60144032cf8900c90f36b878237073e011c1508125082e0024099868904cd0dae20b85430a8a1f5a092c12501920e7c01d80090bba17642e980471e86073c1e681c704420dac5758acf15c21a443c88001134e2eeca2e88430b3a1ab21b5c0090bba17642e9836b00023e44a6d92332dc10dae1cf8125019200242ee85d90076174c7a181cf0e0e0daa1e6c10d03820dac3c8899f134e300442183cd082b2b3c56c860f19810f3697487bc86d707045668ad715d64a84332909711a90bfe4c99227130102f6266801309c202f212dc0090bb2079c047830d0616067c40141c780760e7c7a1837f091e5c3a092c1250012174c2ee85d9038e3e44a6d96e10f2233644cf89a5133a2f3c5a68bbf182e168431186a315de56ec5f08a4318b5071e00485d30bb2177400081c1038e2bac5678791196e121a0e3c1c11df2341c0e08acd15ae121c63088d4824b00242e985d90bba049426b81c700023e44a6d96e10f22267c4ce8bcf182e16842df862328b9049619282ff024a023c00485d30bb21774023825a864b00ec1cf80e703de3d0a17fc047011600242e985d90bba096e12d81e704b60c4c0e380011f22536cb70879119b2267c4d291ab179e39d426085a10a16188c2be95bb0ee5079e1cf80470d9e0a82092c0090ba617642ee839f008e0494007832903ce096e08681c683cf067c1508c4d038e178400095890906536a092c0090bba04940f38001021a55cc01d8047073e04ec194868906ea5c3a0f3c0090ba617642ee81c6824b011c1cf81e70012174c2ec85dd0266124c09281c783820dac3c8899f064a2f3c2438f98824b17640cf85d30bba011c000810d2ae62ea4ae4949b099a48a4301400980760e7c0238141199e096c06480eb039e002420a812505fe071c016810d2ad90bfe09284150076096c0f48047073e050407587250eb6004c7a341c7838e55b2092c03b008e0e7c0a080df05fe096c0f4841503ce00240e780eb01920494667803f09c612dc25a848d079a071e39381c6879b00ec12d8047073e050406f8ccf024a03ac00482ff082a07a40f3803f09c612dc25a848d253a004c19484d7039e03249618fc1054215f41ba836d189a0c141e681c72de23e24b708cd91f9255fc55b448d805a04343019205258510562468009008e0e7c01d814101d603240928ccf082a0004016810d092a0cac03785870a221304a6d91ab1f211256246803b008e333c1cf814101d600b408680df024a0a84b87820d007a08eca5384e124ca5054037448d824a011c39284e50a1e161c037847b84760cacb874415811e00ec12d81e9073e011c20a87271342123424a94672b951056004803b04b6073c023839f028203ac0648ccf038f071c0e0836b0f22267c4ce8325179e305c2438ac70b7a42121b5cacd15ae4a84243866519890bfe004803b04b6073c023839f028203ac0648ccf0cc60bfc7c285750ad61c94393810d0a1213040e083250f222b3457592a115ed0c964cf89a7179e210c24386ad25d22b3a17fc03b04b607a40238ccf033d079e11b93fd0021002601d825b03d2011c1cf814101be03ac0928ccf082e04a435d800903ce0dac037823b06565c3c39282ff033d079e270819f8d2e000434d4009808e0e7c01d814101be03ac09281290d76333c00484e3033e0146000802d26d2014411d8fc0833f00ec023839f0282037c075812502521aec12d81e909c2004c19484e309ae333c0cf842d08ae31347c481e7053208846b98aed1d222b920cfc03b04b6011c1cf814101be4a74075812502521aec0f484e100260ca426b8417199e3064192880910263e240cf82211ae62d920cfc047073e00ec0a080df01d6049409486bb04b607a427080130652105c192881309c6135c9a983351a2645145724009808e0e7c01d814101be03ac09281290d76105c667836b00de08ecb21914906565c3c3928267060a0024172804704ce023c6438b35019211a4b878727033e54ac8d592a086d713342848587190e150c3eb42ff811e15ac13385092c864f1a093c54b0cb104961cf80e7016b07bc7a6409d96362b9201dc03b073e027437f80eb270a07a42db96570226151c368409d824e0274393810d007603e41cf8047016a4b1c08981cf03e604941a68ccd038f07040e38acd158e2c3c8ee41c78382071c56b92a10cca37248ee41c78f22269c421899d182e267c5e791ff23ba135c56c92e913ba3c24359410d8002014205ac09d0e4e5084093803b01f20e7c023808d011604340e381e903923d3406480e701de01b405a84d709da13c427484b505fe0dac76f93450829) (ReplayFast.packedGroup 6 0xe41cd94690e4657220a4c22327ea01fc68082f922aa004c008800f007244ec0a488111f0207e419b8899075203244a283a50bb605020fcc22327ea0be48aa814910223e0403f8d01213e10ec8198e7c829301fc68086fb213e004400780130642088c9fa82f9122e00bc21d83370e7e17d40a48a570cf227947d388eb138627144e4810b170a39d442081f90b7d0526007801100260be48aa86fb00fe340484f822327ea1cfc2fa89450bb610ec0a48fbd10e505260a4876112751bee11193f50df61e2469b87450bea26844a246fb86aa088c9fa82f922aa00440078013007244ec39f85f5128a0e948c485db28e517d611193f500fe340421d8d3c84470be48aa85d705f2455440580130022003c111893f0f0e2fba065c33902b203f4065913f10ae2332111c011001e004c4618d3700fe340419082f922aa202c3c3891711da093c45181030212042c4a28caf215a22a4944842d086e1ff43ff873b0cc61bec71e82230be91bee6f986fa9153093c46b88a7045e09ca451c8c31a6e093c03f8d010022003c00983210002295c48b88ed1146221c2e285c30cf622a4af588d691530e341c78343068240b2451c24f11522364139838d071e08141a184371145230e17c91551016209203fc2f922aa230c03f8787229a42b45ff88cb0e462392465cd37229a42b4008800f002600e4366909f045e3f7c1278945023237ea03fd3f511860be48aa88171196364c39f93bd215a0e841d1909f128a040c03f48eb9b7219e4762407f904a34dc127807f0ded232e17c91550022003c00980390f123f7c69b89450d9a427cab9824f0d7642b46fd822f0231230e17c85d722a90be60088013001e00fc01c869f05f21e1c4618d370e4255b44658d01101a2fec94a90ad11cb489484f48c385f2000452b86650f0e1a7c0088013001e00fc01c88c32ada17742e888cb128a006c680860f101a2fec6e090ac91870be40008a570cca1e1c34f819f0026004400788c30bba1e9c4a288cb1a02574c6a3893a91970be40008a570022004c00785d10036183c2ee889b1289230e0098011001e1cf437882f900021a7c0cf88c313261d9476548c380260044007803f0072287c9b38f0915ed0be6008800f00264fd49258d370e8a003c0088013249634dc9fa866f0fbe270c41390470cde00440078013122e23b43ef906513862e1417c48b58c1e226a44fc3370751226e3328dd49047208c48d4899866e4b32439d4b31f0121366d8864b05c647f23f8c58b1ea51fb632585b48f5b3fa440b90b9072e1ee23d2c6790e8a39dc3ef44f595c204a427a47a18c9223aa3c6cad10c462bba3b9c83b0be61d6e77a81268ea33ec43ef4713a82616da387d3711f051c1e880871a8e0b151c1be950b0b5e196237eca81158a373c55b46dd8daa1b740cb81f48da7032407585a115a11b466879161086e0cdc1a0838f04965132367c5170ea21caa366c8170bae3ce2364c3932c5d1afe52a800114d105e60ee817908ed1a5e2a48bdc8cbb151c32e46919c4e304a344c5cd224514f655b833f0a7916f615583b88b3b0a3c7c4459995de19a456c4587851e2b6a28ec51d14fd15ee629891a8a832af453c8d7f155d147628e8ac28a7b12345718ac515de2a047528ab68a731b8c872894f01124e2a28ecaef28ba2c9464e44fb86922dcca2986e1132913d653f8ac315de2b640ef86691c56246a278cbc514f113b66d38b851386279225bc8f9155d12d63378c92892b0f541e781c30b31124621683cf0919123e1318718891b460caaa9552890f3e1ca83838e890710ec55d447b9586186455c446794ce048a211caef2b761f7a1bac7a12b0230521b5c6870b121b521b4c64b23190c9664e843b2962270a0e3d3a1038e0f4217fcc5f15610a8658195530fc107365628ae3154e2adc8c18d6d185e0732146ca9f1d022af213dc34f1f6d09d625c947a84cf558c037425b9d923f5a0f3c5cd1655073656283db219e410490a8a80838f0d4421141c187da34bc7074119866e257c4b48b131156233c97a827502320d7a0b8c6e90eda4c3c163826b289904ce56e8c1f15c504a69748ad915c2183c567410d8fa61f442078ede81df3b1c6ab95f8817b135c7544093a33a03ac3e6919509a616ea028cab7155e2a5c68c8a70807b10c4292403b959a4a842d04009808e0144192809300de1c941cf875b0076037c366800f092213040e38221001217642ee80ef0ba6538201dc0ef064a024c0378051073e011c392932d0eb600242ec85dd017a124401d84e3007902f639284cd011200f201dc0ef064a024c0378051073e011c392932d0eb600242ec85dd0076124401e80bd021a1b2201ec98b010a00f417f938b0542000439d83131e364fd2086c00902660324192809300de011c02887250a1615f42e985d9175203bc1cf875b0bba1b8405e8e55079a1dec2ca8b770e361cec086837504f6125c25084591031043600485dd0ba603bc2ec81c100a20e7c392970f06ee0c4c1ec8771130e261441c8c01090e0da456740ef864a024c0378051073e011c392932d0eb60dac0f380df0d76138c266850a81270144392847a80a30c9400485d30bb2177401d839f008e049402884fb09ea024c249806f01be04ccb2181292c4e03ba049c417073e024c666969b069a1aec1e6853d15f9024e0868417073e)) (q (ReplayFast.packedGroup 6 0x4952008c805072e17cc20b914d1076004c2eb8010802720143c3809e8023004424d8fb3032e3dda008c45908ae492425082dd0659003e01f93f50022003c009800114ae00e484f807f213a245c476802f0f2e267c4d2899d134e30ec6008e75182e30dc6fd86e9215a088411682511f0223543de87bf030e4a6430c83d91a1e006c736833506fa0324075894523ae0a641118d0085331efc3de81871af61d041c842518072427c0088013001e01fc84e8797133e30ec374822d1bf642b437389a91082269473a891711da00bc35d8d01064235ec76187410e8614cc128817f065e4452128c03f27ea000421686fa807f01fc84e8795133a2efc659807f213a1e544cf8c3b0072427c6fd803e82d7429458f403f80fe42743ca899d177e39f400790ad0022004c2168d01007e10049ab83af00fe42741288f810f2a267c6008c3b122e23b41e782b70f7e1ef415f818725320fea01fc0130022003c49d84450026003c008807f213a1e544ce8bbf03f234dc01f87e10fc61cec331867912460a64650877b02d50a6600980110efe05aa128c2511a0200e484f807f213a003c00980110d763f84856425185f22fac4ce42238026003c008833f12760cdc856833500021044200939c83f7201c8fe853b0fa507e603f909d007207ea09dc24f181d00e611193f50002295c0088013001e00e47c081f91a0201fc84e8795133e30044768f2907e622a498089170f7a18744288895187609a44d18e6c807301fc84e80110026003c128801b1152088c9fa800114ae07e46808269122e23b40178791133e26944ce8c3b1cea2c4c60b813b066e00e46d891550cca4774842928923da34b4084930f0e5e096201cc0130022003c09d833703f2340403f909d06aa1e444d48841133e30fc454803917d20f649c0926d06ba11cc14c80c90756073c0098011001e094400d913b057904ee03f909d03f2004400780130f2226a4420899f11c6094400d8be3007244ec85683df07b246542958403128a0e6407581410276173c4b0440383f234043dd80110026003c12888a904464fd40008a57122e23b4017847108e60c7c0ef81d903a620d468289490c6a19dc28b85e887bf07e485684c3080601fc84e8d010022003c009822327ea1e444d48841133a2c4c4cf8c3b04a2006c5f188a9000209a448b88ed0fae36c48aa8f251dea1ce46b993a90a56088449d812d128a077c4e98f8708e64c3c1ef944c8987100c0fc8011001e004c11193f504a2006c5f1800100da01a4426823b083a0874b0b816d025a03248b79250880701fc84e8011001e004c11193f50f22267460b825100362f8c0008a571dc2192c8aa88a3215a08ec096840284a3088c9fa80110026003c0008a5704a218644c9860f22aa201c306807f213a130c85687d5081a499a261c07f213a1e544ce8b13133e30fc5e7822327ea000452b82510c3622a40098011001e245c01783371a56130c1af88650b45130e11193f50002295c128861b0026004400788ed122e185c45481f91a0201fc84e8795133e30fc4d48841066e36b458f888d133a2c4c69586191326183c8aa88070c1a035c6858b5084a3004c007801104a224ec19f887284a307e4680807f213a094411193f50002295c13480130022003c476802f075e21cc19b834306822f943ca899f134e2f3c4718c370b3e17ac2f48177094e4a444178b1910fe21bc422815b01b601140e981ab024109460088013001e01fc84e8795133e496c03f909d03f234043ca89a910822674589899f17ca22a41d784c308e611c40be81a9063e088c9fa800114ae2f3c2cf88e31152004c008800f122e23b401788c304a2343c428887b1da23c7c42e84a72521230e11193f5000219dc52b44c3875e01fc84e8795135221045f280c90022004c00788c31326130c11193f50002295c03f909d17ca060c3ca899f133a2c4c46188a900260044007891711da00bc465867704a1130e1ec822327ea22a40fc8d0100260afc1f682c9215a4d5c23a9479128a077c8aa88071dbe1f52128cbcf0b3e238c261852f0bda3c7c05481af10fe21f44158af9252209441c448cb97ca060c3ca899f122e23b43db83fe918701fc683909c915310b411193f5000207e445186fb8df638b2451c33710e701fc689909c8df7004c008800f215a4d5c681816d00d2102c652422385f226745df81f91a0210ec11186fa85f301fc3ca909c83f321cc0fc915505f24fd403f8f37213921ce17c873f27e91bee5cb8d368de7413c2facd9d0d590be603f82f9213910460098011001e0cdc19f90ad17ee24ea201ce31128907e603f909d03f24fd417cc2f910b242b217cc011001e004c1aa86bb1f0201fc84e8011001e004c3ca899f1802000452b8269122e23b468387bf1a26061c30e8d7306820b2ca2641f980fe42740098011001e0be44c987911bee267433c81f91245088e0088013001e1f6c01f8be904450be63ed80110026003c01f8be90f765724111c725080507e60098011001e1aec40a86f30821052619b8dde80ff0044007801305f2455403f8d0104464fd40a490ad087607e44c988110bea1e240b28c89213d17d60098011001e0524856822327ea01fc680803917d234dc3a28c352dca24fa0fcc7bb03f2427c11193f500fe34041d4c43b191107e60a490ad044601fc0098011001e) (q (ReplayFast.packedGroup 6 0x19640485490a7e019405d87810f06350414d40bb80ca0d4c2a2854900d6205404380890bbe202420b8393199a0ddcb6c916f11860a2c2884065810e02242a2853f0a9201b403588150bbe20243e484170726144428384e3053633341bb96d901e208dc13e828b017601948b787850c120aec3858f8911520c442168e9b04cd0196110800f2186019214dc78106960d34aee40898f121c8c21840878726022412f85490a7e152c14d8735082e021c1bb443190262fea14dc0e50b2616e2043c237010a1b842c88e54810b0214043426791a22a0212fc3931efa4f2c13340898e4a1df41a6834b0f022c1c3c18393099e097c39c82e10111097e3c187810a7e3952044c73906560a6c12f84e31caa1c5421887670002149a043c089010e003a461c08d28fe125c24c881503ed22a65768a7d15ae2acc451c6791fc922362a485b890f741cc5998fd490e72b4430c8ada90cb19e456c485d902a2f7424d481b8a6a3b0a3d4cab1157e35fc53d479f901e0652168c2d106591c161a08343105614640bd46fb97663d8235dc0eb0c6b173c3f645a993ca2e6c6dc45a3a70e595a2a9c9a5169a267c4bc8b1b0e7a081c396453b958a000455d452d92e212942d144fb8cde13ec4ab8b852e5113ee33784fb138e31f227dca730cde2ae430786ad17b6221c7668db889df00cc01a92f489db192c3ea44e18fbe0bec3f144b9872a105c24d43c5872e205c3dc4297947a29044d08a6084472aec7c58a8a80ff4674378801300fe1e1c402914d1d561f4c3ea80490a963b849be85a90b5e1e140b7858d24f214220b7c4810ffa15e43ff407fa33a004c03f877b21e23aac111839702dd09d677085a92765088e878877b233a004c5ec816e83ab0e5c5ec416f8de224bc3f3873f1386552441688270e6e35fc0ea407fa33a1bc4009816f01da01fc04681f7246a088a03fc6f102de03b41e2806d01ca46742c684e100fe0a5c1bb956305c201243e992c304ea3d1214bc6f102de039407683c500da1634270807f25560a5c96184b90f461e12270d19d0032519c11c84e900920ddc284850f0b5e1ea43ea42238de205bc07683c501ca4674009822300fe519c024823906ee0e5c27686410b5e3e24378892f250e3c1c27044ed8de21f548db87a91f1224bc9438e0509c31bc43f3873f1c510f16770806f0fae0eae2a485b08447004ca3f808f0de2467426784e10b623b8414b83772ac64f5c024849704450a5e3788013072e0e6c95582239e8a15f439e892f1c520a820b7d19d00260de41be90f90b6a16dc9558ee10caa133c9be82390f5201fc109808d02de362a009c40d06920f144088813100a088c00a80130de20eac14b859301ca0de490b92ab0f521eac03685b71456058c109808f08c90a5e1e284c304460054408829709da5b641a4840d07aa2c8c034806d05ae196447344ed8986088c00a83c510220d24206921700da01a432c821c85a72e6cb944013878a204440284c31f12088c14b8349081a004c1d5842d05a62b8c56d8a8109da13bc56844ed8b2603941bc87ab0b6a18346ea44c384460f1440280f708222d0c97390292c090eae11180150692103460c80b72856485a169cf89014a0ebc1d582d315a613b453c42d385a609bc53b43ab802a0d242c980e506f2485c1cd87ab00da46442da81470c1a5bf46b389c111c632242f58a8a85a727944e189c1138e2e1447188430b7e170c6d18299a50a183c8f996870bd617a42a9815b0952491443f4223852e0d2420682d311ce088c14c83791dea03c214cc223051e0b4c4738349081a0e6c14c8ef52b5d0a660518ef504a1088e1d582d311ce174439c83c5052e15242a2963d0446012414c87a90a21100e2e8963c87bf16c42da85490e390eae16988e7078a20144098811052e0d24206806d00d20b5c8bf852d257e0f5412880490f521eac3cf81670b1e58f42328785011e253c10942d3878a20144098811052e0d242068411245e0f7c770865522fe194c16982b300920ddc1be870500fe1eac3cf85a907561e1404684b910350f7e1b9820f05a60f7c0789216878b10343ea8403078a0004208c64101ed100e20687d30faa152c1a4801507be01bc8b780b726f90f7e034819b242d0f1620687d30faa152c1a4922f05ae3b8403783730336083c90b4297869210341ce929f06ee0de414780e701be0944169806f052e1f4c2a587d4852f0d24206839d06f2037c1bb929f051e039c128820f05a6204c402829707570d240b6830708ca388a03fc089010e021403f42518692103412843918b422b1a17cc3d5057b0c1c01fc20f1e81004e402881310220d242068abd158a004c1ce929f06f20a3c55c80c91576183c3348bc520961f7c93189c28027204c009803f15750a661a4840d06ee0de450080a301da09469d792be84470d24206839b28ce558c1bc80e501da45bc0b6808b038624a2009c40d1026204455e8805158a004c320858f11ce088c1cd83c50a59088e206881310222af44028ac5002619bc2e8858f1026201456290f901ca13ec75d403f9026204455e8805158a29cc334803f1026201463e8ac4807f270c01ccb851c6100be7c2956c80270d241478ab91576183c33480130d5215f40178927177e22e492a402f8b3e168426080c906f24aac00dc7a90f561442009c60f069225544a988e3177e) (ReplayFast.packedGroup 6 0x1f433f961294af1ffc22c800e9487300447187c10bd60f640a383d28323152c02e8190947707cc2ec86de94672abc21a96fc8e0f1c1c38a41278faa049c3e9495b883e256a515cf9d0cde0004553470d8e1a359a10bc21712c9287e1d188f69437039c8544a0f8fa23fc43e94a0586960d340424a018002201c32c49938d1a264a4f0c3971aa926ce402897f9f6625fc3fe499b8af2067a4ccc81717f520fe41f8e30932b126c25083010659264e347800e86a30d44042496190221f424a2d1270f791d1e3a396190ed505ae47989b526964b2c0b546d193862704764882d170a300459d91e921024b2c852919306820d0c58f90ab15f21b44376493f820616a245bca2722d62aea43dc971098a2c7a3e6c34907a9167619f8dec8a8f1f84653921a8a0b52b464e44e7864235ec3de87410eea187473043718b7e17143328a2685271dfc95a83710b6a09ce2a385b6833b03a40ce85b4839b0c8413941c787462f620e0caa701df004c34f86fd03da3e2205ec60f15b501fe393807f154e252405e8ad10ba23b3c40980ef13aa1ed43bd81c1008e318c04684e7042616c20e0c0bd15a2174439380ef13aa01fc5538ecf10262b144a48ae315020a4c0e040ef80fe2a9c05e8ad10e4e17447678813158a252457183a52dfe2a0408181cd038258f487c84d3099e032485c80ef085a071a0e0cae303be040c19b8a3914062b6c7c48e311baa24d449e8b850c2a30fc759884112ae450469681c1116d02f6393807f154e2524571859b017a0e941d08a81158a035c0778103091a167487540bd8b361c9c03f8aa712922b8c05e80f301ee3a3428240bd8b361c9c03f8aa712922b8c56d8f890c1e25145628813134221ea03fc7270736004c55b807f10b626843dc8a810ba2175c0798f891a8d01fe1cd8811017a2b444ea8eab0ba22ba43bd877d00fe1f346189194817b204457188130736166c05e8f89005a3a340f640bd87362044571859b1026004c55b893f01e62b6c30786fd0b361c9c02385dd067e594405e8cb0928b166c234894501e61c9c553894912c20cdc4c080f9131741642e149818bba011c39394731c4a005c65a808d09d255b24b0cadb15c6183c2cd9514929320442eb8ece928b166c42d8e8d10222b8c49f95150c1e2b6c07b8504927f3a3449dc0130df908262638025104e316c3a2888325e21f7c10489c1138a238c4bc8e750bd64444058882b11622cbc3968ceb16f924de10486170c3605c485589370dd505c68cf8170926f082419b944c88cb0a3c32b8299100a24dc009860d1f121194a8a893f128a2ae449d8ac8928b3e244a2894914f233fc4938bbf1a7e490a4a4c3af1292270c4e08839170a238c5fe970b0b3e17ac93b8e1c9293279421d84fa927f29bc54f826f153111961d28e8d051e195c14c87cd100a24dc90a877d127d070e1ea83cf0386119249fc3a50e4e011c2ee84e7011a023c23292c72d6e0f42273c4e7258524e63a292429047246c411928d064a270c4e084c702122e147e244fb95323704539429993420a6449f8939126e0a3c32b80130c1a13ec4b0894914de275c51e90fe92ff15e48e5819e92c32a844a5cdc114f50a6649f8939126e0a3c32b80130c1a1bc4391885b074a0a644a58f1d1f664ec43ae819f038a25841a789659cae514a4b0c6570d86340c37084e30f063eb432c93a112b73bd43e9494b88ba116c007940118aa15d42b58193050e336c28549499fda375454c44fb953e370453c4299851e0ebca8a894505322a7c6768a78853313ec64e89c31382271c5c288e3108617ac84782990b7d251654e8abb15a6468c53b494188ba116c007493f927224dc55c8ac90c1a268449dcdd514e924e61478f9b0cc60a3c32b80130c1a16743c387ff085a24e454f83370eee3acc76389a114f124e67ce89391342199453b4939866e352249bc28f0cae004c3068283080e3824409854b27a2115449b8a9d1f1226846e08a76926f0a3c32b80130506204c6038e090a96101c9e8842d08aa24dc49c8ae3153e1d1419b8f89265124e61478657102638242a5840727a211547c48939022a0a3c30686570026204c704854b080e4f4421684550d0a270c3f1887b154d24e6141828f0cae004c4098c071c12152c20393d1085a115449b893914de2a0419b8669173124e614786571026268249bcadd15aa2a8457486690fc6270c41c91871be124a63348e1883230f44af8819100dd248e2d885b509a642e49d383d0922f0fc4b3e48ed941e170a211c42315cd2396309912711a923367af8aae83f3116422b81f888fb11f49f448cb8dc609847ba87168c9b03b432685b491871cfc54048a98c32385a385ccdb0d6e14222efc00f04c6451a283c2e10479124e3c1927c88c71ef457742bb8cd22b22145c25d043d09fe22983ce84cf1c5413f871e8077002401d40e380de1964195962a8077105c1c9803b04ce0d34666837701c60b84037854b18e109f638b84630ecd099e01d839304ce31c42a58ef50925099e01d808727c231c201dc725007501962cb8595010900ee3e488151012022420b8087072601943bd877d1a9a0ddc06496d905c200ec90886088077099c56f8a7d00762b5c5998e3084cf3e241338795133a2efc60b87e3085a3064222943480cb019420b8087072602ea133cdbd150102ee77a90090e71)))) (q (q (ReplayFast.packedGroup 6 0xae600d80010e461e243d78bad01ef0e8440e40518baa0e945d6403d81e600f41d28e8c807b01440798723000203dc00d82b905a600f42eb82d485a70c441b282d306990d9655a96dd15850b4e98e82d301ae0dd2188c31114fd0d3655c8ad115561cfc21a854686232a044618a71265e29ca169ca99264e2a9c9978a9685730b4c40b8051000203dc00d803d807a0ae455a42d3980e03ca01ed31d007a521416983e726322a7a169ca71152e566c6a4429b8bae063a028c0f3031e175c00d800101ee014400080f700360a6c5578ab52b3636d214dc01b0002408c14d82b994fe51746a3429b8e7e4eea0f6c9c3204500f601e805195c62adc577878d263d00f601e8c7d138627045c28c01286a1efc848403da8ba1efc4d78bbf0cde34fc5818aae8037100c00d8b27007a0b4c20e805104760e6ca31837f069a4f82028c40301e61c8400d8645080603cc3c48b2705a61074028800101ee18ec0f6829b0f0a4baca29803d06aa12340e082b909ae4db42c6856d011e123a0e0c1c115c50ae673e82b913862aa4539882d170a5c1a14dc0010f020d2c14d84e30e0d0b4e201800101ee0b4c1b2931d06210d96000807e862307b4000840301ee123416fcf971cf90b4e0f6801b0c76000420180f71ab507b601e801b0c8a18ec593840301e6000407b94a310262f7416e8c0701e205561cb8b3e81e3128424c81bd249100f600d863b007901463c185950b2e0dcc11c80848037100c0798789000203dc00d80511022176c3d98caf074616aa028c01b007b100c0798789000203dc8718bc5242a356a00dc40301e61e2400080f70036005c028803d102203c414d848d02aa01fc0f68147016e0b4c1ec8a6a83db000420180f700a2006c0aa807f0b2e182428981ec85a739f44e088df05a63bdc538826f155d0b4e77b8aa883db12347874155880603cc00d8051007a204407887890002005c14d8597185a005407b81550f4e1eac4f8954f2db218143318049091a2ea437e84d718fa0ae416941558092000420180f7091a03cc390926509ae055415c81ed15c505560aa8aa8857312d4519418f8f124aba078c0510036165c07886030cc6100c00080f7263a3f8c37e40f180a200f44088001080603dc00d801701e6144c21291d301e20d94292856f1b5e1c8c38c8245091a2cc47878447158903c629f9308807b1f443ea82e30036165c7788051080603cc3c4800101ee16ac908873902ca430c2a485450079014600d8597080603cc00094a310261f547788bdd16be15242a290c3180e00f66d791af0d35006e20180f30e42100c079878901e200f400080f70036528c77a95ad0f0a165404288130faa2f742a28419180e31c416f88cb0572087c122818f1f1e003c26b959320220142130d05f154d063e046924f2d2103be40891ae8037100c07980f1007a000407b801b0b5620440778ef50fae063c30386090b2a338c0428f21141e356a077c001080603dc00d85ab102203cc078803d01de356a078c6e10dc60212077c40301e61c8c00080f72b5a1e243c28411206e0d4c12e876710bd006e01e840301e61e2400080f703fa03c4ad6801b04c203ba0fec06b1dea585a00dc03d080603cc3c4800101ee56b400d80ef810a1654732401b807a000420180f72b5a03c402480f328a64ecc03780ef0faa1f5c1bc85490a8a006a077c40301e203cc01e800101ee56b4a2993b300de1c8420180f3000203dc3c486e3062215244b0848d096e03bc0fe808d249e36aa208c0010116338c6d54311880603cc18885450f9646bc000840301ee123402484b701de351425a4311880603cc00080f70dc625842a6848d096e03bc0fe808d0ad636aa0fec7891f1e135c25a403d880603cc3c4800101ee10443eb94a3098600f403585211db203c4042829b03fa09861cd8af283fb000420180f30f12130c01e851f0a420214371841112c21f5c07b94a31db20a6ca2986010bf601ac289846103fa003c25b86b904c20c44077873b2cd20a82261c4032379104620180f30f12000429f8721007b10448b68539007910462b9876706ca022c4a785f68807104420190b52049104620186410d82130c2088811157a00045628d671d2a270a261c5d1098619042c785b1098210ec3738c6d1cf9130e26186410b1e000455385d10b62506c0b4807f152a459c39e84cf15d20fdc0424a0ba0261b9a208c00108220a3c7de87d50baa4e8497b8a0a90b70e9442d4b8b9f6631542b0845d001d2e263588e331b4d12c640284b096f720143c389f4856f0f5418382b696ef482c5414b73a1ea2a62132c30b04c92dae3788a9915062a9c83d8c3496cb0cdc21d93c493a327445804b61acfa2b0a5aecc8915312d6e75b8a8086671fbc54643118622087c16c8332941f097442f475b8b561d6c50740bd817a2b425abca8924162b2a598ca9f066e33bc5fc8b3096ab2ab45558a71230e2a5a5a8c517273d2d0e2e6912b0f652cd643a812096670ce44424b25951619e454a4b178c9e2f72507c7d31db2283a587c42f0b390aee15d8ac696133bf45684b078cd23f62582cabb086a2ab2063c0c701092bfe5138d2a8a07140c5554afd8ffa072c3fd4af58f120cdc5504a6b87360de2533c67915a9297e6a38aaa8b4f1e1c40685a684a30d242068ce707aa02dc0c6825091fb156c15788b311fa) (ReplayFast.packedGroup 6 0xc062ea87b485ff1e1c90a421395622adc1808aad08be2abc0fc89c3104e0bfc62d84d7048a117c1d280470bba1c9c2868213011e4f7222fcab108be546c55a88111341117e1d28b8086032ac4000801b20f107e633487e6837b0d545588ab52a360fc458089d10f0e3f1c4da89b713762a1476488c9104e39d442081bd155e48548cf83f106aa278c5248a1914e2258c89f931d08723c343a3860715f106f63c3880b134227d4281418b831606f455986cd150a00449128a96837b11f4331818b037a4a5c403800108ae117c53881f309720c0454b832903f1117e558873d08be1374753447d831606f494b88070002115c4008303060229c4a83845f0f2e37348f4430183e612e424f8a97073e07e69128a84837b062c4038993037a07e41808ab30a9e000422f8a710bb216249a2445f955a2ac439e89e314921e5c4cf89a5133a39b45a68c1706862c6c8238da70cf62d2a180c807247e1e1c7658fb314e22d0c2b6842d155627f46088a9683f3201c0de8ab1132607e43b28800837b264c3c58c551b364d7a0c5c47d031606f42be89931566201c180878b0ff61cec781430180022ab434f88c2837b062c23e8001155a1a7c4618ab313262aa440389e314921e2c3fd87ff08be1cec2168793037a4a9478194951ae6267c4d289a91b3214cc5e78e6d1cea21042e583370682254455591f72899062e23e8001155a201c34f818b0ac2230a0c5c08b011e11f45598001155a201c34f86b5150a232c21687f90fee31341808d730aa60884558872511a2062c53848cb80022ab49d888c39562154e39e8ab3292a1e4c781899f134a154c29989791cea1b3c396876d0b0a2c445be46b588fa201c34f8aa906422acc4f18a49292a1e446b989a513524a941168e7510821cf43a08ec3156214cc2c293b1123e10b40bf8b1e88fb1e1c40388c31d96198c23e86b5235e1c9c5588a850e7a482c68e931d12e60934443943488fb230c2fd8787100e2bf42d587d5232a093423e85d70bfd230e40388cb1dea230c2d587d5232a09342a285d722b5230e465873b0f0e201c2a5864b00ba230c54b824d017605bc1cd8a85235e2ac48038d1d1f6625cca838663110e170a461c787100e230a465c555152e201c3e8878711870cdc0b791af0f0e2ac4803920b1f662a1439386b48c673b444a3863290bf2efc789484f85961ba21e4c3c9156d1eae2b182ef1da11e9e1cb8bd9229a41e23cec60f0f791c0e06a8be48dfb1e544cf8c0121490bde92682f716411b1e21f8ee8887b1d3421e87e08d8719d4972469b867a03441af460b93261ffa303c6e90dce08a443d4601901e28ea2fdc805109d119e23385a082e301640b845f78cde2cda2fac3372031140613785008b47188c6024281838a0a022ccc3372309058e0b186c28b270194a6b416d8b1e168a072c59102d90216072808482c7058c04240e181c2021206fc0df010905a60b48084818b0314042416d8b26021205bc0b7010903060608084814b02940424017802e05b20b9c01702e5005600a816c8b2f00540b94113802a044a2cacacb15561cf4305458d8c1e59922b7c67b2459159e56c866515c1108e2cc84228a8f49fc577400d953a2b6455d800d19e114e65708ac303be29fa292ca931512347c545448f8942123c24d451f8f1a2b8a201c4032089143e00083072a450d461a78350898707cc6ac41978a96126c24c819705ba01ba25bc41700761f4a25ac83b0a961f4a247c30127ad1186075883b072a4f0c9b98ee0888f184c494442b866e402a212c40110c64fcc9eb84a088230f845db4403a1c620721bac66f124e2f3c41c8bbf183a25547768eeb09c217d21adc3a306b50d9622a849a86b7177439087b8869b31a41ad42db83962f4216ac8ff120e22b4768805b16fa19ac7d542a38b1e4e1c2d885b52836134c38e423581d6472201ec727007a08d41d2839b05aa006c15c8001046a0e6c9a783a516b60e8401e859b2dc2207428e81030ba20dd45b08ece846b00f415c834d00360b6c12080012dc2166c2f085d10f72207411a860d06ca1ef211ac58f0b6216d4269941b099e1c7405b90b9010a0cac023823505450dd61f8916b06e90b6e01e82db0ba21ee216dc2db0002006c01e834d103a3aaca33858f0efa1e746a6825f01ca18fc6058084869b0b6c01e85cd0d124edc31b87b90f6a1df485a941b016e0d34ab194672d061344042434d807a4edc31b941b28421a242e6858f21720d3430186c71c490f0eb4b89172e410d364998567008e3fea16dc03d069a4edc34490b505b60dce26992b485b700f41a685cd00361cd49db80f50d1218dca0d87ad033242e41e1842b074a0b6c750434d87b2000415c801b007a166c2f096e106e60d3207bc0f70f690dd63df89b712fa26d476480010bc22ba47b3873d0dce1c0c4c843738f7e0d964da89b7135e3b244138e7512fa2efc6b38ae91ece1b9c3a384bc869b0ae401e824180360004577859b0bc251745738c7d2236270c4e089c5104e25e473a874704810ae601e85d105710c4654c843b154d0b5634482d3a76e18dc69342b98e461e243d7801b00022eb41d0881d057200f40c780510b1e1a249db86372172558430442b9807a2eb41d0801b0e461e243d780010572139438c82870a1e162440e42b9831e014415c858f0d124edc31b90b92179)) (q (ReplayFast.packedGroup 6 0x2a0c01e805106222a7453789e51d2619e496b810313860d0c1a08b851187243c2e4483d8c264c5a411c67b0202170a3d3c39904691e7630f8c048eb303d49db46819326574a2f2c83d1975117e06b846687bb404408c43c9868239b21acc6831ca10d364c9880084db1dec8ba421998de1d6471b41e78b9e16ea0dec67f087e1f8a08cc1190e4204643c4834d037a0d645fd41bd83ce2aac10c8a712a0e06f408c86f11492286454b931d01ae33fc49389311626305c43c88cf25ea45048f4811f23ae05241008e6904da27e21acc2192a0e0d344068817156e1c34557434d9552086453881bd02320f2455787f703ce2aac10c8a712a0e0d3455a8aa913c6292450c8ab7091a1a021a6caa9043229c40de81190f120f248538aae8433046410c8bc5152d086608c878904322ad450f85dd03ce2aac08c878904322ad41a68aa9155e06f44f18a190f5e201455b866f1046117a1a6c5db1655086619b835503ce2aac0de8a4914320f7455495a7160208641a689b51aca0d621eed0e30231079e3d38aa90f3a29c42f28a970232230c39181e7156a0f742e695b9113e2ada1eec7a70bca079c55a95a7152e1e745388aa9037a2abc1ee89bb1082258c246800111362ab20f3c11911861c8c3d38aa90f3a29c40de878903ce0f2455748c38f3a17943d38119074e27523d3c1190da21e9a43fc5cd17fd1e9e08c86330bca52ec55a81bd12b21ef23cec11900a22a142f28a97037a438c554879d140e2ad23cec11921c62aa43618811100a2abc55b843b0232014454283210bca2a5c98e89e3143252ec5b283ed00362ab448d8669138a27245ac8e751082092c5b445e582322f1443f879d0bca0e5c554839b150a15843d38ab690ff1e742f2839707362ad45428aa906421a7c53881bd0f7a26d44db89bb1d9239d442096711d86458c2ab8e61037a14cc57b47f7901646ba3f3c43903a611d23cec5e5072e2aa45388aaf037a0f26137889b079117964ea8118837b17940de8aab02321e74408880b102e2ad455b848d15521f9c54b8899019245dc344882d155a34ac4f295072066014454247e7823206f455585e50b9a063c542879d10162adc40b8aa90f4f1234644479d823246bc2f2caaf0f3a2adc3f385e50c4e18443d347e78c5218543d3c45f15691e7655781bd155604640008aad0c262ad435ac8050d8517960de8aab0232179455486b5156a1b4640986c38ba2209235ac6b50bca2aa455781bd1556184c556858f037a2aac30681190ba227542da85b1072e03242608a97263a52ec50546b58bca2aa40de8aab023218ce1d089d48bcb1f6c55781bd155604643c484690e4217443d7881d0bca04640de8aab08d21f6c0288bc5150a2a5c98e848d06421ad431985810e9639dc6334633823206f45558051150a0c843dd89e314922864319847508e21a8c1f68b1f15f2092c5ac463391e623bc4168bbf23aa246c12586328d6b34a4479882d1a5906f62cd81bd0d3e183c22f959a8d2f38544b441bd82321e244f18a4914322abc0de8721178a175c59595b914e20f1455a848d156e2aa4a8386818da22aa408c878913c6292450c86c7087a0a846118af90e7627b40b542138bb632ba0dec1190e422abc08c81bd1c962aa20dec1190f12175c59581bd156907e63408c1a837b2bc454b41bb8cd238ac0fc41198d2e2aa408c82130f0e06ec35a8805037a3aac54b46b58376084c3c389f502311a5e08c82130f0e06ec40689f48ac3202c3c38b42823304642b08ab082332ac454282130f0e06ec406805f14e217446218a97297637ec12781188bcb09bc53842139562546c55a821308bf006c5564213956e2ac4a8d8ab50e8a06ec1098aaf0bca117ca8388ea88bf2ac422f95488bcb20442b6912d168515b6408864b0b9a1dec2d887d50d2e1f422a9c8111b26140e1cb925284272adc558951b156a1d140dd86690fbe270c41382131026174479c92ba84272adc3348ab10e8a1f7c4e18b85286a2ac41098ab6897319a43078939093b270c41c82090b3d06ee55880f3155a140c55b84b9155629c42a981bb14e22adc55589e314922864a8d8745156a204435a8aa905424c8c4e189c1138a3b2441c88271106002c73a8c5b1e6a24dc2d0859f01aa05c485541bb9492286454b931d0ada035c4418cd10eee186c4e18927118a052424e955101f617940dd46b5872e494c2eb87a68adb2a5c98e8d488aa72abc33489e314325544334860f138627044e386cb11c6002c421887f0bd6510c361815a89732ac42818ab70972084e10990888a0703cc5568553156a140c2b685dd0d6a175c55746b594e22ad455586078cca186452388d48adb20343c38c431e724c52281c0f3155a2aac2a98ab50c321e1c5588aa90a06181c557856d0f7a26dc4dc8e7510861ad45f896b88d6b177453881df1981181e3c385d713d1140e3c38ab10a062abc2eb880b0f5e1c9c2b045038aa603cc5568aab156215b41cd8503150915b655481bd152d140e5548ab50c32278c5248a19073a29c412785031495154e3c380f3156220140c585530ac237e43ad45619cde2aa22a9caaf0f0e1dcc54b81c716aa24b459e8dfb150a0e8439396f0838f17740e34503907222943658fa30b42415406a885089732adc1d185dd2a361d1455a8bd91026494c4d0931d17e62a1223ec79d1569) (q (ReplayFast.packedGroup 6 0x14ee5469225153d143e54e8a6f01e33924718405d9dc2017416e80f089f317346c942359576184c5614145873a17540a2823489d31cf457444bf807226d2257c72109221cfc393873d0e862ba45478001018a2b545b188d5136a26dc4dd8ec91cea21046fd86e925de08b4257914d0ba21774565860714f512be5478a2d13ee2afc1908ec31a5243b40ee83f525b5124639e8ae689171cf43908ae888f32b8c69f8b02860f11e418386050c1215c4007447982ce2d1220dc001083611e4553441b800211a43c78ab70692106c306863b164e207c3c8937d133e11fe0648bcf0b4111e60008a6914720fbc6b98b1520a6183420dc7bb00021324234878f07b217845348a0314721f5440f869f0f22267c6b98bcf059647d431883fe88171e0c2d84405872a288a0cac78b101e065430543d78ed61dd416382ef118d0dbe332866f0a750d9e33b867b1cd10c9e49c882918b50c36147878925a10586186816113850c360008291158905860008ac501e62e140b093b7157a19bcafd972882c33b240008ac501e613040b0860d0b5e18dc3208abd158619bc2678a050522270460087c107b20df411086ea82c32afc079858f243e20b42c78001158a29cc2e884cf0b6a02140b090b1155105861a4858f0002134c95a830d02c2143c1e8430d86924ad4037919d28ce0acc5398a870922040caf34303958a198c3378abd06060c344e1830f8e7e0a82186c82d0cc619bc55e830315521e245d7839d216229ca181c349051e1a242c78637276e2f9ca298479016d0936147811884472a6445a8a9e82b32d3c59c413d8fb604f20a6cd4b13a22a3a09ecb6b154104e600b8350818b088c09c89930ebe0314468813d029a04640ac8a99154217c45414159829a046440587870bae1ecc46880c5044604e44c9875f0d1a1a3c39d8001049a4aac20d847f0ac215544ad81f502b21f5476f864f0a4e0c0c95c81110f021e0c19a8e6d22ae234c26084bf0f52135c8a24159a32a01742ff414d90161e1c2eb87b3018a088c09c899306121d7c3fc868d0d1e00040a68159049a4aac1a483cf07ae4ad420593e9002e162c36f830389d21c2a0acc2230272264c3af813d11a2031439d8a99226a2a820a6c3af027a0314111813913260c2418687f90bae253c0a688cb1549053640587870bae1eccadc824d06920f3c204836f0816363c1b3915a827b489498d897b128646c41aa88d1018a088c09c899305ce198c39d880b00022a1c4ed8a4114222a2c580872b0e5a2a4c28b85190a2a04f41d7894f066e21a4442905b066e0d541148231055e50f44598855106201f406c814d23b504f608c85ab0c1a33aa065c3d907ce0f3c08c40c59016175c79c87871b26088c09c89930ebe000491f80c50f9e158408c931d10d239b46688b57114e234c462813d140e40d42778869167a22148ab86e91aca08bc58a8a8b14da056407e8856818b088c09c89930ebe175c40587870f6648fc79c8d9306120c0c3fc868f0e76000439a80c5263a032a062c049018a0cd41a89521061e01ac0f89646861f005ca9a83d30b1613341ec848b0dbe142430684d710d233445a689af0f8d03161e783d7080a005c00a80c51ae104e611185d710161e1c09c87b3104a1ffca818589200d04e611184af0bae202c41291cd095e088c18783270eca175c468880b104a1e1c3d9800108ba253c80383a716da16242fc86d502723b7c327850927924bac26094a4864f175c468880b104a1e1c3d984af04461cec27c83af064e11742c485f90aee1b5436e81390c1a084c28484c12a6513e640585d7104a088c8e684af90163eca23fcac315ce12bc54942238446202c3c385d70f660e6cadc824d1b26264408c8721083613e42fd8ac315ce2a4c217847e89f3202c3c389910bae088c6c995b90e42093408c833f09f245ec3d444f98f0e202c4c885d72b721ecc1cd8721049a10b44b243678d6e13e42dd85b106ce1dfc10f80e492cb046419f847f227229b223fc119067e11fc94047f7969a35f220dc119083635d421792de8837106c221ca87157e093c2ce441b991a0f844da89bb105a210423883211af229b2111c80b0f0e27c43fb899102320004468841b0bf647ec3fd8afd085a003c33184570b56183466887771cda220c4af88a1118a3acc4b68a0718ca04f411195bd09de1cdc1ed8ff28837202c3c389f10fee2644065c8d1023200044fc923f140e2594668888310d2455c4af88a112f62d3401286e9027a08bc6928a8f14da0f9c89c873d16361b3c06584430835281e5bb8aa093f327e4a8e496592ca2a2a4fcccd112be26bc3748dfb1a4a2c0454349f18f0e202c4f4d31d13231ff43fd845b1325259650b8ad892c31624a81494f8c96202c27685610f0e175c3d98369128f4e842dd81310bfd1d96009880b0bae1e1c6c9816f13261fec077876492530d2c4b2491b8936127c209832c922f29dc06b8ac691a3175c39395b891971eec465934f154256e439392ef15062a5c0008a9d10161e1c52289df21ba2a6422a95d30b4e54a43318993061225b45218c3b1802187430f89ab07f61efa465c7890e4221fcadc8a9911964edc54e8aa70cf22a5c99392431c320ea44e189c10c1a2a0c4418c0112f216ec02883350f7e1cb485c83d9054a0f52465caa70f121c8443f8a990de2277c260932722d2) (ReplayFast.packedGroup 6 0x40c5e68a95064229a45018a390e2a1c5c26b824504c226d44db89bb114a2e144be88410b921f9c8b1836715f220ac28c84ab0e6621ec16181cc84c3040c3de87bf0c3e18741f984d5163e2e1457c867b0b91096e39f802f018a1cec240844f01ba05e4562933d154e1e242e687b5073a2a045e68a9506421a7c44188f3130e26d42379163044608fc38b82451a42234c61d84e6847f1dfc37186e1010a25ac3de422382320d240628adb276e1a242c7830d0966514c04241798e7e00bc062844f0f1212044cc9327066e1b34130416bab2e18642c340dd8e7e00bc062844f01de2bba017c0dd0e7e113c143802f140605e4378868d007a2b6a06ec73b0902113c143802f04460e6c1d29295000205e4378873f02d600043c4873b01ba158c309933d1539037653b80dd14dd088e240844f005e00040bc82870f121bc439d89d525d2088c90a856b0cca158c53b42238902113c017873b252a000414381790de21cfc0b5c16b078d05e60178287089e120469f878900021cec94a8abd242a29e4081933d153e3aac97487bd044626d2017c287089e120439d802f02f234fc55e80010b4e20342f98ad302321b0c8228a9f1592369453c4179850e00bc3dd844f0f121cfc240873b02f20004562849113aa17c41cb8735264e545c12d8e43047d1246000851f051e118c992811882f30a1c017844f0e7e120439d8179078f2b6c55d85a7101a17cc08c86c3208a2a749748ac72dde29da0bcc6f102f21b0c1e3880d02d50f1e3788a030d1905e633286f10e76393441e89b5067e2e1408c816b0b4e438c7ea416b93ce1a32017c287089e1cfc0178a95151a00045458613113629b45e28a8301bb0cdc41e402f850e113c0178bc501ba274454f40dd892200040178287089e2f144e88a9d1456291450a861311ca146419087bd136a26dc4d789bb1d9239d445c88411d8617ac3748583110602c40bc8e40805f12440008469050e113c3c4873f090201240b5859b13aa17441d38355078e00bc39d87430e8203721e3c2870e761204227816b0ba20124248800106421e2452c89f314522b4c53c87430e8200bc387861d0c3e046426a853d1d92220c1e386e70dd20d0c1a08af9045a21ea1e3c1a10fce332c1e388f089ab23cc4da87e717261efa06ec3210c2618a431386bf13de289453b8a2701ba1efc1f98d0f1da210e469489ed11e503764da89bb10ea20b442080dd07e63fda017c321050e113c3c4848109aa0ebc01780010e76158c51e89d7141a29dc3a187410f7a199447289bb107a14644208343068234a457d45638206077c3de89b5137227b44218b82805f000439d8a5913e628a45698a790e861d043de8103136a26bc4dd882d170a22e442087e722c6158c21688030cc600bc26b85c88ac74d2c59d83430c15088e5c2863082d711a42488001050e113c3c4873f09021cec97484d50a7a05ac5698a7915924cf43de8103044626d44948b8504c617f42e2416b80024ba4378873b0ad6198c2b1866510061afc4f78a2514ee289c563842d0e8627b40b5456b9baa275c3468a768a7b023c045819f0d79135619081190f7a26ec4208f8289230a1c23487bb089e1bc439f8481140634fc40e86c32242177434685870a790a1e39f82870533000400d8aee850f1cec240844f0f121a4c3758ecb092217ec40285d103961ec40cf808f0aea493c9fd81930ad61b8c1319295050e05bc285829923161352375c44f0f121cfc2408f8900fe2a549128aa708621b765e2893a8d271d043a1856715b21cfc5778481089e1a4c361880d0f121b741aa83370e2239b490a8935205d1b7656189d50ba2166c5328a3513fe2b843c48aa5178a3aac9558a7f0a722a4c718889b17120c8449a893d0c2a18442be8c3b10f23acc42080dd0a2211dc16595a48d272b645708789159e04a43498aa5178a17cc35bca7f11362b0a349c3551b821c4490a8a7e8d1b199446a883d11ca26d41a18341170a243c2df40dd82062144687886d1da245840e9834301ba38ba318c5c3240e27b22f8c3a3060115863c086e30dc202143494491900a1eba227c73d0e7e13a42b084910f0e120440287af0bba1cfc27485610f0e120424888050e763b2c3d88afd018a2d8c31885f114f61cfc274800115aa1cec2b084910bf610b40628b63089e4bba318ca7b00022b542fd842d0f0e10c42d383a1263a2a3c41f92808ac31cfc27480c516c60004240873b0f7618c439e8ad50ac2169c2f981190f3626d45c2868d1c6229ea347c80d192115862b0873f09d203145b180010c622b54346889b14f51a3639f84e9018a000431891730e7e13a43c3848125de0e7464a463196c6184c39e8ad48c17214c5a8888102b617b22fcc0f9028e031a2f9c3972de117c6009816f033d16be1cb89d4895f122c186416b864223cc0b587e715f1045e08b93f889171b843718084847f1b0c4ea84850ba21e242c783f7047e0a8c9b182630e2e1e0449143698b9a20443d9864b06d213b44a38b4289031cfc257873b0916031440287871d9617ec57e8721033e1cf42d7848100264bbc19b872720ba2a3a2d7c7210e7a12bc24580c515ba1cec3c385fb085a15dc97785f1127a3acc76385ae8be3006c56a8e310b5f071c53d45778f0e2014062801b00220e6c3b9883b0be6462402e45618e7a2afa227c44f1c61)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1c7c48129052a01fc273872116c25b84ae2843104de135470d80c916b60d241ec839d06f1139e18183c71f1204a414a807f09ce2d847c896e1052209bc4e189c716b620e45c288430bba0daa273c303078e3e24094829500fe2f1470b84f489ab41343de4303852a01fc0798721178a1cfc18143c780fe1cfc1e38bc5052a1c8403f830306e6270c5c284d5050f0a1cb9443738fbe0dcc3f044d5938227146008e751af61492181c07f049a0a3c08c82a1138627045c28c01191a0c0a126cac314fe151c3f08103138623ac4168ad91afe09321e3c29500fe03cc5b08f91078e1cfc3ef89c1138a300473a842529790f1e7c8807f052a2d84079869f078e12cc87b8a8f15aa2974516867f0cfa10944db8e751af63b0c3a68ed1123a1614268c4c915ed12ce6a5807e878f01fcae2829580fe0e5c1e385d7102e392c6c980f324a60a5408c84910957299c33c84959a962b62248cfd900fd10966a590f70f790f1e03f83c70e4203cc2128481882e204c227c95b024d10c67c48cd9183e04a44e08c01138620e42d0833118ee2b3a1e3c07f0e7e10c422790e3061a0f1c1478119090251742489338890301fc39f8481138627044e289c7170a39d4421849113fe28d45498acf15c229fc840944321de410a248c397259d12063ef807e878f01fc22790e30e7e3e240948e19078d113e079842488630e5c218881324a510967c48f912dc204a470b8ad909722b9a1e2c5d707890f1e53f970515c107b619f844519ee07b2181c0f306065ca21b9c67909050dae2cf84c10d5255642df433392b22352186cedd14090c2e075919b06e616da14cc39d01e605b40758c8f233504860ef8120852b175c621877d072e3c449f98401084a028c65587cd04fe07ccb6c928f001e18dc1b542878cf22aea0f2cad9157607945454261879e12540e1830b0e2d088e7de80f28383023c045869c82f310ec5f68b0082d71864742410186662b7203fc07f154e46c40b5407f82d626e442189af117226dc4be8e75136a21d47648a69140628e4052817900fe2a54396872b0202088c37486e7072e0884112822d0a5e3c4408c82ab238e2b8c3b6876b04e216040e0859b097a0b546a941c195c62bbc5348a0314722b4428f818903821ed439080f315b619ac4bb41c18bba507c54041018202004c03f81790bae03bc0e041019406004c08c80a502d626dc4be872d0552006c56d872b0a3228e428a8a69055a054c4d788b915c604043078f890bd5088e6bd8ac480ff00f456d817917e23aac03f92150bae2b445778a810c0e2b8a0bcc16b136e25f44da88271d92280c51c80a50f122ba46be8a95007a1cac39686e915b6220c28c82c304060d0c14a416b814a098414c878915d205ac54a82871a3a25b461d86e929520884788811882d705e4366816b15a205e42e6826105321dec326822315de565c3de87bf22fe18341ec806f04da16d4a3384d101090a66130816b15a205e42e68d931d560a1e1118aef158a1efc1f987bd030e05e434f816b14d2280c51c80a5152a440c4c389851d9225e437492990e560894687862f0a322c641a1888284c3088c577816b15a205e42e68aa716022b1440b82610f660e8454a8a17235e515a130c22302d62b440bc85cd154e2bbc5808ac5102e3b3c3c48260844705ac56881790b9a20441118aa705260da41438119225a321456290fb15290a4e32588110ada09b48c685aa850f20445a1422382f205ac5688223047f192c408826d09da15542a49194844705ac56881790b9a20442a980130f660e6c077892e8383364c497417982d604045778ae315a229a450180a511aa1ef456d860d0c52189c2c7803d152a17442d884c10dce257c61d8b6f130a1cac39690ef0eda1dac289885500b6160445989190a3600145be83af1f7d040603f8a9502022ba413481788203070456840fd820203f457d41c180360294368807f152a2b147c486dd22ce2a9a0b5c16b044608fc0e0828682f305e454a41c183822ba403f829910260a4c2818b1c85332ba4497801316390a4e4098bfb16390706052859b15c602f43c4807f152a07045538dfb22ce259c5628bdb038e335a0e0c78906aa10c45e281c0850f2b8c6b18aee847f05ac5718d630531088e2cd91bd02d62b8c2cd8e4d15de1c9c54a872115d205e658e94a9002604620b5c16b15de088c0bc823f0e4209863938b1d15d108fe00987210e4e24ba111c17901de252403f8aa7002624ba0bcc1790e4e2a5491285d70aa62a9a0bcc6cd0bae2a541e29225154d05ae3dd859b0f7a186456d80f3051e392cacb40a58e7e00bc06280dd0f7605e41118ad1014a05ac23140a5805e031439f844f01ba05e4562933d154e029414d8a94814b26ec420802f018a1cfc1118ad10e76120422780dd02f22b143c4846f02320a3c56d8619014a1c5c122823e84b734cc540423f864226dc73a89b5114a2bdc3ba8ddb0982175c2be80410a21029601780c50e7e088c56880dd137621040bc8ac5064226d4764844f267a2a9c5348a390dc61b84052831b178a458c54042238e7e00bc0628481089e03740bc8ac5267a2a9c3c485cd0f6a096c19f811904461b8c3708293047e0214a0c8d811369088e39f844f005e1cec24080c50e861d0406e8179158a4cf4553825b067e088c1a083430f1217343da839d1502) (ReplayFast.packedGroup 6 0x298414487230f1223dc526840514b201ec04b809b0c161ac44ae88410d410a2603d802914821a345308099012e0e6c1d283a1148a28f4526843b066e11d414488f280f700a4520868d14c2025c04d8a69018a296403d8a65100a216c51e86318c162e2203dc6bd149a29a43468a61018a296435f86130c621a34530802914820e6c5228bb100f518c63468a6114d2031452c86d10c622942368c68d13aa298235eca690d1a2984406868d14c21e240148a410e4636845228a69018a296435f89f508be0a5a352c0010c02194407146a18132025c21d84748d271d3c9344191880e1df453181910fa5197e6a787948cbb1df440a8407021a06443ea460b8cca19bc35f45fb8bf604b6096823701c917ee075812d04764f52014c0290d2516964028a6888bf025404b8a510c1e117a014c65d0052261a03dc3f12e1100a6452807100e6013403a804b009e00a46c68099012a01ea014c65f00521a3430540298b4a00a41a48a490132026c34980a50ee2260c2fd8bbf149a2c0c4068a688d271a3453045a58b4a298451e8c41186e025404b8e728b4b026404d80a50b4a29343b785fb80520d245248a3d2d1e261a2d2c7210bf500a63498a61005208842d246938052088404c809b20ae22944c380a50edd1a3604c809b0a0500a6014865f948a3ffc62b8dfa8c63188c708963482370a3c52a40298052298408d837b06fa0e5c1ec8a4d2e1223d473a865c823700a453080c90c6228f432e898710ea025404b81030235197605291108c6300a4305cbc514c100a63188a6500521e44794899f134e26a41ec8bcf186e21041bb80c9012a025c32e8123149a28f4b0d80eb14a20244305465d812a025c1ca8795187228f2318c0290192026404a80970f2226944d389a9114e30dc4208277024628f43188377072a2934b0d83811a2518c61ec84172e122932014c02914ca48641be8a4d07b25c2461588f28c1710ec35f460794b229a433794868bfb184c44d45fb8f122fea2d2c791176a415a2c6d0150645161e77f8ad887831db41e087ea8aeb183403f8d0715d915ae1c988628ac71ef430f861d10a91556195806e8aa7172c3bd8c328a5f01bc6c78c308a4b363c03784d304d9101640887b087af257c4d786e90f7e08841ec9462833b16dc0ce865c82971e240a541958f16203c0ca82db0eba5aea177ca3113f62bea16dc7fd0ff6115c4c9426ba49e0b6a12dd6f51ebd076e0008a2483a301b4034865e8337133c44585b6829720740b240fb80fe2bb206ac06521aa164a05dc1671681021e2c086670d5101ae2e9840480b32bb43c889a71086267c5e78c3b0a3e0d8c57186e90dce088402c80870b0202ec07d8aa7082e01ac54081db0d5a03540a58f8881ab2bb43c883630a3e267c5e7841700d62a0456880d50b4103ee5768791133e2f3c571970b06aa13043c889a710862b8c56880fb0bc2015c3c889a71086267460b89a515c629a451c8f89210a49dc35684f50996074479d900081f72b6c320963d017e174c3319321150102ee05d8aec810f2bb404380bb8c2a189456d814b15a1021e3c889a51cea1dac28182ef00aa267c61d86e90442269c4218bcf08d229a451c86b30d52076c0e88de3150201f446083231fc22a9c20b806b872a1b4c1bf405995da1e444cf8c3b0dd21b9c4d38843133a2c4c4d28e7506c611a45718a69140628e403580590a6e1314299902728ca1acc2818de303520bbc6ce8e6900fa2304191822504d620ac1a180fb071901ae5768791133e30ec37386e9133a305c4d28e75179e147c1b1846915c629a45018a3900d608bc11883d71a1e21442c08909109201140438ad1098e359458a85a10d4216fc2e1810709be3cec2d24087940629a4428887709821e444ce8c170b36132c252819b0192021c54085d32c7a02ea043c791134e30dc4ce8c17010d066e92c80bba10a2b6a043c1230d4a49da035caed0f22267c61d86e90dce267460b851f06c62a9c20b806b010e128c2528a0528a2096a043c791134a39d42cd8a691406227420b82bf058e08b4770876d152a1f5c04384e880d7147c5538363082e2bb43c8899f18761ba41108525045a2a541c9800906fe0ddc50292b900d6066c05d96168a4b1e444cf8c3b0dce2b442638a69140621447368a0314724a4228fcfdd133e30049f88aef15c60d8c7ee899f1802269c61b899d182e269473a8c3b15da147c46a8adb0b1e166c2348a69140628e46b986e7098257ec5408d070f7e18343148627059616e468788510a4a032443b84cb24ee475c6f186a11da20c5c281451f9fba267c28f8aa68a4b189c42883d710ee1a84b11451f98764f7c57745038f222ee43ba436386c62bbc5768ae30f2a267c60088d515b647146838ac50f2a269c61b899d182e269473a899f18022bbc571851f1412163c31386290c4618342608a69140657ec54085b903be03248c9812310a2212443b804509963b0c350927689eb137c7fc84ca89cf19ac2c644d5868a33421b1c363156e379c57644318b02106e3a08f0286c7207c5768ac510b22a9c1a4840d12b61f4c3ea854b00de0b8408882d7256e094495f83d506c610b43c992712db226a420d83991082410220dc3af07b2106c56886410fa90ff642a8851116633f4415424390aa2144474884904860ff21e3ca8b153a412455643038606)) (q (ReplayFast.packedGroup 6 0xe0c7688af90b8a21ac06d852c83931e544d38843133a267c6008c2908d20724689833f03b607ae1ec84010f822ad20edc795133e2f3cb6b8d1283932efc5648acf10be19bc05e4121805200c400480410f2a267460b8bbf134a39d406081211cfa113439f8d67151a30741e0876b123a14d42c24121808203043ca899d177e267c5e78395024203248f58ccc8243359c19840c18f1e016205ec03109c23bb43794077955a2aac23e8aae80d70104004806b082601dc05dc5d3037501de1ca80bb00ee0b64431406b80823e24004878f00d61e5405d8077133a0cb45df845105fa4afc63e851e80ef3e241ca8795133e26745e78c01177e01dc05d83492292333405e87e3014633ea05ecae3017a1b4a05dc7951f1237d44c78ab680ef1e3c40c851f1f1a1f8c216849907b2100403d406b872a1e3c2e980eb006e33346fb851e808300240f985d90082046c05d806d0b160304261866303820cb403b803700d501de1ca8795133a01dc5df84010242125c683842d0fc621ca090c795133a2efc56c913115dd030608d80bb00821a7c004860d0c921e544cf8c010182118a08dc815023502ee2ec93cb0376010434f80090176030601880290f2a26745df89a51cea267c6008bcf1dd603045fe8c1d02422a2c56c86fd2c2a4bec768891d1a1e161418e41218cf231fa060c795133a2efc8988ac680ef26745df899f18022f3c05d807701f204fc06480c11612279456340c196262efc5fe8c1d01822ab40488ab4818300c40148eeb067e3d7c8ec88651da2033205dcadb15de197c5684077982e2c4c7f38db9155901062ec81f300ee03049e5954d2be61a7c0048795133a2efc02080bb001e162436b81db02423bac0e441db83e601dc2ec804100121a7caf980c12796553405d800f0b121b5c3068795133e30045e7839503b6032471c85a1159d076e1a4837f027e028ca1083d481774f2c0d08121069202ea090c03100521e544ce8bbf134a39d44cf8c01179e379c55a8ab713c62a1455592fb183a1bf441b8af9124a1614b0a8120839315d457740418bb207cc03b80c1279655341ca808b258e01041ca81f30bb203049e581db2be61a7c0048227072a4f2c0ed8795133a0724887802900620b9c3ca899d177e269473a8ab515563bac60e86fd106e24942c28e7d085a1f7480f849683931e544ce8bbf1ebe07ac3f140778f1e01dc3318df7039107ae2168795134a229c0ed8497150a0c4c6e2838704ed076e22892bd05fa125a0e4c02900621e3c33195f300122a545688fdd133e37147948d07187604240c3831a837700dca284121863a2c7a08dc41700120e540f9811a8227183c5f240c18b1618e436b406b83e603aca28806b0826072438493d50226030201aca050f06174c01a411b8fa6040625082dd132900de5028783006b03ac72d4033901212da018c1010062305c88c403198a228b43908789006200cc4388035143a00dc1e2887f1fd22854510912f141900de01a8a1d124e31445168721145200dc00085f3101a289450a86c31442461c1ad8a0c806f28a401a8a1d18a228b43908789147200dc50a839717f627540908a20806f28a451c866f006e16fc08d893c824300dc01a8a1d10263a2c51a403590e2314451680350066076c5148121141a2f1450a8337071a23644438033006e171c8ee866f0375048601880330241076e4508c51145a1c843c480350062175c5958a352e3628545f88ddb142106ee0ed8a3882373acc2774101a232221c4d3909a813703cc2e688110445026607586ff0bf6011c1cc81eb140a1c240a0409786823bea04ac101153d01ee5558ab513b22ab203aca2b153d01ce04581c280e30dcc14782a0809f2b8435b8ad8809b3aac9a7404b8052007c87e8044805300a404b809b03761a3453080c5009629a2014ca3d0d1a29840148a4100960bfc534404b812a29940388073009a01d4025804f00f6352c6c640958d1a298404a801b14a9025604a868d14c200a4520809916f629a204cc07100e6013403a804b009e01ec6c6809901361e9204ac68d14c200a404a8a4d10260a5c04a8a4d012e026c08d81bb8c62296208dc68d14c200a43668a40812b1a34530807b01e6295404a8a450026292408d81bb14b203144518a688377294408d868d14c201ec07988b514a9046e3468a61012a2914009846900f603cc52a8a510052025c08d8a590c1e06ec2d28296812b11a43468a6100f603cc52a8a510052290404d8355012a035c51e811b074a296430591f312ae2e148708980812b1a34530807b01e62954528809b012a046c52c860f18f247ca08dc68d14c200a44088296812b1a34530807b01e629540388073009a01d4025804f1b1a025404b845f0246296443880c5177e24e4534407b80f61f6c08d8a590c0e182c63f895282371a3453080291482046c14d8a44823701ec3ed802914821a3453087230f12025404b811b149a0a24028887f147a181c0818b3512ad0a2608d8a4d0512299403d802914821a34530872314a2101452a828f149243a41f384451382423465d8a3d1fd22962202c11b149a0cdc1448a6500f600a4520868d14c21c8c04d861919da28f47f48a5923e6220c4ab411b80f60a24532868d14c200a4520809708764fe42fa88f111de040c8748bbf147a29244f2805102350a260148a410d1a) (ReplayFast.packedGroup 6 0x1e1c03f842d088a197408c423f850e08fc10486cd0f0e0a54052811b00fe0cdc57a931d153a2a0c32e86791739040640b83a303e658ac080428785420eac14387870f121fbc9a743ab84121e1c03f87890d9a1a22150c787023608fc3c48ad500fe2b2c5738a6711510a1e104823f0f0e09363668302841308fc3c3807f07560824b2d878700fe08fc08d8209158e2ae421d8f3d075620442128a9b2bbe0c9454489a11b4508261d5823f02361e1c03f8209157609344088745050e2a7419b95df1516268453b8de1105a270c03842878f0e01fc12683ab0e8a004c08c8fd1054109363c3807f023612541d542098756046c3c3807f0f12082421d848d16c210ec408801315322dcc19b8e6d134224d414342098f0e01fc3c482090cf20934212904b153252b43f4424d8f0e01fc104878916c108263c3807f0756175c11f811b0f121494104824d0956186499a424d80fe2194a7183031d220934393804709ae513c286456385b207aa292c42504131e1c03f83ab0e8a1f844e28e7513863b244e0888300160cdc4ef8b5d064e1b9c33c85c7041110963c3807f00260464052833f0cf24ca21d5c23f0f0e01fc3c48abf2bb60eac53d8425102226846448a8e884b1e1c03f878902362b5456589e5138230042128ae68757046c3c4878700fe24fc56a430b852e07aa136d31b154908fe2e6811b0f0e01fc3c4877b0ac608fc2558b61052210ec4e08c0104da4d3c2b683370c1a16d406492cd075509b613685630f0e08fc3c4807f023612ac14889c3105a2d8421d85cd0ef61de4326830b0b6a487c5ad81031afe0e3c08c82450a4a133c042823910650c2e2b18787047e1e2403f811b09560a444e1882d16c218346c7830b16b635fc08c863122fe5712185c6490b9a1df43bd839d06162dfa318c787266a01fa136c5630f0e08fc3c4807f023612ac14889c11802270c4168b610b9a1dec13685b70c1a363c2b680eb16b635fc08c917f266a57122b6c43b269e0cdc67883aba5ae2b62149c77b1b1e0eac037423f847e0a4a2b1c563074215b43c3807f0f1218c4344ca8f1a962a4a318c5630ada0e5c3c38789244a4d3a2b1c7890f0e01fc08d856d09561df463e89c313823b243669447012e4b3c6fd934e812f352c54740318062025a014c0290ac50bbe01482ee87fb00a401883fc848700a41214367806200a41b3462f8052509207ec031005203f216ac03100520b52305c02900622d42303c02900621eaa17bc02900620bda1bac03106e917ee018802911f905c601481708beb00a401887048b8f00c401489368b4b00a4018887a8aeb00c401487508a5b00c401490aa84b300c401482588a3f00a4a2644ef80521cba261c03100524bb2250c02900621a62197c031065d126e01880291979033601480cc891f00a49ac44898052231a23ec0310d95118e01880291a09117e0189410889f00a40188d6487f700a41fd414f805200c40a7444b806200a47354441805200c42204153806200a40a94413805200c48064189805200c40c44405805200c49a443ff80520ffa0bdc031005205ea1efc031005225da1e2c031005239021e1c029006247421e0c0311b110e1e014803122c10dbe014910c86cb00a471e435f80524542198c0290c5d0cb601890ec863b00c441840078062001a18dc031105d0c1e018897085ff00a40188ff285fb00c441542d980622c62168c03100522be214cc031005239a214bc02900623b42144c031005220da13bc0310052214a03ec031005201f2132c02910690906014885480b700a402d4223805221420f7c029163d07ae0148d0e839300a46eb416d805200c43aa414d806200a4675411b8f1203cc3be877b0ef2072408d8689276e1734a0d90b5029a0f7c17182e105ae0f3c9db803d04ca20cc2678168829b1e2407981c9276e046ca0d85cd0d121d643d687890392046c04d878700fe00f45b089ad029a05b49a7416183a205820edc26f14dd05b63c480f30ba20a8c036877b0b6216d4a0d84cf216a02dc95a82b3047205b20e8c36f157907263c480f304821e1c03f8789003603ccb70866f18fa270460089c311921cd401e802f0ba20a8c036877d0ef607249a7946d078638643df8337274e18342d885b5060e03d426780c9217202dc1d182b30f72032c24482e504420d7a0e4c78700fe1e2400d80f30cde1744151806d0efa1dec14c8b5b04de2d841cb93cb1c3235341bb860d047216c4267808482db1e1c3be87790386523c95e411b8c6e03ca060c1c5133501de19f8ab280d755d457440418002105c404844e806f00241ca8041000200dc03584170236202409387d303de0402035c041006e00241ca806b0f2a269c421899f11c630040008129131e030403b840106922fdc22a8147079e048424b81cf0d5a17ac569412185fa0b42060c0010ace1e544cf8c01000201ee09487bc80d7000401b8009072a07cc2ec880f00d61e54060899f07b230047d0807a818300044ca848f0202126c0e8953113261b62035c40106c900de07583950ba600dc66681bb2796134c2dd860d0f2a267c6008e6d067e07aa020c06b0082174c0b68413037501060208395022a03040908795133e26745e781c91a26305c5df8c1d04462b240ed8ae0844719bc62c83830b85076e014803106860d04775811506aa2ff43168e7d0896))) (q (q (ReplayFast.packedGroup 6 0x1c9c14096f11576077c4f787bd136a26ec6ea847d108219c433693e305310a060fb8a9d00c62fc42eb8ad31f12291c3de41f780c61c9cb1b8ad903ee0e8447b41f7957633fc4938931162621e446780d71c5e3b1c2368d30832b2b5c00987cf153a01fc124842d1cfa270c4168ad700c6071c57f414f8692483a087c08f0116067a071c80901c6043c0ca878b0faa1f4c2a580011dea1ce409382bf05ba40c44cd87fd08aa2acc03b8809032a000456b819d15be18340a78461032f351c53e414f93f62a8c5998869111225f42f48fab029a17ac39681570e86182a087c78b18aa5aec3ff40e390121f543e9854b021e038c22a807715662b9439e800115ae18344fd819d10d2220c4be89430d95038e22a807715662b9439e800115ae202476f86511b620afca7f8e6d01c624d453e8acd13f6208c0a7410f95ca1cf40008ad70a9620244fd81971dbe19446d882bf05ae043c566813903e6062c53e814f0cf6351a0cbc809032e2b9439e800115ae2b7c0fb8aa3072a0e4c53e8a911a3a25cc4438e3083ef20240cb854b15ca1cf477a873905ba043c14081f7073e2a445fa8dfa8503472c8188800827300040998429079e0a0409c40bd970e305c05e46eb85560aa430546dd94ee199453c46d990263f2a369c90d05311b46031897e82b305646be46cb829a1cb21efc3df1305024e03185d1013e00d404946bf80c603144d988050c62401c57e46bd81ca16e213ac27501c91ade1a586e30f091ac61cc93308d4302142da469990260e9a0edc1db15311a3620b91de8d1354c4b25428d94f2040c146463180c6067c00795051f65050607583990ba6011cb2b9385028117f63708e54825b1e0c09645f791b637822e3cadf0cc619a46d48ad68adb23ec168452594f617f456a451d852e4472251d633154d10562e5915a81fb0aac15680fc820f041c16c43ab953a4afc55642eb8e8a0bac4e28f4e85d71d1473a8b4d0eda0bac62d40d582d203521bacc8b14050dae11b856a8637061c198426d8ba616ea11fc4a3010908d63a49408841301dc668419d95be5664332800115ad06460ee81d72dee07aa099c80908aa0642092cf3506ca1bd208dc337067e2a945fb8ab4817b59dc2e240638f0e01fc08d82091f1208fc0928063017a2b845618ca31386271c41c8b85108617740998129159e2f8420a85a106d603e40e780c90f4604fa099c23f017a0824570878700fe04945618ca3138604cc13640bd824a082405e8abd033a04cc99e8a9e833b1e1c08d82091f1208fc092807f017a067455e40bd80c604541048787047e049408d8f8900fe1e241d58abb046a0c6c55c8375017a024454c80c9073a35341ec8e1a8a03210c1b5431b824a0eac0998a99066e0c6a1d5c78700fe328c4e08c010a0204cc28e861319e20eaa28ec13300c6175408d877b153a33c46bb88988267018c2ea823f0412046c3be877b026514063c3807f041208fc08d8f89033b04a499a406384121e1c11f812502363e2403f851d00c604a42868a7314f232a4651406384121e1c092823f0a3a046c7c4807f0f1206740318501153e227c55e45018a022afc74b8a98833b08243c38125047e147408d807f14ee29cc53c8ca30c2632a2031c78702360824092852502063e2403f877b0ef217440ce860d0c2616d42d88abd01da133c269843b193a02140378fd9138608e408c882d00c620ca292cad30a022aea0cec19d266a2af20cec1031a2a4772099d19d01d6067490f4125841208fc0998ae1024a0d543c3811b0f12108c13689c284e70cdc82c8e30826704941398132889b2e6403f41338f0e01fc104878915ba04cc309811b1f12385a05ec33725ae39b4441844d126a25544e08e31017909ce3c3807f0236082419b8f89173104960928133847e046c56c878915aa1e1c2594125847e08243c3807f0f120eac09294e304e604cc8108e310ada1d142ea8a7a826708243c3811b1f1201fc3c4877d126a2e1447189c32aa204cc20093ac84e70eac11f87870f120494a71820902363e2409482730a1b34546d342738f121e1c104823f0756046c094812529c611a403f877d0e8a2b7456583750b4203242928cab080217da092c209047e1e1c1cb811b1f1201fc3c487df13862e142868ae11c6229fc09285dd04e60c0a2b6c23f0f0e0e5c03f87892d9609ce3be877b258a5764075827316fd14363c3811b047e01fc1048f890fbe270c5c289c10efa1dec2868525233a03ac2ea8713243d1496600807a8a1b1e1c08d82091f12369c03f87892d95109617e829887571e1c11f8789269d08fe3c3811b04123e2403f8789047e0cdc19f811900262bd454f907b153a1f7c4e18b85104e38c453785dd07564d6ca9443ab847e0cfc08c8013066e082454f811b153a1e1c03f878920f63e243ef89c3170a38c453785dd138e210c41c813d0e4e0eac54d860f06d50eae11f833f0232004c19b8787023608247c48af5153e01fc3c4907b0fbe270c5c2813d0e4e2a747188a6f008e0e942ee877b18c6022c193824527b908fe11f831b8f0e046c1048f8900fe1e247cb829085430c6c440428787de470211fc287041200bc11f428790261e1c03f842d088a064408c423f8f0e046c1048f89265201fa104c11b0f0e01fc3c48209014a1b3411f8869169a0a1c9948a671a3a2c92143c2870412) (ReplayFast.packedGroup 6 0xb3c006818d0bc6018c280839b014a07443de83b1136a046441c8349056e0dec5a48eab1f350ade167800d014a06342f187bd136e25f43968e75136a3b240e889af0a32145428b82210dda0094332867b19a200c449082990b0a4e220c6c501059e3e24052800d03a2154411b823b07620464275853d06920f647aa9217056e0f3c0c680b708ba005a2a8c50107360b3c052800d03a20ec408c84eb0692350a280c0a503a201d41f88b01136e25f419b872b059e0034258c5e319a9125606880d90ac50b3e16787bb078f000440e42cf878e0b3a236c3a915b910861d48a8c859f01fc05282cf02324cbc0e843c7814a0b3c08c81d1000200341d8c3e121ce179c27542cf859e018c1d88ba1051d0ec603186631f122e2c1d48add1742018c97487bd262e26d419b8827153e35f46d08a8c875319bc332807f00020032167c2cf075219bc03f43a9859e0004332800c859f07443dd87212dc21c8403186630ff61cec3938295951a1b94a634293a99a0d92061c459018506fe1ca9332816b03a405a403b882e00ec3eb412f8f96192c0cc82e300de17fc2a286d5037e15242d8859101ca0a4c09793e91076293a097c6d5037e0664037860101d604bc21087f113222de47b44007800e4c2a142c6531dc219049d091e704f507963bf85b4816b0e7c05a41b9acc62f7a0cac43525ad05ce023839914361e9a08bc007120d043639e8f650e5a409c3b682d51aa5032e2178aac801b032c56c800d1516043455d80d3018a2b4c06e9167153a004c08c83210eda26344208987104e35f42178ad51d7a2f1453b410d801a2a2c06980cb15b215dc54e822f022e046403180dd1bf6257c4b48b6f1626233c396810d0db229dc4de83b11d8d043606980cb15b22014062810d07b2049e3e98ef5024d043600680d301962b642bb8a9d151637ec4b488cf022e273c08c40cb81a60314569800d151602940658a9d021a2aec19093eb1af63c0408c8987130a0f641a48ec910ea4b3c374839d044229dc7b7837c821b032c54e80a501a603143dd8ad3001a2a2c4f7914d021a2b1c0948e4d031226d44db89b91d9221d473a88430bba1ba43b68a7704e2507a086c0d301962a748a6878f1c7504060608397101a040404584590372246a080d2350b2e05cc502828481832034062806317ee574c06085a68197029406980c50f762b4c0068a8b00c60d546fd81e512be2cf44068b6f136e1cb44d887bf1c9a1ef4152845507b2032c2e88fcb0c1a0f4c3c18ea281a7034c56980630202043427c81948203040403f800d078d0436080807f001a0f1c080807f001a2a2c14a8abb160a3222033c32100cd040608080d315a6018c0868a9d059e2aec18bc4f904990b3e0808ad9075e01fc0068a8b13de029419091691af63c044c3898507e60fd47648c0112f21ba43de82252532002c1fe410d82022b641d7807f001a2a2c4f7873f1bf658c44af8b3d18762dbc4db89850e5a51843de87bf0eda1dac29883f9062e15440f588ad12220abc002851a8203034c569807f001a2a2c031881100260da40868a9d158e08bc6fd8969119e0b3c55d86c1080e3b7c16e8101029229da069c0d3158e1a7c03f83a915b2352c56a846d09032074361446d88da2a7403f800d20562a2a236c07f07522b646a58ad501a616bc56344298e960b421d4c0d3158e018c3c781951026045c08c83a91c76310a1d4c69f001a4042167c00d07522a2a0cac00d00fe065454540d380fe034c1678013023211142cd869f001a2a2c644848115750b3e03f80d3001a2a2c1e38117032b2aec2418c88822f1e3c0ca40d3801a2a2c06992251539034e2cd800d0605022641c8b850a01003600680630e4e429c39380d3157600340448ac700c62b4c90a8a77022e20146d084b11539045e03f8ad300c6485453b811701a7003403183a10e4e23da006c089001a04a43668089001a04a40698ad5059e0a6c54e42cf957602240068129018a01fc56c83f10906029416740d38112003409480c5092a01fa044c08901a50a0642482988113018c4fa806301123aac54e4089811211b419b826f00fe2014b6f8ad8822f09bc55d4089822a2b4c06285cd00fe0224408881715b2352c56a818f116e2a72044c06313e900360318089158e27d40448ac7001a2b64408880510262b4c03f8abb04de034e53b83a5085100361408a9d01122b1c03180d315aa01443918a770f7a26ec420800d15a6031443f807f1576120c44c811722d500360448ac7001a11b655d83a1085100360448ac705022a740698ad50f7a26ec42089b9108626dc4be89b51192014453b87bb13de11a41f881df12c611dc18c831f014a003472e872b066e4bfc21c8229055e3c3419688b31ed6156c03e40d385022a740448ac700c61e3c4f78d4b00fe03144068ad315760fc467889b5136e26ec76488c9104e39d4420919f0dd21b9c11a82291c76028453b8e87227e258c06985a508721d1c168442980c61e3c71d8c6a8503022456381f780c63aaa044c08914ee059603192148113018c0fb8a9d05022b640448ad3102237e2044c1f7153a0a0456c8063085205940448805157609bc03f442988521a7c1408ad903ee2a740318f89100a37e2214c1f7153a0a0456c80130232018c34289c31bf2201440994d100fd0a060fb8a9d00c62fc42eb8ad30736)) (q (ReplayFast.packedGroup 6 0x43c3ae875f001e024407b8bc5000200343118e5707ee1e14ad395a9010226d44d7871b170a22e426b8e130b8217ac0e780f902bf051c0af410f8002043c38b8263010228fa10bc13d0002003407b86230b36018c82287f30e42485404882170e321c5c3de84d709c61dfc3c086e3136a26bc41c8b85117216842e085eb019217e210bc21728190e8e4da89af137220e445c88430b4217ac6d992850152036a0bbc0a902ee056a1abc0a51c31084e3348a6f153215ec6d9413d81ee01fc04886231c2d03de09e859b01ee1c840798add25d21eecb70806304262034060809f02320244656413d81ee1c9c29d40f78b361eec07b80f315ba5b8497482130be6203454f9225027a2a344d08cff14f1084e4f98abd0f7a2bdc98b89b5136e131c2648341068600c476488271cea0b644908747112216147618775063e268a09ec927125a20e46688b3d136a1ba41ab87c481ef166c07b92e9027a177453c80910a1904f62cd80f725d2024409e853b178a143453c413d831e45cc54f40f7800201fc2cd828f012223344e189c1170a30046d384f1168d034e28c85150552158a04dc04f1022018c07785d716561ecc393809b04260e8c062807f027a4894062807f150e2a3c21d83372851026e0278089818a01fc044809b085a092422281188137175c062806316561c9c04481d5014a01fc07b8a83066e4ca4077809b018a034c139c67900fd03de07785d7018a018c595872710221ecc0ea80f7014a01fc0ac824f263a2e44124866308a2114ca818589001d03de54792251541022606280ef1022018c2eb87b316561c9c04d80d300fe0e9c00981190cf23f62027c0f701120a3c027803d06061d8a044c04f15de03dc56780d310ca09cc1d887270d9a2b84094842b1b4e29fc06e85dd01121f7a215c935170a2f3c4e1859f0b42131c2ba4089938602244e343b181ee013c181871084e709cc02780d315de03749214273809e2bbc4e189c1170a25e42c382730e961564395427381ee2b3c02780d3138620e42118aef10ca0ec45c28587138e210c4e28e751d922b0c4ff827303de0c7c215846709be242448e80dd1af61dc454985850d3e183c356881d134214e2233cec901ee5aa4567427381ee2b3c02780d3138620e42118aef10ca0ec45c28587138a39d4764890b04e610acb5484de88572bbc4ff95bb02e20c9a211c4c90c2e167a1d8c9c111c6270c41c861b0b4205dc2f54273809e034c57789c3170a36e44e48841158621944ff85470216118c7ec850507fe11c2080c1bd09c20b4207ec10103c503de07b82731c9603f2080c277111d03f607e82730b9a03dc0808a7f009e018c391818f10fe2a942a38ec7105a270c01e938c84e7013ca2e8272873717947f34273820229fc081898915c2013c6b38aee81ef013c5778ae701ee034c1398a93049e0c9a02dc58500b62492139c04f01ee034c5778063023601342a392d882370e8403185d118d503de02780630ba2046c13989f50e4e03da139c11b009e5174a23411b809e2bbc03193b7007a1cd407a887f2b8904060319215152617540278aef00c60404573824f023644b45708c5b12da2d344e284230b1e25342158aa48237040402796d282031c8403185f101fb26b4027c0c50002046c53f804f0ba2159c0948101159d013e08d8a7f009e2b9c07e80c515c2000400689ff00c61ebc3da80a5101a2b0c29c827307362a941d883370b360c367368869110a455c4b6898512fa3cec4448f350e8e0c164a8810c84e7013c03180fd0f5e20348ac411b81fa018c2ee92150f5e1ed4052880d073a4b8a027c04f178a046c4068063242a119a05cc3050171013e08d880d158603f40628ae1000200340318a7f0a7209cc2b3804f1d5617445498049061a196c7188b89127a15f443c88410a2238bc75e8ff709a6032421683d914a65372027c0c5023620340008129009d09ce0628001001a2a9453f827315c1046e06280010d8604a45678567208a29fc080c0fd018a2b84000800d1136370456185f3154903f63908ae70e4e2a4c6be896d187625e47b28001001a14646fd8aa5014a1cb436789751d66093c4ff8063178e203408080c1013e046c08c8a7f01fa0e32233c0a525c50ec613480c515c200040068129159e468c06b91870cce19ac2338931008a210442293e3052d043e08788031002018c4104091814a13140c687bb0e6a0ec403f8001001a4ba432b8f9b0f7a26d44db8ec9107225f4395851309620e5c2cf809126ce1ba426080c90afa08842a694e6898b1314258818d0ba24532258c075031a018c33185011f122034ae9811906720f9c00680a5096213aa280c001098b01fc1d8cd4b28b21f6c7c4818d0cc60ae421083b102320a3c2c784c500ea37ec4af8b3d16de26dca3095910f7913161cb85610d890ec66a594590fb63e2415c87bb20220c0c2d7818c859f22bc168418d859e0634210800d03a202946bd8985180225e497c87bc831b07440c6933d00e906362628221031a11b413482cf001a0744332867b0cee27cc37483b112be2cf41f983f5170e26dca6687bd052e18740f544c5873606342368269059e00340e886650cf619dc4f983b107b20f841bb834902310ec63df8fc7136a26dc14c82971d92220c73a88950062247437386e91346131416392fc856f1bdc4a8934c831b) (q (ReplayFast.packedGroup 6 0x351a0f8c2b7153a2ab419c826300f22b6420c81f10c9e205415b8a9d001a2b5c56d834d0ffa1f448ef83290ef615241ec90a1093e505c0f9891684c72ab422284ea80f3003456b82b7153a27bc13184530e7e267c4ce8c0112f22efc8a787bf0f7a39f463e83f90e5a0bcc158862b158e18342e58078856307bc1e08f0284c7106415b8adb101e098c229899f180225e43df82b107b23c741e78ad5054a3dfa03cc00d15ae126415b8a9d0d3e27bc229873f133e26746008bbf0f7a31f433186d703e601e42cd862f1e0501e603c8a76893312640068ad70afa10644078f1d27a62b5224ccadb001a2b5c2be8ee483e320545ee885d093207c42aa441988322b6c21684eb801a381c56b44df8b162f7220cc42d056e2a7422a845908ae0cdc556800f09be129c56a815915161624407842d056e2a74275864b1dbe193c56389fd08321a9453b44eb88ae264c40792470db5137e15b8a9d15b243a44cf8452898b264c331842d15b61f8c5e084528963369c53b44a78f16203c3cf8d9b05b61d7400742b7856e0d54234869f001a2b5c3c9899f180230ec4ce89ef0f7e49c437487bd030e0b2c94c833103d639b41fd84c7068a117a15bcad9102a0adc20d8adb10762e3476f825185ae0944235caad001a379c56b441b801a2b5c39f87931e06267c4ce8c3b12f22efc37394610e5a39f463e8c450a66129c28d82f311f60f0213bc27713390ade110829f801a35cc56b4277962642c20b9c0e518160dc2066d017052e03320a0c0090ba605cc0a0417d88720b4200fc00d15ae1e4c4d28e7502fa1db413b876b1a0e14d400f4277801a2b5c3c9899d1626267c6008c3b034611ac3df417d8e8205f200fc9ef001a2b5c9b58aad0f26267c6008b01153a0d243df83f307b2341c0c38c3b0dd211a400f417d801a2b5c3c9899f12f2300461d89ef26d63c9c1fa83f302f9068e9878341071105f63de86e90dce1d0c29b81eb115a24448f7873304060aba00fc51f044209a4701801e82bb1dac15b8533053e1612054c42f07b6003456b8453135221042398339133e30fc1ae817d08e236b446f89ef077235bc0d180a905d20574440826504ee15fc20d447d898e00c4668442b8482101444b89a30855119e4ce8c17134a39d46f48de31db63c0a229c00d1f751146574800115a910ae085838b036a37121e9c795133a307414b86fd03d50f0e040804e817f198c7c49387017d0ec62c78795133a305c2df85c502061b721d1c7951e52267c1ec8c01079e26c21b8c0e50d410d6e9d88992866705bc35f42a793aa1a6436142a18d9e0432121c88305fd069e54580011529060612b84370711052623881a708ed01e65638c3f2c42052200fcef90f220c844d289a91cea229c420801f1036060403c934b03de35ec761891f234d01e61908791135221044d28e75030201e43b6418187ea060203cc791134a39d440d8321114e007c4cf8c011df2090c03c87f4803f007c011827884870bec3c8899f18021d043df822b852e0fcc0f5415b82b6026a017c115157e018c565808115ce20144d08a8f013e08ac4c38d7b018a00ba115caa1066e2a3c1178abf13ee3b2445288c9222656f4707822b193e090a131c77d05b5085e03e88c0834b145430b85e88313057c55e967d158a0004006833311aa08bc4da8a87170a003455e8063242a058e7188a7282bf056c062967d00fd056e062807f0e7e05e209ec2fd122904ae5e886b907a5040633c8bbf1172307408085eb10fa056a040c7bb0b36020406285d70256057c08c807f02c604f454c873f265d04f62cd8081018a057c0b1811921d2270409e41638f76166c04080c50bae04ac0af88170d9a058c0bbc1190ec201fa0afc59b051e057a0b1c0c5235e4d3a0afc081018a00340b5807e827f205c2eb80631f7104f603f80a500e104ae0318bf1060503de05288dd0f79020607b80812d7a0462040c081027a03040528091010204f4000800d01ee188c3de89b5137220e45c28843025617741ce91dd0b421ab407c80c9039e04fa095c6230f7a26e442189b5170a20e4b948c0909ce0622087c6a90afa35142df4081810204f4000800d01ee188c048810f1542277c46a89b5136e26bc4728b8508fa3cec05e85592e220a62087c62311aa26d44d789b910722e1445c8843181216844ee908723ba17ac3569277034a220c4e6817706760a82063ca7b13ae29bc53683370eae08bc434877719a2531459e88cf124e132434d970b0785020609e80c70102166c048800101ee188c72689b5137220e45c288430b3e1aa4260857d26da135c1b840c7827a1c8c04080910002003407b8623018e0d542f980a50f7a23944da89b7135e26e441c8b8512fa22e44218c090b42167cb9485eb250a519425383a3015221ac437872d05b20a9c13240c78102024407b8623018e13ec3de89b5137220e446488430b42167c6d98a6f089e296a063d2950279020609e80c700c6485404040c7901a0d6a040c09101ee04f439085dd00020034311806301021dfc3c086e30dc21ef44da89af137220e445c88430b4227742f591f3019213040a3857d0256031a040d045012203dc09e8721178a085c000800d0c46166c03187bb021e1d743af800f01021c1c2718163266e569cad489af1172384c2f581cf02bd020609e87bb00c6166c10b8721208a) (ReplayFast.packedGroup 6 0xfd455683491a0e189c1118d730dce21dc110837d047e132a054c0a90246083c54e834b03fe2b640068ad7003e2b4c06189ef08a6341c07f899f0c1a18a461d8c01259e1b9c37487bf09820b2c2dc851f01d609a41d640a981520392091c00d15ae083c54e8793134e30dc0e5833506820cfc5568123070608f46cf8ce6847b030c55d801f15a603240758d6b14ed048e54e840d001a2b5c0618abb0f2626a442089a7186e007c5698d730442274c6738e03019203ac1348a770466077c09188971096011209ec13d0a35083e19b81cb801a344c56b41b9867a0bf2061c00d15ae072c54e80c303722b620cfd2fb05a1030e128823d041e2b540068ad7003e1a54404878b0f2a26944ce8e75182e067c21687fd0e76266c142876d15160c4c06184b0833f067c142c00d15ae072c7f08a9c833f083c56a801f04a21a540e58a9d001a2b5c5698795133a2c4c6958a270212042c19b8389182e267c46f8c3f0f1620244f78a8b073e067c3fe899b03d20db41ec8407004e2ab42de8258833f083c56a801f0d2a003456b81cb153a1e544ce8b13066e0e2412284592802067a128c20f15aa085c56d823d001a37dc56b423d803e083c56a86631f12085e40492970f16315452b4139880e202422a8a630fa63b84329865505ae04e2107c1cb153a003456b84690e7a0b6a106c7f7134907c6200834906fa0de41c9823c8397003456b801f06aa11a456989ef0f22267c61d8c0103962b643de87bf0dd2061407f86291f420fea0e5c417001a2b5c00f8791133a2efc5698d731ace088456d883b101201043e982511dc106161658f2881ff189c68340a983fe007c569800d15ae27bc0548ad90f2a267c4ce8c01182e03fc55d81cb0c52189c0c285c30b7e1efc1f981eb187627bc73680af05b2129437341858f2a267c600866d0ce232340c241cb801a2b5c0548d0715b106163ca89a91082267c4bc86290c4e1a8c96481eb115a0a5c0c284750c0e2df4396418585f607c207fc00d15ae007c0548ad90f2a267c4bc8c0115a627bc0c2866d0ce203fc556836f052e1d0c155872c81ff1dec3c180a915b203fc0c281cb001a2b5c00f8795134e30dc4cf8c0115a611540a795d90802083c53b837d019238bc35187bc8397198c0068ad7003e1e544cf8979153a43a4556845510061cec78583a2830b003456b8795133a305c2e1818510b22a720c2c00d15ae289caec821681ff003456b801f01522b643ca899d182e2efc4cf8c010ef61dfc56989ef15b643c479b8c2106b203fc2e185bf0e7605b456a84d7153a1c7c3df8a27041a0f640df40a98152106c56d40ff977e120c3f140a981522aec404846b0f0601e453140a988a6269c61b800d15ae007c56980a9153a35cc110846b19ce032407595f914ed02a60068ad7003e2b4c22989a71086267460b8b13134a39d44cf8c3b0f061dfc2cd801901522ab403c81cb0fae0f649d0852b1ae610c43738dfb233e08842608a8b01fe2b5412e821f066e5c441df90a1080a4e6c0ee81850a521acc2be90628397003456b801f15a602a455689a91082269c421899d182e2c4c4d28e75133e25e461d87830efe166c4f78d7308621b9c6fd919f04422a2c07f8ad504ba087c41983372e2247b41528739052e0b4429581eb11f60fbc0ee91ef214211dc39881850ed21aca07fc9a5169a267c4bc873d0dee091425e855f043d01e632a828480b7074c07f811c803f016c0068ad7003e1e444cf8c3b1ab9016e0068ad7003e01e455d8791135221044ce8b13134a39d44cf8bcf1876072c4f791f708ce016c37489d30855016e0068ad7003e01e455d879108ce26a442081cb133e2f3c8fb89a51cea30ec34f89ef1d861ba44e9805a839701e455d81cb056d06c60d881b50b85072e03c81cb100e0f3a0e5c00d15ae01e455d8795133a305c4d28b4d1cea10b40e5869f13de0fa456d88010ffe1cec3c5876d08ce2b5418c86f70dea10e41a643e980f2120a1e7c48315b50f0628e850286e300346838ad6869b130c277401f958e007c56a873d001a2b5c3c889a5169a3cd44d38c37133a305c4cf85cb13de2ef468e86f71516095c8238e6d066e0d0c54e8365060e02644238a77008a57d46d3401f958e0d341b8800d15ae01e455d8793133a2efc00f8ad9226610b48fe8e7d15b50dc60068ad70f2626745df842d1cfa01e455d801f22662b642e58adb1b62201c097846b231a16ea1a6c07915760adc0068ad703961e4c4ce8bbf069a2b6c3c59094869b01e42418e7c85db0394a038370839701e455d81cb056f007c56c41cb801a2b5c15b8adb1326072c33189ef100e4ec456a8793134a26745a68c171cf613bc58d42b7801a41c456b41cb83961314047869d098a116c23542179bce2ab203cc00d15ae085c56a80790e760adc54e846905b71e444cf8c3b233e26945a68e7512f237ec938872b0eda1d1c79d83e923dd085e10b84a715b5085e22980790e760adc54e8469133e26944ce8c3b1cea2efc6fd8c7d1cfa467c3b68de3036a0bb410b858c856315e400741f185e61cb203cc419001a2b5c15b8a9d00f22b6440a81f1075e197416d8adb04c71cfc6b992710f2630f41148231133e26744bc8e7f0e561cb417985fa83e3003456b82b7153a07c47f08a8a83e32ab403c8ad9102a10640f8839f14ee098c56d88010cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc7c487df138627147648e75054e1c842f8907d0a0a2dc206ac12301720304038804f01221744390812b0002163c151807f08060fdc036806906ae012486b819b0c1a0352095c0710d86048c027809101720294006812b101a01fc3ef8447031e270a095c00d0246013c05c80a5018204740a493d9136a261498d907c82471c84095800d018a01fc03880a5013602e4060806310fe0dcc4e181231d922dd2095c07100c60da4062858f0c6e4edc1fb859301aa1cd434386e1095a03d47c740b980e20d2409585cd0172003425791228173004c0318071025613e4062807f03ca31f44e28e75138230042f080c1014a17340278355075e1c841ab87bf0c1a187430f83d905da1b8c0e78191038209ac927827d001e02e48d241cf950e279c87783fa8323004c02780710256031403f81e518fa270460080c10b9a1efc1f9843b06ae183417681ff139221044e28e7512f202941d781910642276c92f802911662df20c8c77108ea15f40e7819083cb04ac0628272825701c42d7801300e212040958013014a0004006804f01822f149ec8935130a06346bd8162831b38c4536412b80260294000800d009e03044f98abd151a0c847808d7b07ea0fcc4c28e7510d20f244bc834301521caa060c07100c63aac038863300e21b0c0c680c500fe01c405282b906e627044bc8c010b9a030402780510f7a1efc30683d902561e040f290b91e160f52095c18d018a01fc03880a505720dcc4e08c010182013c3df83d90e46018c095878301ca098412e82b504f904ae0c680c500fe01c405282b906e6270460080c1009e1efc1ec87bd0c1a270c5c2882d001a1734028872300c616d485c8679025602340458f8f04fa135c12285c9041e040c7b8412b8e46018c142808f02550a163918661001d063606083c700e20144060804f001a05244da818d2636003454c8a9f09ee29ba060c07100a2018c1b480c10427201403f80a500360dcc4e1882d051a4c6c0ed40c18d8601c60608081009e026c00980710f9e20145c586630426119442d87d507b20a1491b8a9e850b02040278013051e003430784fb001a183c6ea8a6f066e418443494c5167a113c374421380e20304040804f100a1f3c009904500c60e9c7d4407181820204027809b051e01c44098407024d01c603880c10102013c009821315324894543421381820204027807100fe0294009828f001a10ec3f089c3042619a42828b5d1505084e0608081009e004c04d8ec90b5a01c603f80c10102013c052801301360a3c006856900e23e244e182130c1e063e98d8a9e82f30a3c040804f0026026c006860f0cd2084a060c28f01822ae40bc804f0136004c54d818f00fe0aec19282b700c60a1215bc0a52341063e0bc804f014a030400991a102f2013c04d8805051e3e6c0098a9b066e216c6d1898a82f3030455c828f001a018c3dd8179018a2b2409480a511aa26dc73a8d7b151206346ea921514e905e63dd828f00fe05e409482bb1c2d05e60608ab900fe0a3c00682b701822ae421d80a50fc205e44e28a9b1cea063c6bd8a8881830a0c0608a9b066e417454440c18026030418142b7818a01fc21d809b0102176c6d185a8853f12940184285a42a368a128cab90c1e2af2109c28f001a018c1288505153e4854109425180c62ae411fd21509f508f619b94bf151a5c0483084a111a623c449a89851a5a2e542318e0c805f2b2c550802f1295083e8ea97190719072e22396e08323173436b418380fe037463e9261138a0c9c73a9128829323543df8a9f07e22af2091d243138227146008e75160241f2087c60f2486270c4e38839170a210c2cf84c1021d047655e8a9f22ce2a3207fc08101362b7430791a314f6018c8b380dba42a2a3a065c33902ae220cb6040c383ae10fc23940ad82322aca054c5190a2a158a053c743281101ee1b2833d1cd9007e0559074801b029c054800d15ae007c3ca899f180201ec56c40a7801a2b5c0618abb014e29dc3ca899d1626083c54e80ad069235fc55640ad801a2b5c00f8ad301862aec0538a770f2a26a442081df041e2a7405683d9081a032c23940ad81522b1c0068ad7003e2b4c0618abb014e29dc3ca89a91082269c61b899f1876077c1078a9d13de0a7c1108d2f06fa032408e86e70992131c7368be5040a02bc31283c50a3d029e0068ad7003e2b4c0548ac7041e2a7405387910b46267c4d289a915b239d442080ad155a0d2420680db07322a2c00f8ad301862aec4f783211af63b0c7f5847702920bec21681dd07560cb4152822d10cd036e0068ad71b3e0dda056c0a701522b1c0068ad7003e2b4c0618abb0f2226a4420899d1626267c46f8c3b13de0cfc21789bf08e611c41dd83b9015a0b046ae8190814f02a407f800d15ae029c091800d15ae083c0548ac7003e2b4c31086250f2a26744f783ff03d613540068ad70f2a26744cf8c3b13de1b9c263845e814f007c56980a9158e003456b8795133e2f3c06d8fa3014d036e4cf8bcf03060e42053c0c3157602a40068ad70f2a2674589820f01fe04544f781cb07fe088c436823d01b6029c4df423d801a2b5c3ca899f179e0e420e5c00d15ae048e1658d7281ff007c97483708153003456b812315b23ca40618abb02462b640068ad7003e2b4c3c892c9133e30ec054820f153a166c4f783d907c2) (ReplayFast.packedGroup 6 0x1440098119105a2e143d4818d1c6256ac5394049807a024403f8013091a56cc024409781d617541ce8063060200f40a28013006a13fc8cd837b26ea16ea03ec72d0dd61caa038c03d00260464038807d012e013c0948081157230344da882d178a5c0a04bc071178a01441d480130232025c53a8dcf1571025e3908013023201441d48063012e4aac3d888050921025e03e800d00a2183c038803d178a004c08c83a90f1e025c07d8805024e0f6419f8d471106275ca7282fe812f014439087bb07520374087407d8002006c038803d02960c0a038cbc503ee004c02883a90232351c5398a6d0026046419f80a51af6220c4c34051807a004c08c8051022a23e2017c02f009d014601e806314f248540388051100a00f453c804d208a2b72038c03d00e2004c1ee4071807a004c08c8051151a29e455e8063013e201403f84351911014601e8abd009e01c402888f1151a004c237811880e300f40b28a7880a300f455e801326820462026c6f1005d00f604d8081007a01340288a9b0536026c04087bb018a3e42028c09b010200f40ad8ab8809b00f404d8081151200f404d8081018a004c08c8ab907c2013403f40498026046419f928120723f9a01ec07100c63aac03880c500fe026c009811900920144246931d007a00344f289c3138220b4874910480e3026c3dd80c500fe01c44ea8b61002604641f0843500ce025a038c0710026046404d80c500fe0e7403e83e103da29ca03ec0c5002601c4246839d0232026c03f807d00ce29b485890f3191901f65398f3f216101c604d80c500fe004c08c95a702ee2a0c54c804d886a019a024c09b0f7603140af934e805f004c03188050665004e038804f009200bc026807f012231f4a56801280e300bc0248013066e006c3e78249014a01fc7c4842d265100be03e804900260cdc017807100c62afc0c48abd150e013c39b8159169a10b44e289b31ace01fa03ec04900260d54017806300fa0a3c00680a103a22ae4128823e8143012403e846505061b041e1407d8ba201240098337005e01f402780a103a202e41d291bb14e502e601780a100e22afc02481d100260cdc03187b3100a1132050c06307422f6203ec013005e01c408d81888093004c03880630136057c040881700920a0c1d0911e80930124009835500fa173405082d322450286038809b0026031403f83371106270c3dd84ab18f901f604d808100e2004c19b8b568093004c04d808100e2057c062833700c644b4141890315962fcc54440138026026c01780490f76031403f807116c10126009809b0102031403f8071027e01245508a9b0b9a4d6c541824f1d1e198c33c800d224642e45f3404981361eec0628063062d004e017807100c6012455f8a99157a004c027808115723aac0b0873701420032024c0a500c6013403f80490036004c0068a9f2486071c4e1803914dd0126026807d0092048c01e800c8093013c048804d00fe31f44e08c0101720e5c03180c100921ed205cc081051e02e4563404980e2013c048804d014a01fc63e89c30182271473a8b852bb20124091873516b61dac00680f51e0e3dea060c04f0102013403885d11f2101f6038934e809b01c440684550da100be01780d50102013c052801301360134147800d00e211b407f8aa0805f0354040804f0026325c06a8081009e0294026828f0136004c017800d00e20ebc03180c113661afc402842d0a9e049c1ec93a10a5601f419b8075153e3bbc90a8a6e80fb451444191571cda21a4252897b130e25b479d872d0ed6254458d8f3522e222cc489831d00fa09042c2810902a219ec0eb886081ab0134147800d00e227ac56580db0f76004c04d80a51536035456440db809a01c456589eb051e003402780a51f2203145648f9b025202e49ec88e5061a2bdc07b89b7135e23c44c2851706820e0412b897d11724d2c086402f809a0a3c234807101b603140178acb07960474027812901ed047600982b6805f036c062804d051e0034038846900c602040278013100a029408e81270cca183c1ec93a1005e14ac64c823d2269036e026828f001a01c4234807f087650c433c87e325ae02044e18183170a0e142e140a1a7b225b2026c46900e2018c06d80a1018a026c1b4804c8143028406d803d001a02942cd806302f2013c7558469029226d44db89af1d92209c4418e7512fa3cec45c8c650dd21b9c79a833712a21d1c086815c831f0b3c157417981b611a403192150026018c10989f481b7028406d80c50966026a06dc071014a0a54050859b21ba10844ed80db009e352c0d388d527b22394309830d136e26bc4c2851715ee0d044be8f3b11720c1206dc0a121ba276c2cd801b0026003454180d5866e0c32050c071014a063c56e80db08a20284547912922ce261455093d901a902863c780db01f60004038818f15ba018c2e889f5014220140bc40db80e2063c56e8063087609bc64480db14f5063e038846900c6031404d836902be01fc596934f08762efc1a48c8907ae2a3a0bcc525009d04ae79a82a0824702940278071039601fa026c15f00990356009804e81830204027809b08ca1b04147800d00fe030419b8b991cda19a44e08d1b15790306040804f01361194360801302f22a7a05cc8d5159101c603880d50d6a035400d80a5024602e4060807100c6)) (q (ReplayFast.packedGroup 6 0x14a087c11927690176325805c80d301a4087416f80da087204cc0990281038e40480e282d3178432c40158bc2005200bc5e1002d059e2f0852682cb1784294400d8c1200320b0c6030019057e302800c82bb05a4006415b8a4600320acc63f00190556323800c82a3059c006414d8c8200320a5c52100190526322800c828b1a2c006413f8d0e0032097c63d001904a631d800c824f18e400641258c6e0032032c0650019048e2c7800c823b0b0416a405380a605c208dcde700bd04660978db080bb1f2402e410f85c6402207fc729015903de6b9805e81eb49c407d403d807a01c2079c5cb0a5d008601084948133176404c40f1894a13d2039c27f00e5009601285a481df009429640238046147a05ac5d30169038e20b84b481bb202423040db8b961e8203cc34f00f1035639f804b1e5e307a000c0010339031e00085c6818b000407140c18002082205cc00114250296000836280ef000403b40a180020bba02cc00100b10276000809c813f00041de409b8002560a04bc0012a55025600094da81270004701409180024e8a044c001075902060008a9080ff000456f4071800227ea033c0011581018e000881e80bf0004575405180022b32027c001154501360008a7c80970004572403d804a39c44f5402f8002065c559402d80022f2a00ec0011cba2baa00dc58b0a15004ea66812480230cfc8c74001803a00b440680c50036018c01787270002004404f804f0102024401e4001803600b401787210e4e0074009811900c6012c0e3804d00be0314026803d003a2034000800d1fda29e43078070809b004c08c833f00a1012e009804b009d00be00e880d009a00ba025c0812d6100be00e85f30026046419f80c500c6012c017804f11ee0e84028404d99220072017c067003a17cc0098119067e2034062800100c6012c02788f70742049c1ec802f1b6e0132038c01d101a3fb40634067803a17cc0628013023201d4347805f9a8e29ba028c0c5003a198c2108217241611b2025c013023202040488a751536012c6d3402d80360074009802d00a2013c040805f0d9a0934a80405f8036020403f8013023200740488ac91976270c5c290e312dd014600e8013023203bc2b489e1202100b600e8063005a071c04480f31f1201fc0098fd9023100f60098119005f351c53a402d809e02047c8401b80360074009802d1c961b0c4ea880d07420552016c5d1003a00b41d08397005e031404a402f803a17440168013072e4c741d081192b7e01fa016c01d00c63b043d98bd9102e5b8200dc3a9003a004c08c801b00be01fc22287e31382300400e80630be21b6402785d500be1a7c00990e30e4e51f40dd894d07b22edc006401b8d3e0074009811900c61e3c01785d1007a006c40981d50d860144216844500590146006801302320cfc28780f1009b4174536403d8026046419f869f009e00f40268001107a0032026c013023201fc9188b5a807b007400981190d8627544068397202100be08d801c805b26cc07d401d80260464031878f007a0144016804d04d2007454c81d100ce29cc081802f157227d412d80fb0002003440291dd009e012e8748934805f040c6db8dc101ae18841f183e5009623b200ec013003a00b4868401d80a200b40098119007a1e3c00e80fb0002003403883db085e013498e806311c223cc4a189b50772433c81e828708e20c7c18c8bb7009e20140b7863107522bf439d802f10b6275c0a6860b055a0cb4308809308c613642b2402f8f1e007407d801300a201c408c83db000200344da8bb7005d019e0b2804c803b0144038801302320f6c217804d04d200b498e878f075232ec1cd89c313822724594810b02122d6446f8841003a0ee41038b8500cd01c60168013023210bc026931d00a2018c3c7807101f6000490a850e80e300b4026805100c648540ed404d809a01c2033c48f04b10136009802d263a2d4c0168013023200f4000800d009a277c03a8a8300ce013c40280a50b56183404b404d805a004c08c800100a210bc006931d07b601344e5809b009e184c1d9409b800200344ed802d007a1084009931d023220142d5860d0485013602680130232026c47890e90d6a013a026c04d005a004c08c8aa1157e35d45478c4721b50136000800d009a0284027409b813602e4027409b80e2000404d800c817301c4000802d007a004c402875a8137020404d8ab880cf004c08c842f005a569c03340a180a200b400995a722962eda04dc013023210bc01680510102184c54d84271511025e54c83df1af5024e0a985ee80e3004c08c803d202200b601680710126025a038c063005a01c404f805100260464079800d013602040278805160e01fa04dc07101e60034031802d242a027c05280510026046455c85951512201403f86690fc90126000800c805b01c40098119005a29ec6ba801312560462016c02d001a0284040804f014a004c08c8063067e220c4e180491bf22014581807e809300b404d800c805b01c401e8063005a006c75580488143178401e801300c6026c7558a751f36297a04dc01302320cfc04d8a87278229b204dc01302320cfc050842f014a026a050c01302320cfc03880511672234c46b8c01169a02840278613181a110a050c7bb01ba347204dcbf3150d0126028804f0092000400686131496) (q (ReplayFast.packedGroup 6 0x3d6061864b11ce172c17681ff01da0d540ee873901e614ac0918795134a26744d381e71cea2efc60b8c370de22e548989093158a03d4274813b014e35cc4a8823f816208ca0f3c59b133a2efc60b913101ea2a04081846701e217120eec019140a0acc13d8073002a048ca1b40b986fa08e405c41cb8ca63b8403c81ca817302e41be41cb8692537405cc23b0171022e00c916f002e022c792807282b7056c0e541b7930a10b4096c9791e164afa08cc17300dd031e1be8379046e0222061c0c301f6031c32593b51b62201c0fe91950a92151420a80eb03cd031e033807f018e3b8413a841d02320454075823f01020c8401a85d31a6a16dc11084c10dde25a461d88ab1082261413c8d291d86029c021858105010466063860d00fe030c07d804900ce226c02640c783fa031c0758035048605bc03740c7818603ec0fe807f0092019c02680011c6224f46e78879015a57e42068349019205bc1bc837d00de022411b84d30d79030e033843b0e7e39f47878c89138627044e48081105a2e144bc872d0186031c09686ba818f192c1528513087601346f0810300ee0d0c1a0838f081a1f341788147018e198c33c812302c1031e08180710b92243c1b281d3036d030e39f8067087639f44e089790e5a272442088e3138620b47648c8901023c3c28987db00e2166c03f806301861f540a68ee1018e013407586b0818f146428b851503be11d437381a30232132a061c07f087601c41ec840d08e6030c05681dd00fa031a124c0630fa90916075824389a609b211fc41d0d6108f642c80fa83b30764231417d886e05f20ccc739033105e6038807f00961cf40bc419980de3b842da81990fad034e038872b01a61cb20abc15701590876912808080770874329806d082e0e54075803b146d0876329804f09a6174c2dd80c9042a03141ec8407023a02b210ac0fb295a359a109c4cf0bf9083e50293bf01090836a2887832b4508263c193bf01c9080630c931683ef300c3b38309029d07ce3718e8283af20540eb8b1709be28ea0f2c74d0851076e331816083af2054b1587d906563b7a0eacbbf183a3bac16841cf8216042405040f98c1e170c2d080f90429071e0f98735102a073439c8545038d073619582e32c55072e09f8160838f205476f86de838b490c2708359256637a436941c19c6201220cec1290339014e03888e300a617ac056814707a904be26a845e824f049c097806e816f005c05b41bbadb2591459141ad8252239a0cec06502c1066e0008b98832f0a940a7418f85e6063a0c8d6d90309063628981608313005c00a80de830b0af43e64183811600fc03941778fa61f440a48bdc82af01dc995413382c2551c0064107a05224cc8dc815e818f0534091800d018e051c9cb87e28167174c618405391c6014c28c85e880a7238c73685eb068a054a003c807000d007e8ee8a78800f1e2c1ad87fe800b02cc00280b3020e013c0998a990f22269473a899f1876001c54f801f0f1635ec761930f0e761b9c689853302ae014c5524157809225e4600804f02662a644ef8d07191a187c1a183fc820f013c3c8899f187626aa059c049009e04cc54c8791135221044ce8c17134a39d40038a9f003e1e2c4ef92711ae6344c23380a7040a02c4119818513a62544552842d0e7644da058c891112a0a5c1b385c324ee041a002c04f02662a643c889a5114e41540e68049009e04cc54c8791134a39d40038a9f003e1e2c6bd8d13000a1cec029c80713d100160278791134a39d44cf8c011876277c5528d071036186430f8467000a1b9a003c0071a26013a003c177133e014c099801f0de22a64024804f0f2649c44ce8c17000e184430780ab81e24212003c04f0f26269473a80a7135221044d3884318761ba4102927112f2238c4ef800701660a641688877115e02ac0ab8d530bd21cccb8682ae8157238c5e780b1015616846a985ec8167013c3c989a91082269c421869f13be075c3358d2f0d5e17ac05981ad065d001e3c989a7108649c41a381570306146428a8006830725e44718733076e17b20abc4c709ce1092029c5810092199c099804f15321e4c4cf89a51876238c73a8d730eea3b0c3b58205063e15742f4929900a502ce1908319063e2a7c0278793134e210c4cf8c3b1ae61b9c102823311220a5c0eb866b28ca1ab4029c6150045001611188770fea132c0028022803f04cc54c8049009e2a844ef92ef0f2648846b9899f134a26741008c3b12f239d479d8b1300a61cac39686cf1af608cc28c8891115a0a5c16c82af02ae10cc1a1801f020a02ca0bcce0b1bba25b44138c3b11c625e44c386e90e561cb436790270eda354c1018118826705dc4cf8c0102f22a7c024813311aa2a920bcc177133e05e422a96a082673444404833503064c74099921d080e0f443fe87ff06120714158418388aa5a8a0bcc9a5169a267c0c48183094e05e455092ef2a510626407846900920624134817910021cec0c68aa1154a26945a68e75133e25e460089df25061ef4a66872d0eda061c162861d09110636407899d0f16574ca5a4189950608342538aa08307203c3ff865d2d4105e64c986630652060c1cf81788307264c22b880f0cc6127c0f9817994de369c44389a702ef1e5402741718b3a02b208ec3392df10466174811c80ab0cfc2fa405380aa) (ReplayFast.packedGroup 6 0xd24001801b11ce06b43068edf057e038407d80510e7e44c433c89c111c625e40d2872d054a014a070c0031d3a2b446b987910442267c23f8ce68037031c03380fb0e7e027c03886f1081a39f46448f0f138627040408b85110625e400d872d009a082c081800b121e1712063c0031dea022c206834901862b143c88d73133e26944ce8221187639d460b8ce706ee1b9c0418131026e04d42608399152a3b0c2be86d70a12198c73c40c38e7e381c3c8842d025a267a045c40d06923b7c094811103ba022c06f808280371c941a4839928f2011c1bb932d030a0b8406f871d09c6133400d400f828a003a05fc6830216371205cc61b0e050236331819c803f31f473e873f1bc606d400f4083ac8a5b648b740138f1625043ae8990801b0cec0dc40038006004c002800d0b36020c033808d001a000c04180010026001405c84d7251502e619b92251316455c040810309821c94129804c816753345a78180811b012c024807f00e205e439e84dd066e39b4434888322ae25b44c28b3d12fa3cec4a1809d12a24c3c08640838026000c03dc8590009000e001800d0149000e05c8013001a000c09180c321e21bea001c0130006013c03380b9015a0f6c21a800d00fe3fbc02680c30ba6053404140038026003405c8795133e267461f8bbf182e02fc05989e524862e9c04680031f4a2aa2001c2fb0fba238c86c81bd210a37a475c800300f6071205fc795133a2efc4cf88df0172053400680131ec2198c03a81d12b1e057c21a96388173004c05c80bf0026013c00680010a0a019a05fc0bf001a1e544ce8bbf13ca038406340e985f61f7460b8bbf11c63bfc0d88c1d0532243400192b30de20dd475c807a8007000c254817a81c31e544ce8bbf13ca490c17d87dd182e267c47183af183a307c0e2800301c1031e5df92430fba031a070c51902f502fe3ca899d177e216400680bf01c2004c1888c5881c3003406340bf829a004c124840f2742134c05f40dba4220242046c08d1579031e64e8abc8187019c07d804f015a0ce40ca40b38cf2128a006c00d0c9647f442685cb021e16ec2698738801b004c0068073809e0cdc07d809f05bd003600980b9001a173c32580731d3a020a039c013018601cc09194ad226101ce00685cf0c9618d405985b101d24e840cc84cf0fae0b8416b835101c21e5403981c303ba26740478bbf1dc624cc0ed829081874c9c5e18a98817308f4553400d80260034033809f01f6013c19b85f7009900362e58013001a1e544ce8bbf22622164553400d8c96048c2d887ed2172003200fc18f0e59004e00991950ca6091400f408d95c610d4557407988e211cc0e981d8803f004c20683d9018602340248079018e007c45e8795133a305c05c40c7957a1e546e68162803f031c3ca899d13522c4c60b884108e6077c00f8487070a344a063cb0d0a8102e62178034811b004c206848d07b2030c03c8795133a2efc589854118b22b146138a808107048c08385b480f3004c8ca8653083e107426985cb01e6162c0b9812322b600643e5854d02ca15c404681f501b500d67188a708027030c00980eb0ba600d413a92730b6d00d601a80eb048a1f5c0b787388027004c07a80c3010601e47708653039602e43be8a05099e031c1e685fd09ae1e644d2899d169a2c4c70587a8818f059c024407981061f5c03c85b881071e0c06380e480f3134c26781e70e71016e37486e70466225c4828d530bd1004e07a8db100b63b8415f82750ca6032402480c30b362c2c5c38b6f1626305c45c80830f32267c4d289a7187639d461b90930026058c6b986e7025608841a4807904d2024a095c7a9046a1cf409540799dc20afc30680ed0b3601e4042834900921e644cf8c3b16262dbc1aa8d730dce051c216845d0346005c11983d5112e0a944828d530e65051e711814704a1020e024878b09161adc04180850692059c109405b8fae030c02d80890f32267c6b9822123d60dda0b3c1670ae215ccacf405b81ea36c406180490b3609a402d872504721e0c5028213032614fc0b3405b81922c2c3cc899f134a269c4d48e75186e21046b9805b1bce5aca02dc04901922e1c61d8c650026305c0b186e716262dbc1aa8243085a25040d1854f13a608cc44b89051aa61ccc39582f50161004e55e8a7915ba39b402d8b630686004a121cc1716de0d5495f8e23054a0b5c0a3871d0a56090c0b1825107920932128c8b91901093630a8023058e3c6469742439efe2b7211cc78b09161c9404180e5076209747a540f5818603d407585d3006a34d4110823904ea16dc2608bba847303d4075823883cf281405c40f5848603d40f3814d0c1a030c0e58795091a26745df8b1313ca1504562889b1501090e07a823983ce0922006c00d2052057a0f3c64b0b960bb42da85bb2766134c6c841dd856609ec039801481eb030c3ca80f5049226745df814d2262029209dc48d1cfa029207ac0f5091a192c2e5810705da07fc07680c306aa0774037852b0f2a079c4cf89a5133a269c4d486f118762efc60b8c37108239f45ca90931ae61b9c79d8ac509d204ec4e9823e83bb192c2e582ed0032281411c8093018603d408387d70472123416b81dd0f32267c4ce8c3b177e2c4c60b8c651cfa1ea456284e9156e2e5424d41dd80322814245828a820f048c09981070b61)))) (q (q (ReplayFast.packedGroup 6 0xfc74e8128807f003400188152d3e298c001401b98fa39f4331842d02c257c4908400d8006004401b801b0252004c6f3800c804f4334006401b8d1a000a009c6510006205404581368023000c40a864b14c65a7c001864b0d19003655b95070e7e23aa005c003102a192c531812302ee13b4171921117ba04cc446400799e61cb2001c01300360034024800700fe000c033800b000a012c028860f00e20cdc059803f0f6e25542738087052e00440f580e117aa108a008d19f1792004200dc00d000e004c001800b000a014400d893512aa26140138066807f03641f79060804f01fc02486f1000216fc028860f010e025c04680aa8037012403f860f00ce2f3c08390870b3e30fc00880159d7203ba003c00d0092004c0058005066e000c028806700e2001c0258e6d19a2221443488d3124e2314444897d0302041c21186cf002207ac0f78387052e05f40d5810503660e242f782550151004611883ed1c1d001e009800b001a0124001805100ce00140038011085a02b41ed80ad066e01c40b885991cda334443480cb023a234c49a8927118a25f406c8423137a009c06982311e2a37a41854013801601ec0064011900e004c003400b801600fc040800d0092000c028801500fe183c0338071003602b403b8b0f0022221443494c5048e092c0848889059a1324086401b801a0124005803f0102005403f800300a2183c03380011baa01c404b84c7003639b46688885131625544c2895f1112042c94280a71356182c2f4401b86420d0c1a0830705b2211c021806d044208b4673801b019231e2036c6970dd100fe0058015000200fc005804b002a01fc00680490006014430780671baa0134038806d015a01dc217841280db002c1cc800d0092000c028807f0c1e10341a4947906ee03241108c74807f002c00a807f001a012400180510c1e019c0008dd5009a011c1cc8725265a00fc05680772afe39b4a6284d712aa130476991f2807f0e6420683490a7a51e41bb80df007e064c4a092be802b002c0068049000601440338071100e256c00a80ad00ee10bc7368cd1110a21a446989271112108c03680811f0e0044123824b059a455c084810c80db002c0068049100e256c00a807719a2257c03380ad1cda234c6bf804d110625ec4b6893500e20d54134806d00962e54a66873d1e6a1b9c39686e901620aa4119406d8bb20034403895b002a001c3928399008e050c75a400b9bce003402480b70f22267c5e7806d17fa269c42189a51cea30ec4ce86e700161a9c218847d155202ae05384e70531002e05b8003001a01240368791133e30ec37384c71ae608845e7842319ce032408985a10c1a186c00581fd11ce0f140638a8c80db000c05b8791133a305c4d28b4d1cea267c61d8ac91ae61b9c218822100da263c555406d8982000c564800d009210341a48ce706ee02ac47381372a16280403685430376574409a850909ae4212055c00315722b2400680491dea031c5448d7d1d86160c05540b7801a02be403895b015e00560fd8807009210341a487d51dbe0b5c08892bf0f9a117400a80b6815f379c0c5403d80fe01c4000819b0e02308483280af1386270441c8b8512f23e8c2df872d0e56136c105813c80374a140f5862121910036006803d003602940018067009601fc0008c211d1e0354597911b1382271c103831f1086040201ec6f100360294006873f007a270c4e08b8512f21cac396807f00e2000438685bf1cda02bc105890e8203014403f80010e1a4a1473680af01dd00f6006801b007a0292031c9791876018c373400d801a2ecc00d813a80c747bca304053933a2efc4d28e75133e25e4029400d821e04c400d80a5075e018c095860d001a04dc3ca80751766414c5f2899d13ca04b406c843f020104de20687d2801b04ac77a854b001904c600d8063025605540a493a10fa60036095860d021e000c006806f05c24e841a48dc706f904ae001812b001904b6b3580a480eb4c9c03a8c3c8257006c2068248821f006c05280031e91043626380ef05fa054c30d83670bd5041e30d967481eb05440a2815e81d72ac433c8f8c81c30b446ae81ee811b131c922401b803603840468f9501f5023604680670e7e013c0568fb519f1038600d869f00060d5407080fb14062b145688ab70f2235cc689899f134a26741a28c3b12f239d43738d5d098e117c448891d01d616143a0821a81d7140c761831f0465038600d80e100ce1cfc0568cf9138601dc44140e18036023639f8bc31c0e344c5548791076a372c4cf4073813e1f82029ceb9003d006e001801b001b0ebc0068072807b027c73e400d807a280c5628ad1154e49c43c98d73133e26944ce89a908ce08c41148bcf1cea305c42080a71a26131c19e800d01de0a640d891f6807b00f41318a98807b1cfc3c8899f134a26744bc8e75177e1db418f8d731a26081400f401b8006006c01e806701f6014439f804b011a020402988e7035a183433c849d2485014e77a808b00a5023664481b72b61014e77a80532422031c11082370dd2257c5df8c7d24860232063c40d06920382029c40d06920b84029816e807b006c1aa8003018e239c0d6860d1dbe00f415f8e9d158a2b442748ae90f2239c49528d73177a344c4d2899d040a137479d8c17047d0386673805386ee0e64041401b881a) (ReplayFast.packedGroup 6 0x1cf40038f6522e20d846a940bf80be0ce41f3888322ae1ddc4da84c1119e1f0c1ae860d0192172c2dd40bb82d60142002d615000902be46a8d1f159101b63c8899d177e02bc021806d0fc102de341900e813707ac30e87bc8023003407d8011001a013c033805f01361a441148b01135e2efc4db8e752c6225f486f801e802311a400680fb0166013c02f80172c62598c4c289c10e7e44c463e81f90eda048c0928683202a0a5c45d858d1bf6257c5b78010816b06bc2f440b3801a01fc02f80b30092184c8b9804e8167003402794ad001a013c8d880fb00021f7c02f807f009e01c4775816c8007000c7e940b18006046a00ec003003902be00194e28157000c2a34097800611ea04ac0030f19024600180fe810f000c07b408380063d7203ec003218d01ee001809480eb000cacb406d80065502034c00313fd017e001805e80c7000c5614061800629fa02ec003159d014e0018ae6808f000c570404380062bba020c0030e6900fe0018a92807b000c55a403b8c521ef201cc84f0f7d00ce3c9899d177e26945a6899f00660fac3ce40339802112410c82f7088a3d6a017c6e724be518463e8e7d05e6156cb0981b50ad9006e30e8d06802f000c006805f009e014400b801b0091005e00680fb00a2013c3db89c12362005a00dc3370401005e001805f00e249ec00b8eeb03f2067a00bd14f214a07ba006c07b001900560f781d4801b21640068aa680271e4c4ce8bbf25f6267c60087bf134a39d405f8c1d000a0a5c164891d25f900363c9899f187625e44ce8bbf0085002e31584d0800b1e544ce8c17177e0d641e940038006002c40a8005082e003401780fb0026192c1068a6300760132009c00d0016001401780fb0e7e0054038801300a202b403b815719a2220c8ab80070cfe19f4493897b098e0ab4155807d0142186c06785a0800b0034027800d000a0872005c00b006600bc0018417000a00e40a68123001a31c43eb80fb002e013400d803b83da02b200dc73f0692008400d82211382218c4bc848500a500e6006807f0066000c005841701f619a463e80bb138600e40264033801600bc006800b01f600cc03b80ad1f2e408a019c003082e0d24010822122920ddc1be96d9183212144ad8083026d00866c286e92c920232005c0050006018c040804f0042002c06280ad045e37ec1ec80608043018c0278005010208bc07d8bab00fd002e0018407018900160068005009601c4001873d001603ec017804f066e00848a28e6d10d2455c2cd813909ba136c469897d015a112c39584411202354a010c00d005e013c19b804b0e7a000c02887b7228a21a43bb915712da136c59e88cf09923cd48cf802106ba0f64062402f801a000c20b80c480170034002804b0e7a01c4134800308d200bc005807f0002359c1758b2f01aa270c16088270646411c45f80311731002e006873d00062054005402f801a0014025873d00a200bc03f84b9007900be006800500961cf401f8003009a040c0178393002a024403b805c805f01a40274005801a0104000807f0006001401980fb018a2f74203803b005d00ce0068041000a1c9403f80031ace270c7648b8500660e7c023803b0ba602d486b806f09820cac79986ec806700046d3804c800b1c94006800100fe000c028806d01f6012401980050c1e0cdc9458d491cda2214a6284d7009a24d44aa8bdb09820e7c02386ab01f101b603f87db0e1a0854081804f00120132020c041007f176401f4041801a010400184a701f6013c40a873f00d2002e005864b0cf2298c0ab4069809a040c19b805101ae39b43bb9139000e24d446781b1088a47a48e1835d058a063a02ec679131501060018815096d00360068063015e018c006800300820174001800d00c620ec30684691dc20afc034813900921e5c4cf89a5133a269c61d88e3169a305c4218c65298e16cc33291dd1f56040c0f0406980062e3c41d8ee105c20b7413a841710124a5c10b878b0d6e40c42ef878109160df202ec003001a018c0718b8f10762024024839300ba01b40b4806f039a01a2036c003001a018c77a8b8e80bb000c5c7883b01ba0172031c07b0019005e0df94510422141a006c017001a016200bc087002e000c01b8074802f003400b8793133a2efc0368c7d0cea19a4339899f25f60a2448c8062802f030c00b408d9cfa1cfc2168053832e1cb200bc0170f2626745df83af18fa26745df899f12f230ec02993270dce2a0c97d872b1ae61cb44d582250bf5005e00b800d0f2a26745df8c170119005e00180970726005c0484097801a1e544ce8bbf182e01d4046d023011901d60068795075e01d4029c99f1876467c02940918006105c1a4886303223332046d58f2869005e00b80879766003463e90232b1d005e0068003080e021c1c986c90ad60dac1a48209199a3b8406d8185030602147be80170e7e022e7958160810f00340018087029a048c0488ef501160d443ca899d177e006a045c4cf111616e2043c00d0f2a26745df899f075e490c4f2807501d234fa036c479155d00fe01f800280871cfc6b986e728c239f463e872d1a26080c17982c3076a17ea009c003102a004c531403f838e075a00ac00302521a32008cc7d28c2198c0c6400d801a004401f860d1dbe0afc0218ad1154e1e5c5f28e71133e036406880148087)) (q (ReplayFast.packedGroup 6 0x4a6401c86e900460814668401b81a6039a002c0050066018c08a8793133e26944ce89a9187639d45df8c171082006c01f832101063b0c2ab80590092008402e856f004d0086002803300c6006c01f879313522104034899d133e238c4d28e7501063b0c2ab8115177e0c8461d8059000600f4029878b00aa3fac1ec80af00410156024873b085a10dc21c88030532198c02a8cd0807b00140198793133e30ec4d48841003600fc03189a51cea3b0c0418557169a01a412786e9007a39b437c822508720d0c04b405980c6010c055843d0d8e328c0bf80fd08e900f64d586e70a6600cc0028063064201a400183af1fd605fc063401b806600143c9899d182e269473a899f1876018c00d809900ba15bc233802780d21b9c053847d0531006e00280158f2626745df899f12f230ec0248026800b005401980f70cbe2ae4683861f1936006c3c9899f18021efc1f98223112a269473a8c3b000a1a7c01e8d7b1d86155c730403d8f26267c60087bf07e630ec4d18d12802b0164002803d00921a7c01981150f2a267c4d2899d13522f3c6008e75182e210462e8d070f7e061c03690a5002a2b140d383f31af60c8413281ef1bd2223c0be847503c6342c0d485c2802b000c002803300b2341c01e8795133e30043df869f134a39d45e78c5d00da42940c3899d177e029421e83f3002902961d78a8701a21cfc877406d830e2ae4544881b07e60cc202cc269000a00f4024803300b201b45628a030f22341c4cf89a5133a18ac31692c908ce30ec73a8b13085501b664d87911e52267c4ce8bcf18022efc60b8c1d23ea42941ac806d0f22267460b8bbf06b2267c60090a51e522f3c8fa8c1d000a1a7c00183af01a24bec16483c080b309a4002803d00921a7c0198ab913d62b4402c87931a0e267c4ce8c3b18022efc58981a30f7e464c3f086c70636079429b8893017e1bba036c43d0455001607b806d0066012405280f70f263ca464d899f133a2f3c6008bbf25f631fc0e8866f07e6001207bc003015e1e4c4cf8c3b1e520f64010cf2d01d90036010800c811b0234006405b83ee0032008c01100b503be107800c81db34d400640eb82e60032074c1410019039e0f8800c81c70dac00640e18916003206fc6b7001903760a7800c8133026400640db8ad6003206ccbf700190216042800c81af193400640d584be0032069c6c90019008e008802281a300441fd40cf9a9a0032066d5d90019024e049800c81974eac00640c780220ffa062c0ed0019030e1bb800c817f004411940b786fa0032058c379001902be1a4800c81471024006409d8802003204ac23b0019024611b800c80eb0e4c006405988762ae201ec00d024a048cad1403b801a0e54200804917ee11540a780a302420dfc24b80e703d2062201bc00d1b063344110892716920dfa01ac00d1e52457c6b9400f827e003a004c0090019000e001803c805f1e4c4ce8bbf2262010a013c02f0085004e30f9106800700dc0248027001a00dc024801300061e4c79480af1a0e267c1ec85cb0c1a30ec37386e90982088420580928007003400180370f161c9404c80350f2a172c4cf8c0112f21ef430682ed00321b8c12e823703e6281410f873b1e1500de0098795133e26746008bbf061e01d2013c795133e30043de86190c85004e0068003002600dc25380348027009c0198795134e30dc849899d133e300402c869f002602441134027806600ec0138094807700cc23481230076172c0929436812b1e4c4ce8c171626267c6008a03156e2a04683801b02060cfc6d385c50c3e45041c5844906bd02465df80b703f2033404e8a7480271e544cf8c01179e2adc55586fd2c2a004a032c00d00ca08dc24940598f2a26745df8091012a02c201dc793134e30dc4cf8c01187601648498d070f7e061c05f8aaf221600ea05fc793133a2efc04e80b0816700346c7824500dd00d60248795133e267460b8fa1006902563ca899f013a2b8c04a8e3481632a0465d8a788007000c01ecde70079025e26d836503925072001c0b1000601240598793133e30043de8619012e323455540b1800601240598793133e30043de861f0c3a183461d89a5169a39d4058869f00d607fc6f3801118ca2ac455487470dd200e43fa8022816711a46f380030092006c3c9899f187631946008d070f7e187c01d40b18166000c05880610f32267460b81c1008d02ce3ca899f145e1e544cf800327b20122058c0b3016200f2059c0330166000c0248791133e26746008b1311aa1d4a059c00d00060124004814101221e4c4cf8c010f7a186455c8411159100d601a8aae815f1e4c683899f0c26300455e8c8d155d01b63cb899f180202ba01dc01100720fea019c0370019000e0368227007603ac01d8793133e30ec63280330005027613b8794807700ec34f8793133e30ec9268c65013a000a035c00d0b960bb201dc03b0f2a26745df869328b201aa002c005159102763c9899f1876300401c899d1a0e1efc37383eb0636131c09781ea809f003411d82371b1e046201dcab113c62adc5578793133e26944ce8c3b18022d345df803904323c4c01d82f680230d54006c011001a019c027933d00bd005e39e872d299a3cd415740118022005c25380b2802f0034025804f002e02cc2cd80bf066e39b46c1886922ae25b4118897d013a) (q (ReplayFast.packedGroup 6 0x84002800100a218643de8af7136a26dc4d78ec91cea25f4374876d0e5a080c00f83af16fa11f445840018006002400a8005001a019c000800711064c5c6c182c3130e187c30e82031af6008a000c003002a002400680670b3600141a080010f7a26d44db89af1d9239d445c86e91af625440538011017e22541b340018016004c00480030b36007c000800d015e0014020860d00d6006437180df001e0204392825d01220d4c10f871b106605941528997003a0a741ec84f3019601ba007c00300120054010861d0c3e0d0c1a0800d00ce0ebc0028d7b0642261c4c28f011d9225e41f983fd0dcd000600180150012008403f80010c26239457b93170a32354c1a0803a800b005400180090042005c3a08743000a014430c87bd136a26bc41c8b8511724c5c1a083430036131c0e78031001e028200dc0150006002402886190b3d003e1b388c30055001601080050006004c005800d00ce166c3a0873b001e006c4da89b7135e26ec764888312fa22e442086e9066a0884102801f075e01541a18027004a0afc1168d8f010201ac39281f2804f0054001802100ce015c0ba83f5004e01e4026402781da028c05940258042005400486e70e861d04054802507fa0b4494c867b1289007e001800d007a019a00dc0030042005400480050016004c00680670e861d0439d8c8d0f7a1efc056860d0c3e0f641f980af00d6026c371829703424c1404784e51a2e1c7c80d8092801f000c00a801700121d0c3a0807f0002235430993d911ca26bc57b89350a2a354c45c80f111fe32042e481ab052d00360028013094e00da005c0050f16004a004c049000b000c00a80fb000a02ec00180150042001407d873f0012019c04f80732bae00bc78740098006005401380ad01f61cfc002844700fe172c01c8081001226d44db89af1d9239d44be8bbf13561ba4112801e801300540108003004e03ec00284690f7a1efc30f861d01a20b2c6c29130800b000c00a802101f61cfc01380ad015e0014033809f00e6575c78789c10a6230044bc91930f7e1cb41ec83f5054a09040e188b305ce0f2415740058006005401380ad01f611a4002805100120204005800d045a003c4db89af12fa2efc046400f802a00843de87bf0c5a0342004c003004e02b404e80fb0e7e0014019807f002601d404e80af0012019406d809501220be4093815d2db21b840ad84e3019e016c13340058026000c01380ad013a02bc02080fb019a013400d81030102003411080050026048c09280f5015e027405b80c501c2030c2e580f300d61a247719513001e2582002c003009a1cfc03f8d671e36270c1388004804f005400180fb0e7e4eec81140178de2004e0108003002a004c033804b00f6012401383af0052014430c820115ee1ef41a18341098e26d44db831d104e39d44be88b30e7a254400b402b802a186405a93ce805300a40018013004e02bc033804b0e7a4374040877f01ca07fc048802b136a26dc016897d16cd00ae0018015004201ec024801300ce012c39e90dd0f7a1efc30f861d07e6088c01186e91b06257c0188b87208d00a600180150042004c033804b0e7a437404080350b9601ec02480d7009e03cc15f802b1876300473689a30052225a015c003002a008401380a30026019c025873d21ba020401a869f008225b44c2874700561dac189915d05ca12ec4db403b8686045a01ac015000601ec024801300ce01fc00080e90c263754026402780060054009803500cd004e001804b007e009c0098080804f000c39e920b1a3a01dc4b6845501ba25e47854013807e00dc407826900ea009c00980af013a4bcc34040138006005401f804900961cf405680770182220c0038d83135e25ec15682a900263d9428a8022806f000c024807f006e010c004804c806f0054001804900fe184c0219317009a00ec03b40278006005401f80490efa01d4004804500a2186401b809d004d00de001801500ee030401b89af1b8501163be855301a9010e00a84bf11a900fe001807a807b000c00a8035815a01dc18a40059d9221d4374811f04420012019c003002a02bc02886231ac6575c4db842d09f900be4e189c10c3e220c60083c90686464c0544021800601c200ac00300bd001606480b6800700bc0248021002a017400280610f22267c5e78423134e210c61b89a51cea25e461d899d00d2000c1d780b9010e1b9c6898205098e11f41a183fd05b20f1449082c7108a01143b687750e821d0c2c282990c1e507a00ac021000a0184034801500c61e4c4cf89a5133a30ec73a8c170066012437380a71b4e040c6898367053e1712019c021002a1e4c4ce8bbf008602ac73e4015800a00840308015006600bc2538034805f0054010802e807302bc07180d50c9203aa00ac021002900d672980468067008402980330042001403080690f22344c4d2899d068202f41a18b4d182e208c149403380420124021807d00662f0c031403380420124021807d00a600cc911803e8067000c04e80210092010c03e8123015e01d407180d501620564042814b0115006e09180af013a01d407180d5003603bc0a582128043000c0108005015e00cc0448034806711a43cb899f187631946008003075e341c79480392532061c068402781b25b64058402184d21e4c683899f133a30ec60087bf030e) (ReplayFast.packedGroup 0 0x480150006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475784 : (runProg 6 (evenMask 217) (s2475784,get4 s2475784 0) p2475784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h41 h43 h44 h50 h52 h53 h56 h58 h59 h61 h64 h91 h100 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u114 := (R u50 Z2541 50)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u56 (R u53 (R u50 Z2754 50) 53) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u53 (R u50 Z2493 50) 53) 57)
  have good : Claims4 f s2475784 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3261 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z795 1),Z3936,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1508,Z2320⟩,⟨⟨(R u71 Z302 71),Z3446,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z4031,Z982,Z982⟩,Z1618,(R u43 Z2399 43)⟩,⟨⟨(R u43 Z481 43),Z3633,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u71 Z1144 71),(R u100 Z1842 100),Z2624⟩,⟨⟨(R u6 Z648 6),Z3823,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1333 27),(R u56 Z2019 56),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3316 u120 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z845,Z3957,Z845,Z845⟩,Z1528,Z2340⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3508,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1002,Z4057,Z1002,Z1002⟩,Z1639,Z2437⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3691,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u56 Z1181 56),Z1883,(R u100 Z2681 100)⟩,⟨⟨Z686,Z3860,Z686,Z686⟩,Z1419,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3086⟩⟩,⟨⟨⟨Z141,Z3339,Z141,Z141⟩,⟨(R Z896 u114 114),Z3981,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u27 Z1545 27),Z2361⟩,⟨⟨(R u65 Z409 65),Z3550,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1060 6),Z4099,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,Z2468⟩,⟨⟨Z577,Z3735,Z577,Z577⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1944 70),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R u71 Z723 71),Z3882,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,(R (R u43 (R Z2192 u41 41) 43) u44 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3388,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z937,Z4009,Z937,Z937⟩,(R Z1582 u91 91),Z2381⟩,⟨⟨Z451,Z3593,Z451,Z451⟩,⟨(R u70 Z1102 70),Z4145,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1773 100),(R u121 Z2528 121)⟩,⟨⟨Z616,Z3776,Z616,Z616⟩,(R Z1294 u58 58),(R u7 Z1977 7),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z760,Z3908,Z760,Z760⟩,Z1485,Z2276,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z806 1),Z3941,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1512,(R Z2327 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3467,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z986,Z4037,Z986,Z986⟩,Z1622,Z2411⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3642,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u71 Z1152 71),(R u100 Z1847 100),Z2630⟩,⟨⟨Z656,Z3829,Z656,Z656⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u100 Z2042 100),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3320,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u50 Z854 50),Z3963,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1532,Z2345⟩,⟨⟨(R u1 Z373 1),Z3514,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u53 Z1013 53),Z4077,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u1 Z1653 1),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z560,Z3708,Z560,Z560⟩,Z1194,(R (R Z1904 u69 69) u117 117),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨(R u7 Z695 7),Z3864,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1423 u91 91),Z2150,Z3096⟩⟩,⟨⟨⟨Z188,Z3353,Z188,Z188⟩,⟨Z902,Z3987,Z902,Z902⟩,Z1550,Z2366⟩,⟨⟨Z421,Z3566,Z421,Z421⟩,⟨(R u6 Z1071 6),Z4115,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u50 Z1710 50),Z2473⟩,⟨⟨Z581,Z3746,Z581,Z581⟩,(R u121 Z1249 121),(R u70 Z1950 70),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z730 71),Z3886,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3198⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3410,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z4013,Z951,Z951⟩,Z1587,Z2385⟩,⟨⟨Z460,Z3603,Z460,Z460⟩,⟨(R u7 Z1113 7),Z4157,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1798 u107 107),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u54 54) u58 58)⟩,⟨⟨Z625,Z3783,Z625,Z625⟩,Z1300,(R u71 Z1991 71),(R u56 Z2869 56)⟩,⟨⟨Z771,Z3914,Z771,Z771⟩,Z1490,(R (R Z2297 u41 41) u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3302,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z826 65),Z3945,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1517,Z2331⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3488,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z992,Z4045,Z992,Z992⟩,Z1628,Z2422⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3661,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1158,(R u100 Z1851 100),Z2639⟩,⟨⟨(R u70 Z668 70),Z3835,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u27 Z1348 27) u59 59),(R u121 Z2098 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3325,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u50 Z863 50),Z3973,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1536,Z2353⟩,⟨⟨(R u1 Z385 1),Z3521,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1032,Z4084,Z1032,Z1032⟩,(R u65 Z1675 65),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z565,Z3715,Z565,Z565⟩,(R Z1214 u120 120),(R u6 Z1914 6),(R (R (R u53 Z2724 53) u54 54) u61 61)⟩,⟨⟨(R u7 Z703 7),Z3874,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1430,(R Z2164 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3375,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u27 Z909 27),Z3993,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1562,Z2371⟩,⟨⟨Z431,Z3572,Z431,Z431⟩,⟨(R u70 Z1086 70),Z4122,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,Z2480⟩,⟨⟨Z587,Z3757,Z587,Z587⟩,(R u121 Z1261 121),(R u7 Z1962 7),(R u53 Z2818 53)⟩,⟨⟨Z743,Z3900,Z743,Z743⟩,(R Z1477 u125 125),(R u100 Z2263 100),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3432,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,Z4018,Z963,Z963⟩,(R (R Z1609 u28 28) u64 64),(R u43 Z2389 43)⟩,⟨⟨Z469,Z3615,Z469,Z469⟩,(R u7 Z1122 7),(R u100 Z1831 100),Z2594⟩,⟨⟨(R Z631 u69 69),Z3789,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1307,(R u71 Z1999 71),(R (R u56 (R Z2883 u54 54) 56) u64 64)⟩,⟨⟨Z781,Z3922,Z781,Z781⟩,Z1494,Z2303,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3311 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z834 65),Z3951,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1522,Z2335⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3496,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z998,Z4050,Z998,Z998⟩,Z1635,(R Z2431 u107 107)⟩,⟨⟨Z529,Z3670,Z529,Z529⟩,(R u56 Z1172 56),(R u53 Z1869 53),Z2643⟩,⟨⟨(R u70 Z676 70),Z3841,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,(R Z2112 u107 107),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3331,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z876,Z3977,Z876,Z876⟩,(R u27 Z1540 27),Z2357⟩,⟨⟨(R u65 Z402 65),Z3531,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4091,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u65 Z1682 65),Z2464⟩,⟨⟨Z570,Z3721,Z570,Z570⟩,(R u57 Z1223 57),(R u70 Z1935 70),(R (R (R Z2802 u114 114) u117 117) u120 120)⟩,⟨⟨(R u71 Z714 71),Z3878,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1450 u61 61),(R Z2168 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3382,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z921,Z3999,Z921,Z921⟩,Z1570,Z2377⟩,⟨⟨Z440,Z3578,Z440,Z440⟩,⟨(R u70 Z1095 70),Z4138,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u43 Z1757 43),Z2484⟩,⟨⟨Z599,Z3762,Z599,Z599⟩,Z1277,(R u7 Z1971 7),Z2823⟩,⟨⟨Z751,Z3904,Z751,Z751⟩,Z1481,(R u100 Z2267 100),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3439,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z977 u28 28) u52 52),Z4024,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1614,(R u43 Z2394 43)⟩,⟨⟨Z474,Z3619,Z474,Z474⟩,(R u7 Z1129 7),(R u100 Z1837 100),(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z641 6),Z3803,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1318 u122 122),(R u71 Z2004 71),(R u121 Z2936 121)⟩,⟨⟨Z789,Z3928,Z789,Z789⟩,Z1500,Z2311,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3263 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z798 1),Z3937,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1509,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z303 71),Z3456,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z983,Z4032,Z983,Z983⟩,Z1619,(R u43 Z2401 43)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3635,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u71 Z1146 71),(R u100 Z1844 100),Z2625⟩,⟨⟨(R u6 Z650 6),Z3826,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1334 27),(R u56 Z2025 56),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3317,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z847,Z3958,Z847,Z847⟩,Z1529,Z2341⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3509,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1003,Z4060,Z1003,Z1003⟩,Z1640,Z2439⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3694,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1184,Z1889,Z2682⟩,⟨⟨(R u7 Z688 7),Z3861,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1420,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3087⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3341,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z897 u114 114),Z3982,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u27 Z1546 27),Z2362⟩,⟨⟨(R u65 Z411 65),Z3551,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z4100,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1698,Z2469⟩,⟨⟨Z578,Z3737,Z578,Z578⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1946 70),(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨(R u71 Z726 71),Z3883,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1460,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R (R (R Z3182 u54 54) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3390,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z945 u91 91),Z4010,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1583 u91 91),Z2382⟩,⟨⟨Z453,Z3596,Z453,Z453⟩,⟨(R u70 Z1103 70),Z4146,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1775 100),(R u121 Z2529 121)⟩,⟨⟨Z618,Z3778,Z618,Z618⟩,(R (R Z1295 u28 28) u58 58),(R u7 Z1978 7),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨Z761,Z3911,Z761,Z761⟩,Z1486,Z2278,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3296,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z809 1),Z3942,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1513,(R Z2328 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3469,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z989,Z4039,Z989,Z989⟩,Z1625,Z2412⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3644,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u71 Z1153 71),(R u100 Z1848 100),Z2632⟩,⟨⟨(R u70 Z661 70),Z3830,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u100 Z2048 100),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3321,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z856,Z3964,Z856,Z856⟩,Z1533,Z2346⟩,⟨⟨(R u1 Z376 1),Z3515,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u53 Z1019 53),Z4079,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R (R Z1661 u41 41) u49 49),(R Z2457 u44 44)⟩,⟨⟨Z561,Z3710,Z561,Z561⟩,Z1200,Z1905,(R (R (R u53 (R Z2721 u49 49) 53) u54 54) u61 61)⟩,⟨⟨(R u7 Z697 7),Z3866,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1424 u91 91),Z2154,Z3097⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3357,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z903 27),Z3988,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1552 27),Z2367⟩,⟨⟨Z424,Z3568,Z424,Z424⟩,⟨(R u6 Z1074 6),Z4117,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1715 u36 36),Z2474⟩,⟨⟨Z583,Z3749,Z583,Z583⟩,(R u121 Z1251 121),(R u70 Z1951 70),(R u56 Z2814 56)⟩,⟨⟨(R u71 Z732 71),Z3896,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,(R u100 Z2260 100),Z3199⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3412,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z4014,Z952,Z952⟩,Z1589,Z2386⟩,⟨⟨Z463,Z3610,Z463,Z463⟩,⟨(R u7 Z1116 7),Z4165,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1827 100),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3784,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1301,(R u71 Z1993 71),(R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64)⟩,⟨⟨Z772,Z3917,Z772,Z772⟩,Z1491,(R (R Z2299 u41 41) u61 61),Z3242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3303,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z828 65),Z3946,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1518,Z2332⟩,⟨⟨Z315,Z3489,Z315,Z315⟩,⟨Z994,Z4046,Z994,Z994⟩,Z1629,Z2424⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3663,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1163,Z1852,Z2640⟩,⟨⟨(R u70 Z670 70),Z3837,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,(R u121 Z2100 121),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3326,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z866,Z3974,Z866,Z866⟩,Z1537,Z2354⟩,⟨⟨(R Z391 u41 41),Z3524,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1035,Z4087,Z1035,Z1035⟩,(R u65 Z1676 65),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z566,Z3716,Z566,Z566⟩,(R Z1215 u120 120),(R u6 Z1918 6),(R (R (R u53 (R Z2725 u49 49) 53) u54 54) u61 61)⟩,⟨⟨(R u7 Z704 7),Z3875,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1433,Z2165,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3376,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z911,Z3994,Z911,Z911⟩,Z1563,Z2372⟩,⟨⟨Z433,Z3574,Z433,Z433⟩,⟨(R u70 Z1089 70),Z4132,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1730 100),Z2481⟩,⟨⟨Z590,Z3758,Z590,Z590⟩,(R Z1263 u91 91),(R u7 Z1965 7),(R u53 Z2819 53)⟩,⟨⟨Z745,Z3901,Z745,Z745⟩,(R Z1478 u125 125),(R u100 Z2264 100),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3433,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z973 u28 28) u52 52),Z4019,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R (R Z1610 u28 28) u64 64),Z2390⟩,⟨⟨Z471,Z3616,Z471,Z471⟩,(R u7 Z1124 7),(R u100 Z1832 100),Z2613⟩,⟨⟨(R Z632 u69 69),Z3791,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1309,(R u71 Z2000 71),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z784,Z3923,Z784,Z784⟩,Z1496,Z2304,Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3312 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z835 65),Z3952,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1523,Z2336⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3500,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z999,Z4052,Z999,Z999⟩,Z1636,(R Z2433 u107 107)⟩,⟨⟨(R Z548 u28 28),Z3683,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1174,(R Z1874 u5 5),Z2644⟩,⟨⟨(R u70 Z677 70),Z3854,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,Z2117,Z3083⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3333,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,Z3978,Z882,Z882⟩,(R u27 Z1541 27),Z2358⟩,⟨⟨(R u65 Z403 65),Z3545,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4093,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u65 Z1684 65),Z2465⟩,⟨⟨Z574,Z3722,Z574,Z574⟩,(R u57 Z1225 57),(R u70 Z1938 70),Z2806⟩,⟨⟨(R u71 Z717 71),Z3879,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1451 u61 61),(R Z2169 u122 122),Z3158⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3384,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z4000,Z925,Z925⟩,Z1575,Z2378⟩,⟨⟨Z442,Z3579,Z442,Z442⟩,⟨(R u70 Z1097 70),Z4139,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u43 Z1760 43),Z2485⟩,⟨⟨(R Z601 u5 5),Z3763,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1291 u28 28) u58 58),(R u7 Z1973 7),Z2824⟩,⟨⟨Z752,Z3905,Z752,Z752⟩,Z1482,Z2268,Z3211⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3441,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z978,Z4026,Z978,Z978⟩,Z1615,(R u43 Z2395 43)⟩,⟨⟨(R u27 Z477 27),Z3620,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u7 Z1130 7),(R u100 Z1839 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3805,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1319 u122 122),Z2005,(R u121 Z2937 121)⟩,⟨⟨Z790,Z3933,Z790,Z790⟩,Z1502,Z2313,(R Z3258 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3291,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z800 1),Z3938,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1510,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3463,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z984,Z4034,Z984,Z984⟩,Z1620,Z2406⟩,⟨⟨(R u27 Z486 27),Z3639,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u71 Z1148 71),(R u100 Z1845 100),Z2627⟩,⟨⟨(R u6 Z651 6),Z3827,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1336 27),(R Z2033 u36 36),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3318,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u50 Z849 50),Z3961,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1530,Z2342⟩,⟨⟨Z368,Z3510,Z368,Z368⟩,⟨Z1004,Z4061,Z1004,Z1004⟩,(R u1 Z1644 1),Z2444⟩,⟨⟨Z554,Z3696,Z554,Z554⟩,Z1190,(R (R Z1901 u69 69) u117 117),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z691 7),Z3862,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,(R (R Z2143 u44 44) u58 58),Z3088⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3351,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z898,Z3983,Z898,Z898⟩,(R u27 Z1547 27),Z2363⟩,⟨⟨(R u65 Z412 65),Z3563,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1065 6),Z4101,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u50 Z1699 50),Z2470⟩,⟨⟨Z579,Z3739,Z579,Z579⟩,(R u57 Z1234 57),(R u70 Z1947 70),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z727 71),Z3884,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R (R (R Z3183 u54 54) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3403,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z949 u91 91),Z4011,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1585 u91 91),(R u43 Z2383 43)⟩,⟨⟨Z457,Z3598,Z457,Z457⟩,⟨Z1105,Z4155,Z1105,Z1105⟩,(R u100 Z1778 100),(R (R Z2537 u114 114) u117 117)⟩,⟨⟨Z619,Z3780,Z619,Z619⟩,Z1296,Z1979,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z763,Z3912,Z763,Z763⟩,Z1487,Z2280,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3297,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z821 65),Z3943,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,Z2329⟩,⟨⟨(R u71 Z312 71),Z3470,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z4040,Z990,Z990⟩,Z1626,Z2416⟩,⟨⟨Z501,Z3645,Z501,Z501⟩,(R u71 Z1155 71),(R u100 Z1849 100),Z2636⟩,⟨⟨(R u70 Z664 70),Z3832,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2061 u120 120),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3322,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u50 Z858 50),Z3967,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1534,Z2348⟩,⟨⟨(R u1 Z379 1),Z3517,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u53 Z1022 53),Z4081,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u65 Z1670 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z563,Z3712,Z563,Z563⟩,(R Z1212 u120 120),(R u6 Z1909 6),(R (R (R u53 (R Z2722 u49 49) 53) u54 54) u61 61)⟩,⟨⟨(R u7 Z700 7),Z3868,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1426 u91 91),Z2156,Z3098⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3372,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z905,Z3989,Z905,Z905⟩,(R u27 Z1553 27),Z2368⟩,⟨⟨Z425,Z3569,Z425,Z425⟩,⟨(R Z1079 u54 54),Z4120,(R Z1079 u54 54),(R Z1079 u54 54)⟩,(R u100 Z1720 100),Z2475⟩,⟨⟨Z584,Z3750,Z584,Z584⟩,(R u121 Z1252 121),Z1952,(R u56 Z2815 56)⟩,⟨⟨Z735,Z3897,Z735,Z735⟩,Z1475,Z2261,Z3200⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3415,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z954,Z4015,Z954,Z954⟩,Z1590,(R u43 Z2387 43)⟩,⟨⟨Z466,Z3613,Z466,Z466⟩,⟨(R u7 Z1118 7),Z4166,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1828 100),(R (R (R u50 (R Z2566 u49 49) 50) u54 54) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3786,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1303,(R u71 Z1994 71),(R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64)⟩,⟨⟨Z775,Z3918,Z775,Z775⟩,Z1492,(R (R Z2301 u41 41) u61 61),Z3243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3306,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z830 65),Z3947,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1519,Z2333⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3491,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z995,Z4047,Z995,Z995⟩,Z1633,(R Z2429 u107 107)⟩,⟨⟨Z527,Z3665,Z527,Z527⟩,Z1168,(R u53 Z1860 53),Z2641⟩,⟨⟨(R u70 Z673 70),Z3839,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,(R u121 Z2107 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3327,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z872,Z3975,Z872,Z872⟩,Z1538,Z2355⟩,⟨⟨(R u65 Z396 65),Z3525,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z4088,Z1041,Z1041⟩,(R u65 Z1679 65),Z2462⟩,⟨⟨Z567,Z3718,Z567,Z567⟩,Z1216,(R u6 Z1920 6),(R (R (R Z2800 u114 114) u117 117) u120 120)⟩,⟨⟨(R u7 Z706 7),Z3876,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1439,(R Z2166 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3378,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u27 Z913 27),Z3997,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1564,Z2374⟩,⟨⟨Z434,Z3575,Z434,Z434⟩,⟨(R u70 Z1091 70),Z4134,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1744 u114 114),Z2482⟩,⟨⟨Z592,Z3759,Z592,Z592⟩,Z1269,(R u7 Z1967 7),(R u53 Z2820 53)⟩,⟨⟨Z746,Z3902,Z746,Z746⟩,(R Z1479 u125 125),Z2265,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3434,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z975 u28 28) u52 52),Z4021,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R (R Z1612 u28 28) u64 64),Z2392⟩,⟨⟨Z472,Z3617,Z472,Z472⟩,(R u7 Z1126 7),(R u100 Z1833 100),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z633,Z3792,Z633,Z633⟩,Z1312,(R u71 Z2002 71),(R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64)⟩,⟨⟨Z786,Z3924,Z786,Z786⟩,Z1497,Z2306,Z3247⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3314 u120 120),Z35,Z35⟩,⟨(R u65 Z837 65),Z3953,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1525,Z2337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3501,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1000,Z4054,Z1000,Z1000⟩,Z1637,(R Z2434 u107 107)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3689,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u56 Z1176 56),Z1879,Z2645⟩,⟨⟨(R u70 Z679 70),Z3858,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,Z2135,Z3084⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3335,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z894 u114 114),Z3979,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1543,Z2359⟩,⟨⟨(R u65 Z405 65),Z3546,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4094,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u65 Z1685 65),Z2466⟩,⟨⟨Z575,Z3724,Z575,Z575⟩,(R u57 Z1226 57),(R u70 Z1940 70),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R u71 Z720 71),Z3880,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1455,(R u43 Z2188 43),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3385,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z928,Z4003,Z928,Z928⟩,Z1576,Z2379⟩,⟨⟨Z446,Z3589,Z446,Z446⟩,⟨(R u70 Z1099 70),Z4141,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u43 Z1763 43),Z2486⟩,⟨⟨(R Z602 u5 5),Z3764,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1292 u28 28) u58 58),(R u7 Z1974 7),Z2849⟩,⟨⟨Z755,Z3906,Z755,Z755⟩,Z1483,(R u100 Z2269 100),Z3231⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z4029,Z980,Z980⟩,Z1616,Z2396⟩,⟨⟨(R u43 Z478 43),Z3625,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u71 Z1139 71),(R u100 Z1840 100),Z2621⟩,⟨⟨(R u6 Z644 6),Z3806,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1320 u122 122),Z2011,(R u121 Z2938 121)⟩,⟨⟨Z791,Z3934,Z791,Z791⟩,Z1505,Z2315,(R Z3259 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3293,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z804 1),Z3940,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1511,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z309 71),Z3465,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z985,Z4035,Z985,Z985⟩,Z1621,Z2410⟩,⟨⟨(R u43 Z487 43),Z3641,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u71 Z1150 71),(R u100 Z1846 100),Z2629⟩,⟨⟨(R u6 Z653 6),Z3828,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1339 27),(R u100 Z2038 100),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3319,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u50 Z852 50),Z3962,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1531,Z2343⟩,⟨⟨(R u1 Z370 1),Z3512,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u53 Z1011 53),Z4062,(R u53 Z1011 53),(R u53 Z1011 53)⟩,(R u1 Z1647 1),Z2450⟩,⟨⟨Z557,Z3707,Z557,Z557⟩,Z1191,(R (R Z1902 u69 69) u117 117),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z694 7),Z3863,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1422 u91 91),Z2147,Z3095⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3352,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u27 Z900 27),Z3984,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1549,Z2365⟩,⟨⟨Z417,Z3564,Z417,Z417⟩,⟨(R u6 Z1069 6),Z4114,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u50 Z1701 50),Z2471⟩,⟨⟨Z580,Z3742,Z580,Z580⟩,(R u57 Z1235 57),(R u70 Z1949 70),(R u56 Z2812 56)⟩,⟨⟨(R u71 Z729 71),Z3885,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R Z3184 u54 54) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3408,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z950 u91 91),Z4012,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1586 u91 91),Z2384⟩,⟨⟨Z459,Z3602,Z459,Z459⟩,⟨Z1110,Z4156,Z1110,Z1110⟩,Z1784,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u54 54) u58 58)⟩,⟨⟨Z622,Z3782,Z622,Z622⟩,Z1298,(R u71 Z1988 71),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z769,Z3913,Z769,Z769⟩,Z1488,Z2291,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z824 65),Z3944,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,Z2330⟩,⟨⟨(R u71 Z313 71),Z3472,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z991,Z4042,Z991,Z991⟩,Z1627,Z2418⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3651,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u71 Z1156 71),(R u100 Z1850 100),Z2638⟩,⟨⟨(R u70 Z667 70),Z3833,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u121 Z2096 121),Z3052⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨(R u50 Z860 50),Z3968,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u27 Z1535 27),Z2351⟩,⟨⟨(R u1 Z382 1),Z3519,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1025 u5 5),Z4082,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),(R Z2459 u64 64)⟩,⟨⟨Z564,Z3713,Z564,Z564⟩,(R Z1213 u120 120),(R u6 Z1912 6),(R (R u53 (R Z2723 u49 49) 53) u54 54)⟩,⟨⟨(R u7 Z701 7),Z3873,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,Z2161,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3373,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z907 27),Z3990,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1558,Z2369⟩,⟨⟨Z428,Z3570,Z428,Z428⟩,⟨Z1084,Z4121,Z1084,Z1084⟩,(R u100 Z1721 100),Z2477⟩,⟨⟨Z586,Z3756,Z586,Z586⟩,(R u121 Z1260 121),Z1958,(R u53 Z2817 53)⟩,⟨⟨Z739,Z3898,Z739,Z739⟩,(R Z1476 u125 125),Z2262,Z3204⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3417,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z957,Z4016,Z957,Z957⟩,Z1595,(R u43 Z2388 43)⟩,⟨⟨Z468,Z3614,Z468,Z468⟩,⟨(R u7 Z1120 7),Z4167,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1829 100),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58)⟩,⟨⟨(R Z630 u69 69),Z3787,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1306,(R u71 Z1997 71),(R u56 (R (R Z2882 u52 52) u54 54) 56)⟩,⟨⟨Z777,Z3921,Z777,Z777⟩,Z1493,(R (R Z2302 u41 41) u61 61),Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3309,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z832 65),Z3948,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1520,Z2334⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3495,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z996,Z4049,Z996,Z996⟩,Z1634,(R Z2430 u107 107)⟩,⟨⟨Z528,Z3668,Z528,Z528⟩,(R u56 Z1170 56),(R u53 Z1866 53),Z2642⟩,⟨⟨(R u70 Z674 70),Z3840,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1414,(R u121 Z2109 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3328,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,Z3976,Z873,Z873⟩,(R u27 Z1539 27),Z2356⟩,⟨⟨(R u65 Z399 65),Z3528,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4089,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u65 Z1681 65),Z2463⟩,⟨⟨Z569,Z3719,Z569,Z569⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1923 6),(R (R (R Z2801 u114 114) u117 117) u120 120)⟩,⟨⟨Z709,Z3877,Z709,Z709⟩,Z1445,(R Z2167 u122 122),Z3103⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3380,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u27 Z916 27),Z3998,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1569,Z2376⟩,⟨⟨Z437,Z3577,Z437,Z437⟩,⟨(R u70 Z1093 70),Z4137,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,Z2483⟩,⟨⟨Z596,Z3760,Z596,Z596⟩,Z1274,(R u7 Z1968 7),(R u53 Z2821 53)⟩,⟨⟨Z749,Z3903,Z749,Z749⟩,(R Z1480 u125 125),(R u100 Z2266 100),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3437,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z976 u28 28) u52 52),Z4023,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R (R Z1613 u28 28) u64 64),(R u43 Z2393 43)⟩,⟨⟨Z473,Z3618,Z473,Z473⟩,(R u7 Z1127 7),(R u100 Z1834 100),(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z638 6),Z3801,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1317 u122 122),(R u71 Z2003 71),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z787,Z3927,Z787,Z787⟩,Z1499,Z2309,Z3256⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3315 u120 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z840,Z3954,Z840,Z840⟩,Z1526,Z2339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3505,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1001,Z4055,Z1001,Z1001⟩,Z1638,Z2435⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3690,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u56 Z1178 56),Z1880,Z2646⟩,⟨⟨Z682,Z3859,Z682,Z682⟩,Z1418,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3085⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3337,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z895 u114 114),Z3980,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1544,Z2360⟩,⟨⟨(R u65 Z408 65),Z3547,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z4096,Z1057,Z1057⟩,Z1687,Z2467⟩,⟨⟨Z576,Z3733,Z576,Z576⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1941 70),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨(R u71 Z721 71),Z3881,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3386,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z931,Z4004,Z931,Z931⟩,(R Z1581 u91 91),Z2380⟩,⟨⟨Z450,Z3591,Z450,Z450⟩,⟨(R u70 Z1100 70),Z4144,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1769 u36 36),Z2487⟩,⟨⟨(R Z604 u5 5),Z3775,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1293 u28 28) u58 58),(R u7 Z1976 7),Z2850⟩,⟨⟨Z758,Z3907,Z758,Z758⟩,Z1484,(R Z2272 u107 107),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3445,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,Z4030,Z981,Z981⟩,Z1617,Z2398⟩,⟨⟨(R u27 Z480 27),Z3632,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1142 71),(R u100 Z1841 100),Z2623⟩,⟨⟨(R u6 Z647 6),Z3808,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1321 u122 122),(R u56 Z2014 56),(R u121 Z2942 121)⟩,⟨⟨Z792,Z3935,Z792,Z792⟩,Z1506,Z2317,(R Z3260 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475784 ok2475784)
