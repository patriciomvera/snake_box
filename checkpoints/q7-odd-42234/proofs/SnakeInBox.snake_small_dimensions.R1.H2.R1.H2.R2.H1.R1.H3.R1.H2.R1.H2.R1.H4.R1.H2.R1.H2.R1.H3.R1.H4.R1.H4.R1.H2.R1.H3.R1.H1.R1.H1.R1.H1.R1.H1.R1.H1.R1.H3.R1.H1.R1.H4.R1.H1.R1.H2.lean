import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 1153061708313116862) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 136351522422836) (lf 15235113123) (lf 15235113123)) (lf 139101174472885) (lf 12839492374438441746460)) (node (node (lf 1302673) (lf 3244331) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 16912449648) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235326147) (lf 13060772240729089523746)) (node (node (lf 2080579607) (lf 10201636888) (lf 2080579607) (lf 2080579607)) (lf 8781505959783715651750) (lf 981897982156300482) (lf 61030076801067)) (node (node (lf 4093878293) (lf 11274616849) (lf 4093878293) (lf 4093878293)) (lf 8120639541) (lf 46734747664404) (lf 17114718415))) (node (node (node (lf 73733) (lf 1157563659344150720) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 1786048) (lf 125905692565667) (lf 125905692565667)) (lf 8523341855) (lf 123710025162959)) (node (node (lf 1319057) (lf 3195205) (lf 1319057) (lf 1319057)) (lf 129205167055019) (lf 125908377182403) (lf 59380406698020)) (node (node (lf 31338296188949) (lf 15033475168) (lf 31338296188949) (lf 31338296188949)) (lf 3557187619) (lf 14027432133) (lf 1062978719843958954)) (node (node (lf 6375596059) (lf 15301640209) (lf 6375596059) (lf 6375596059)) (lf 136902151184537) (lf 122610110881991) (lf 16510632114))) (node (node (node (lf 1630343) (lf 3244301) (lf 1630343) (lf 1630343)) (node (lf 11342766243) (lf 139652204838996) (lf 11342766243) (lf 11342766243)) (lf 141300197744829) (lf 9371954918370892693662)) (node (node (lf 12013756563) (lf 3162451) (lf 12013756563) (lf 12013756563)) (lf 11611234469) (lf 14430036163) (lf 16040927459)) (node (node (lf 119309428007061) (lf 10200743943) (lf 119309428007061) (lf 119309428007061)) (lf 33538930286629) (lf 14966989007) (lf 68727060930605)) (node (node (lf 53328528793629) (lf 116558433779736) (lf 53328528793629) (lf 53328528793629)) (lf 103916399648923) (lf 15101272279) (lf 2072701))) (node (node (node (lf 1679505) (lf 3162395) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 125359358771296) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545776) (lf 141302345490593)) (node (node (lf 117108257235091) (lf 3211631) (lf 117108257235091) (lf 117108257235091)) (lf 4228243499) (lf 972891882010476680) (lf 1108013066850189478)) (node (node (lf 120409073885339) (lf 15033171975) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 15101206735) (lf 1135037413527748780)) (node (node (lf 2617548835) (lf 123156577386536) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 9150593986187843240088) (lf 69826438225983)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304359002305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 116560715481146) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 69825498701911)) (node (node (lf 1433735) (lf 3211569) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 139654889193596) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 15369789603)) (node (node (lf 5838725143) (lf 12080685108) (lf 5838725143) (lf 5838725143)) (lf 11215841098488869093392) (lf 5167996997) (lf 486447590205374506)) (node (node (lf 10537361557) (lf 12482723857) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 118761551593620) (lf 62129789829200))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 1572976) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117051) (lf 140202833862815)) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (lf 1053944578930204834) (lf 125908377247941) (lf 128108474425541)) (node (node (lf 252219172996677640) (lf 15704563818) (lf 252219172996677640) (lf 252219172996677640)) (lf 417811) (lf 1695823) (lf 68727060930667)) (node (node (lf 10805829787) (lf 917521) (lf 10805829787) (lf 10805829787)) (lf 1116998273120764056) (lf 122609976533143) (lf 2089207))) (node (node (node (lf 11342651529) (lf 3162383) (lf 11342651529) (lf 11342651529)) (node (lf 1384489) (lf 128657222615126) (lf 1384489) (lf 1384489)) (lf 141300197744817) (lf 53332690051105)) (node (node (lf 46730922074131) (lf 3342685) (lf 46730922074131) (lf 46730922074131)) (lf 12685025453) (lf 13356277897) (lf 16040927431)) (node (node (lf 7969822186296669536392) (lf 12080021511) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270246767524986916) (lf 16040714443) (lf 110016824881924623227781164)) (node (node (lf 10625756950164884652048) (lf 125354526933016) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 102816351084699) (lf 14564384921) (lf 8389361724))) (node (node (node (lf 1417373) (lf 3178785) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 138553498501216) (lf 128104984289447) (lf 128104984289447)) (lf 9445602263833815416992) (lf 1153045214564909264)) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (lf 7449600047) (lf 1044953874766004360) (lf 1908965)) (node (node (lf 120409073868947) (lf 15704342535) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 5704933443) (lf 62129856929839)) (node (node (lf 2886000675) (lf 136350717116456) (lf 2886000675) (lf 2886000675)) (lf 11658900734476825231388) (lf 122060489179290) (lf 69826371108926)))) (node (node (node (node (lf 1204359) (lf 141304224751841) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 125356808634426) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808193998979228) (lf 69825364418639)) (node (node (lf 1695919) (lf 3244349) (lf 1695919) (lf 1695919)) (lf 10994736881380318609451) (lf 55531042086981) (lf 15772442819)) (node (node (lf 118208171548823) (lf 1572997) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783081) (lf 6241787981) (lf 130307900334283)) (node (node (lf 12684861589) (lf 14227767313) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 118761551593620) (lf 62129655382064))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 117661971955796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866527) (lf 140202699612367)) (node (node (lf 5570224147) (lf 3342663) (lf 5570224147) (lf 5570224147)) (lf 7315234859) (lf 1468216364241534982) (lf 130307766132901)) (node (node (lf 119307280507029) (lf 16644087928) (lf 119307280507029) (lf 119307280507029)) (lf 12148170915) (lf 7449747535) (lf 59930565189709)) (node (node (lf 10671579287) (lf 16912449553) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 1108007568621101206) (lf 141303956300009))) (node (node (node (lf 630801) (lf 3293455) (lf 630801) (lf 630801)) (node (lf 26940786647049) (lf 139652339056726) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728441) (lf 436900847076114464)) (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (lf 15906349229) (lf 15637995657) (lf 16040878279)) (node (node (lf 10404224882845128286226) (lf 1572871) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524872212) (lf 8781650092566125297862) (lf 139104127639757)) (node (node (lf 106113677893785) (lf 138548666662936) (lf 106113677893785) (lf 106113677893785)) (lf 846779546229620890) (lf 123709622493337) (lf 141304224653501))) (node (node (node (lf 253969) (lf 3227941) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 136354743648356) (lf 128104984289445) (lf 128104984289445)) (lf 5570601027) (lf 9445746397715736690848)) (node (node (lf 6641530511650192507012) (lf 1105925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819243183) (lf 129206509478091) (lf 1908905)) (node (node (lf 981886983818403986) (lf 16643981319) (lf 981886983818403986) (lf 981886983818403986)) (lf 34088618967078) (lf 12470386349580669698066) (lf 69826438324271)) (node (node (lf 3615787041520735256611) (lf 12886376500) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139101174472891) (lf 68725987057749) (lf 141304358953151)))) (node (node (node (node (lf 1597587) (lf 1157564759124410592) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 138550948364346) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341883) (lf 123710025195735)) (node (node (lf 270353) (lf 3211583) (lf 270353) (lf 270353)) (lf 129204227498147) (lf 14295802051) (lf 59930162520101)) (node (node (lf 963857191877664902) (lf 14362386518) (lf 963857191877664902) (lf 963857191877664902)) (lf 864788446778294416) (lf 7315628109) (lf 131407411765419)) (node (node (lf 4228128799) (lf 1785873) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 51682885648454) (lf 6577340466))) (node (node (node (lf 581639) (lf 3211529) (lf 581639) (lf 581639)) (node (lf 2751782947) (lf 128657088397396) (lf 2751782947) (lf 2751782947)) (lf 1144019871287591070) (lf 9371954918371161194702)) (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (lf 4094009381) (lf 14430101703) (lf 1062977070778040484)) (node (node (lf 119309428007063) (lf 17046741118) (lf 119309428007063) (lf 119309428007063)) (lf 837768498751226002) (lf 7449731143) (lf 68727060930661)) (node (node (lf 14966579351) (lf 92369177608216) (lf 14966579351) (lf 14966579351)) (lf 270248416591036442) (lf 123709622509781) (lf 1153058410315186360))) (node (node (node (lf 630829) (lf 3227925) (lf 630829) (lf 630829)) (node (lf 252227970163589128) (lf 1785968) (lf 252227970163589128) (lf 252227970163589128)) (lf 141300197695665) (lf 141302345490649)) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719399) (lf 14564237449) (lf 16577519783)) (node (node (lf 102815008792731) (lf 14362001415) (lf 102815008792731) (lf 102815008792731)) (lf 103915996995733) (lf 12396644407632502292496) (lf 1135037413930598604)) (node (node (lf 7084274890716363292816) (lf 12886278184) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504349) (lf 16711950553) (lf 140754468831420))) (node (node (node (lf 647175) (lf 3227943) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 136355146301546) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 6778806339)) (node (node (lf 7822230220957885309060) (lf 1187845) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040452267) (lf 120410416439491) (lf 16712016041)) (node (node (lf 6241361947) (lf 17046683655) (lf 6241361947) (lf 6241361947)) (lf 34088216215574) (lf 46734814781461) (lf 16040943823)) (node (node (lf 15235063971) (lf 123157382692916) (lf 15235063971) (lf 15235063971)) (lf 139100906021037) (lf 68725718556749) (lf 140203773386943))))) (node (node (node (node (node (lf 286739) (lf 1148553160883421374) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 138550545711156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472877) (lf 12839492372788570325020)) (node (node (lf 1433745) (lf 3260715) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 17046683760) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 1876195)) (node (node (lf 47830836387863) (lf 11274616837) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 1053955576194228418) (lf 495455339820105802)) (node (node (lf 6241361941) (lf 11275477032) (lf 6241361941) (lf 6241361941)) (lf 3825541145) (lf 50583239688212) (lf 17114718383))) (node (node (node (lf 172037) (lf 3162371) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 15033958496) (lf 125906229436579) (lf 125906229436579)) (lf 11732696719070832476190) (lf 140202833862871)) (node (node (lf 1450129) (lf 3227973) (lf 1450129) (lf 1450129)) (lf 129205167022243) (lf 14295867589) (lf 55531914428452)) (node (node (lf 252219172996694036) (lf 15301640197) (lf 252219172996694036) (lf 252219172996694036)) (lf 3557187603) (lf 15906513101) (lf 1071985919098699946)) (node (node (lf 4228112407) (lf 15302008932) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 135804653084887) (lf 17114800375))) (node (node (node (lf 1122313) (lf 3260685) (lf 1122313) (lf 1122313)) (node (lf 11745435815) (lf 14631485526) (lf 11745435815) (lf 11745435815)) (lf 106115691389089) (lf 9371950412022486253726)) (node (node (lf 801725406134829203) (lf 3178845) (lf 801725406134829203) (lf 801725406134829203)) (lf 12684992683) (lf 14430101703) (lf 15638225095)) (node (node (lf 6789122479188201341064) (lf 10201653272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286613) (lf 16040730831) (lf 68726792429645)) (node (node (lf 53328528793625) (lf 117657945423896) (lf 53328528793625) (lf 53328528793625)) (lf 103916399583387) (lf 136904298930391) (lf 68726792364093))) (node (node (node (lf 1286277) (lf 3195163) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 128657893703776) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545760) (lf 141302345441489)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (lf 7449468971) (lf 1044949476048404616) (lf 1108016365787725990)) (node (node (lf 102815008776339) (lf 15033491552) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 15101206733) (lf 1957999)) (node (node (lf 2885984291) (lf 125355600674856) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 122610245001371) (lf 8523726942)))) (node (node (node (node (lf 1204357) (lf 141304358969569) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 117660227125306) (lf 55528357404707) (lf 55528357404707)) (lf 7084401006900703232156) (lf 53332690001951)) (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (lf 58827831861283) (lf 46734412128323) (lf 1925347)) (node (node (lf 84023517438318590189256710) (lf 12482723845) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11216124826914795126800) (lf 6241755211) (lf 495454789460115498)) (node (node (lf 12684861595) (lf 12483436602) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 14497259668) (lf 62129789829168))) (node (node (node (lf 1220741) (lf 3227907) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 16644571256) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117039) (lf 122610245099727)) (node (node (lf 1812111379) (lf 3162439) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 8412670172895966150788) (lf 128108474425509)) (node (node (lf 88520954929301) (lf 917509) (lf 88520954929301) (lf 88520954929301)) (lf 3959840803) (lf 5436465227) (lf 62129722712141)) (node (node (lf 10805829783) (lf 1187952) (lf 10805829783) (lf 10805829783)) (lf 1116994424494424216) (lf 135804116066455) (lf 17114783959))) (node (node (node (lf 6198790635083801870468) (lf 3211535) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 14362214486) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744801) (lf 53332689952801)) (node (node (lf 46731190509587) (lf 3162463) (lf 46731190509587) (lf 46731190509587)) (lf 15906250925) (lf 14027382921) (lf 16040927399)) (node (node (lf 7969822190145161576584) (lf 12080701492) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524986900) (lf 14966972615) (lf 139104127639781)) (node (node (lf 106113677910173) (lf 128653061865496) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844221098) (lf 136903762043033) (lf 68726725247036))) (node (node (node (lf 1679517) (lf 3211553) (lf 1679517) (lf 1679517)) (node (lf 101716168335497) (lf 139653010145376) (lf 101716168335497) (lf 101716168335497)) (lf 1597507) (lf 1013431976446263456)) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (lf 4058562945784431853606) (lf 1663051) (lf 15638241449)) (node (node (lf 837756402579759250) (lf 15704580202) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228325399) (lf 5704933395) (lf 69826572574799)) (node (node (lf 3422871587) (lf 138549740404776) (lf 3422871587) (lf 3422871587)) (lf 106115557187765) (lf 14698496154) (lf 69826371108926)))) (node (node (node (node (lf 1335431) (lf 141304224751809) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 128655343566906) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 69825364418591)) (node (node (lf 927837191354318982) (lf 3277117) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 11953868503918561476612) (lf 15772442787)) (node (node (lf 118208171532435) (lf 14227767301) (lf 118208171532435) (lf 118208171532435)) (lf 106114751766697) (lf 7315529805) (lf 130307900137643)) (node (node (lf 846764701413228692) (lf 14228267092) (lf 846764701413228692) (lf 846764701413228692)) (lf 106115288703129) (lf 1761367) (lf 811091))) (node (node (node (lf 73735) (lf 3326211) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 14631469140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 864796144299262110) (lf 140202699612319)) (node (node (lf 5570256915) (lf 3162443) (lf 5570256915) (lf 5570256915)) (lf 3288703013) (lf 13893165251) (lf 128108474179749)) (node (node (lf 88520954929289) (lf 16912449541) (lf 88520954929289) (lf 88520954929289)) (lf 12148170899) (lf 5302214727) (lf 59930565189677)) (node (node (lf 12819095707) (lf 16912621692) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 1108004270018969750) (lf 141303956185273))) (node (node (node (lf 237573) (lf 3326223) (lf 237573) (lf 237573)) (node (lf 2066251531580122365960) (lf 15034171488) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115557105825) (lf 53332622835744)) (node (node (lf 46732801155093) (lf 3195235) (lf 46732801155093) (lf 46732801155093)) (lf 8707709976289488486564) (lf 15638077637) (lf 15235342503)) (node (node (lf 1270031589472165906) (lf 1572999) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103916265447603) (lf 1712209) (lf 139104127639725)) (node (node (lf 123705863938201) (lf 139648178307096) (lf 123705863938201) (lf 123705863938201)) (lf 855786745484361882) (lf 16711885013) (lf 17181941996))) (node (node (node (lf 385041) (lf 3309861) (lf 385041) (lf 385041)) (node (lf 101716168319113) (lf 138553766936676) (lf 101716168319113) (lf 101716168319113)) (lf 6644342851) (lf 1153045214162190496)) (node (node (lf 7822122132367603810436) (lf 1089543) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040468655) (lf 120410282221763) (lf 16712016101)) (node (node (lf 1286173) (lf 16644104312) (lf 1286173) (lf 1286173)) (lf 34088618967062) (lf 1744981) (lf 13503521126143666798638)) (node (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 53332555767837) (lf 141304358887647)))) (node (node (node (node (lf 1597603) (lf 1157564759124410560) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 139650460008506) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 123710025195727)) (node (node (lf 401425) (lf 3309887) (lf 401425) (lf 401425)) (lf 129205167038635) (lf 15369543875) (lf 55531981545509)) (node (node (lf 963857191810515078) (lf 1785861) (lf 963857191810515078) (lf 963857191810515078)) (lf 1466419) (lf 14027432139) (lf 1071986469458690250)) (node (node (lf 6375612447) (lf 1786001) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 51682885648406) (lf 2023651))) (node (node (node (lf 1122439) (lf 3227913) (lf 1122439) (lf 1122439)) (node (lf 3154452519) (lf 14227996756) (lf 3154452519) (lf 3154452519)) (lf 1144019321196232862) (lf 8265145767599913156766)) (node (node (lf 12013707411) (lf 3178833) (lf 12013707411) (lf 12013707411)) (lf 7315234853) (lf 1695943) (lf 1044961022799544484)) (node (node (lf 88520954912905) (lf 1187847) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 7449862223) (lf 62129722662989)) (node (node (lf 14966841503) (lf 98966247473176) (lf 14966841503) (lf 14966841503)) (lf 279255615845777434) (lf 14564384981) (lf 1153058410315055288))) (node (node (node (lf 9887797121271134814212) (lf 3277077) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 252227970163572744) (lf 16644784248) (lf 252227970163572744) (lf 252227970163572744)) (lf 141300197695649) (lf 123710025179297)) (node (node (lf 83418980840616371454885892) (lf 3309933) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228259887) (lf 15637979273) (lf 1108016365787955398)) (node (node (lf 120407194837147) (lf 14362402902) (lf 120407194837147) (lf 120407194837147)) (lf 99517816152213) (lf 12396716465226540220432) (lf 1135037413930598572)) (node (node (lf 8264866511433774596240) (lf 116559507521576) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860085) (lf 15101272217) (lf 16980476092))) (node (node (node (lf 385055) (lf 3309863) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 138554169589866) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570650179) (lf 6778806307)) (node (node (lf 1237015) (lf 1089553) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 129206509461699) (lf 1925227)) (node (node (lf 2214830101) (lf 17046757502) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 51132995510293) (lf 16040943791)) (node (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 68725718556701) (lf 1153061708850118878))))) (node (node (node (node (node (lf 548883) (lf 141304359002361) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 1826911)) (node (node (lf 1695889) (lf 3309867) (lf 1695889) (lf 1695889)) (node (lf 32438613270563) (lf 138555109113976) (lf 32438613270563) (lf 32438613270563)) (lf 15235375299) (lf 15772459235)) (node (node (lf 5838675991) (lf 11275378728) (lf 5838675991) (lf 5838675991)) (lf 62125695688745) (lf 1053962173398221003) (lf 495455339820105770)) (node (node (lf 6241624093) (lf 12080021521) (lf 6241624093) (lf 6241624093)) (lf 8120639529) (lf 119311307415701) (lf 1144045712696787118))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 15302393956) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 123710025162911)) (node (node (lf 1712273) (lf 3260741) (lf 1712273) (lf 1712273)) (lf 837765199746654370) (lf 15369609413) (lf 486444291670442020)) (node (node (lf 252215324504653832) (lf 15301910628) (lf 252215324504653832) (lf 252215324504653832)) (lf 483379) (lf 15906480325) (lf 1941613)) (node (node (lf 6375596055) (lf 15704342545) (lf 6375596055) (lf 6375596055)) (lf 864792845361676440) (lf 135804250415303) (lf 2040055))) (node (node (node (lf 9739988966106397196292) (lf 3293453) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745419427) (lf 123159664394326) (lf 11745419427) (lf 11745419427)) (lf 141300197744825) (lf 1843297)) (node (node (lf 1220629) (lf 3195229) (lf 1220629) (lf 1220629)) (lf 15906218155) (lf 14564253893) (lf 15638225063)) (node (node (lf 7969714099905612644488) (lf 11274616839) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638464533) (lf 13893198023) (lf 68726792429613)) (node (node (lf 53328528777241) (lf 14630977560) (lf 53328528777241) (lf 53328528777241)) (lf 105015911276699) (lf 123709622509721) (lf 8389492828))) (node (node (node (lf 1417349) (lf 3244315) (lf 1417349) (lf 1417349)) (node (lf 101716705222823) (lf 15033303136) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595480224) (lf 141302345441441)) (node (node (lf 117108525670547) (lf 3309935) (lf 117108525670547) (lf 117108525670547)) (lf 4228243495) (lf 1044953874094915720) (lf 1108016365385072806)) (node (node (lf 120407194820755) (lf 15301640199) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 1008921229322190992) (lf 69826572574827)) (node (node (lf 3422855203) (lf 128654135607336) (lf 3422855203) (lf 3422855203)) (lf 11658617006051033448476) (lf 14899962058) (lf 8523726910)))) (node (node (node (node (lf 1335429) (lf 141304358969537) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 14631256122) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401632412) (lf 69825498701903)) (node (node (lf 1433759) (lf 3178813) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 55530505150531) (lf 1859779)) (node (node (lf 87421443301523) (lf 12483338298) (lf 87421443301523) (lf 87421443301523)) (lf 11216124826914660876304) (lf 7315497035) (lf 131407546245323)) (node (node (lf 10805813397) (lf 1572881) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 118761551593620) (lf 508967238280806448))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 16913006716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117023) (lf 140202699612375)) (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (lf 3020251173) (lf 1630279) (lf 130307497681061)) (node (node (lf 84122774184073) (lf 1089648) (lf 84122774184073) (lf 84122774184073)) (lf 3959840787) (lf 5436465223) (lf 62129722712109)) (node (node (lf 12819112095) (lf 16643981329) (lf 12819112095) (lf 12819112095)) (lf 1116998273120665752) (lf 1108007568621101254) (lf 2023639))) (node (node (node (lf 237585) (lf 3244303) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 136353804124246) (lf 22542605918217) (lf 22542605918217)) (lf 106115557171377) (lf 53332622934096)) (node (node (lf 46732801122323) (lf 3211615) (lf 46732801122323) (lf 46732801122323)) (lf 12684992677) (lf 15638143175) (lf 16577798343)) (node (node (lf 7969822190145161560200) (lf 12482723847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 252230719546621972) (lf 16040714439) (lf 130307900350669)) (node (node (lf 106113677910169) (lf 10201464856) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844221082) (lf 15101272277) (lf 68726725247036))) (node (node (node (lf 1679533) (lf 3277089) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 128658162139236) (lf 128105521160359) (lf 128105521160359)) (lf 4765294659) (lf 1153045214564909216)) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (lf 11879702699) (lf 1486230763086635074) (lf 2040041)) (node (node (lf 981871590655615122) (lf 917511) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228276247) (lf 5839151171) (lf 69826572574767)) (node (node (lf 6644097059) (lf 139649252048936) (lf 6644097059) (lf 6644097059)) (lf 106115557187757) (lf 122060489179290) (lf 141304358953199)))) (node (node (node (node (lf 1597575) (lf 141304224555201) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 12483166266) (lf 55528894341157) (lf 55528894341157)) (lf 4228341807) (lf 12913153249393488019486)) (node (node (lf 1187857) (lf 3309885) (lf 1187857) (lf 1187857)) (lf 129204361732267) (lf 11953940561512599404548) (lf 1876069)) (node (node (lf 711652314142883974) (lf 14228168788) (lf 711652314142883974) (lf 711652314142883974)) (lf 797232803100295312) (lf 6241755205) (lf 131407411962059)) (node (node (lf 1302559) (lf 14362001425) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 52232641470487) (lf 811059))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 123159530176596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1144019871287689390) (lf 140202699579599)) (node (node (lf 3025491222364862709779) (lf 3195211) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094042157) (lf 14430036163) (lf 130307497435301)) (node (node (lf 119307817394327) (lf 16912523388) (lf 119307817394327) (lf 119307817394327)) (lf 12550824099) (lf 6375989323) (lf 68726792478797)) (node (node (lf 14966579355) (lf 17046683665) (lf 14966579355) (lf 14966579355)) (lf 279256166205636650) (lf 9076798002144061472918) (lf 141303956054201))) (node (node (node (lf 368669) (lf 3178773) (lf 368669) (lf 368669)) (node (lf 252227970163589156) (lf 15302606948) (lf 252227970163589156) (lf 252227970163589156)) (lf 141300197728433) (lf 53332488618016)) (node (node (lf 46732801187861) (lf 3228003) (lf 46732801187861) (lf 46732801187861)) (lf 1433647) (lf 14027366537) (lf 16577847495)) (node (node (lf 1270046982769180699) (lf 14227767303) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 101716973740197) (lf 62128917192783) (lf 139104127590605)) (node (node (lf 123708011454621) (lf 98967321215016) (lf 123708011454621) (lf 123708011454621)) (lf 1548349) (lf 14564368537) (lf 140754468831420))) (node (node (node (lf 647185) (lf 3162407) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 139653278580836) (lf 128105521160357) (lf 128105521160357)) (lf 5033746499) (lf 1859683)) (node (node (lf 7822230218758660702340) (lf 1106053) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11745452199) (lf 129206375243971) (lf 136904835899561)) (node (node (lf 1946378261) (lf 16912449543) (lf 1946378261) (lf 1946378261)) (lf 30789681332246) (lf 51132995625029) (lf 13503584176538449985582)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 68725987057741) (lf 141304358887615)))) (node (node (node (node (lf 873787397950718084) (lf 1157564759124213952) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 14228652116) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 140202833862875)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (lf 102816082649251) (lf 117111747289283) (lf 59930162274341)) (node (node (lf 1253401) (lf 1785989) (lf 1253401) (lf 1253401)) (lf 434227) (lf 13758980293) (lf 1071986469458690218)) (node (node (lf 2080595991) (lf 15033171985) (lf 2080595991) (lf 2080595991)) (lf 106115288604825) (lf 47834259308566) (lf 2023603))) (node (node (node (lf 1237127) (lf 3178765) (lf 1237127) (lf 1237127)) (node (lf 10846892702916925472774) (lf 136353669906516) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 106115691421881) (lf 9371954918371161194654)) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (lf 7315365933) (lf 1761479) (lf 1062975421309026468)) (node (node (lf 101715631349909) (lf 1105937) (lf 101715631349909) (lf 101715631349909)) (lf 33538661834789) (lf 14027448523) (lf 62129722662957)) (node (node (lf 8191210140627843104918) (lf 102264782405656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 136903762043093) (lf 1121531562716496056))) (node (node (node (lf 1286289) (lf 3211543) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 16913219708) (lf 97318121824421) (lf 97318121824421)) (lf 141300197630113) (lf 141302345490641)) (node (node (lf 86321931657363) (lf 3342701) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 15638077577) (lf 1108016365787955366)) (node (node (lf 102814874558611) (lf 1785863) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447573) (lf 14027448525) (lf 1067481769849749676)) (node (node (lf 8265006124671624773776) (lf 117659019165736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860077) (lf 136904298930329) (lf 140754468831420))) (node (node (node (lf 647199) (lf 3162411) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 139653681234026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 7181459523)) (node (node (lf 1677910035) (lf 1187973) (lf 1677910035) (lf 1677910035)) (lf 16040452263) (lf 129207314800843) (lf 61030211084331)) (node (node (lf 4093911069) (lf 10200743953) (lf 4093911069) (lf 4093911069)) (lf 3825639465) (lf 50583239802948) (lf 140203773485263)) (node (node (lf 12013854883) (lf 128654940913716) (lf 12013854883) (lf 12013854883)) (lf 106115557138605) (lf 12839366271999003951132) (lf 1153061708850118846))))) (node (node (node (node (node (lf 548899) (lf 141304359002337) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 12886425658) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 53332690001999)) (node (node (lf 1302663) (lf 3178801) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 139654620758136) (lf 58827831877675) (lf 58827831877675)) (lf 1017924579749298371) (lf 15369789635)) (node (node (lf 5838659603) (lf 12080021509) (lf 5838659603) (lf 5838659603)) (lf 62125695672361) (lf 1679437) (lf 495455339819909162)) (node (node (lf 10805813403) (lf 12080783412) (lf 10805813403) (lf 10805813403)) (lf 8120639513) (lf 14497259716) (lf 62129856946257))) (node (node (node (lf 565253) (lf 3195139) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 15705047146) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 140202833862863)) (node (node (lf 1204243) (lf 3293509) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 15369674949) (lf 59380406452260)) (node (node (lf 252219172996694024) (lf 15704342533) (lf 252219172996694024) (lf 252219172996694024)) (lf 417827) (lf 1062963875027697860) (lf 62129722712165)) (node (node (lf 6375858207) (lf 15704662122) (lf 6375858207) (lf 6375858207)) (lf 1116998273120764072) (lf 135804653068487) (lf 16712130775))) (node (node (node (lf 9740061023700435124228) (lf 3326221) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 783718705347707014) (lf 125358687682646) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691323553) (lf 53332690051153)) (node (node (lf 29138736029715) (lf 3277149) (lf 29138736029715) (lf 29138736029715)) (lf 11879686309) (lf 15637995717) (lf 16577847529)) (node (node (lf 7969822190145161576596) (lf 11275395112) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661720085) (lf 14966972619) (lf 110016382146554406048989228)) (node (node (lf 10625473221738958618640) (lf 123155503644696) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911211163) (lf 16711885015) (lf 8389492796))) (node (node (node (lf 1679493) (lf 3277083) (lf 1679493) (lf 1679493)) (node (lf 97318121824393) (lf 136354475212896) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933327044768) (lf 141302345375905)) (node (node (lf 117110136283283) (lf 3342703) (lf 117110136283283) (lf 117110136283283)) (lf 7449468967) (lf 1044953874766020744) (lf 16712016101)) (node (node (lf 120409073901723) (lf 15301927012) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 5839167571) (lf 62129856929871)) (node (node (lf 6644080675) (lf 11275206696) (lf 6644080675) (lf 6644080675)) (lf 11658900734477227884572) (lf 14899962010) (lf 8523595838)))) (node (node (node (node (lf 1597573) (lf 141304358772929) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 123157785346106) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 69825498701855)) (node (node (lf 1695903) (lf 3195197) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 55531042021443) (lf 1859747)) (node (node (lf 118207768879251) (lf 1572869) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783085) (lf 5436448837) (lf 131407546245291)) (node (node (lf 12684894365) (lf 1573009) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 14295793812) (lf 62129789599792))) (node (node (node (lf 1613957) (lf 3260675) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 17047224446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866543) (lf 122610245099679)) (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (lf 4094009387) (lf 47834057990211) (lf 130307766132933)) (node (node (lf 101715094462613) (lf 16643981317) (lf 101715094462613) (lf 101715094462613)) (lf 12550840499) (lf 6376005711) (lf 68726792478821)) (node (node (lf 14966595743) (lf 16644186232) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 999917878962077846) (lf 2039929))) (node (node (node (lf 368657) (lf 3260687) (lf 368657) (lf 368657)) (node (lf 26940786663433) (lf 138552827412566) (lf 26940786663433) (lf 26940786663433)) (lf 106115557171361) (lf 53332622934048)) (node (node (lf 29139004497941) (lf 3277151) (lf 29139004497941) (lf 29139004497941)) (lf 15906218149) (lf 14564253833) (lf 16577798311)) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (lf 270245118056103956) (lf 16040845519) (lf 130307900350637)) (node (node (lf 123708011454623) (lf 136349643374616) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844155546) (lf 136904298930389) (lf 68726725247036))) (node (node (node (lf 918828892453732484) (lf 3178789) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121808009) (lf 15301738596) (lf 97318121808009) (lf 97318121808009)) (lf 5033730115) (lf 1153045214564843680)) (node (node (lf 117110136348821) (lf 57349) (lf 117110136348821) (lf 117110136348821)) (lf 11879702695) (lf 120410416455883) (lf 16712016041)) (node (node (lf 981886983952629915) (lf 1106032) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228177943) (lf 5839151123) (lf 69826438324303)) (node (node (lf 6644129827) (lf 102266661453876) (lf 6644129827) (lf 6644129827)) (lf 106115557187741) (lf 53332555767885) (lf 141304358953183)))) (node (node (node (node (lf 1335443) (lf 141303956119745) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 136351925076026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341791) (lf 12913288357382309134366)) (node (node (lf 139273) (lf 3162431) (lf 139273) (lf 139273)) (lf 102815948431523) (lf 13758931139) (lf 59930162520133)) (node (node (lf 963853893275631750) (lf 14362001413) (lf 963853893275631750) (lf 963853893275631750)) (lf 864788446912512144) (lf 7315497029) (lf 131407411962027)) (node (node (lf 2214846487) (lf 14362484822) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 47834326425623) (lf 679987))) (node (node (node (lf 319495) (lf 3178761) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 125358553464916) (lf 1368103) (lf 1368103)) (lf 1144019871287689374) (lf 140202699579551)) (node (node (lf 10134659219) (lf 3293515) (lf 10134659219) (lf 10134659219)) (lf 7315267629) (lf 1630403) (lf 1062977070778040516)) (node (node (lf 101715094462601) (lf 17046683653) (lf 101715094462601) (lf 101715094462601)) (lf 12550824083) (lf 6375989319) (lf 68726792478765)) (node (node (lf 12819095703) (lf 17046839422) (lf 12819095703) (lf 12819095703)) (lf 279256166205636634) (lf 1108007568553853078) (lf 1153058410315186392))) (node (node (node (lf 630813) (lf 3195157) (lf 630813) (lf 630813)) (node (lf 252224121671548936) (lf 15705260138) (lf 252224121671548936) (lf 252224121671548936)) (lf 141300197728417) (lf 123710025179345)) (node (node (lf 83417800140907063963435012) (lf 3309923) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719403) (lf 15638143173) (lf 16577847463)) (node (node (lf 87421711769747) (lf 14228185172) (lf 87421711769747) (lf 87421711769747)) (lf 101716973740181) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 123708011454617) (lf 102265856147496) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504365) (lf 136903762026649) (lf 17181941948))) (node (node (node (lf 385031) (lf 3211559) (lf 385031) (lf 385031)) (node (lf 6789194545579406164104) (lf 15704391786) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 7181475939)) (node (node (lf 7822230220957683957892) (lf 139269) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226795) (lf 129207314784459) (lf 15638241449)) (node (node (lf 4093878299) (lf 16912539772) (lf 4093878299) (lf 4093878299)) (lf 34088618868758) (lf 51132995624981) (lf 17114718443)) (node (node (lf 12013838499) (lf 14631206964) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 68725987057693) (lf 141304358756543)))) (node (node (node (node (lf 1089541) (lf 1157564758855778496) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 14362869846) (lf 99517413499043) (lf 99517413499043)) (lf 8523341871) (lf 123710025195679)) (node (node (lf 1187977) (lf 3178821) (lf 1187977) (lf 1187977)) (lf 129204361715875) (lf 125907840311491) (lf 59380406698052)) (node (node (lf 18143619768341) (lf 15033171973) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 4228112411) (lf 15033573472) (lf 4228112411) (lf 4228112411)) (lf 136902151184553) (lf 51682885550102) (lf 1859763))) (node (node (node (lf 1368199) (lf 3195149) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 138552693194836) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421857) (lf 9371954918371161129118)) (node (node (lf 12013723795) (lf 3342673) (lf 12013723795) (lf 12013723795)) (lf 11879686315) (lf 13893165251) (lf 1062977070777794724)) (node (node (lf 119307280490633) (lf 1187975) (lf 119307280490633) (lf 119307280490633)) (lf 29140480991253) (lf 14027448519) (lf 68727060930637)) (node (node (lf 1318945) (lf 12886147096) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 119311441764505) (lf 1153058409375531192))) (node (node (node (lf 1417361) (lf 3227927) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 17047437438) (lf 101716168335525) (lf 101716168335525)) (lf 7121298999747529801888) (lf 123710025113761)) (node (node (lf 99516071190675) (lf 3162479) (lf 99516071190675) (lf 99516071190675)) (lf 3154468903) (lf 1044953874766020804) (lf 1071984269831225510)) (node (node (lf 120407060603027) (lf 1785991) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 123709085573325) (lf 1135037413930401964)) (node (node (lf 1335331) (lf 14631108648) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 16711884953) (lf 2089087))) (node (node (node (lf 9961593105864873607174) (lf 3195179) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 16643981424) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 7181459491)) (node (node (lf 47830433718291) (lf 10200743941) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 129207314768067) (lf 59930565173291)) (node (node (lf 6241394717) (lf 10201735192) (lf 6241394717) (lf 6241394717)) (lf 3825639449) (lf 50583239802900) (lf 140203773485231)) (node (node (lf 12013887651) (lf 12080513076) (lf 12013887651) (lf 12013887651)) (lf 106115557138589) (lf 12839492374438441811996) (lf 1153061708849987774))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x304e4cb899f182625fc60a859b0c0a18244db8c1706f60e5c1ba831d130d305e3d480a3013e09dc14086cb0d8a200c3d0841306360de260ac0a301421e5c1ba837906f60e04209898f130e117c1ea84010f8e26ca609c997014a027c1c383750de2138c3cb8c11895a1672602c6f10912081405280a3013e09ec1408237180a176c2e084e312fe265c2568567181f04142ce4c0593260dec2e885b912fe265c0828375063a301206dc85501b53036082837498170c741b94c098e161c1428684ec980f033c1a54b6781a62d9a602c9870722263a601c62d13352fd62568bf50d3d300630285e697ff20f402d4bfd97d626aa5fdc42908c92fe62b38bee97ef104c1e54bf58912138a5f9c61d13352ace4128ab297e3104c1ea846497df034c2bf4bed81a60d2a5f5c7290f892fa603f877310a2234447248b391d622ca5f3c47f0a3a12aa5f2c0bf02292d062028b4097c7148c29086b697c309143704bdf848a1b725edcbdb17bb1d543e94bdb96c61f4a5ecc1d50cd92f5e3fd87ff085a2be25e9c7d30eaa1d5c5e94bd58d061aea5e9c06f17a310143eb4bcf873a075c0a54bcd88020d8a5e5c4bb0db52a3e2ea8a8e979303b42e88146978f126c35d4bc585fa09fa5e1c381169d2f0639286b6977f1d8c3f14bbd846e1b925ddc4ad0dc92ee620c8b74976f08dc36e4bb5894e16325d9c39b0f752e9e34586da971b177c3de4b6d8bbe1efa5aecb6912252d1e076858a80a704140294b398aa619ba447c8ed111d23de34287a080a7014c5d3892f071a2d3a465c52f1719014e48b87ad01f6241c5a3890f00a624dc4658b9d1265232e48b88cb123e170459c48cb96ba244c595891680a7241c5a3802100462e9c4978387122e03ec080890f025206fc02988f716da1f943f3853b176607244348825119618525b6c0250042104c1b7841912160fac232846306060e445b64b47974e24bc483891701f6243c5a389331012205449b891f12561eb41c38023004204a45d987e70fc610643b2890b124e2ea61978ac4968f243c07d8b47126e1eac407891f16ba244c2dd8ba896bb009c0118b5c97230cbc1f58360968f1eb40108023174e24bc1c38129020203ec02988f7176a247c0e48869125620944248b910fc617045a34b9191ee23bc5c84bb58fbe2e9c3e0864510312ece01380230c0a19242c189130b7616c2429c6830db920d603f883510a520c64278831119e185259cc7ab16712e9e0828ba697630f6c1db4baf8f3e1c725d6c1690bd92eae3cb85809753246c31685b0974f245c2e3891701f61e9c5d2c4bd0b652e8e1fb87da974305a41e94b9f85f20f2a5cec4010fad2e6e25386b6973318d45cbc7810ff52e5625e86da97270bec0494b918ed61db403f4b8f8c1a194c5c6c5310fc52e2e1ca87ba971318642d84b878df21ee2584c7a716112e1631187fe97070c6c1e64b818946161a430c8eb10c12dfe0dd843896fb1f9c29d87e496f70f543eb4b798c6a024a5bbc32f0799218e476886296eb18243f34b7389fe17aa5b8c5990a721f8a5b7c76b0fc52db6129890296d70fdc1e6435f86be1af25b4c02700462d9e2b3858096cb18ac27e85ec96c71d5c0374b618dde2d7e1cf87b896bb17c42c14b5b8f4e170c5acc8170f6d2d5e2de87bc96ab16f43dd4b538c0a1f9a5a8c3950f712d3e0128023169b0c741a64b4b8df22cfa5a4c6f916752d1e30285b0968b18bc2db4b4389fe17b25a0c40300dd2cfe3d38b3d8b8e1ef259dc3990f792ce62d88619123521e639c8922905b20b443c823c966f18b42db4b3591d221e2599c07f0a52024a598c8090fa52cbe18f8b2d804a008c1a64b2b897a2c6a594c4a709d12c8603f8b2110952c9e37387b6964b1d2c3ea4b238ba61eda590c82910c6054a58fc4bd0dc12c7642688af91d222ba58dc5bb0b652c6637486e0962f1004234488391c6220a58ac31f07b60d22589c56d0f312c4618e837d06992c3e39f874100b52c36254858506ce0ffc1fe806e9617079c424884b104a20a44378827043219e40044b098b7a16c2583c8b311d6227a57cc54d15f12c163c1854d01252c0e1518722960319dc393870495ff090437786e095fb1e943d04afb8cee1cbc3814af985fe024a57bc48515eb1a3c00e4af382c205a40b38af3003a0a5c14e806f09de024a579c16102ce13cc27c806f0526024a578c51f058a01ba577c51f0bd52bb62cd8105138d2bae28f87d295d30f042f34ae7886210bc0494ae58d1e1e82571c6890f412b864e380d313f12a5e54b800895bf03142bf4add8692081435e4adb817e1e8256cc7ab086218dc4014ad7818a0d3256ac3cd15a706ec2f34ad182d2179a567cac910052b3621383cc959704141b94ac98c6618c40494ac78f522b1634587a09587209c0044aad801208545564ac187f62a9255fc335066e007255ec71d0e460b4428f806e9577212c55cc05b156f20a441f4ab5904a0334559c82300112ac634884ff0e412abe0048aad80b6208c475883c95571e8c40287fa954f2a9c4244aa98f4620143fe4aa791d622ea552c7530ea201ba551c4fd154318c42f24a9f865e0fac1e64a9d88321f9254dc4bd0b592a6625984f9090d2a5e03f882711da212a54ac84b00fd2a4e240847f0e352a4610d8364951f03b42c64a8d870227c2545c02b017206240b5808100dd) (q (ReplayFast.packedGroup 6 0x1a9c33c84929a270c9420c83b69a2301ac034875c9a1f1f5c21bc5e70bca0b440c58aeb00dd10d621b808d0869332e2fb8ccb0f91343621086130fcd342e17c82a69a13181c3298d078a5a1662682c06b00da102a681c7290f1134061b28361032203ca67fc21d0d712e4e01f8b9299fb00ac017858c99f7257c0494cf98b7a162a573c09315ce18dc3ff4cf792e6024a67ac1b70b6d33ce00c801b195133c60c585ea99df23ac4244ced88fe140a675c5d314b533a6015802f0b1d339e40187fb08522082672c7c519c71ce44d548df91d6237a670c31f0691337e39e86a0986723f449f8c3299bb1adc2b384890af9336e40684329947174c6514cd98eee1fea66bc31b0f412c461098b1099ab20343dd4cd38e5e1f12668c817131d333e2dd8cac999b104c6484ccb82fa193a664c0e706c5331e34286b6998b104c2324cb38d16269a09cc4130146028420c898b131e0fc422f81391965330e040805d198303040b54cbf81a6160a65ec7ad0032130408a85b6997723f449f8c330f4132e61ce845e996f117c65ac4130fc932ce040893f196304545f28caf817a0f32656c7ad153532ae109834c99530ce43d0435d814602841ae4c6d8ec631b2653c7630fc9329619788f699471bcc594c0a5013e2ca2650c7ab0b59327e19987a0993b1a0c11486eb0d75326e3d587fa962f028c0508395162d30de4d38727186d326637586b6992f213403f4c9589121a7a649c80f131d324607d8372991f13fc55883c90bd9323639c869e99171ce44d14c898146028422f87f708d1321e1ed87c896ab1e9c5aa4c858e721f12641ca9f1315320620983d508bd31fe050809f06f60e041c3898712fe16fc076814c98fb0c741a44c7b81ce0d9a63cc3a701da0eb263bc48909c11c5e38b83d2963b2c7403f4c75814a027c639c4bd0dda171c2734c71840a31be069834c98db1d944d3868b0e3531ae1f8898e98d3017c47e81f70459319e18e879898cb30144d14af5927e23f43468af498c7052c4bf4c61989e25fa62fc5670b35317606280d306c6261a62dc61d0cdd31662b3857c98af26ac62ac7650fc5314e33b8c518e4e1a82627c1050b35313620987e698970f543ed4c498cee311e39786a0988b0e643dc4c418ace15fa61bc67701b61a8261ac80d131d30be0e18652985720244c74c29864a30962b387989837204c4c74c05980a30ac4d34b378f562cda602c0db134e2ff633b86a0907b1d94412c6090fc5208e2b385f10afd1f3605180a1010602043dc84670f4610ea3e5c32506e50d76209841908ca0fc44c540db934e19dc60289830426261c3e5883d01b60d744c7840113661cbc61f869e81b730144c1883d0426261c06d8c4112fd036e3e68c05130620f41bd87cb0ae6084c4c38209040a269c33b893b11f230941b3831b183615b42b7810506ea00245fe824d1046049c412817b01b530963e68c05130620f43e589a7018a04145fe4c238ada2aca60fc6050bc92ff61bd80a301420494091824d0b9a267c4c7837506ee1e5c209859b08ca182432489b710122ff44d9483d8f9630944d787cd0b2630144c18213130e081460f897f071e20f41b08369063603140828375049a0492610cc35130d20f61ea8c051306084c4c38c351079307e050809f010224fc076836502860ccc08d483d9852269a3e5cc250f9a30144c18213130e08241088205134e19dc4c985671862306c3e5883d18420d8241ec9a7180a260c10882090426261c61287cd132630c43e586770ace306c102808500c2017447e883d1366307c611836701e6006405c85030bd6266a611c9a7040a30144c182110412084c4c38c250f9a19dc4c98567183630c43e58c21907a30d44d9483d933e264c61885670cee24ec47c809500ba23f4397869f091e176c4bf8c210afe17ec02d883d104a208c00480a701e60d9c1ea8c268f9719dc4c985671836164c10286450bc2308c2be857f0d3a03141b28367183e0f543e589b2984719dc2b38c1b127623e404a85f10be626cc02d883d104a208c60f8c2f091e308a60fc141183e0d9a3e6cc051306084c4c389970f9a30dc620c393131d30de4cb89a71882264c61b89b30e5e1704621c99f187317c43e24c37984a30144c18213132e1f344c38695187230da620c5bb132d30fe244858e987b1c943ed4c3988020eb23e6cc051306084c4c38205134e30e44d9872f0b7617244c98c2d07aa1f342e085f1133d30ee2b4856b155d30e660289830426261c34a8c35186f018402f875d0fb530d6200898e98670cc4199801c986319dc39884910d3d30b602e88fd06c20da419980f2984b269c33b8c25185930be33b8567183616040628364985b1a7c615c727135530a64d98c278e5e1f1a612cc051306082410889a70cee24ec47c80950b8e265c2e985d90bbe264c4cf897f0922123c2b38c210afe17cc02d883d104a208c611c00906521e62610c93b11f2025406480d1155d307e1fb898b183b0c943cc4c1b86361e62602c2050146027c60289af0dde0a041cf898e980b30144d38c199356305e33b8c138e4e1a7a602c48918263012413c8ed104d304e052809f0de212f42714c05980a0814051809f182608dc378827a9827265c10284890d3a304c082897f182e2b0e1ce898e905320a42478ac295772aec03f4c178146027c60ac6f10501) (ReplayFast.packedGroup 6 0x2b3c520860918aa28e46b8868b0482355425b86db0ef2024c519816716e5355655f8d55003935ce51a8609167a167c3b184ad0db535c65678a410c12315451c868b1adf2efc36e4d4f820a08dc12e8b9113e60c741bf83749a8301242ef814a959f255c4c98809147e1ce43c58763159d34865648a32915716d445586f71a8e27cc18e8d4f07aa115c690831d0dee1ef42ef89c1020a0dfc658831d1a81354618e8d510501353e4558d4713e60c7437b85b51322244c4c9891508be06fc6a78a3d07023514140827f040a089c11b8349069a0dd40c08105020e270406c81d110b201bc47485071082016c1f08a3f0eaa1f6a6a7c31d0dee1ef42ef89c1020a0dfc1ba823704fe010c09348ab91560f541f88d4f147d348651e8d210692352c102823705020dd40248d6b820a27026a7ca371a5a28ea455ca370de22b642da845f037e353c51e8d45050209fc1028d6b148228ec11b81bf049226444898955048635b44e08105070e049c1ba80470f2a1e5c41b86a30b361674475861108da22ac2584d6d92ae264c69981cd146a024c30484bb18aa28e434587790db535ae4ab8993101228ec51f87390d42090c33b8a390eee2b3e5678a329a9f117c3788957132624544068817171a28ec69a8d4f08be34d46ac83cf0f3e2afc3de84b709b21b8436d84870486152438c87849a9f28dc48a828104fe08140f98c5314720f3c54f829b046535160218049138204141c3812695b316d42c9895715b2353c3ce8d6b08aa32bc6a24d6b8f361bdc4ab8993122a35cc51f8d7107aa0fbc1f6806f094a1adc6b2c7250f8d353e56c8d4713e60c7437b80fb0b6a164c4ab89151aca0c441898455195e046c08b81b1037201245c68a3d0702353c2ed8375046e09f410e801d0d0e126c6b68803079e0a9c38786b69acb2b646a389f3063a1bdc07d85b50b26255c6b28a3d07020dd411b827f1a96012422f81ab023135964ab8593101a205c3de8a41147628d42ef8609022e0cdc47b8d6495b316d42c989571ad61154657811b03622b643ce83cc95b335ac188831308aa255c2da8593195e046c0d88a9f13e6045c02486f101f62e3451e8ad91a9e176c6b6ca4112ae245459e8763079a1e7c55f84b70db52b664ab8caf023606e40d88803079a0f3c3bb8ad89ad728dc37885b50b2635ac6b687a51add35b651d89570b6a164c6b98a3f122a1ce440c8d6d0092176c0eb814d08be349e05b8d269ae70fc46b8c45f195e06ac08d4d6f946e255c4098a3b147e1ce45c68d6d823206ac5e24d6b8f5228dc37880fb0b6a164c4ab880d101228f451d8a3f0e7235ac350820504f20a0411b80491382045c1c380bd06ea2a7c18e89f29ad71e4c33b859b147218146adc7771005351608d81b107992cf64128a348b6b28c425e86f10f5a16d43418d47167e1b844f98a3d046e090c18e838115cf0dd407d8d6e8b6b28c425e87ad132616d457385b30b6e17242e08b3d062234aa59ec46108ce0fbc0d781da95cf28c42da899312ae1bc45738a41146e1eb425e89151ab60c4451d8b3d1a8a28fc6a187630eca35b26adc4bd0de21eb423084671ab60fac1f783ed035604540ed80170b8208cc2d682790c42090c04945b5946212f43d685b5062235ac6b7cd2b0b6d35b65d38a389ad716d422a831114621eb437884bd12ae03ec5a58a3d167a27041c38caf022a06c41e6879f06361b84658c23706e92cf64ab89930b92012408884e7012615042d64ad9866a0a9a2daca3714621eb437884bd12ae264c56c8d5b19622cf46b585b5147535ae3d6899307e220546ac879f0dc216dc1218d2a8b6b28fc40c87390b821f1c2da83d51ad3198422f4cb19326255c5188d5b196235a451d4cb187e232c422f4d5b8f5a1bc425e85c9009209fc27382430b6616b4088854101252b6651b8a310f5a1bc425e89571326202451d8a3f0e722b646b58d5b0f3e1b6c3f985b69ad728ec4048d69947e1ce44ab8cb1178b34bc22f4ad98de212f42e4804904fe090c56c87f319412de64c9891507aa0fc41f783ed069228fc0378205094a1f1c39286be95cf1eac3fe87ff16f218d40248ae706222f126b3ca411322255440c86450fc61f944658559034e107c5534ad98f562b626b2cc551471358e2b1866a9ac3147c3af4d5f9a6a0f325bcc7ab0ffa1ffc2a786370c462b9c188846108ce0fbc0ed4aa7954e01fa56ccad916f2200a695c957132634ac049862f1465357615183ca9ab7202451f880f132634bc6acc3cd1a6a117a6abc32f0795355605c83cc9aa70f546a8c2050691353e1c0831d06ea08dc13f827d08ba081456b814c9a9b1e9c3de4d4b87aa11546a04d498e5228e26a3c229172135161f88463195e06ac08a4d438e721e2c3e3830307aa11826a0c349040a09e2658c1ab08ae32c269fca3307960f3457985e4995f0cdc6574d3d8fc6170430285ac9a7712d42d64d398c5a200a69bc23704ed347e3b18d1e9a6b06a40c381da9a6701240eb85db029534c637a87b89a5f0f543e34d2d8e721f1a695c62b146534a637c87bc9a4f0fac1f780f69a4b1ff43ff854f0372024a691c4a50d6d2af61e983cb03162af2690c37b070227cc1f5845e9a3f200c3168a329a3b1c943c8475b8e4a1c723acc75900da1d6a68dc30900fe33bc4434d1991d622aa68bc6770f16092c3504d158d42))) (q (q (ReplayFast.packedGroup 6 0x23a44514abf94621bc4133837b072227cc228831d073a255c48a8a33157e34ac25e8ae70b6e08dc65786e1022a2bdc0d885ec957f28c425e82430dc21b8c3cf8b9e909b28fc39c8789190a16d62888d668a631d8c3b28a39097a2e9a22ec2db05b20dc2133c993122a099c37b8d4713e60c7429889c106fe21341898abf0f3611741ea83ef069201bc10284a50d7511762da8531138204141338d4713e60dfc18e845d0dee21341898abf0f4a28f41ba82370f3a1e6c1888993122a118c1e683cb037e061c6a2806f04fa129410e86b70e9a0a9a55fc2671a8e27cc29889c106fe0c7437b845d0b6a34c451e8abf1a8a06fc5bc8462957f09244c88955122614c44e085b504ce11746a389f306fe041418e86f706ea08dc13e820506920f5423181bf024e011c41b88eb10920dcc172884d14760c4c188895713262afc5208d730842073c599484d84ce351c4f9853113820dfc2da86f708ba264c48a846108ce0f541f783ed037e01bc2528d511a8a28f469887bf0f361e742ec86b70d7634d40ed874d043a0f4c04682a68a63099c6a389f3063a1bdc22e8993122a0124426879b0f3a349451e83810a620c441898ad900de129435b86bb0e9a081410e82a706922c2e1ea83ca95b30fbc0e88462909b245422e804904ce351c4f9831d0dee255c4c98d31147a0e042988311062628ec56c884d03a207340378093094a22ae2ae889b8976138a426c4631a9620b61ea8665818a0d2a298c4611aa60a02133c6f108ba28dc33285b51136270408288ab147a0e1c5858a3b1a820c44181879b049226444aa878b0f221d8c69085530a6229043b6882d0b3e2fd425682670dbd20b630987e100fe0ddc1b9884d064e20b2450c8ed11412c2e230846707aa0fac0df89f31a8a0c741a48d3706e922ae3d286649137199451b845d0b6a09244c8891312aa2454024889b060628ec6a086f1115628d43d48a410c121e2c3c8876b0eda154c2ab8bf50212041c03f884b11da228468a820504fa2e4436c89f309c608542448b0b0d3d2fd62cd859f0f262fd2455c049115634ca690c95713261d8c69088009a831c9439c8d77147d226e22e8d25147a012423083d507d627cc18e889a9a4b1be45b64665946e11742da8665138204146a08303147635b451e83870de234945208d711a861e2c51f87251aef0fc43ec4d718ec61d9451c868b0dba1b6c11b84ad06ea1e5c2ce4d6d88ba2e1a6a0c5b50cca2704082845d08c2119c1ea83eb037e27cc18e837f170e28f41a483751a8a34de1028d368ccb28dc22e85b5122a1994181831114762b646998a350de2349452086091ada31542318d4b14720fac1f7868b01ee349e19b87a09a4b1ff43b187770f162e363938a3895b3117402485b512ae264c48a80fb1a4a290445586f11ae522ae2ed81d7029a349c23146658092117423083d507d627cc18e8665147a226e1c08349040a3052332c6f9171911762da891515b2226c3cd879d115628f4332830308ba115451d83cd1a821bdc6a389f3063a0e046bd8d4b138204141b98375046e1ea45208d77102a28fc6b88d598ec61f846ac4d7b8172062407b4d4191361e743328455079628ec22e8313060616d44558a3d15b21e6c4c88955122a28dc6a0836313e60c741c08d4b138204141b9837505ca08dc3d48a4108421bc46aa827d0086351409280cf1aee191440a81c9147e21a439c88eb0f1621243b5807e9aef28d459e86090ec635662cf84ad0dbd35560fa82329a9701240a14d4191361e74332845507960f3418983110f36255c4c989150172062407b806f1722086c1538d55092e13d4587c4b7090d19962da88ab147a2b6444d879d0f36264c48a8665146e1bdc6a389f3063a0e0458789c1020a0dd411b827f1a9635140df845e961f1bdc024828104fe081410e8227069a0d2406283d502860f2c0e882f5054e01bc3a68d228ccb16d4455889b161e350451d86f1147a1e744c98d59102a28fc39c87c707aa117c0df86650cce351427386d904fd35666ac83f110313506587889b0f3a264c404880f147628fc6ac87391a5d2c3e2da88ab15b2226c6998a350f5229043048a3b1482264c48a8c55103228e41f8845f03a22b3e55287da91571e9444dcad90b6a22ac18183110626117422a8a3b159e28dc37b8d4713e60c746bb8d41147a0e0444d8a41161e27040828d7306ea205411b8a3f0dba1d8c6b8c78b0f1e1cfc6b34b0f9a8e27cc51e83811a6635c244dc5b515b222ac5678a3706220c4c22a8d771a8228f46a389f307020c7451d845d06060ebc4c8891312aa1f7c404880f147e28d46b889c1020a0dd41b982e5157e35140e281c30846226444d88ed11a220fc4288b0f00fe1e2c6bcc5310f212afe11b8d770dee255c48a827d043a1b8436e84b70eee2afc6ba4d7193e60c7437b8957132624540248143018a0d34102827d1a9e355400c849b096e03dc27186db00d6150c2b24d4f83fa07ec1e54d4188ba203440b8d41148228d44e08d4f1ae135de3cf86850d1235d615383ca9ae31bdc34186dd0ec62092567c8ab14760c4418185b5132225543788d71138204145678a411ae6191440a8a3f0e7232143c8878b1a1a144446585590eda2a9a6b9cb3d0eca28e43458d729ae316d456c88ab0de228ec22a845d06220c0c4ab8993122a01246998143146a) (ReplayFast.packedGroup 6 0x23a2471c90111c5235e49288d691ab241446a48d3921a234a468c91d11a1253e3d28afe812723f404948c591fa2312460c8fb118100ee014803a806323cc018489d803e227247ac02d1aa9012e014804a808b025c0224047812e011a022c0330089011e0198046812723d40494015802a024a009c013012500460088092803b25bc00e494b92b600724a3c9570039250e4a9801c927f25dc00e493d92c60072478c973003923b64bd801c91d725ac00e48e992960072471c9430039235e4b3801c91ab251c00e48d3929e0072468c95f0039231649f801c918324f400e408981120072043c08700390106020801c807f00fc00e403b80760072018c03100392276478801c8117022c00e403d807a007202dc89d00b5002644e800880ff234403f48b791a222da421c8e3108520ce4718832905f238c41748a591c62292427c8e9109d20ae474882a90e323a4438485f91d2217a42cc8e910b120ee474883a8d0323b434048b591da231244bc8ed116921fe476887e90af23b442b457191d615c243ec8eb112d21d6475887c90a323ac43a468191a61a02427c8d50d01211e46b86808ae323042b8407f90a201fa421c84f00fd016e423805a9083210402d48339086016a004c833001120be4178008905720ac0044b038d262c0a608c38718212c360178b0c997b005465e4bd780822f5a698c6851a6134961d18d2496bf1bd45af4b6b865e2daa5f0c68f17c12f6640a8bd8960b0104582410b806a042a185c09b06150c3604d830c838f02640e341c98132072206cc02301b10c2604d8308842f009410b4219804a086211ec037047912c601c84b0892b009c24a4493804e124a2acc09d0ab12bfe3478afe808b0084022455b813a156a023c021008d035e01180d69b0f1bcc59f4d55858235526c2c3951721351e1c88d46962f204c58b4be5807a2f92595c7ad16551596052856481e300ac07840f5805603d2079c02b01e503de01580f6862b028c18a431781460c5a18cc0a30631076605081d8809700ec02541db8142076a57cc04115f1045601e8114823300f408c4117807a045a123c03f048d046e01e811a81f300ac07c4235805a08d20eec0a103b912ae01784aa846700b4119422f805a08ba118c02d046108b6016822c9a6b028469a4d7b805635ea676c51d19d92f9e0178be69b071bd43de4c11820a0ddc1b982370f2e30443714d81843608941534d7f8d0a1d3435c4d7d80da10426bbc049029535ce3b287e49ae3130c3724d6d87e21f5a6b3c6e11abf08dc1b84265947609942148a4108261f94132842914821d9451c8265085229044ab8993084a109c04984130fce18145198d5389fa17926a8c5110f11352627e868b0ef21c6a6a2c68b0dc9350e06e81929a830dfc5654d3f883e1f9269ec04902992e563d68b949a6f1c4c2f54d338f5a1e825cfc2270d712d863d28b60909708dc6ac483f97ea1dbc03f884b11da20fc5cf87370e6a016a698c74d0e36147435b4d2b836a0f32690c29b0795347e0c187c899df33bc03f4c1f858a0a9a5c2c7ab17092fd62fb8ba787c61f225cfc7c70f8a0f8c1f085f500b52de617482e706e12cf62108af38c1e1f9a573c0cf07c60d2a564c18306952afe627879706e920c6418807e908b016c468884490a71ca43e34849865e1e822dac7a70b961eea298c0fb06e9099e2fa87c484cb099c1ce89c1072227cc18e85b504920dec4298a4104ca04141b98375046e25544898991083e10844248a3b0a621f8a424c6090c2201fc427884911c623ac4368837008e049409380cf039114c63b28a390de21a2c6ac42659476099c1bd839113e60c741ce85b510a629045648a310de212f43d6853104ca34f455f426586220c4c13286e10f3e1a2c3478d74957f1eb44c98465157e34d43cf83cf0db61b8417c823715cd2b261ea83f1147e1f1c39c8a370dee2de2298c5b510a6290437887ad0a61214e3d48852904f209c0044abf9abe1192453c8d1114d214e4ab89930ffa1ffc5198783159121363d487fc8b6b099c1c889f3063a0e7c1ce89c106f609244c88955109a28dc37b8abf020a0dd41b982e510a629042108af30fc62cf4308881500fe28ec51f88490b6a23ac3a0873f110e359c184878e95e708dc3b18bf5173d214e133837b072227cc18e839d13822afc082837306ea213451b845112ae264c48a8809101e28ec51f8a3510a62bcc3ce87ef1a7d2bde06380b495e70c74082837306ea0b9411b8a370dee092434186dd0eee35245d34853846e1bdc3b18bf510a52afe4268a370dee099c2288a3115ee2afc3ce87ab079a0f2c5208957132624545198af3175f307c3f145b5947e1e242da87c4974f26444898ba695ef1eb468f8a410a6314c451d484d84ce0dec1cf839113e60c741ce89c115ee2ebc082837506e62fd43d4884c97eb08dc3cd87a914821bc46ac4baf95ee1eb45184af784ce0dec1cf839113e60c741ce89c104921bc455f810506ea0dcc1728af7175e21365208b3d102a213451d4baf9322244c404880f147628fc51a8739174f1e2c3c487c70aae0f8c1f08ab78612016c55b888895ef08dc082876315ee29045cfc7e10b3e12b43714af79322244c404880f100628ec51f8a350c0a1ce4627879315ed2cce5d783ca95ef1f1c3e2869f07c60f842fa847115b3016c24988411147)) (q (ReplayFast.packedGroup 6 0x25444878e6b1c5637ac74d81c701a63a765bd834a9d3721a44358cef1cae3a66465864c9d0f39d41be8e8715393a5e345871c9d0f39d47438e959d1e1f5a749c5c71c1d3a3e1ea8ce09d0f084c7478e870fa53a3e10983af1b5e18147498e911d1d3a4e02e805f08161f5a748ce89086d3a3e1098205144a38ec746c6830d713a2e5138c5514513a1e7448e8713461d2c4d58765134d3a26492874b12521d944964e8797a22f4c5528e8594de1d945364e83944e1d945144e818cee29222dac3a10b6939fe2ef8e0e9cfb1e2c3c483051bb139ee33b8e7984261a8273ace75153939de34982990e3939d64ec8e71920a260c4f387651ce139ce4828983042a278c5e989d89ce338044f24e6b863e0f64687c0d506950d766f6835d1a1e39ac5444e6f802a004401f4e6b9b5e39763048605149e333c51f450d8e0a14343854e2d8d761adc0f98e2c9ca302ac0a94e1588ca0c0c3c84d0f875e343c49c89b713da2904543838b0fae1f4c21b83d505a239a453a8bd30e9639742054d0f9a1e3942708c73b0aae1e22328c1c70ca1343e6748e111a1e0e2c4d78a2b1c2a2f4c5388a7f1cc3084c6294d0f9c221f5c3e982d107aa33a41d78e610c0a343c2f385e500c202145458e690b1e268c3a58cec9cc338443eb83d50fa633a41d78e611cd239ac5e98e6d8e96315e62b89a69cd733a44d18e0114da31545374e6984263382733cc5514fd39963928e6389121a9a730c7d70fa60b443928ce9131e102c21b818b032217ac2c78547091233b43a58a251cbf084c3534e59880a2d0457585250bd639642c74e1199d2260c21b860513b2380470889e486bb37b41ae8a3f13d62a246d786050c12293c58480fb06fa0c7c710435d875e0d744db8e5314810d761ae8e519ca2276a590c2e3164110de3eb84370fa5394648a89931ca228dc5e98a1c9ca324544c98213143a28ec6298e0114710d7618f83af0fae394c728835c9cbb062c0c885eb0b1e396e2a38cec86bb1f5c3e982d1075e01744cb840b06ba2dd2729c7d70fa60b446748d0f1ca606440378aeb0bd6396605c8dba9ca7174c2c54e5187aa1e9c2de8cf90f7603141bd834a9bdb27dc6f68a529c931ba45ea4e3f8eca2a72709c4890b0137b66f68a5e9c170c0c3c74ded9c2637b44ef8e3f1ca2183c3068a33123625744cc8a5d1c1629547248a95192e33bc4348e531caa395c5f7857d0afe035455c850f1c69395e2f985ef157139561c58e2b863e38aa729ca331332257448d838b063e15a42b5882b040e0d3467080d501a615dc1eb81c7157219542ab8a589ca3277c5198e0b14aa29747138e4f94ae315452c4e0b87161ebc18f82131c1639361a68e4b8f2615e43514e458f261a8271fca3314b61e9c7228e3f14a9392620d87e50ee2389c52b4e47840e083c61d4e458f4e0c7c72289c50b9638943dd4e4584260e246374e4387660d2a720c7a71c7f171c5934e3d8ad215ac5594e3b8dce289271cc5bd0f4e1eda71bc30b04b5384e7098605199e37b271ac1c70ca938ce2df85869c63333c5958b950a9e06e431f4e2f8d761adc716c2cf045938ae1eb820f069138a668c889e9c4f1d2c3e94e2587422882711c3a10f7d388620c83729c3f1a0c37387a50db5387633e828e9c3712842434e198d061ada70bc3050f1d385649889af1c0229e2709cdaf14bd383e3d28e0e9c2331544f34e078bae381a707c6ed0f6d2c7629c8b1d0961383604e80990ca533ee4cd8cfa9c17246c4ae899913be296c109838b1be9382618f87989c0f0e843dd4e058fce297a701c7a30ffd38063e987d7080a2a926ffc85f192d37f629287d29bf7071c6fcc83310d937de01c8533096200244584df5863e1e641a68ce10cf219ec06a80cd07ae2acc5ff8df38bde37c6248857c9bdf28346f6ca5f1bca36ba6f5c64f171e17bc55d4de993b20e2c4f84de7870a0e044ea4de594be294c6f1c6091485378619283709bbf15042a584e69bbb0a8c55e4ddb925e299c4b889ad14fe273c327864d038a070c6ecc5570aaa2aea6ebc59b020a272a6eac0ef07fe0d8a6e9c1050b3d37461c383851371373e0d781da9b9b09143724dcb942e36bc5434dc98e46255c1524dc78a96151c2434dc5810e022c31d4dc3808200f42d94dc1837204626dfcdaf137936f66d78a069b7336e453e872f14e936ee0da816a9b7329f46d88a749b6f021404086409b6b1cbc34f4db391d6235c6d8c6770d3d365e6cb8a770e5e29ba6d7c4190fcd36b604686409b5700b401583649b531a4c31ec3310f4118e631e808f0c71369e04580870c81369634887a09b47128c2704da1893213826cfc68d0db5367619887a103f20d826cdc36306d20cc41174d9984720dd26cbc7290e7229b26cac16b0bd5364e005800d0671364639c8a549b1f04144e24d8d803607fc28087229b1728343e383db13ed362618a82cb057e1c726aac47f093a25ca5edc6dd099a1b9257fc06b02d525ee016802b06d125de020803f0dc9165e2cb837492e71c6c4ab876092a707d44a9496f84262c524b5c36506c60b3411749678ba6258e37687bc92bf13fc243495b8de61ef24abc71b058a1c8a4a9c2c10459252e40a8bda803b24b400e49479232252a4a1c915128d24fe4888942926b24d449f493d924224f2478c93111e123b649c88ec91d724a447548e99212) (ReplayFast.packedGroup 6 0xc7c1eb8bef0bce3aec0a782849e5b034c1c4831f1caa2cbc1a682071d8e00d401981249bd71f9c20d841d071639547958b2f1bd6193c32681c710d625b42ab8ab897a3027404c865484a70e2c5e882529e570e2c7354f299bb238d2793c7e115393c8e1ee87c705620ed278ccf151a25385e3b68e169c43107420d8a9496ab0c94710435d96aa0d745028f1913e627e47918dae9e4b1f9c20d841d0f921f143268e9907ba144c55d4f238c1227d4790c605199d3c7e2ea8eec9e3b261c0088015002623a278cc9f90be226144a489070f921f1474c83dd07be3c643f287e70c1e3c743b689fe9e3b2a5403f8ab911ca1cfc39a87729e373a646778efb10d2144c71a4f19930a2524483841d08362a5455c873f13fd3c5e2f88a329dbb1a0c5cd4b5596aa27b41be8edc9e2b067405781529dbb3b745aa8f1506b92ed62e98bb49e2b3c444f64f13833e3b92788c3db148239a453a831f1de12d5676e835d16aa278420c837d133a247c787c31f07b6321c3e385191c563c340bc83b69e1b17f441988c69e130f6c4ce891f063e321c3e38ac919f314642fe88c91caa016a5aacedd06ba106467c89db1e122d543f34f0b802623525aac37b0c1227746f38b5513d13c263f3860d0c1e2fd44a2890313023abe1ed8c870f8e17d47574f03898e16b2757c31f19c20ed43f282bb1d5d33e61be8cf89dbf004c4784cf99e0e3bcc3f38665863e0f6c3048b2d1dbe26543328cf89dbf2fd418f8edf006a0dca779cef31e062f0c4974f0786fa2fd43f389551322244c76fc60d0c1e321c2fa8e2b15723b7c54a4f059322244c51e838b1e070c7c1ed8c8717ea0edc3f385f50c1e3b92780c0a90ade166a77dcab91df62a5277fc6850d793bf6062858a9df7183474c88cb1df317d46fd86529def1bfc14740538046008402981249deb129c35f4ef3863e0f6c4c88e6913423bc61a580c51ddf129c2c74ee3883610747714eed894e161a775cce11c563ba61038aae9dc738ac55c8a950c1a3b8a773c4a10b0d3b9618f8e2b069620cc055886702a53b8e4358a951196071c3294edd86ba3b7476a8a6a9dc3071c6844edd86ba106476a8edd0fce0c7c1ed81a1076d3b7676e8edf8fca0c7c1ed82e307693b764f08961123e26741be8b7d1db733bc64385f90bf638ac5ff4ed993c20c7c1ed8a67071639a453087c7076a1f9439286fd05061d8c341871d14c51c06380828e96e318445b84ed78a72166276ac5f1190d3b361c5831f07b6321c3e38e5519c239ac1a58519040e03342bb8bff108220ac3cc886110ea19f40a9828f07713a663068e98891733bc2458a9486bb0d747668a049cb31f4c3eb8e59086d3b3650184191d993b4e3d286e49da319dc4fe4ecd9d9a27c2767c9fd0eca27fa766c987121238044ff8d7313f93b2e5ba89f50fca1d8c761c32506e208dc7614ec981f61f2a763ccef152a395c7638ebb0afd3b1e06880c909172ffc24588269d8b13b444b8a949d8712f437248299d821e64351832b10513b0633d8679104d37b63048c5e86bb0d745348a6b1bda288a75fcc410a2a16026f6c4191bda1f92748c1a506e537b64cf89211c0215e6532876514c50d761ae857913d62a246f68e9113a13af672b8bef1d7715a42b588269d731a1435c4ea999de2a5464b882b17fe395c2454e9181a60e244d88975063e0d3420c882e9c6f07ec1524ded93d60df44f58933136225d408e8bd10832094a5e8ce2b1cd6081c4178ea9083a106c3f08dea8af30d746f6831f0af227b471b8a871d220e245178bd113a53ad62ef8b2697a316d45e88ead8ace2942748c9ed1c6e2a1c7488a510ace0c7c5178bd1936e24e45e98bd10fa629d45528a7d1d3719dc3cc4e91863e28bc4db893917a616d453a89d31d0f084c6374e37936e26d44bc893712720e2c7538a7517a628ba2bcce870af238dc6f389e89c6f0df42bc4ba58b922e922bcc31f1d2215e47568b2d1cd638ac1a680d31d6a39c47398253083a106c6f5860d19de2a5441b8869110e2ffc72b81c70caa155c0228e369bd73a6c0e38dea84a70c7c1a680d3019a38ac7358b2d0fca1f9c307860d1d623a7c6778a95106e21a44438bff10c6395c0e381530caa0eec2ab81e9008a0c2c1294eb79076011275ac31f165a3acc7538033006e095a759c0970136096a142c28507713ac616e82e704a93abe1718aba9d5b0c7c0128213040e083c7358e711ce63aa441787e1083a106c6f58e9b038e034c74f88cb0ede19342f78e47108a211e3cc858108e6211a739c8f312762f4c4b2482f8fce183430787e51cd6081c012831f105e083c1038213004a0c7c2f78e571c8e211454a87990ee20b8c4238473076a0d1c2c04e7191f602545e989a0905f3a9441785690afa37d62398798905f20bc4158867192e054c7564579863e26044c18903120a25145e989e31ce20d346fa87930af21a9439287d29ce3260c4828bd313c6251448189811ce608347388ea89d5b0b8c1dd4eab99de2a545ff8e570922160a754ce6b0fc61f94307860d08363a7e6778c97152a2ffc72b848b1d4a20aa748c9d91d3e18144c7898d12a2243c54e8ea71d221f4a753c31f042639346fa4ea58ad603342bf448b8ad2122c2be4ea3863e0d2c0668971135a37fe1b98b791bfe042a750c57d0cea122435e4e9f863e1f9c20e841b131a)))) (q (q (ReplayFast.packedGroup 6 0x1662799cdaf0c12293c54084190fca1d8c3b28a7b0d163cbe3768b949e4f204c79349638bbe258a794cebb0f3111e623c84b08ca32a544218e5710da1942793c4190fce2dd430287a5143e3c262e38a9a9e0b0e244178e2b15713bce4098a209dc714fc2b249678f4a259a76cc5d31dd93abe2a28502919f233c2f24005800a3abc4f4837d14ce3b6476a8a3c9db3299c77189e89d5f00147578961123e26744f08ef3146a3b6420e841b1d993bce2b9838b1e113abe1c080051de62514481898108321f9c5be860f17ea3aba779c0051daa3bcc20c8f049de70014771c57308323bca72ec6bd12a61c8271ac9530d7138862f980d51881387672385750aae19326fcc19706e5376e2c185810bde391a648ca790cee29c203bc64f0c9a065c0e385571bf1001618f8077000a29a44f08a67071636bc3028ddb138e38746f285bf08321eb464885b09c3b271c30289e1071629a418f83af1c3a16fc1294e1d8c0a179c0a789e10716267448f8961063e291430986111caa106454e8b7906e60dc41dd8a95020e165411c887f104e38743cc4ddb8c0a376c5294deb8d261e826edc11d14ce179c1ec858f09122eec2538a6097770e2c7348e5f07aa30f2002c0051b5d2b3e11b8bba95170f642f548cf836a17aa328cdd90ca11a060e3884310d90f660c480b901e1001603b86050c1200146678a4c800b01dc2b98e5d000a0e34304860500ee0c7c1d783d913be27742dd825287b3001430280771caa10643f283d9199e37921ecc38d0c0a0c7c1d782530bce053c1dd83b707aa1f6c1ec8099012e04a41a38eb287b30b8c30285e50bce33a4304860d0c1e16ec4ac8997152a21fc525876514920a3c27f8aa503be057c4a3425399d2161c2c585e70bca03140c480b902d611fc28e834b011e02041ea8acf0a05001603b835d10320f64304860d0c1e0c7c1298de512ba26644ef89c50b7e0e2c2c58419153a03146ff8373069a2de400180050162084c54a8a590f321d9434042538c12181418f83af0bce17940a788cf0716094c4be89950b7e161c2c58d130a3a031454583d5069a1f6c10987571341233e30285e7029e17946748609075e260c4ee89b90b7e161c2c58d1308fe147407580e107aa05ac3ed808f154a140a129c31f0716233c1c58b211caa18142f3814f0c1218343078573063e10643f283bb05c62a5442b887f04a61d941478003040e03641a64b21863e3c9a1ecc6090c1a183c18f8bd107b225744ef838b08322a746ff837316f2000c00280a901622a547998a58908f1eb42d843d997a218142f3814f0c1a183c18f8847120625146f38a9d16f2344c42183d907ae21b479489e6908f0c7c1c58847119f00d401b8374908f0e2c5978e550c1218343078605063e10643f283b707760f64171884310da3ca4129cccf149501de03b8a6914ce094c6d746158dd22e52129c9e1071628d44ce891f12c20c7c7958e5504a610643f28b7d050a0f54532876514c63cb45308213069a03342bb857b0f321a9c33d86790a322aba142c31f06960edc1da80cd03422c82129c9e1071628d44ce891f12c20c7c7958e551d4a299420c87e516fa1db4748848b152a210c43188cf02a618541dd856703de1e6203bc28500ee277c1298a331bb6296c2f985ef108d094e51987e704a617cc2f7891b12ba266452d838b1dc5094e52d8e0d1bd501de307860d123625744cc89df1466296c03b8e551e56094c20d8e211086395c43681c714b2376432a4285850a38d46d74f2d8e961f6a423c0d307121f9c20d841d0fc60c7c72a8b2f069a383410982071e5a211403c876f1c8e211a793c3d9159138d618f86051c6a276c2f3814f128a240c4c0860d0c1e10643f28ea387760edc15782e31cae2a5271ac6470c1a183c302831f1c6a0e247518a3f122626444aa8a3d1caa179c0a7882f14763c9c3f283bb0ec61d943b6828314722a54345887f15721c7414785150e96081c0f786a3146d3c9e3f08e210f12146455c4ea3871219240698ea3012e04a2751c3890c1a183c03b892f12e23c9c3f28a7f0eda2a547158e569c6b18343078605063e38d44c88955147a0e2c72a85e7029e28ec20c8a9d1bc22de41dd876504722a5443f828e9c6b182418f8e35135a25f44ca838b08320dcc07d8ba58f5a2e9271ac6090c1a183c797892f12e210641be8a9d1d460f5c72b8a950eda29fa142cdaf063e183c3068609050a2604481894513d2276c6f38419153a3a946ff8de116f2034c5f78a95069a078475d42858c1a183c18f8e3507120a144c88955147a395420c8a9d105e0dcc6f08b7901fa08e454a8a3b10c621fc3b281531e6b0a3c1dd428597a201dc20c8285153901de306860f1e5a106c03b4e358c121834307831f1c6a26444aa8a3d0716106454e8dff06e62de40018005015202c454a8a3b1e670d343cc876504261a0271acbd10c1218343078f2f125e25c420c837d153a3a8c1ec83d714fe1db46778dd910d238d2797c31f0832094c01a803706f1094e1c58b2f04a5376e1c487e7083610747978e2b023a376a798c20706993cbe5e88e991e593af63a586bc980f0a3c0f48256905f0c7c1ec8c06850b29fc3b6860517a201dc49789710c1e183454a828512e20e240698bd1152a24bc18f834d040e3af203bc0d307121834307831f1e5a01dc417834c850b) (q (ReplayFast.packedGroup 6 0x2fe42c084730a2a125430088a5118d266e1c5831f075e1f641298f35146d094e2e682530cd224744cd856316821f5a3ecc7d9132624545e947d98b9a094c5ec891d1336252a185c60514fe2a043ec8a4b071624ac4b6831f1caa333c51d8f0514de084c1a680d31c96033441488391112011412d825705b20c2a782c5c117b224b44d5894a8fb30e2c49689ab135224ac4b6831f075e3c1452c8e5917a628ec53782131cd20f543ec87990e4a19e433d8e5f09222ad27bac6190cd92ad618f8e2b1cd60d3455a8bfe9ee3124439d8e5e964b2c94202894a9e6b2dec73446158d061852782c92d1356159c51d8e5914b13b0e7b38daf1d86206c75b8ebf871628aa75bca2908323adc3f287630eca289c50f868b1d7d3ade20c87e50c22184c5148f050832181418f83af0eca1db45108253063e2cb4515898d12a22874743cc971d6e3a1a782ca29083218143f287630eca0e2418f83af1e0a28841298a1d01a60d341098a249e0b0e2418f83af1e0a094c79a8f2707aa3cb45134f359c6a28e2782ce3514ad094e2e682529d8720545428a81071610645be87e50ec61d943b68a7b0d1617fc6038a4f1d7f1eb47614c0793a2176c72a838b126626c44ba8605063e184c64b8a9514ba20ec43f80451d0e28fc77685e714e6053c1098c0707753a1e54a887f10c639541c5831f0ace39ac142879915723afc18f8347019a095c0a981ed1e6917fe1c58605063e17fc5278ccf0c2a28fc7438a728bff0e2c4178933136225d418f86450c2620d454a88c91e0a3dc45398f750a2a2d9c2ff4f7597f228fc7b9c5cd1dd92a6e2e08a9a9ee3084c39d834d0d42031c7604f679d96122c50289f91ece18143048f0913e91d6e3ad87909edf1db43f24f6d9ec23da45ff8f6b8bea1cfc3e24f698bee0f7c3e44f098f4e3c227b3c48b1b5e28127b2c7411ec70c1c3c84f6187ba3d7e3a087c69ebb0aec3e34f4987ba1f1a795c7370f8d3c4637386b89d470c941b98dff0ad602a40578ea30afd3b2e2458a011bce122c4fc8a0513fe36bc54e860913ea1f843b289fd0d161eb47654e358d161d2c3748e350e393b762f38ea787b2163a5dac6e91db9122e00289ed09160df44f68bb512de29d25daca6b176a3b545204bb593da3a9c54383db063e0d2c0628bb49d4f29ac1c58ed51e21122e002835d1512122c5ddc813145d194641d8840891700144f689b512f224dc5358a8707162eec520848b1d4e29d2245c00515122eec3288a6b150e29041ae848b103d387642088a30929312e2ab85170f1121b63d685c91535122e54489ed15063cac72a838b136a25e449b831f10da3d2453e8c4b019a387424587990afa19d47adc4891eab1ba435b448b93da26d44bc8937063e15a43ed848b07aa1cac7754c4b98960d2a7a4c38b136e24e418f86851e5a0f545a08349040a129435e486d950627b44da8979126e0c7c392874b14fa21b406980cd1c3a122c3cc867f0cfa209c415886b1082155c32a819b038d122e30289b512f224dc3c98a5f0bca13ac384870305120a2c29d848b034e3a4270ec5771eaa376e33f879890db26d44bc8937069a08146ed84891c911946002835d14d627b45438a411e923cac72a838b136e26d44bc893712720c7c40f8a8310da17bc3288a5f07aa1f445a083490696081c72380cd136a25e449b8f5b0f3229f433a84f70e4217ac141814f077121b64da893700ee193c3268557106621b40e3819906e519467968a7d13a63cac72a89b7136a25e449b8939063e1f6c39287550eae01bc0e88e1d018a03340c9814f1eb60a2c32883ba9eb73d54326855717fe38f45598f598cfa1e627aac5ef0aee21043cc867d105519464da8979126e105420b8e7d0ece194270ecf2b071626d44bc8937063e0d341028ddb091238743cc8675187d3d2634a8f2b1caa0e2c4da8979126e0c7c0698f27069a0f546ed8a831c3a2fbc2f78f2d108229f445187990cfa12525ddc005150e27b41c5835d103e2a2418f8f49177600144e98f5513d93d5e2538f4a9eab0e2c4db8939063e3d541ea8b41069612a47a64f55936e24e43ed87550eae01bc0758f538baa162a7a4c00513da2a1c1c58a89063e2eec0028a8713da0e2c18f84a71e923d461ea8f4f86963d36062858e9e93001418f8f489e9716ec2c34f4993da2a1c253811d15120e2c52f858f1e5a1f6c06283d90eaa0d342f385eb040a151c2818687187f1ba435d4bbb94ea084c1a680c5187e2eea7a3c20515ad3bde2df858a9613084c77e834c800b19941ae8005161229a453284190fca1d94531868b0ec60f6c3e387250e72298438e86e71c693b6e0d08eda83df07bc77b4f45990e1f1c79183b70e7e05e47864f43818a0522789c5df12b53536422888507b60c7c7894b099026288a332cd4d0cca2c2476a89da96131994002841913ce25144c0831f0fce2dd45be87e50c0a183c4ee876d0eca1e9c2de85ad1612325c4f284c101f62cd434587a1017e23540ef823d06f13c1e18487908ccb353433284191daa3c1a793c38917d93c4e58a8f131e4d3d062b685988ccb00146a68daf08320df43324f3f860e1d043c54f3d804600941a74f3b81361e3a74bc2830ec61db41478885108a3a5c4d24f33813a3762793c3b9040e0a3a6a6c00506ba3c9c79945cb8b96353279cc3a112c71e944b14f378ace) (ReplayFast.packedGroup 6 0x206440f8fb308b60dec1c08e8992f6242222dc00f001a002c017802b08b63fb2494c59b1231116e007800d00163ef43ef86451032207c7d9801d0ad63fe42c0857f11a21f6c22d87251d12249479689291ff71e243238c549ff30334064890912023fde1c9897a88b71a5403380650fbe3ef440c881f1f661f6c3ae856b001e0034005831b0af6116c05a8373029e104c20c85eb11a61c4c1e7445b805600a4007800d001603ec08380fd128e24042e4814508b605227faca951fe7107c5bc87e49fe30a8438e4fef801e003400585f11fb93fb62c789429fd72df44184fe98d2e1f127f3c925001e003400589290e5e19dc3e28db30aea1e627f2c69b0b013f8e72f82131fc315ec1a646978f321a5c2be4fdf869a1a742c14fdd99d2250a6c9c4291b253f6e0dd81b5079d3f663028dae9f9f003c006800b1f9d3f5e33c867b15653f565f285b29f7b1bb4005800d001e3ef43ce893f102e17643db4fd38ffe24e27e8c02f0052019c771c4e51dc613a27e7c63311a13f3631888d09f97174c67e4fc9885220343ff4fc78e7200727e2cea5042a083406a8fc38922123c5574fbd99d22454005800d001e3ef449a89210be21e7c017802d003a1f147e0c7250e721af44924fbf8be21f227dec91110263eee7d987d69f5f07740d48faf0bcd3ee63bc8dc89f6f151c2f54fb58fae24447d9c00d00163ec620083f106713ebe0d781dc9f5b16e42c54fab842a2ff27d4c74f0e9a01ba7d3c10710553e9607683629f47101c204806e9f431f4c1fc83fb0a4a01ba7cfc1610bd53e7616283d09f370e7c5174f99879a0b0c1e94f97835219aa7cac2df03d20a327c9cb7707a20bdc60f4f9184521ae27c7c6751f1b2cbc34f4f8b8a223c327c4c6a11f0f1e541a4444f8fa61f5c1688f8700de148c3348673089e06bc0ec4f878322162a7c2c50909253e0e4cf8013002224f2556c20d15593e061f087450f8d3dfe33d83210f313dd601c8f749efb1e9c2de85ac9eeb2ae47ba4f7b87262e427bcc1b102293dde346868f11d53dd629b8f45834e2a5279ec37305ca0dd279dc0c706460d2a79ac6f700921392787c6b10d66149a6e4c79f1b913c162518f4a9db7004c00a803c9d9b075c0a64e69871639a2597c4890b0d063e7b3818f0002279c20c8b2f0fce2514481898107b60c7c6438f610bf217ec55c83b7156a2df40d08a949d2f078c156828e965f240c4c08645165d33e6258859c91b7079c10c4001831e3d9c67c8daf11b610642ec837d00012cbe1ed831f1e89000676d8ecd165e321c2fd8f610bf2211444283db0f8e1ca418f8e97076a2ad4000828e9d9b2cbc7668edb92de2684593881713193b363228f0e9d87034c09248db883226a44958ec306fa0f6c64387c70bf217ec715884511b63b344b787469d9b0c7c37e4ec386fa19144d4892b1e1d3afe3228f0c9a9b0b2418a4cf9831e3d9c6d7837d083233e46a689ad12e224bc3228f0f1d2f0f6c18f83b7156a2df476d4e878e721e226a6c3db063e0e2c64387c71ec23cf41a48ab516421c9439f8729040e35341da8e970fc93536590831f07b63cf43f08b251a9933e61ed831f0c8a29fc4b6892b13520e2c7348e55190e1f1c5908519108a236c3a38cf90dfb0ed437e87e499f3321c1ed87c707162c8420e841b1d9a33e2185c38b1cd6184414287e4831f3d9c129830b13d6279c74385d90c0a20441d7818f102224144c18e011c7e279275bc1d70cd93a1e4f389d9102224144c18e0118aa27925adc56713b50c2e1298f671b5e0c2c51685d9102218141d7818f8cda1f4c3eb818f123b0b44205430b902e0c2c54085d9164e29cc109891d149e1e9c40b8605063e2d6c2da87bb13a20dec1a687a7018a034c51f85ad098e163248ec6110c26205c2ec8b2714e610641be891c97b33a5454a491d842624cc4d88975063e0d34062858b147e2f647b78a9486170c2c2ec837d102e2474743482981fa20a2743c5ff153a1d9479a8e869d2b3b043cc4e87924a38045364b278f4a2c9a48ec8170bfe2472185c37d061629bc10988171d290c2e40b830a9ceb159c6274e738cfe20aa129c25313b2094c4f58f67102a39d271ac8bb0ab132b62448c07818a16025ecce2b1cd63dc455c4b63806600dc4b2821304ad247671f891c964b027479d4ab588363dba4cdc75516c5252e75982131341247648e892917a5247659286850e9600b401786bc914b00ac0178591122917fe05080a50ce50c2e49689ab17a5094e7618f6704a628b475f8eb71d7e28a43f18c550ec6289c71a8f351449094e7618f671b5e18141858253126226bc542843714b5094e3028f6704a610643f28b7d0ec61d943b68a7b0d1617fc4e88c070bb632b452747d98f5a16b2129c38b1caa0c7c5968f67114a094c73587d9123a084c7b88eb3069a2ae40698e4b10721e6402286790cf6095c01b8ab4923b181449289a3086e29523eccf670c0a0ebc3ec85c1123a252c05080a50ce124765ec800b123a3dd42f381cf02d5252e5ec894a8fb324644cb8bd284a70e2c79a87d9063e18141d78253146d1f6618f8605075e1f62452c38b063e2cb430286451336159c3cc88a504263dc433c867b1d662ad4738c039006a1672452c38b063e159c3cc8e6b114a39c473984191ae61844309838b063e2cb420c87e50eda3a1a452c56701a6))) (q (q (ReplayFast.packedGroup 6 0x3f362fc87c48dfb0c9420c8f2306a600ac007800d001600b41b2836707220f5446a87c7076a08e437e828e850b191449c82df07b6106419288fb11e6007c3e38c871e461f946d78b7d164214641428f0c9dcb170c2ee89191596238a766c02b00523b3216fc02b00520dec1bf8381120224c42ee8ecc833b2434007800d0016248477280671272243420c832506a623ec479802b003e00b41b2836706f60f543e48f691e460ed459e8b7d06e217d45ff82df19dd019e007800d001606747e68066a00f11bc2764067833a002c006800f202624d403387ef101e248400e900711d2403c4698353001e00340058fef17d623ac47b89250e721f3c46883d50c6618c41e582a10125019e033884ca02b10fc3eb5013833a019c006800b001e20243d487fd1f9b10ac2168fcd0125067603387a9033a1fea806c4430cd93b9677288e8833b0034005800f201a23a440688f11b5606743d48802a02304242cd500f92423b96007800d00163b547ee419d801e00340058809126a203c490831d11f600a400f802d082610a4222844906e20dcc486823707b6321c7b48277076e17d446a819d1dc940361a9802b005a0d941b39007087a2002805c105064a0dd2804c83311260f92803c353005600b41b2845106cd3fde3198fed82ce179a7e7c42d101e18a43d487fe9f670d4c015802d1fed019e0078fed1f9e023c03387770a063eca7f6c7831fd940161f883caa0070d4c015802d1fff10041b34dab86a60dec1c08dab12113fde1ca83649fdb024c2a4854f1f653f9e1f583ca9f67003c006800b1d1317944684cfd85e60c52579c41d15e525ee1c68bec86a73a2418d800f001a002c4bd835306e603ec3ce8cfd1f82251a6c9c45d0f1d33f6744800d001e002c49f8cfd1f660c6c4bd835306e604144808ff71b2624e43eb881516ea24826c9ccfd0f3a20246c987fe9fa700ac01481d70bb605127e0c4bd0b6d33a6287851118b130fe0c2818118810d4e1a9893919fa3a243ce84131ffe1ffa1a9c00f001a002c20f8419084224fc469832f11d233f47d9800f001a002c00e88fb11e633a43eb87db122a20543928921187e0d4c54a8fbd8ed618343f14c3f8f3e00bc0168c3f12490d4e1a9831b11e6007c7e04e8999fa0034007800b127e3ecc302801d1d1224e462a88eb06a60c6c47d88f3003e33a448a87db1e5a1c944928fbd083e106421088d3065e23a43f1876b152a3f0676087990d42083475d4fbd8c0a3a243f389389f77123c54b497b99fa003c006800b1f7a23c41bd8381127e24247d9897a9d133a24007800d001633f47dd893e9d133ffc67ec00f001a002c49a8e8919fa2482744c00b001e003449a8e8911a60cbc4748ce9122a00747e088fb11e6007c3e287c7127e06142fc83e1157223447e989391fce3fb430287e30fce1db43b5842115293fb6005800f001a3a2446988d10bce17940b3900309fa024c2ed800d001e002c7de88f1003a3f0474488d3065e23a41c0893f2006075c7f688d10bce0f241e2831b005600a40a681450cd6116407d855306ea1e2411b876306013f9e007800d001624d418d879f00ca00bc033802d0ebe1af47f350038016003c0068e8911a60cbc4748fbd11e20e0467489151f821f1446885e70f8e0f840c285f90f3a0c6c4718f7920063fe647d801f0ace041462783731e7a3dd42ce4fed8016003c0068e8911a60cbc4748fbd11e20e0467489151f82007446885e7078a1f1c1ea893f0f3a3fb44718f7901a63fe40df8123020a400e4a385c10b6140061218ffd86220c027fcc4650cde0c0c2a987909fdb075c2ed866c9fa71e74214880f1f5f18743ff4e899d1233f449083af001e0034005879d00c624fc4688fed1272203c30e87ff0bce10b40b54e899f820dec3e383d507b63a2267ecfc11fde1f12494c8150fad116e1ed87c686a7003c006800b1f7a23c41a9837b070224fc484897b07aa3ecc49a8fc10f8d0d4e007800d001624a408380fd128e24041a989430b7e33f21a9c92901fa2404005800f001a041c4a380a9016203ec22d800f001a002c3ce83530b8a2e244684353801e0034005831b00c600ac01489210afe17c446889350fae0f547d9834b1f5e24241a9814288b7003c006800b125203f44808107128e03ec3ce845b127223443168fb58b9216c2494cfb51242400c18d800f001a002c1b984131f6a248467489150ad624a449c84190842234c19788e9019a02d42c0834d069605dc15c8ea511f6007c28a8bff10c20552494c79d0ffe2e1430289289f6b003c006800b0f3a0c6c800837308263ed44a18cfd0b7624642b7859b0c0a18247e94fb5801e003400590010ad63ed42bf893f1ffa3fe47d989349f6b003c006800b0be23ed449a500388b624e44078910a00333a448a845b1272400c007800d001617c48005003801e0034005845b12723ff4800c9351fff20244884ffd9f821f1222dc91108b62484007800d0016205449a8fc10f8e0f5467489151ff223447fe86050c3224640838c5e9ffb33a448a856b0f3a0c6c007800d0016179c0a780b501f6041c07e8947120217142d84fed801e00340058fc10f8a33a448a85f90f8e061400e831b11f623cc00f84191e4636bc55a8b7d06e62ae40d28a949f83003c006800b003a1e7c017802d1f81116e3ef800f001a002c7de88f10c8a) (ReplayFast.packedGroup 6 0x2a94204874b0ea61f5c77f8ea29e371d8c4bb4eff901224fa751c93f1d4623b2774c32f08753a8e00588c5162224f401f80411d46234c5dc8a9d128e1d8c772c68b1d7b1eb43724ea388120cbc7518391045e0d9c0c487d7088a2daa751c00b065e102401f803b06c62e440c4822f0fae2dac22486f104fd2c460058b1097ef002c0448c1f17ee1f92729c3bb1c9307a411e4dab8c1219326c2c8070fa52ab6248848f155930567a887da8a6f167429b859a96f7040c2cd819b02452c4640a8e00955f08441048aae95ef0834190834c9273041409149318bb2383a496c68b0ef63fc2492c7770ff924861f180cf06a1246640c8462922b1bb427149118f2e2fba486c80d0f7124262f88c58920b204c3dc49018ace167247ec5e50a9e1c6a47dc19903361f9a479c3230f31231e0e7866a83d707ac0f08348914b1a1475e489b865215ac3cc484b9a5e0d9a1a9c3f706cd002e0058910850b033405a419d90e20862049c2ff087100be150842f07a500b608483728053083c774401f8cf220aa007c833118e1802006cfeb0fcd002e0ce800b001a003c014893507e2007c498802b90261f5a014c00d0016003c00f893100523f2c4a14029803e24c404989250052248440b802f005a1bcc2ec86bb0f361eda014c00d0016003c016819d003e24c46c288e90052238c04989250c8a17c45fc89470de6171c7e840298126249400f89310bbe007c49883a1001600ac0148149029a07346c3811a8127007c49880931202177c14286ed1fa1024e006800b001e00b40ce801f12623614474809300ce2352049c00f001a002c1cf86ef003a1ce43e285f11242205c2ec87be80cf034c588401f833a0d4c015802d003e24241f5836680c71d94580401f833a019c49c800f001a002c03188d5003e024c49242df8ede33ba049c02f005a392200fc3af0126007c446821307020c741a6834903020f9c02c82b5057a096c73c8e5f0cf2227c41b804501a6124a0a8c8cb0ab1007e005800d001e084c1c0831d11e6007c1a6834902a239e433d8679156603347ee4151830223ec00f82bd07ce2254422873b1259024e1098381063a0ebc47d801f1f020d341a483e301522ffc420886111460d7404980d3018e054416f87930d4611c4249435d88420dcc0d287e681531d0c72f85150f89024e109809307023e0400f831d06920f8c47d87c50e86210442c834d11e60d74490884b01b202a479e8f1a86bb0d74425ce4b0d2d0d761ae8900888f17442c4409392020e04109831d06920f8c1ea834d1f020d4c47d88f3005600a4007800d003e002c3e18e791fc6397c33b867b0cf2250c28a88eb15662ae405483731e7a104c77d8a9507960f3449085290542075c2e880930362051216fc31d11e6007c3cc8f7f0cf22acc07e8af680c7018c22382de8dfb0f847af4665884204041b94447888e1994378802f0052003c006800b09ca12b437e84bd128d1bf637e859d01f604147e989008dfb00bc015800f001a002c2b38589128519961c0831d001e003400585db0b8217344718919122a2fb42fc85fb07c23fe2223cfef12410c2e425837485bf018c017800f001a002c016801d190a24945f587c511d61c9477f4063849206740338939001e0034005893500c6238c005800d001e24d41f883af061624847ee8381063a23ec00f80d317da0d3415c82df088e17cc2f78064888f2cf415c8e99088e20dc44685b5038a0f9a2dac0470251111e47d88f3003e38f467781e103c6107c22e8b7905d50c2e005800d001e24a449a42df81a623ec00f8bef0b02061428a806587ce20cc4494063801e0034005839d003a06741f8835300ca018c0158029005a0b7c0a181cd0616111c18883cd07960a9c049816d09fa16d4378827c8b6b0c0c017802904d21a2c3bc871b0e4a1e442a9889a861700a40168c1485bf0e740ce83f107020c741a9806500c600a4006800b005a03ec1b98375082608dc1e683cb04ee06c4176811b02da0a9c04982538c56354a0cec067121a067416f8253120224e4007800d001623c449a900311d20e042da86651242075c40a800d0016003c80188e907021064192802b00520dcc07d8143028a0e742e288d51232106447d88f31b5e2dec1854665883223ec479801f16ea2bcc3f28b7d1d4516d6006800b001e400c474838112721064192802b0052250c1ae89210cca0e741b980fb029216fc5ba891886bb002c007800d128617444524253801e00340058fdd0016003400789352006003c006800b11e223a449c802f005a0d7412989250dd62f521aec0d3070e106419288fb11e6007c1a68daf0fca2df41b9837103c206945bc80fd152a3b0479442df80160034007819d126a400c474881305be0dfc1be89011a4a241216fc00b001a003c0ce8935102623f44688e53122a400c474890d05be1bf40698daa85bf0034005800f033a24d4801881300ce24e416f890d0b6a238c77289470f4e1eec1cf835c9dcb2434766c419064a2b2a2dac02b0052002c1d085b5029a05240e6811a9b57177c48046fd90260034005800f200623a41928e9c85bf0034005800f200623a44868419064a0b7c77288131c1d0a161d08ecc833b2434033819d050a242437e8fb312611bf60338285121224e46d58419064a23ec47987e51b5e2df41b9837116f2069403f88850df9)) (q (ReplayFast.packedGroup 6 0x300e60189b70c0a3ec63458c569917186467d4c03a0b226ac60185871326322c0418081010a17c48254c8b97d6269c3428c8b0f89300e7d88c03132e181433a80830102021439c8c370d3e1a4c3488f41118a1f1482d904ba096267a82dc515012a020c04088f9010a17c42fb89930926163c07388a91e3a3e0402d50598d06415e4d189ab091219d464646d38da63ec634189a2983717c42be46d38da61a2c6024af587aa0d42369c0a50146027c041808100be021460d89930b1626ac7d889a30d161a3c57a86ed134e039c2738f1d04661b4c13d8e6113053ec660d89930b0e12042c580830102021403086850d12140c46280b91f61306e030857318364146828848109554146052809f09d21b0c2704c1b9356383c60d9050a0ab05a42f54c1b8d0a269c60d89b320a717c45f54c1b9836383a828ccd1133d2fee05180a117f5316e62d8cfaa09f119c214840ea09b353c123504b8c3a33ea823c0a1013e020482450458dd22ca2798c3211e613a5620f876d0fd10bae20f876d060a08ec1754c63952a24ec47c810706da3a525e0c36d0fcd2a5e2448bc10f891b8e3cd86e2915b24ec052809f11f2411c4d1904520961bc44c189ab152e167c2cd87e3095a1e4c2b7856d0ed613842588489115a1a8c1048826952f411c82586f11306028404f80fb152e0dec1c78c62952f03ec4d586f1130641144d1893b014a028404f80950106020447c8085020a25fc0a280c50212041c54b84891e82138425685990ace1f8c4c9876d0ed603b454a8f1d15ee209a54bc0c5010602040428a970b02264c0768f1d0426410254bc93b012a23e43c9856d0fc61a8c3b6876b04122a5a825d047208a268c2c980a5013e018427384e9095a11f4255904b0b32167c3cb80fb209a374c4bf504d8142027c0418081010a05140a580c501da3c741a682131586260a825c0a1013e02041bd838712fe41260a5814d016e046a823c0a5013e1ba459484e7132612b42b380a50142166430286090cd6267a822c609133e028430280a50cd5410e2f28cfaa0831a8c3ca834ca07f097422f503d8dd61d8281dc405154940e61fb8d56924b1ea449250378e4e1c0a2cbc7970b2d40d600c80f2a0670a8c390502b86ca0d840c8902aa0630cbc1b0902f87e60fd4037502d86621a241b283610d721aec0c8852520570b44037502985d218246f685670346166429c8be8a04f20d447350258c121f8c2cc85390961408e15083cb05fe1c727b7c2db1edd40863e287c90e7e0f7c5ff501f87320e6c025501d87de05840c9501b85fe10ec0478784a0330cbc7d25017954a10243eb501384861b72807c4b70dc1400e21687fe9ff320243c1842b0ff93fc64068b609fdf333c59581b902293f7601380250d4d3f4e25b804091bb226c193882a8e8f016c46e8746977b106454e83710ec62ef27dbcfb70bcd238e4bf8013002a00444714fd18aae17bc6d54fc5832203c27d8c5eb19f53e861ea84130146027c1f8843d13160c746708371040a084c11b82771305316e4038c5a9e8311b47a0400b80163e827d1c00b1f453b6e0058eda9337002c4cd4fa980163ea2227c00b089d10de00584369cdf002c7374e5980163962700c00b1c0137760058ddc8113002c0444da78016369a043c00b010d00f6005803c8117002c045403f801600fa6e1c00b1b850106005804092ef002c4bb4abd80162af2680c00b1a012f4e0058bd29683002c5a04af180162bc2037c00b00dd2a960058aa49583002c5604eff9072011a62dc0a50142316a58cc79d0f3e2c62744cfc5188137163cc87c517ea11c42fa85f115b12c6e0058dc511ae010458d8ff11f6200ec7e98fdd09c6148c7444b1b80163fc46e28fb1118a2c6c3eb84d70b1e06445528fd09637002c3ce803d00823bfc58d89469dff002c7f88fef0cb2164c77f8da69fe3002c6e288d71f6223142c384891fe22a9400e8c1711d53fc60058fb10b0e14946e284890b16235c3928041007603bc0c888e90fae3a242738e5f0de22352744c00b0116159432e8fee9b8b002c0458fb10e961d5428188c513361e7401e80411d123fc458d84a70b9a163c6e281890bd53fc6005808b1f621d2c3aa8503118a266c3ce80871b86162c0c481910bd61f5c6e288070c853a260058fb10eaa022c3a585031d113fbe0058fb10116231446885e70bca147c2818aa50312163c7ee858a9fd7147c2814fe38baa03c27eec00b0f3a1e7c01f804109ae1b827e9c00b0d2a3ec446287d71fa2380449f4fd185a21d7468884a30b0e163c2ea835901e13f2e2ea81449f6714742804fb18fb63ec449f4d45831605aa5fbc00b173a2024200808701122fdc21d8d450fb53d463b18a9c9e370b041524ec580163c6a6a2cd45173a202447684011ea20d840058d45173a20244768401011223147518f51059e0d8c76288d70452266c18a818d08bd2fde5ce880911da00742008bf70fb53d7e3458d3297ef0cbc7518bf70eca23aa6a2c00b173a205449e880911da00742008089088a3514469832f07961f6c7518c1e9a8b002c01f804117722a744a387630eca1eb46a288ea98fb0e0463e4f458a5e3d12762c01d11d61d943928031118219dc62a87e5034e1e24465869f0e062c04287846f05c23b127a8c32f11a6106475188eb1ae60072794c68b0f521b92751c00b118a) (ReplayFast.packedGroup 6 0x36bc2098c82985b0d5467289b29053040c4cf835520d916160418081010a410c67d4355931e10043ed8103133e16144c980a1131e10040518c2d08be0dec1c88983135641c44bf893b012a017447c8355105208441048c6506ce03cc05c83cd13162a745798c5c98cb040c4cf893b012a23e418d832f0cca262c54e8c5d956a1dac76348298e4a02844c78401014630b422f837b0da61a843ca88290f3a0cbc619898b096e2ef2414c98f080226ac39286a706aa41c44bf86d306ce031463287a086ab263c3928103133e16144c980a10802028c616845f06f626ac1c8907112fe1a5449d809500be23e41028355045e1a840fa87930f2a0f2c59e898b153a106455a876b06e620a454a4c2da0e225fc2c28993131e10043ef86d31dd241d43928b9d088a26ac6168c5d040a1a843c987a118ca160283ac98f20e710043ed5071931e10043ef80a301420e4c22f84131dd20d841028c3d0206267c052809f0d4e12245ba8997203317247a6c4bd09c13ba604180811dd116164c784010fbe028c0508083010216141c9901920e516164c784010fb625fc4c78401187a1a543ef805f00c226ac3ae8585091241d42448f4d18c9229e1848493114e222a632c103133e41ac4d7893b012a23e43d689970c1204147a08387189e3a546e987e302461e4c2b785970ed6070c63286a08b0b040c4cf897f131e1a543ef805f00c21d748388401187a1a7c35387930f2a08142c290750f5a265c3048c4ea0eb1b4c64f90751b52231283ac0a30142020c0408da50b1e0cbc1ab90738876117a2c2c4010da616141b4836706f61e741978c33131611f45de5071a0d626bc36988ad132e161c24c8fd5986634ca6d0c0810f5a3f546d04d41863a3502837c01901e141ae83589930ba6263c081899f014a027c63a89670dda265c1d084e70c1225fc2568dd2a0d7040c4cf906b20db26cc6718c38a0d7263c4098b61130602140418081162e3c743ef80a3014241ac23483f1031e262a835c21306f60e844bf9069863a31ba833c083010202143028cfb2086179a832c5190a261952821c4ff0bfd368636987a099a31cbc33b8c270d420f541028360991707cc1174c6d82063d9a5f9c73d17fd2fb6140827f03e608ca2ffc08100ba17fc00b82a302d517fe041805f118a05a415241038bfe33444d581031326173405080a50cd62fcc0428081136e322c3218eed17da181404f805f00c21d8425e8da10fc614046364bf38142029408189930b9a2fcc3354d55818a0d2c076898698d712846aa4bf1879610644c545ff9356263c5f689b3014a028433790430c3a26dc08189930bfe16e44cb86050ba225fc3f384130c8a028c04a88f917e2119c232837b07aa1f1c39f87411e1a060c0bf89388207040c2ed8c6aa0a31f9c0d1859a996b1d8c65a4bf1814602843e48bf10fcd31ae4c78c6b136e020c04080850bfe205c82889aea0bf17ec3e450478f4e411a649c0a1013e01740a6814b016e03da635cc930206176c2ff4c618dce1ee2081c10318c2181405280a10cdd3186635856718c1040e081898ea0b715643c841518eda34fa081cbed1366416c2fc85fb18d6159c4bf86451276025447c880f135626dc5b8905f0eda040c54a8cef157222ec3a081510f8e418e15a87908207040c309859aa0bf2fb44d986450fc6184c82f90618e821f1c15a878aa0bf24ec04a88f900b62ae445f8a9502a23dbc3c74ed78a763b5a82ec22306cd416e82d89aa99a333444d7505b98d6159c5f689b30da615f43e284890e4a1ce44d186b720af1ba44d15051991633ea635c997014a02840418081010a31aa661c6d30bce1e841978cc29cdb1eac3d04c6b8b8231aa62dc0f306cd3066297853b0f112fb660c8bec984313fc2f24bed8bfe41444d78bed070e176c4bf4bed814a028433780830102021462d8c2117d9316e62d89b70fa60294050866f0c0a39b2610c7d71842268c2ff90570b9a264a82bc567014a028433786050bfe166c3eb83d50ace24ec04a88f90bb625fc07f80d317f216041a88af7091e2ab4109882702fe20e42da4c638ace166c49d80950fc61f9c3b6876b0346318a828c5d90bfd316e0418081010a316a821c0830102021467d4c8b814a02843358619115a265a635cc8b0cd5319654a81e1104d2fb664589968da72fb403086830da641425f6c68b0d0631925d5c38d17da034c5d54c19902a263a602c0bd0bcd300e0c2834a8da71b4c4d786831346300c4d98675010602040428c0509121204635858b018a306434988c501c2039c4bf8f1d071a1a7c39287db07aa3ec618e834a9833269c60284890d0630644d14c6b8b76265c2e6899f18d626dc3048fb098d7300c4d986831346301424486750d3e1c9461587d2980b0204041808519f6300c4d986830b1e268c2c38c050d261a4446280e112fe1b4c4d78085010602040738f1d071a02e42f58711182a1f6c18f8c6b131532ce052809f094e138a623c16907a1300e6238c031326161c77690569807300c0418081010a01848218c0301420294623866b133e17c44d187c50e5e32ca623cc03010602040428061188e410e34286870a06410a623c68b188d416618f904b87b60d2a68fc7430f8903e60a080f885230f8c68f835083e324ec04a88f910822ffc415887506420a440f84c47934619d44d380db188d))))) (q (q (q (ReplayFast.packedGroup 6 0x26dc042808301023c741c089b3019e25fc561839d105a260a561c0a30142017c02e904f08d120b6671801f136e25bc41687c686ab26bc042808301020d5478e8ac313061f4c3eb872507aa310a561c0cf12fe2b0c042808301020d5478e838118ca0314042808301023c7418e8e9c98ff005c07b4c65810a020c04080cf12fe028404f8d4b029a03ec2ea85c91326265c62f860519f6301408d4355803e0d544db4c5d872e17540768d3c98870e041098f88986f10a43fe49878206310a416c98b07aa2fea414cd2f08d117fe0fe87a08b4f005c6324355931e07c64048b9c81b712d465d40cf823a033c0f8898706aa26bc2d386f113060e3c4148c7f136620b425e80db132e1e5c2ff482d9356007c4db87a90da61b9462e882c81b70d544d785a70de2260c1c780db097a30344cb482d803e26dc3d486d3014a027c37284e1105a30da63fc103133e26ac067899318eb17c4642482d810620b41d68247002e07f4632c1f31a01317634a808300c231fa414c6cb0d9220a22d3c355019e007c4db87a9023a1a54052809f18ba1ddc4d589a7186e169c60b4355803e26dc63a835518c931d618d8c7498ff12ac63bc01b048d31d63698afc98cb31d44cb80db1819318e00d84aa8bff04142ff41f181b6007c4db81f1135e31d44cb8355185b04145f841f1803e26dc61687770df6033c4c980d30206267c06d87a9023a1a543d7838d18ba1bc44c189ab04263dc4820835118de095424782b50f2a1e5c18f8323060a15fc2f981f098bb040c36980a5013e018436d8b95096e178425584e8985b029404f89a70cee30b44c186f113561c9c34f8c370b4d30b673089aa819f036c00f89b70f521b4c1aa80cf19ae0dd25f8c31d06e9214611e8851171f221c1844b2f8cf607843504b09a04e1dd2416c01f136e020c0408085101224945ce87d71f423c72414c6d3003e26dc4d587a9014a027c41440db81b6007c4db86d3046e26ac3d48105132e12f437086e50de21d8c3bb8983134e1c9c68b40db803e26dc1aa86d3046e26ac3d480a5013e036c3cb85ff10531b943bb89a7186e31dc60b45ff895a12f42ce89968b4f1224274435587060e1c4c789831fe226ba06dc6d3003e26dc11b89ab0f523cf41b980db0826264c1aa85a7132e12f437086e50de21d8c3bb8983134e092c393878a8b4f0784081899f1276025447c856718be14dc3058c971d8e2cd4108823c81b71b4c00f89b713561ea41b9841301b6269c61b8b2f182d0d56369801f136e26ac3d48c53134e036e3bb88030dca181425684bd1ba6265a067c0fb020a2cac4cb401f810a020c04080db1e3a41ac4d7809511f20d544bf838d0b4e260c109801f0f261e5c73c86a306920d3463782bd0a2e11c40678ad8891722a4249401f810a020c04080db1e3a169c4c1848b1366007c3ca8ce31cf1007e47c809520d626bc04280830102036c78e8103133e0d544bf838d091626cc7c08bf50b4e260c05488411efe084c49d834d0f32031c00f448ba0d626bc04280830102036c78e81030fbe169c245898b1306084c1aa897f071a263c1f885ff069a31bc06289930fb639942c745ff931e0214041808101b63c7408187df0b4e122c4c583f113061e5461e8e788b6b0fc43ed45a78206267c83589af0b4e16d41aa897f010a020c04080db1e3a0e344178af3063e092449d809508322a741b98de116f22a5464b8863166a3c5472945b58206267c3068dae8b4f040c4cf898b0b4e18343f1876b1355169e83589af010a020c04080db1e3a040c4cf835512fe169c4d98f8117ea025447c85ff0e862ae41c6893b012a16d22ffc103133e2fd41c6893b012a23e43e285f5157216d618e86651fe9169e12480850106020406d8f1d20d626bc1aa897f071a040c4cf898f07e20c7433289ab0b6a031406980c7132630f42c285ff0f16169c10a82b5069117fe04280830102036c78e831d20d626bc1aa897f071a199449d809511f22de454a858f1d8232522dac0850106020406d8f1d063a41ac4d7835512fe0e343328103133e24ec04a88f9069a0d2c10a8c3d0b0a169c3c5879116f2376464b817d107616d22d3c93b012a117468d45858aaa1dac3c44355931e0214041808101b63c741aa85a7063a264c08e906b135e040c4cf893b012a23e41c08b3d0b0a0e744c18213069a03540668e4b0f323b0442e886b0216071c79e8b8f1529161683589af010a020c04080db1e3a0e044c7831d0146028404f8585040a084c4c18277046e0dc41ba841301f6117c41681428b4f264c081899f0c12317c5ba836d0ace040c4cf8609127602545ba87e30f3219dc63190288b0b0c7405180a1013e31f41a683d5018a117c666814286ab175404280830102036c78e906b135e263c456899718fe0c741aa839d1612260a1aac0a30142027c0a5814d01f63554640837281b716141aa89b3134e1cbc33b882913261a8434f80db165d161661683551366040c4cf89ab0e7216143b187890c8e1f8a2c2c103131e0204041808506aa26cc67d87df0da6028c050805d0b0a1c943e383d517e21c8c2f585e50bfe18146db80190fce05ac209832f08be1e841c985a30b4e36825f8c35513661c943e383d50102020c0428cfb0da613fc3898c330f4231742098bf098bb040c4cf8b750f5a265a2c2c6d30e361c742c290670fce) (q (ReplayFast.packedGroup 6 0x4c0088015127d01865e5805f803e004400a801312ed017600f8b928057004c737401f810a020c04080db1e3a00ac00f837f12fd007e015837b003e268c02e89af0de6177c561402b810a020c04080db1e3a007c4d1805d135e328c4c986f3131e1b4c03083a112fe0c7401589b306aa1c9463886b8805701744d7898f00c20e844bf805f003e268c65189930de6204c6b6898b005610f404a87a30ffe1edc30285c71cea265a04ac0db18d900ae02e89af0056263a030c01f134601744d786f3131e028c05080611366204c3e683f108d1018600f89a31b0e265c3798cdc80bf007c4d1805d135e328c4c9898f073e361c4cb8567010a020c04080db1e3a040c4cf8b610f4a204c78989b312fe17c45f7405d931e0214041808101b63c7400f89a30206267c369805f00c201744c186f7012a264c2538b291b42175458b86bb132e25fc6718205071a26ac4d3875f107a26dc2c78809018a2bd43eb4095810a020c04080db1e3a0e04081899f131e007c4d1805d13061bdc29889b3010a020c04080db1e3a1b4c05180a1013e025447c80a50bde17cc67d831d02720814140827b0d721aec1ce823719c61224676897f06e22eac20983d5057211944228809112a17944db8fd907cd04e604280830102036c78e831d003e268c4d5857301420d341a48c6f018a0f544bf87d71e5a0e746498809134e352c4db876502721f92052c01f13461bdc04280830102036c78e86d30146027c052820505021aec1ce8489197e25fa052c0850106020406d8f1d063a028c05080a5069a0d244bf80c507aa0e746a58ccd08bd14c6081899f003e268c37b80850106020406d8f1d0146028404f83550be21c942d5831d118a25fc1ce828104fe081411b834d018a14c46a548c5810a020c04080db1e3a007c4d180d318de160c456c20509121afa2d5c0850106020406d8c9480bb231449d805d1365029604280830102036c78e891118dd01761aa8725162e264c04280830102036c78e838b0492007c4d186d3014a028404f805f00ba1ae435b8c69045a122400b80f7115a3374069899712fe172427381450b561e8258bc01f13461b4c5cd493b918a0214041808101b63c741c58249131e007c4d186d313562c5c4c58bfb101224ec25386bb0fae0814747493b810a020c04080db1e3a0e2c1248bfb1662338c4d38809063e007c4d186d313261f5c1ea8ce106963c9c10280c512fe1aec2448c331276265a619c0db014a028404f87ab0b92324c2738145087a16a43ff493b810a020c04080db1e3a0c7c1a580cd1cd6040c4cf893b012a23e462c85670bde1e6433e8eea97f7036c3d781031d952c5e4c78bfb136e040c4cf83f1003e268c0428083162e269c3c2883d0c2a265a58bc01f1e5a268a462c01f20ad22b604280830102036c78e8103133e24ec04a88f90b02160c3cb85ef0be6391c1a640db803e268c4c780db162e1bcc1ca89b31b0e33744cb40db803e268c37489af131e007c4d1810301b6265c6db89b7115a315c253849b132632ec2f08c330ace23141c982231959315e081899f01b6265c304801f13461b4c35b8ce318ad36de06d8997131e07c466e89b2997726bc4c98997131e040c4cf80a1013e22b42f0839301be32ec0a140db803e268c36980db09363f5206dc6d3014a027c06d4da1803e3d5c4d145a58832378206dc4e909c6169406d4cdd86aa1c9400f89a30da61adc66e84a7132532b600f89a30da61aec656836499bb007c4d18103133e1b4c1aa85f10e4a33726aac3350f41346e1c0834a9a2f031c1a64d01840a31f2671c01f13461c943a58ce299cb005c0784ce386aa26ca66bc01902d5330e2e484e897f720241f88bfa997703ec6f6498781a60dfc1a5435586aa261c4c94cb386fe31ba64ac3811e393226114839106c10d561aa801f13461bac081899f0da6020c0408085194641142538cb3097a26bc2ea86bb193a12b425b899712fe081410e8f1d070e231458a898b066e320c4db86091ba5320e3d487a099030ae415a825486ab1f041aa89b71902007c4d1805f00c21ddc3af8bb49903020c1aa89b70f521b4c00f89a30f42310c632c6e90db9310e0fe824686ab0d544c18103133e1f0449d80a30142025447c87df0f8a2cf43e385f50bee0f544d588190b0a054454a8ab9060e1e444c78647189a119261ac5ff048d30ae0f98246978b1b9c3d287bc9587411c3de4355803e328c4d140cf8f462034703401f9586007c4db83550f46033c4bf8bc5186a2eca5e2c0cf12fe177c1aa4ac3803e26dc1aa87a3019e25fc5618805131e381c1d085df19252b0e1aa801f136e30d41aa80cf12fe007c4db898f07422b0a416c1f5045d0d5600f89b706aa30ac1aa80cf12fe007c4db8103133e1b4c0418081010a26cc4d58739104220b478e8bc506f611141ce84511306084c4b7831d131639e48268677190a269c3d487771cbe0d342f88bdb091203142c48992978b0d5408189ab104226cc39c801f136e028c0508c4308522f12621c085010602044168f1d135626cc39c845b131520b61aa8103135620844d98739019e25fc00f89b70106020404283930f8e310c1ea879d19f63224661482985461c721aac9af019e25fc05180a106aa26cc671882d131e0e4c4144c43819e25fc081899f0f8e1f141ea85f11f4a264a416c98f003e) (ReplayFast.packedGroup 6 0x36e435390f38c122982872c1030bca17ac315861b078e4392877c5f114c143a61b08367072e03ca872c6f121de081411a8ba321e643a487990e71b2e43943c985670d42291a872c57d0be24392879ca7714de43c633b86a2a1df1a3c19a90ed84061b3e36787a0a1d72a04874ca7b182e29ca873ca371472305c51d50e594c2305c53150e39cc2276a3f8ca471496305c5244317866a18c487187f10f462b8c31890e30fe21e8c2148335002e3edc1e383bf02c217943d084ef03f21be418b50e3a1b613bc7ec50db8bd20efc3ed47f1a1b618c43f88b96a1c30c741b847f18d120cd43f887a0a1b718c486d8b96a1bf28b46cb90dd8f8a28742f88a22972f1ea45cb50db8c6217943f8842910420cd427e8be70b9a1e845168d971f1e289286cc9ff13fa305c4fd47b189de0cd400b85e7078e0efc0b087db10361ec437986f90f4207e418b4ec59d8a1d9404150d78f5a16ca5d7c08b01120a9c475806d0eca140c5d750d582c206441e850d388520202868c743219f0af455d4cad9d9632b2866c1b1017a046a865c8272193105420b8a94a18f08a41c88368a18b070c32781a5024d42260099088a1871ce43504353865e0d4a860cfb7217f33b42f550bda08a0d9a85dc7d70fa61d2c4cd818b03223edc2f58ced0b1d42e624b84e30a36121a81dc06f206e40ea85bc21b186542d61968798a1671e841988333008142c63cf8364a15f1a0c36d86e50dd6091a856c68b0eee2e52855c5bf168d42a61128368a14f1a0c37586dca0cf12f483350a585f6091a851cbe709c5427631b909ca143043c061509f81be030a84ec63500553fd63418ff4a1372fd437e8e7ca1330f6c4295097841a2aca84ac6590b0d424e378909084ef0c4413b50918f023d12845c4c10081421e843908aa11f260c370508d89821b92845c1bb0a9e0bfc844c011002a23b2843c54f03760bfc0095085a0da1b92841c0c911f142063bd8779155941fe4388840a0fb13fc6ec507b8982130c0088040a0f300540088013128d41de794805f0d8616da83accef106e011a838c06f0952161a836c68f0d1a00f2835c2c70629419e37886dea0af17442c5504f84460d92823c7810f062ab266ec61f19b94116199833111d9410e177831484031c7c38d820105490b7e3b882dea07703a41b143178122023c037816d09fa0c5c3ac82d2a06f0ffc1fe806ea067179c2f2816109ee01ba690c3f91a4140c61c389bea05f1e943768904a05b087435d502b84360d82814c29f0025409e3c187fca03f266c3ed501787a206cc0b64ffd87de0fb40374ff58dd201827ecc7db1fab0fec1fc806e9b771f5c3e983fb13352fa61b08c7906cd100e3f28b7d17d105c62ea85870946162c3718f5301d605c40b58dbb011e17946768aa50fb6100c4f84fab878e36da7a9c0e11ea5007e00f903a9f53007c80f4fa3803e40aa7d0c01f20613e2600f902c9623007c588400b803e002a7c2c01f1f45266e00f899a9ef3007c7d4444f803e113a21bc01f086d396600f8e589c03007c7004ddd803e3772009c01f0025004600f8010802b007c00a4abd803e2af25e9c01f17a52f5e00f8bd69683007c5a04b0d803e2c32582c01f16092bc600f8af08097007c0254af9803e2be2037c01f00dd2a9600f8aa49583007c5604f77857a40227a2c4bb0dbd3ca600f802b0022005400980410dbd3c6e16682329e171a3c34688f09dd70b3c1b34edf803e005476f4cf7803e18c43198cf69dd314942c74edb803e08a47c886bb0a4a40aa765c01f205d3b1e16882cf06d1366e07483931b353a766f686090ace17c441287c50afa15fc3278ccb0fce1f2428b811f05d20af477d4e8f803e1bb427184df0bbe012a737c01f154a1c72732c5ad0b6e172408a4e53803e00547854e4b816e0452695c1bb1a55391e3ce879f0dc2367c71bc2fd048d386e2e6858a9bef1a8452a4dd98e421c6c17c82a49b9b007c0098011002a234a6dbc2f7054936d600f90170fa5368600f88131c0136463d28d2899ab1e8c66a4d8d8a8a120c2804ce3803613ec1534cdd803e13dc037815b0bcd2c7e3788b1e999b0cdc19a88e8997f1e0c4014ac383622b0a65dc1bb192532b60b083d099470a6c38e4c95897216b2649c1b30bcd31c602485e08227044c0434c6d874634f2635c419064a0de2634c10d010d315e2b389f50c5a27da619c24104f92fee2e185ac979707cc7fe8234977b09141014b998cee36d25c9c32513dd2ca6508821313ad2c5e0db843295eb285439c8a10958702f40b54aaf9b222962556c01f00223b6a4dbcf1714a526ce08780f7029926be2f289ab8a7a146c2b249a797ce17924d1c1910821267e3bf87fc932f007c0098015002224d24c9c4e509ce1484255498f8e4a1c6c6cb498b80920a024c1c2fd0057007c015497f9e2e1f1249dc325177900061248000831f1f7c0c7400586760012488c7331f551b8e00f818900dd1b7e37186de80ef383403b48dd8f2a2372000c7df000123e60128aae918b0094556418f8676063a3e6c0251c8d00163ef80048d03026434046d3890231aa2d5c79f1b1914c633b9036887b11d46fb43558f562e620f7c09d1e8904e63478dcc82071a4c81940db8eee3ca2052c46f1f09028e15881ee81431a1c70d409f85ea38da04ac1f51e35021605e8f7881071a2c7bb4081803e))) (q (q (ReplayFast.packedGroup 6 0x304e3d484c7091212ac5f3806b00da17942f591b1119e18748b28cc10f0604e43d087fd055208bc33a86c510420c0488f845518260d9c89851bb9ece281a8dcca1b151228148dbc3db077146d634990290e3946ce19980c2854b01bc15280e5011146c62f2911d0bd546be2f390db0dc602e473b8086a35b43fc1b34b93863a2e4a8d5d0c10b1644760da90fe973344745cc91a9883228625ccc4191731469e26b84d30cd12e665088b99142546962f2919f17cd468e1098a02a2cb18c43199164a34340dc7d28d3508c9467e2f290db233b023c676519b946e291c8778c58a3330aa418086c50f41463e1ca8362975b2eb40454f7d9efa1e9c8c785b2a31b0cbc8c6519785ee0bc416950e7a1ce31643f851958d8e1e828c9c38113f5464614d8720a31f18ac5564dc38f5a1e8419b83351b853a067408a46a31b0cd4118518b8c5a32821dfc32f077d46265138beb1451461e8a38a50a30b285c6438a00a2ff0d841b4833301e5450e8bf91430f89460e51f8567149d46063ce83310666370a8b5c08922d545fe643917d93fe2fac4fe5113811e444a8bdca0b020a26f2338d037218d110e22184450ce145e65048a41031e27ca8bbc80917a545d62be8a1ca2e728645348a4f17722a228b8cc9f1b52021a8b7ca070f9245b61ed89f0a2d340dc1b15165932e445e00a80130022445a8b1c6750dc9444e048843a996b446c3e243178dd20c5a1dfcecb06cd0c5e65a9113197645a41df916322b60c5c209849922bd32d665d9169077e458c2148631010110d639c8a24877f32ec8b48435062e12246108ad12066179c04488d701160a6c1df87db132e45b465a871d0cea459265accb511d945b618b843522d22b446108429127d444e8b48435062e104c5f3911320aa17948b6916f0ff2153c00a915ea2df1c7c1e385eaa2db0bfc5498088a2d7004400a89430c5a18744a389091f0545a68b18cbb08760c5c21a8cbb22c62a8c00a801100ba459e02080daa2cb00540088fc70d3d436e86d85e6a2c710d43459114a2c30e1c4e4515f96a623b28aecad1227617928adc0110a8e415284cca1714f22a1453f90991401456681b8c7b866631ea8abc7c90be228e44298a3aa29f286c8a78a88886b1ba421a5155951229f45208a8320a629aa8a9c78500bd45268a48a189d9f3b3c502500d888a40328a8ca17150e063c500514f94fa2a0c84c8a04a29b40dc1b3514b94322a248a4c18f1405451e505818f13e9451607180c280a7014c47f514394261ca450a514194fa1ca4541513fa20e282c62789bca27b023c6769112a25f3d9c50d50df812210ca21ac3170826437c8608169077e1f6c89d85e5086a10a48974435886a437c18b90c102d244ec65d913d08721264044513d885e2a84040513b99da11fc0455139965227ba89bca03149e35044e8513587022812899ca15209627fa898cd9708b64362896c72f1cf5447e5098a11182e285286fc435218206cc86dd0ff221d10d65f39113086a437c88f90db0fa61fdc8968813087144b621a8be7223e437c18b84890b6a436c3e987f72226207c30d912ca25f1814244911ca24f004400e511f862e437c8938be70826122488f85e4a25b0054008912b91d6235c60b801ca24f2f9c8898489154200540088997222f23ac46b872f1b65437e21a8be7082610bc86f85e4a2072a3451550df8912181488b4435886a2f9c889843b17ce2a842f58aff802a004457f84aa886b437c8818be70bca437c8938434a25335143ed51278fee1f4a86fcbe70bca437c30284890826445e3f39124a1ff02e487f5085a1ae1eb405e9084a1bf10ac30e90dea22302f404290ff029944166098d97220936566cb87c6881b01ac036840c862f0c5c65d80132222365418b8cbb002610bc2128ced222e17926cac31719763654009512594ea29f460b8a82a237365c88d8a72a2471f1c50883db13f536566ca91118d2644526cac08d1b2a005c88890c09b2b1ba46ca5121853a080a88cc42f0862004a6cacd95062e2f9c88c85e4a23f181488ec7e71b71446e53d8727150144660dd8013085e109488bc60508261f9c5174d958dd2365288ac2ff05ee1c726cac01b09562f9c0358d95222706ec0d985e89b2b005c6ca50ff831205aa18bd0ff062e023c00b8fb7222305ac0c4910f89ae162a5d8c31f176117fe3d485ff0dc943fe37490fea21b3b544fa510b9476159c525510996821f6a883ca0b0ace2822781c4d71e0543fe18b8091011e006c00b84ab17ce01ac0b590ff0875441634f87c521df43bc51b51038fb611043e950ff8c6217a27d2c3931f4936e66dc8a88a1f72a24527860914d143ce8798a46a1db2a0c525860914c943963478afc98272a0453d8c1314e51ec63d88a50862f1ba418b47b194d624245204317862e3edc87f85e30a7a135c87286690cd6112c3d850e5862e43947db83c7077e43fc2f184ef02c201bc66784fd0fb60cd424490eca1eb292c532860921f543b637890ed21ea2a0453d8a73140639844f550fd949a182453350f59b2e1a3c20990fd2206080c10290f50fe1440e34786cea20329dc4f38a6f1cf627fa87fcfb7077e1f6c18b8489020617948758605082643f63f38db8a1db1a3c10f90eca1f71f9c54150e5803612242558be700da439287cc7db0fa60fc440f50f7950229ec6298a72a1eb) (ReplayFast.packedGroup 6 0x1f8a474d0550e362efc47646cf94f229b44fe88e913c919863748171062e198486081690d9e44aa8d3c54b0a9e1b92367c68f066a43040b084a300de0a5c1e582cd0d9e466a895c48922551986374817105d612242558be7098e01b437890550bd6233c2f282350cc244ac8d391a3866a468a8d3c62b0c3643e488251a38d1e448412280128cc31ea4318866122561a3c89086cb054946861fc87daa3370a5c10151958f3a0cd463c466187820cd43ed8660a277468c4f55117901e28aa474c21318f9235647488d7126a007490188d49cf729cc4f58a031cf629ea882d105233531e6044808b010e454a5d7d1fb1475206e15183d285d71bb426b82ea8d530cbc1f58fa485d705c45d182eb062e162c07780e710361aa4197848909463b2c03783cb16ee0a5c14d829302ce24d404591168d5303bc19786a90d6612a43758c831f423b2c0378c7910320f2c5bb82bf2341206e18b817105d6162c40d80e701de0cbc24484a31d9601bc1e5829b052e44aa40dc0e701de0cbc2548ecb00de0f2c14d829722ba18744768baf00390bae26b82ea8d930d9c0a0836085d71bb417543198be228e2175c6e9095601b403584c702e20c5c89d905517460cbc24486f105d61b2440c881b0206233c18c83eb07960a7418a846108ca0e4c0ed43198632289488287d90c564652882d1050cee47c240dc94311ae007449a8c7512791b2637481711746131c18b86c92392306a175c6e9095601b4035817117460c5c89d9055065e482c17591d510360fac1e591a701120a9a8d3c32f07d60f2c82a81f518b5206e37883191036469c30d893f232b0cbc3478013048a0a748ca8300a3ab47bc60d42eb82e20c5c89d920b23de1bc42558507098e41545d184891a9247243458103125a41e4476871b0e42250c46a8031113a230400e89350ace1d8c141840b16e20bac68691d4a337466c539520b82ce187c2f45121a242004a62dc32f07d63dec62d513b865e14745f38ecb0d660f2c5bb83bf02d21b8c14d82972275480690090b09b5b02446d65209a362162a903d1b1218233b4902c08f21fd05c63768170a4071ce472f520183f225aa8ffcfaf0f4147f638a8a4ea3f72a042f88a64a3170d9c1b0839b01e53ebe2f588cf198134e63d1880b1f5d1b263d4918b0d9234e28fccbeb11d547de3b291e8a3eb063c4f851f38ba22d1a8f8ca7b1492298c4848a38a3df18642f251ed8eca47ae394878aa3d32a7450351e78c0a475e6d791d7142547963028dbca3c72b0c2f351e1942a063c4ff51df9426063c4fe51dd817a00f28edca19141e17c450450fda1fa2a1a756cead148147661ea8852a3af315450a51d59e7e2aea8e8c0eb0b15471e075905691fb13f447e51c5861e0b4a8daca0f0c12282a8d7c18b198146966de8a2ea3330224040516b89fa186c2f250db8bce17ac3188cec9f2f0ed40cf81529baf375c52442b78f1e0adc3c44b67946a29144fc8b67138d304e1dc83b705c20a3a596d16d140d2bfe596890684d309a422f44db89b628220b8c6e902e11fb6706899c8e2b29142f88a308cc318c48b5893489b70f6c4f944d388c211941ce8d34842f41fc10b440b8b02060c2be42a580be04e44bb417198260a9404788cf19da13dc3ed8b4109ae134c3e98171103e187c7cb85e682e3304c15288cf17ce135c2c580c50fa6023c67684f70fb60f5426d8f850c66179c8d781a903620f6438a87ed02e2052c3d0837b06360d2a152cc130cc21f6c2058aff21b61f4c32c858b236213dc7c2861b07aa1bc415280110026373478e8edf1ca639a446b466195fe474460984ab17ce01ac26b84db0bca17ac8d88ac30c0a18643e98661028a44c689f8daf210329445208e7513a502de05b803c95ff102c18b8d49238a436c26b84c721024724320440b9826469457f861b19da17ac8d8840b235619643e9440b895601ac03684d709b61bc4660816b1586005c3e987db102a19842058145075a25aa57fcaff1826122437887d30fb6207c200913095ff304c8d283170c6233b42f591b1221e131c3d484ab15fe01ac03686f11ff21e0c660831902724662609d1c71826187c2f384d709a63e5a8afc71b05f21c82609cc13238e47448ea861b238a135c25182a50022004c6e690890832457a152c68b0ef646d438e8295054a162a8eac5e521b62f9a8e9ca9d1421474630e85e50bce135c2698be70cd606a486d51c78de2471a8e7cdaf1429473611f82029f97346c4ff41dd9f9605241ce81dc82cb059404351cb8e72116a8e4d1cb1ab71ea46ad51c79826135c26391c52102128c18b84892392472c8e38d490c821a2c2c5917101ce03bc3638da71cee01ba8e5c68b1a92249431987f301b61ea438e82f500bd472660985e709ae471425184890b16436c8d780b9010e1b1c3bb8da9238f452c7b38af5142244e435350818d1635243d687d9165618bc55690810e3a1b9414a809ea38b1a2c6a484ab17ce01b439088cf20523762891d11b21d61a7c89151c38f06090c37251c1900646fc2f24c1ba23612245f385e50c3a439c87590ef0d3e36c43c98a391836298a609c6f11825467e11283609b73116c4fc4c1389ae304c6dc91ab233d46fe2a48cec9b7312245f385e5173318145cc8db8a2633d9c88f4c1389ae0c5c8988c12a37b313c4e85131a33e43042c5863321fd)) (q (ReplayFast.packedGroup 6 0x2e4c3cc5307901210da982ca2918a62892981cc25143d4c0616692ff831601ba97ec807086d49469288586a5ef0a0c97b52fb9012380292ec51524b9437e04790dea007203c8014e65896a399297cc2c115611aae3cf86ab06c14bde0a783baa5ab1a1496a52f593124022979c4fd12ad4bc69728a2ca5df06b40db814a9f8f00440098fc711ad4bb61c8821b06d14bae15c9008a5d304246055169872245a2973c39106c54b96215842d132d4b8e189845ea5c306c42f352df943228fc6148a4ea5bb172496dc0850bcd4b665688086a5af179c2c781b321fd4b5638e80950d794a6627e9298a5a713bc2f252d18026005446b52cf863229ea966ca1f184a2872965c39d08cd4b262178ddd01114b1e503916da2da1f1a962c5e721fe163a47ec69109fe23f2961c42f08620202887d10f00dd4b063ce8362993718b464d52bf821e00f27d5c7f71f5617b295ec73b17fe2bdc1a68e3d0d3a160295dc0cd11894ae66b68e58a56f1f5c3e983f71f0a149428f92b5a362163a959c40112514ac656087d6a55f159c70452ad912e07ba300c6a10d3e085424888c500b6180475252ab902a1f4a954c28316014a9e0b4808aa54b17542c352a3907a27d2950caa50fb54a7e200836106d20cc420087db0ea22a943a9929f01c646c427f8bf6a53f058469b8caca53b176c1cb80e903a634f294dc41320714a664ab9032a14305a419b90a09b8b1f1c19e8dc49617104c58550638ab2418a464c5530cd509de11f82768c03232430052978946495a605c38118154a561c389cca3030a8c1014d3b8f3a34ec8c04b478baa2d1a949c38713a54a466438a04a16b38f485a8ab2a51f0ae42fd9008a51b0cd41e8528b85ee0f32944c29307953e0e00a8f829c9b39343cc5287802e03ca942c33f0b011d163a286a125070ae43e352819ffa0b92850c0e1214130ee2c1857d01aa30ea93fc3f3044a0cbc1b0527d8e8a3d2293dc08b0a0549e63e2845b23b549de7c08bfea0fb006c348907ca4eb0e740eb8468a4e71a4427f8956a4e3250c2f8893ca4df32b427b8720995b0cbc656806e96cb05a419b8ad116ca0f4c31782a10021377634983351bb949b60818d5d185f13dc7fe455b80b62ae445f8a950ab630ba935cf41092549a634884ff2459443e91d80ef221d499e6d78a0e9ca7004472952658c9e193447d8cef1176156c24885130d3d498e7c287daa4c333bc92fc6531176156a758cecb065e0b961e683cb02c2496a12aceb10fca0b6c172825492bf1a444af525d8a321a7a92dc29b00dd496628b87c4a0bf0f8c82f4d1f8bea347a92bc5cd0b0d20b6160882ca4ab17ec61f87c88e8712443a1869ea4a714d480352518b1e17541ec524fa4522bea926c0e70b1d492e79682cd0e961a141118f8509ee3762924c37b247e3742923ca9d1429491630f85e6a48717ec2fc8bfea48318642e085aea47f03a41b4523d870227ca91dc0ef0b1d48e61ed831f076948de1c289d68d5f1abc0b852358c0a3a2a919c3ed058a0f2a910c50320a9466634486872331456e8ad8ad0954348845504c47866e311a918cecb079948be14d9032a45b12d4243522b8bce17940b084f300dd48a627585e49fc7163c7f18586a44f2a64045522582e21af28cdc3ed1a9e466a911c66908ae19aa90dc953243608b281dc39320753b7e0088ede9e570f84795522189f2022a90fc4f9002948765bb83d105ee0a9a90dc2cd079d486600a81670bd9485e3d68b44a42b1f642e28cbca4271064517518b9d960cbc8c54bfb8f4e2fea908c46508c2075c1d544d3877e0cbc16084d2a3e3010401e85aea3ab3ff41e751c590261f4a8e1c2f905ea3af28d6c6310c6635a400a51298c5618bc00a4f7d8b7a3df2813c54f0f09351630d861f00290c6618c8a6282e31bb40b84c1b983636c44fe4c1b9b62397c4f242eb87960bb4230417182e211fc17585e4973335148d642eb82e211fc00c82eb173217ac4679128973305c4240847f11fa306c5cc4d698f52409a606cc0d13811ace30286b2973305c4175847f090223f424d848917310bae0b8849705d50c5e53c8a7114fe1c9c6b442eb82e211fc2f5816105d605c423f848111fa0c5c60dc62d0936126460d51558f52470a474c3c10f410c5e0b8847f090223f42f588cf0c0a0c5c359ce8b145d134e76583ca862f475424481610d6612644748015062e134c24b806e89a7134c14991c5231a0f2a6b4ca791b6229c2269c31309a6186c00a91c504ea35a423044d39032134a359c4890d66128424f806f23e22a248aa91410c361f1c00a83d5238a28ba8f8c6051d1647c4907c3ed238947c600a862b0c0a005430d91f118aa28ec5d78c591495471614991c4a41b287c50e92039cea26fa8eac4971ff947261c289d891fb233c47e915f002944ae4ff8a4b14762ebc5fc89cc82e31bb40b84d5d866a357240dc335103523a6315861b220919866ca8a2c85d74684037417182e20c5c3308d49125a0bac19a82a3002623560b383d285d719848e4868b02e20c5c17588d50c0a44ac345879d0d8e1f6c690871b07f6147403748d582e2468481942eb8de219848e486e902e21a2c17583170912135c46a860523aa1e7436388e90e3a14745f385e3053601bc2c5819107994756302912b9a4e44aa46acad111a9472618b84c7239144ae00e88ed1d8a) (ReplayFast.packedGroup 6 0x1a2c347868d15a217948ae804113563a3a9fcc4b71c8d4fde3b28a388af315e453553f593b227c45128a291cc2289a9f9c6dd048a07ec46a8f28a7e31a2c9f7cad10bca4574020803b1356138a9f6ca1d143e288c5179357137d4fae3de84cf04fd2ba63d0903315d21d4c3ed53e5946e291c53a90f31e6d260e37089830db5462e37386830f4a4e1c40e8ad10f724f9404780910a9a12ec75a93d300c2253c0f9877923160e929f2c6e70f4a4e1c40e87b90d063ad49f283a527d30cbc57e53e7896e126c4af53e595a21b9c34187a50bce059c04082431aaa1794370848301114f8e2a485450db5153636e854d0dc14e1e3738683270d4f866cd87a0a70f179c0b0899b270d4f7e2528fd4a7bb4a049edc06d20654f6617683ca9f4f3e9c4204c47a516311c19a8088a7af1f1454453d59742022267fccff27a7489c24d808a97430cdc5d053d18f3a1e6c1508abca79f2b4414e8293245602229e6c1d503254f2e9e386b70a3e01ba4c3c31d130d4f263a79032a78f1aec16786b6a78b059c92253c3a782059c568881b010d4f06046808f26f54efe1d18d82a41720443eb87d31ada0fec7ea852315d619bc334920b0bba07629dec2131c994eee03580690ec14ee617e8722a76f114494540f9866e05a400880c32516064407c53b5924e25a44d28abaa767248c4b289a115754ec6020803d0b6d4ebe501831d140632cc4e853ad893638ba6aac6891aa94a2e94583d09bd70cd46f553ab81a604a29d4c5691c3a160a9d3c4e709ca14842b2448189ca12044c945cb87461be42e55337a66e27fa11ac2cd04694ac695887d2a74b2fac52453a3901a35b29d0c8131ad94e7e27e85ea9e270e84789539d891e2372411ca61104629ca9cdc32910554e6661c8a2ca5b34dfc96c8080a6ff00bc009911926fd2bbe5778760a72f01ac9cb518b8d721aec292918b272f01a43af53959d9601bc0b0921ca727415447653918dea0e6476d538f865e3b2c7d08363045603a40374b6d8de62db2656c74d19594e363a58ba2a7171af40b886b8a7133d042584fab9f561c8a9c3c6b7094a3f629c2cf99054d011641b8bff008a083c12d5383820e2fc29c0c5f324a70714327402fa4a60cdc0b4802ea6ff059c40d92d9811a18cc9bd92d8a6fb177c99ec6f926794dee27f9218a4a71dfc15092530d224de627f8722a6ef14dc25849a3866e34ac7cc89a301854dd63f387e308261d8c6ee495b8bb2256a54bca87142e43f46d749098be22a5c48452258e96492c9129358a6e7292c52791fd17d54dc61cc8b86a6df2044713536d873e1be43df536b8bb22c9a9b4c7a50f6d4d9e3a58eb9012a1c724cfc42b133d4d9662789d2a6c7004400a9362a40728743029203143d4d8e0098942a6c3006400d8338a6bf148c2b2535d87b60c7c51e8987139d089e189822713154656252806ea0ef2acc434889f26ba143c24a502181aa17cc2bf4dc5804a371241fc771107d23d67b0902083bb01240ee423391ea08ca227c811089d366e19b91949b1b1eb483b4c9b87fe366a142c32305090d563bb8c9b0d1624941aa87ab0ff618dc02f82f70e46445428f805d1b1a1b9297ac81512522f745a052bd8eee1e8c40587fb0c3a1a2c31387fd03760174769805f05ee1c8c88a851f1b193c967068f249d131cf495e455b9c1a156a73ecb251cf935860138e889a2b1a1c6b041dd8baa07725e5cfdd1a2923d647a8bca889f173c22752c992164bd290ac4c1242946563cf919485d71094175521d865e48728cdc335233544460d89110a35746ac2c345ff8d1e17fa83bcaad20ed366e0348d9a9f270cbc7c94001867600027e3c0151f8d49269248de689a701b42695121866a4482723c01b1c8d0a162b58284a4a71dfc96450038c52400a8dbc31f236d2a6e3d68a9a98cb1a0c6324cbf8f5232fa58fc7ad163d3cc61c58f30a35f187497e45098a12494a827c331209d338e0488ce2a00f14248034ff98f523fe21e0c3c1235d421e3fc9086999b0cbc6664fb388fe3eca4c5c39d13154d762b38bef0c9a195430581c6a6b7312c24a4eb98e963ae2055c0ab18254d66342874b24961ae29abc1051bd94d568858a4b139a43b462753538a3e1d726b5cd6b146145be8b78a2c9ac31adc6b08486984715bc6114f8984463e229a8c2291db61aec24d9044921b1e8c4864c6d8bbe31b29a7d1db220e2fbc4f7534d977228d29a5d15f012a1c8286fd0df10054d266498802a68f0e8c7895345992610ca9a1c39b0f79388e40b85dd1c454c061bf89bea2df288c50e85f122dd4abe9578a4ea0970c7c1bf904a881b4cfc1b18365081a4c029a0c41316e94cfe05c818901e54cf61d187bc95bf0c6c3cb8adf06c54cee5118a07145e10645ba8a1ea6732fe44df533793f61c9c4fe51e38a0601ac8f1533590262e72998c2cf1d8e4cc41b05333947229246f68a62a66302ec079516d8e7245b2997c37d12dd4cb68f08a82a6571a2431e4cd5872a33528e9d1d314e94ca62e98586a64f173c2c351278026449a968c01125a14c96537932394da298441e8a46a64343cc6d7531fa1da36ba98ec1f3007d2d6e5ad89dca63710645045319864a281a98bc37d14014c56082838306e94c4e3958bfea577035495d53118a92140a987c58f2476266c1afc35f0fb54c360358502a617006c3438ca8a613)))) (q (q (ReplayFast.packedGroup 6 0x481c2c54ff18f46174c37687b710164ffc7f8937b27e61e0425d8d9f27dd4fce5688587093200ec02093a6a6f73fc49ff87a30ba61bb43db86310c661fcc7948da702d243042c351e3a3c617927f8cac70eee1a2c3d18deb005e0cdc7f8897725324dea19cc0bb06714fc612186de87e70cbc1df83f305820f429eac4831b3d437e3c090dea61b1a343d052a78d1a022a94cc6310c6600527f8c6310efa13f494c85ed0d224a9a7bec011002a00ea3fcc5d31691121621987f9192503c62c791b101e212149864b239f8a0f3a067c80d019e1f2e3188b96819f20349e08ff12746033c3d180150022004c4718e5300823df483c810507062c8c3fe841308521f2c6e64b238022004c00a94050d822c8a9e0c42b1ad14e8e4068633085a380a8d6c33315f9404e3bd9012a0f720443db4fc98f4a153425d8561278130d69f184831305208e3bd87228cb7010401f8089279e1b7c3458784878303e47fb83c101f21e94406842927463f246b48d39235a24943188f8326c6004c008801d11d6414c4cb43c18dda03e461a86310c5a0f043d2922120f6006419b816900224a2c217802f1ad20f545d088052786196c34193b7104628729dbc39b12c5208e0b483370232030c0628823276e309c51653b794924b3c62052218d1e0cd400991190f064fca8c6c2431c5d41ee07c8c350c621e940408da78f0602246bec4b71b3d30d656886ed1869349e2178cbe986b4ffc1e080f90f4a30d434693f0986b4f3c2778af9197e0052277c781097e1b6a1e0c0f91016187469c8b97258503e627783c10d1a1a3c34580f902ce06ec5b2465b9afa48822d0c6830f4a12f42e384810b661ef409b804a81f31bb432d83c10d161a3c346879f09de1e9407c862b1a4e01042d0907b02d21edc9db87bc81f303e41e0868f0d1a13bc6d6915b1b4d03e637683c109de186c32d88170c321a2c347868d0f4a388c69387b90f6e2d4408c80f90081196e376865a927f1a3449f465b89de30d48c6854b0cb546361e0868b0d1e1a343cf84ef1a4e0244045816908724e12693cd2700ba0bfc36f4d279a4e3ca436f80891fa70bd45d04d27a04e0be49ea4c358f4a13bc1e0940b0c361a0c345868f0d1a1e7c2ec87b70f7a204461a86d100823ca40b490552516396c28184e91f5235f261ac4e709be00ec5f3905496cb023404383372709196e25e8640878313bc32d83c10376059c5b2881b186a021c19b928109ee233a61acb6509fe233c32d4b6589de196c0dd8b65011a023c3c287a5066a1bb49f94b658dda504a32dc4ef0cb62d9437687a51346260c7e9864096cb1e94376861b15f2260c9fe861b2822503a32dc6ed0cb523a62f184f323a9196e9ff87a509de268c57c915327862e84a068983078201045b28483102e23a4232865b0f6d23a63d288e90bd5268e2a5854f0db50f069ff87a51346349c61a83c102ce021c5b986ed134630d41e087a51a4e463404354179496442c2cc43c189de1e9469387a10dda0f029f4c4f30bd50f063d293cf16ca260c40884830fae0f042f549a3a7fe268a7e9c5a10982370a4d1c6ed13452d96320908b1305268e7e98c3509de1e94a0989a30c82260c57c8b652115268ea0993e909de1e940b389a3279e505627f88ce934706e40dd89a2a8273f4c61a84ef0f4a500ca09808d1b5a4f0c57c8ba12115504e61a84ef0f4a454c0b381bb096e366c9c2d38507a53f4e61a84ef0f4a187c4c18af9281e3f4ca08c77b05421c8c5d084ff0081503e30f8d4500224f3a7e9c7a5186a13bc30f8af91306454c9e18ba11fa5503617982ef0db9502e32b865d0f6d4f0e17a82f90db930d627787a50122469c2a5854f0db61bbc61a44ef89de1a2c347868d27862b4404480870f0a1bb479453f793f6291c6a089c8a7c329445028d4113a5482e10f86e289df4ffc277508fa7ee28ea277d08f09de354c90587a528161b9c3ac817115324f82a05c4ef211e02443d2854d27c617b40b4808b097e1b6c2a182470f4a4f02606cc0d14614f062ec84e704d61ef2847d3ff0dda423c3d2940315a23f4a742ce8514e9423e9ff86ed09de482c3d293db20664f0457c8ad1211e4f3c3a784ff002a1dec4b953c18f4a4f0469380869afb01ac6be53fb89fa1de4581522b897e121a57cc98300ba2be436e44efa4564fec27742ff85fe1e12a04c7650a61501e33b8702a7f71e943d083c50bcd208e4118a46a79f00fc02086e09d1f12ec747518d896e500a48ac81316c113be48a922b231a13bc2f24ed3946228d451d883d147113be04887a50a924f8c27785450dde3ff48268ed2a4571a34347868b27f61bbc9f7518d922a2b443d285e50bce059ca039153231a366c8728c78a31b4f3c9d087a52456120c1f6940328020f2c373918d0eb2483aa03c91515a21e94610903307da3574a02c03f00821bb437053ff866a43929d8c01500264ec24d7c68d0d1e4ec248ac915135e1a3434793c395a2022a90fca25144e1c9c51449af922a1e944d793e10122023c90f85e4a3170c744fd49af95a21de46108ddd011524568c58ad127fe1a3434789a7135e010401d8914a11f2b449e1892d002a004c020908ea7ff1e949ff86ed280612dc9f054038dc21b6c17e8784a8031e9437782430dc14ffe56887a527863084376908f00824ff66ee877b0025423e84782a4a7f7) (q (ReplayFast.packedGroup 6 0xc5c57d8a8f007e033c2f285e7249a4b1496b858f09d634d4a0d87ff10061e84410876306ae0d6422f830328261e2c53b924f14dd2c1e57d8317007e1794275858f25ae493496293070f52506c401930f0f421d8c1ac87db0e4a2894a038a2695f700fc2f28afb19da151458391bf094e1d640b88489062e1ea436d867522452c1e57d84a7091200fc983941095f700fc26c48f18dd21a0c9e348e9873a35da3f7c06b09e6021c0b544d9a54a3b7218bc4d90946126401f85e522ba140c2a483168d8310bc94444d9807e136419780cf0f52320c347868d0fde339c36093ee8fdf2e8c2f2924d0a3e49ea26cc03f0bce05842f28ad11fc6457467691bf062f15142ff403f807e129c2c7831709b21fbc19691b08fdf00fc18b832f0ae31a0c64144d9894e4934319863122ee46649874317807e129c2c78eed0baa0f642f58317065b1ea4374941c862f00fc253858f1dda17541ec85eb0c6242ec3f78317065a140c00c930a865b1d5465442358dd22f5463281f304690c5e01f90bb094e18cc3f987ef1aaa08d6374868318ca46347fa403f846a00fa119d2631a221d7466080788387070c799403f8c6608cc91d8a8f03b600fc0678cf70c6249342c3858f0f521e0c7858bdb0f420174177835706b2117c5154233846608d624480cf007e0c5a119c0cf007e08cc84c80cf1cb228aa119c0cf007e29e45388a7f0e4e33dc217832d046a08cc17c84d88467033c5388a7f0e4e33dc2178235019e33dc21786330c621ea4426823311d2208211ac6771742415414184eb0e1108ce4788233285208d48d1432d819e0cb44048a2a807f18cc3188573007e1d8c3f9832d0ae24a647c1801100264b4400e88eb281e2bec8b285550d4b029458390068ae31e0c01f44d98b0e163c2ea83d916450cb695b87d30fae4944169c2d10eb90a4e3d4829d17bd08ce3d484d881e30a74587403f8c6618c431686050ae608cc01f92991f06004400990791b9a4b4400e88eb113a00c439386770d3e12247a08db30926227c68c858f236213ac384870305161d9c61184b10b3100fe11986330c6218b406780f1168e00fc199924d01ce1fdc24484a32182162c0af84c509ae01bc03c911b0dbe08dc02e82431ad23744410911f229a081435287f12016272203cd2631f0a3baa01fc233052601e43ac80f10466161c2c791b10f520a743d08bdb06620d641ad82ef05ea00fc6d382d309e6443a03cc0f104664adc8d587ef00f2126426b84c517c2022203cc0f1256e1fbc1198e590c5a163c8d88b47206213ac3028053144a289c5038677065a19dc14e87a106b21f6c392869f0e120a2c2b987a106360cc458d879908d6288c6d98493113e15c46118079137136ce28a850f0c9926e668c8c23096200d42cf432d865a1e642b78a1e89b31bc41218da70d1e1b721d4ca191c12280a164ca7b0cee29ca078c23301e23d4c6d984890946481c860858b0182057c26b84d900de0b243fb9122859318b40678e5920620ea486c911f0fe22894164869f0fef19d464142c98e4a1f6c3e983d505920b3416187f71cd20c041408237185a26e26d9c0a7003218c4302858f236202ec28185070a3e32a43d487a10cea15cc5c9911b2246009c3cc84710fda124c44f88a31b66450c6ca8db90bee21041ee83e113dd36ce87b897514e6425c5014ca99cb22cc668287da81e308cc07882938932481c044858b098a17fa078c631052608cc2c3858f0baa46c4078850300361ea4654429380d6128c7f142338c6618c4316860504664a647c18011002641e4968801d11d61c9c62982051b6612241498b470b1e238c0628387020a374c62781250b2e02041268b910722394a149c4890c6618c40098011253223ac33b88c11e3a24446e28997280a163c7f1806b285508ce3198631085e08cc1978b311d9650a41e5829327292cc619784a3249a1626641829d8d1a1a3c0444233853a10bc3198631019e1ea4426882111d208cc2818ffd286908ce410911b00da128c11991a301120cdc0b48ba125160bd417683d508a250cc2c489fd13f619dca114589a236162433a94228b13379c17a911b17b61624062834b0f2a508a474c499096e1a34372848705ea23a214ec29d16622e8c3ed83d51faa0fec2518fe30b1e3d4c06290311f6227c2a19c6f104f10a7621787591a2250cc197903916d64adc14e81690fde4c3404454338c6618c4a1992510a063f54a1ad05528520222928c4a30a3e49442f55433803212647f151a18ea64682a18ccef1ed93ade2e88eb6a85f266c03787db059a1ae21e1c3c315e21f6aa16c0ed06d150ae3188161032217ac94592990a0550a619a8013053a44641e55427872e3b6a48ecd11123939664048e58a84b002c3eb54238f8e50865398a031cf227aaa0fc42d00bd507634193e319da1adc9cb93caa8371a343478086a8331ea43c18cbf0ff610ac4105413950229ec2988a72a82328a45128c17144d36e66dc8a0ea81f1c9c3c4540d8f5218c4319805e95331a3454c8014a80b0cd458d53fd87c63c329f9c683094235549f987a089df1ea434684ee95f74b4457d8996a58f1ea496353f3866e4f3a963d3e30d1e2a827f8c243214d033e3d185d30dda1edc4028eed019e3fc49f9868b0eee2b1c36d86dd096e07f401f8c9f145228b421a92c6a7e73fc49bdc5d32652) (ReplayFast.packedGroup 6 0xa963e887a9007e02fc97d862d005e18cc3188ba1054a29145058a4b23fa293c6428a47074e4432152cba10ace02fc34587d10f5200fc97d877f005e0b5431986310c0a2da479b8c5f1ce212b407d80db22aa08dc17a871d0e461c9427f85e3054a2f846548c3918be03ec2b38a8113d6313c08489d119762f7c5014cbb8ace39c48108e551e6639f43298ed70d0132a65348db9189e0ccc84f89c697c32da45078a151432476c91b89d70f8e19340848c3f19023cca5d0c0bf0fa200fc97d802f0c0a28d451d8a3f1412332c7b0803f005e28243168a3112aa2644489868b0f521dfc16a86330c6218141928ba1095a036c8aa823705ea276c38e8723070a1c9427f85e3181a0dd422d82a501f627cc5efc0df23652e862cf8dd3021201dc7998ef88fa302fc01f862d0c0a1f44410892505f62f7c06d47d1945603c451480bf0c5a18143e882fb17c2036a3e8c0bf0c5a249450f80bf0d161ea43bf802f05aa18cc31886050ace2da462f8f371ce212b406d915505ea39bc38e872302e601a43a587d109fe178c64587a1054a492405d83331446064c0df8653140e27644f881091c563cca264ca79150a28f4533905314fd02fe01f862d017e3fe4264937314911fde24788f9189116261c88311048650ca264c7f70992159c05f8ff90f5218cc318862d0c0a00fc79b84ad0b12260c33a868325be446c5d045898ace3fe4374911b0b122e863e292cf23b610bc87747f7817e3fe4264803f146a28e451d8a09147e1ca401f899112261ea431986310c0a332c7b08beb08b617d44f98841074e228c51b926b182d13265d080bf1ff21e0c3d4862d0856181479b87ed095a04e42648da71fa61b7a264c6051e6e12b43f88c5f16d2159c1d786e90eb2446c0b884c9220239ec65489fd0fee17c45368e211f022fbc03b4ca9987232a2264c139065e2a7c0b484c8995329945348a6113c22fac4298c531cc230c49474ba1875e00fc05f8ff90f5210ac31986310c0a244c4c88a35147228ec1328a3f13b6332c5f588530bea0f54a148c57146e1a0c37493c31742369a62bcc531cc24baa60ec1991815065e0cb811f0d012f7e25686cf97be28722c4c2c925bd132614e80890dca121c17a85e307a502fe05f85890f061e8c373868309921b7412182451c5e1e846d380c121b5162651380bf007e18b41e080f10a67281c50f8567085e2892264c7a30c6618c41d342358ace166c0838109189e39c479b8a95192e215c45780d709623d042c040bf944e18b450f80bf046a03c430287a90c6618c42b38f37095a281c19287990cea19dc4c186e9144910be33b8c1c874f1a0c3748983096e42ca145cd190b36167c61184b105161d9c2998706846b1e0c3d4842f065e1ff44108b6b02d21622078c03f143902fe07887830f5200fc31686330c62181436786e918ca1a0c121824513060e9c6d382350f42132426280bb017e052490646cf8d9e442c53b89ff14de2854616c6771c111b3e3028783143a1b3c4fe89fb18ae19dc98446cf944e1b3c37882430dbe2f862568bdf9e6e287a367ca250cee314c7308b2916b63822078c6cf01e228aa367c7a90c6618c437492211b4e0cdc2b840f1945200fc302862d0fda10bc3d487830ffa20843678a1d0fee03c451347f18de24fc2078c03f0c0a18b450e85f3085e1e0c3d486330c6203c49108da7014e2e8417a86df095a2f7c79b87f097bf15d42cc8be081e303c45edcc17144903c6378803f143a10bc3d48783091215ec078858902d24a2c1ea89f11bd23ec23fbca451646159c37882430b3212b436f46cf807e181431687ed085e1ea43c186330c62439c36792211b4e2e8482a828327860bd427586750dbe12b43fb8bdf0c9a2f6c79b8a4897c325644fa8a47118a314a5efc96114c6298452289f91ac2314a3fbca3514722f6c32646cf8f521e0c21787fd104218b401f90e7091203c430286f1164619342c487f702d24a2c1ea86ce8fef10bc2c487f71742415414184eb17b71c243c3870a81e31e7c19b8335011212dc07886e50bc613cc17a8fd5079d2c8e5318a6113f239844f0491d8fae24743e94afb946a310452249778f521a2c0304293811a02443d48d5b0d162be20b5c9851296260201fc16b052600fc2f380c1158d0cb64f5873913cd05ae01f8631052618cc008877f065a05aa334cefd06950cb63d4868b158e02ec2c584c509ae1b6a149c16b05260cb2263c5bb0b150cb624c803f0f52356c3458777154632ec57c84c705490a4e01f816b093218cc31887a90d161ddc152940d12ee131c14941d9949e2744501838d185905ae0ec803f154617942f384f7065a48ec926816b0cd24b5c6ad4669807e059c8698eb082d70234017816a865b076426c43178dee40b2119c381070e26ea0ecc03f0d161ddca0681d9007e1ddc34587a90b0e163c56391b1017613fc04481fd17b507663198631007e00bc9bf9299005600448b3403f807e18742e685e71ee64bf42f28759046633b40b8808f0ac21514334866b09ce203c0c381d90276162a119d257007d033e3b1924e807f0cb401f831715f6033c25384a3046650643ac8171240e1ea42f291c1237e33b489e84330ff64b1c81b8445160f0ccc1b14233a40e179c2f2919d04650cb657d8b0716461ea419686e90d064cac5878c9f279d2c8e3d48b072236))) (q (q (ReplayFast.packedGroup 6 0x25b44958ca919ce0e143e889e699cf0c94612867d0cfe1f243e28f6917c20f7439a8e589953446c61c4c71874e033c065844118e217c49d283a7019e032c2208c7119521a0c3748908995317c46428beb14d931c63d480bf123e25844ce8a45141e298c2b383251d362984016838513c21f46375872da83a1792016c729064a159c61287c70cfa19fc1ef83dd17d617e472c8417005918b61c089f48883032c06780bf18e21ea41d3829319ce2b443c0844107d60cbc6b48f83002a004c2f887d0888311045228a4920a6292a220c0bf052611042f8872d14ee3fb43164bd1870227fa316c0150c591cb62f885670afe008c8be87c5175a2f4418e8ea501aa1cd439b8c25108219f47394441852602fc7f68f82875319dc6b04287863e159c612867d0cfe32a471085ef1b9a03342c0834b07ae3872065c0cf074e293c2b380bf18e22a0453d8a690f520a4c1d4844114320c946f480cb0bde17cc71587630f02265c9728e65032a0c942b38975126626c4612867d0cfe3964143872d0e0e13ac4674e2b874e02fc63880cf149e159c1d4844114320c946f487a9052638aa065c3a7017e31c40678a4f0ace0ea42208a19064a37a45408a7b14d21ea41498e430ec61e044cb92e5032a032c732c38513d6470464e40cb864a159c4ba8933136230942bf867d0cfe31642448c9d13d639546258e59187e05d4065817b076e209c68490c89cb321045ff882b1c12041c79e4e438f5238ae401842d1fe937a61648798888302fc3d4829319ce0fac19787811ad2265a1d4c56714f629a44ba89331362280c1c0831d1c422f842208a19075219dc33e867f195217bc6e68107019a02d47218c0a9b9b2acc4158bff10ca0a1c1eb8d7782a60ee2654ce211d4a41dc62c4441817e1ea41498ce70f023fb44cb40cf98e20e9c01f8a3f147202fc51d8a350f520a4c6bb8dcd019e023c3c087cb100611142208ca91fea28da654c677218608146548368819f00fc51f8a39017e1ea41499363085a200c0678a370dd250744674dcd817e1ea4149803f19ce0fac19787811ad24d8a6bbca3b0e5227cc22d8a0912aa264448987a90852099440189db14761d8c3c0872926c6065484d4d6982ce10c41e64c7194520e9c01f8a1d18e24b3c8c48a7a98e3288c8298a2c985b11b42c0472b85820a9a318c16113350e9e14980bf0f5218c440487ff172e10a421690791b9a004c0088015064a0e9c4754631945228ac05f82930c621ea486f8c2d01021cac5468d6923911cae07880bf052618c43d490df185a02040ca8de9143e25444878a23144e26342b383250f3219f433f8e591bc20dcc0838c7110562acc3b1872b1ad2276411d8e55192e38ac2aa86070be61932395cd770e5608ec4ec4e59944e0c942b387990cfe19f44c6890f12a2065434a87a90826105440187630e5635a44ec8e09113e3954715935b0815395639683070f1538ae9898e7c9c1333bc55981070a6d1cae51383250ace1e6433f867d131a243c4a881951aee27c44ec8e211caa3a7c73e85370e563e9a6f4c631140d35a634186eb1f2235a42f34d778d061bac2f3815b13362cc4a174d6982b6266a638c7a9017e4d22616c03f0c6214ce50e8533144d2eb601c8035120225623fad079002200540098dcd25a23c742b38c2d11d518c63d4829318e210c43188dbb0fea3fd2318cc7108620a4c3188a29145628946b48c7108622eb49618a2709760fdc1978c53182e0814244835306c20eb406f85ff1aed369e14687089ad302fc6388431175a0a4c51284131ad2289c5468c1709122b4425d87a91aee1a3c372823721c227c26bbd2a7244d35a621891190022005478e8e531cc223aa5d6c7a9052602fc01f86f11e5213bc25d854d0efe2eb22a6c68f048215326b0c31d184931c63d480bf10060a4c7f686318f020202149c0bf0c6231c4376829298e300fc3188783017e32fc17d87a318ca2aac88d842b17bf288c9cc8a1c9743006473246318c622f7a3bfcbe7135618cc63884de8c6302fc5d0877f25f618c43d48cbf0d160bec37284bd143d33de2988a24974335843d58cf7012202fc65f878305f62e848f184bd166d35863188ff9143d34d61ea834a99ef02fc6934cc18be228945038cbb864a3fa2654d0ff0bcd2f8630590108c6318c45efc0bf283118ce4d590a28c630b5405f87a9197e349c3c18ff905f618cc2b38c65144a288c4c68951121e281c1928631095a1664480860b0c0e041c5ec46318f5218c25d0c68d0dca120c2f246339ff203c2318d1630f310a963738683130502fe05f803f0c6218cc00992990022010401580db054a265c93887d1803a18b6008801323f10a9694c86330c620044009802b0082036c475862d20f20a946e6832501020e9e01f936322ee4b4433b8c24854b18cc31892990022004c015804101b623ac01d801d010220248bb8bf708524b4478e884d0e4e19dc3b187891cf2305c2a98e5309121bc427140bf817e0a941d38925101a18b450f86050c6218cc05f82a50f461a2c3e88ba1095a3cda5d0c6ed13051f4601f82a5017e0e9c492880d14390e9e34587a30c6618c43768af8832f17c42b38ccb18823cdc62f8e710c9a193c2968196854b02fc3e892fb054a299c542803f147a17c40178a17064a18b401f8a3d149a159c3d486330c623fa48c283a714e1) (ReplayFast.packedGroup 6 0x26a48eb8daf0fc62cf487c84250ede1c945468a950d4236c44ff887f112e244410690071b4d26e633b802d23ae36bc3f18d0d21f21dbc3b88725152a1a846d8887f112e401c38481e3055a0a323e5c605035a1f2c47a862b0c5e23d48eb8c5513720a4a546c32f16d61e840b4829c937310941f889b9165632bc7f749b9a14216fc04185870932370a47ac02d23ae315487c8a6314da292439285851a1a315452489a512d2249c74a8a9511ea161c244869f0f263b04083859a91eb269474a8969192e22bc52485d51bae272c453c56d0962374a444c42125d11f2e302802d14fa29d41458c1709123d2a145c02d182e12242c3858f051644d41c380ed13a50a2e0628a51182e3d045358db318a61c9c4bc89370ae61f2c5028493111203b444f8a1b13a604141454889840a1aa45c889d326ca0e440828dd3024a165c12689ec8f97305c7a08db318a61c9c2b98911063a398410687cb0f16117445347cb9e8236cc49b85730ece124c2ea889f13724d9230ec62b0f5a12f4a0144858d061bac1cb8edb0f3a260a0d6ca290c0a00b40d68e8b14f906b63028c55017f00b4517403fa3ae29f2017cc55150d00b6017802d017e1874405803f0f962cdc95e83c127461212078c9bf064a06b2017c0bf007e00b41e0861d1a72202c59b9344805b02fc30e802d0fa203c4016802f017e18743e847f784561ae23e8c7a919b100be0168aa3005d0de600a912685cf33a43c482d78a2e146462c402f817e203c51488f5007e02fc016880f100e00bc30e8d5b082628b434587770f521bec3ef8a1f140e28743e88a8d23920e1416b87250e722894171c6eb1f210b5e2b38325121e26342208f6111921f1c43088df07be2ae444482e30f160c2416c82d706f10b8e1928ed70eea0b8c173837987763c541bc47d1943e159c192890f12a2263498184411bc22b3c11b810718ca3f5c512402f805e4b62016c02d0fa21f2a17dc72918621fdc6d8402d805a0bec76f80bf0f52400c51547d1805a03c688b80be805b03c43e580f105f602fc30e802d0f562e1464980ce805b0bec05f802d05263f3c5134533937a261c4f74485817e1874582402d85f602fc3d4802d20f2400c50f402d807e02fc17d87a918ae187407887ff0a661f440169003160900b60408a07145226344a8890f090a00b454691c9227a327262bd36320062872475c3eb18b61cac1e547d181e20bec7fb80bf0c3a1ea43e590d30ffd03c647a80bf101e03c45134293802a004400988ea81e302fc4078a1f0a6600fc0788c57017e203c50e85670f5202fc4078a070f82187419291c90fa20a4a62bc03f017e203c50e8a29121e2544503898d00592ede1828cee962f3064683878895431bdc67f48c98e7e3f32078c0bf101e289c05f880f143e02fc58b880f01e2472417d808f22b62a843d486f10a9903c658b80f1017e203c5d68a2905f614cc0788b69011e456c550868f066a077c2b38781017e18743d4880308260ebc407872910a62fac1ea8c3f0bf226345678109020a26fc5db8c5713e2402411182b506ce0d843648791027a232262bc5670dfa0c74612867d1cb12ede4c68a2518ae018437889d8959f16745678376968b36c49ce8e9a81e302fc40780f0962f0bec7fb80bf101e0202299c533162e02fc30e87a90f964bc43ff42fb817e187417d8b378f521e0c3fd4b17a35e02fa17dc2fb11eb02fc30e8a9a8e5b1a0c8594533817e203c4038a2c85f700fc05f880f0c3a1ea46938783197e0bec6328532890b159c98c8293944e3a6c51240cb839a4b2a05fc03f01960f0414980bf090a356c3d187770ff620349a24485817e032c24287a311ea1b9c39648f5890a032c88d88f5274600fc5ef48f591ea032c01f83c1052602fc5cb8b05802a004c3f748f591ea032c01f83c10526336a3f7c5e70bca00443f7850291eb032c3d1803f052602fc4018781160a004c7be8b16890b02fc06588051c0623d49d1803f15560f04149848491eb23d401f80cb017e20145cb87a30526004c7be82a5162f1bb431985e491eb032c05f8aab100a380c6498b04835b2b2c50f40cb819602fc0d687ab0b5a4b7459b4821947e28ec6428a36835b06b425c80ca899b12242c144c982223ed20d6c0bf01960a4c3d580cf097a06b2219ca15142228648ed8c84835b4b845a240cf80224ec2065c0cb019e1ea43bb868b035a13f49798723013e12ec37241ad819602fc0d6868b052610cc51541ad817e032c6a981ac8863054c0f183b8835b032c2188685052602fc21981ac88833d8492188f488671ea46ad8777283d06b606581ad017e1ea43bb88210ff510c601f81ad019e032c14980bf0f52356c3bb868b00be10b450e8a1f0ace288c6608a2c874f07ec12341ad835a032c97d8a1e835b032c3bb80cf01960a4c34581ad0e964d9c35792d4835b032c21880bf074e4bec14980cf086606b458b8c2108261a2c3d4819525f6288c5128a07099237842208bb6899345c45464441864a263448789510ace37841b98acb046e041c4df86e5095a13342688f370de2051430389d9018a08e411d8fbb0b0110c606592fb01e10e9e06580bf1ab5033e05f80cb05261ea46ad87770d1610c43fd805f09fa4fec9798faa8197032c1d3803f0991032e06580cf017e1ea401f83a7088231c452591fb221626a45328a77142a)) (q (ReplayFast.packedGroup 6 0x5242e483ff03ba2f343cd8edb1a4a0fac3d482430dae1b64476802b0efe15742a88605170b1f9c20c8432968b012409a82430db200ac2ae84e6966f26dc65a49af873a012401e931d1a96114c13f48ed873a012437890b7135e2cdc476879b0f3a12dc85c9168966f0e7402486f1216e26bc476868d096e1b6c37082fd166e0e74024832f217240dc1b4822504ba01bc0e8814308be06dc21d4b37873a012437890b7135e4c3447649af873a1bc44d78a7500920ccc5678bcd22d22a2459b82432112157425d84e709c6176c2ea85c909121ec259bca890de209fc541830306221ce43c590890ec63d12582c48922092b3e08681cd1a952a8e25b90b895430e341918d16951b244433b8cd3184e49749fe49b98d063d524d7c22921624d424b4c7d30a4619ca47ac8110fa521467cd8d908f971be41cc93508c3b40bc5174601865e0d8c7d080ef059e01ba2d5c3c114bd0b660f082d9056621422c4c23d10ee21ec413807f0ada181c25785988b0b07fc3cf85ab0e3a147c3914531919e004a295d2f920f90a1e3418d32807f00fc0168a89150202fe53d876514e60b2488d89750a62503c29590eb0e0a31543f2900705c24ab201fc02f017e29bc53b85e5007e16142f28287091214746d8872522110a1e2f385870b1e16fc05c8edd010a1eb44d782868b0b29bc0168a8314ee179401f823512da26a452590ed137102fe01785e5007e08d405f858514c616243048ccf149116262f2803f199e08d447a4585817e00bc2f2803f0bca13ac3b28531046a3154145cccf21e502fe01785e5007e08d40168979136a29f453a8a6b0e4e314c89284890b0e163c06280bf18323d2c2ea8a5113a6182c1c3810512720494325940f0f221da41289074850f18f484585b6817f00b453a9125091229f401785e5007e08d47a5828a807f28a42758a27017e1d9467b402f807e29fc302802f14f104de11b86de805f00b4017403f807e06b41438a810b0a4bd4532802d150629dc4b689a90c0a475c3f187e7167a0fc43b78771082620d44588589282e04dc33e84b08b131a0c016862f0c561eb41bc87a11b3643e426091c30c620f3a2c2c287035a00fc54092f514ca00b45418a7712da26a4302860113fe0c741c0802d0fc6475c6d78b3d21f20b7c4cd888d02e60584860858f1e9e03141f382b906990a1e01f81ad0c0a00b414392f50b110a1e302802d0b12161401f81ad050e10044b4860523ae31546a389e5070a28e430286830dd21f2c30e8bc1266525a6143802d0802181434186e90c3a36b47568a51204e16649b284ad0fb60e4c36d899b01d24b02143c2870c0a475c62a83f1147227f41c0831d0f97181401686830dd218746d68a49204e159c2cc84ad0db61b7c3ce82371a560dc432084131a9e0f340b493d2850f00b489a8a05063a00b45208a6b14fa26d44bc89370d2a181434186e90c3a36b47568a510d5a409c2cc84ad0db61b7c3ce823706e2104c1438a1b07e234ac1e583cd209a353c3208169183e2a8230ec02d0c391ab67568be114a106660cc8df88b0b181401685850b132a2462a8a7a8b0b00fc0d685850b11180620086010fb61e6c34386ad265631ec5fb45858c0a1a0c2c2860188024c3c3ed84a90942396c86086b5133645645fb88cf02c20cc45cc458598aa27f41c0831d0b09162601681ad007e1a0c2c48a05063a44d42c24589805a100498787db0942396c860899b0d6a42f40b091b08b0b1a0c37484a70d763d1c2c7403f8c0a00b401f8a791cce2a1a01fc605005a00fc5448a7b18aa2a0201fc03f035a186440a8b9d046a161453b8a6f1476292c1d4c3a913fd16160d68235102a2e7430c86450c0a161440a8d6d23ad1616016893712f226d453e8a751482294489a8a05224a19dc3938c530c020c7495d8c3f069508d640a92b8807f06b43e5803f14de299451d8a770cee00b4541892b12da26a430291d70fce104c09b862f0c561eb41bc8235151a27fa11ac7e30ede2cf43b88a950cee244472b9264826f442c525859b06da1e6201fc6050b1200fc62a8a6c807f162401682350f5a18ac3178605026e315401f8293084a2a3209bc589005a08d4315862f0c0a315451c803f05260fc43ed8a6313fa0e0416a8425134a25a4493872526be161455189cb174a04dc07d8caf09122fc414e8c1b046e2c7a551c31d18de034c332821527023aaa09bc4bd07021eb42e48ba509be138407d81330de204dc5f889e508be08dc73c82f322c5162601682350c5618bc3028a7d14ea29ac520908918a608148928c31091212f45518a05080216244f687db14ea29f46298211041208143938a4114d626d44bc893726be2b3c4e9938117fe210471e8b44959f12f42e48ba5072613840968368954730c416a8727136a24dc4888e6113da1bc418887f113161d8c4e9878b27022ada11ac6050fda2a8c8eb8c5507e228e45318a6d14924ccc74a8567189e041c0848dd7159e27f41c9832f1a562f3432080c50a5215fc2f98234959f159c7e889271c422b3c39e8ab9276a21ac7704acf92d2249c2c28a95276a3b0410a86a0954725e453e8a7514d629047568a51224a314c62f9365040a041c5518a051ef610bc50d4aa39c4223123e5c1ad0f9629bc4b689a914ee00b454186051372292c317862b0f5a0de416a8a770cee00b45418a6512da) (ReplayFast.packedGroup 6 0x39f63b186de9cf71ba436f4e7380d20a6c7374e6987022224304831d0022004c00a88c1113a00c43f18b790de20074729876b04262a541a688a11e023b043cc8e4d1cf21a8c2b6873b092539968198cfa9947005400880130ec6010401586df0dd24b423f5c79b0e9e328a142d079050a18443f14285a0f22224149831d1cce0e040088013002a230444e8031050a0dd41b88107083e2a54413867f0f3216543f14285a0f22224149831d1cce0e043ce801100260054460889d00621fac3c9867f1a7e2a54413810718162d5420988d3270a053c05a8285018a031c4a188e30fc6182482b8f828fd7399c3cc8e65152a107c79e85950fd5399e2b68f589ccb225c3cc8c090ade07a44134b1da0f220943048b3d0022004c00a88c1113a00c474e89431f4a238c6278dd30ada2c72721c6450022004c00a88c1113a00c44a192710fce2cf420f8ccb18721f2474c90d09c6f17044234e2b948217c45444df9864a28626f4c7ad0b5206e44c14de381a215fa6d3d06b08bd150e25e8c731e5e150ca014d9b8f4a1a0c70f8d699c6e1b826a9c797071a0d2a69cc79d0f360e4476d4d278f3a48c2692c0c501da15fc5204d23902e17649b64d178942163a683c39124fd33fe47e939299ef266401689b499cf173c2c54cdb995e28ba144c289076933061e08a20996b1a3ca0d829d01163ca2657c02d144124fe1978afd21ca24fa654ca450ace28d2649cead005a2e1a078c0f1140d31ee60789c498e30f441e581b3012531b69098a0697e737848bd8376979f295452e872f14ad2e666c78a42877f2e641df933f0fc618142f48de2877f0efc8f44bc1898a1eda5ccc489151229ac5208ead0be245d25c3c1dd1465055e199815722892b3e7ea8acf07992cde8cf806e960f1cec5f94acf866e50124c9c5ab1435262e3d28b86928f3a148e9493da7c6140a38fc09f277112060dc863a88a7089c8ca422594823ab42c04149896e126c271413580de266c691403d826a17542408149166e01bc01e8049073a1bc462e85db127a0ccc06f8acf00222d146a58225097622ac31982050a4a114c13f894707aa0fac04f89930e3e262a4c9c94707aa0124378839d18ba24f406f8acf002208941028b4509021de44c5cd9521ed251e1ce893d01be2c1a229c45306c524f60a48b3700de0e7402486f1216e317409a85c90bb6262c4558947096e24f24c5c6f1092e022c49e494782922cdc037839d00921bc485b8c5d026a17242ed88ab131624f649e8087128e2344794802d0ec62094844498b826a012437885d50bb6327431984b38d1a2c3a240c149166e01bc1ce80490de242dc62e84b30902037c5fb84b7092e138a36cc79f090d1576404842d08c51206200803d073a01245e68d4b25da0ccc0e6848117ed12ce20085230fb5121606f8bf68903125c00a84b3173109de52e89b70f89089601e839d1a960da4229898a829300f41ce80e903a2352a09ac135044a00f447481cd00920e740a480ed0de2121462e8015132504d601e88e900920e740a480df179e03b409a8bc1044a073413b855d0082120c2f280c5090115762d784b523e1089636c80490de212ec273855d00de0894189898a978301245e086f11bbd2f0601e88e9039a01241ce814901be2f3c31d82772116012401e88e9039a2f3c5e04277843609dc0094bc1a1ae18ea4bbc4b5096618ee31d802d0c8104d6024839d007a052406f80ed0db204d45fb84b700920e7401e814901be03b436c813517ee10045e7897700de2cde112831315471bc44c54977892e13842ae935f0fb51b661ce80e90a43074469e448194660774476857e83bb159c521413584360cc420090e882630f54582410d966e297201ec03d073a012437890b718ba043455684bb0db2139c27280ed01be02dc2a1849b09022e5408d410d8de20e7402490b7007a04340db81cd010e34f425b80e909ce1394290903725c601ba01ec39d00921bc485b803d011e2f045519036807b01241ce86f118ba25dc09881dd026a17242ed85df155a12ec01e903718da0da412e86e10f3e45a2636d03702360ccc5e6881908d100f63788049007a22aa62ec243062209fa551c10d010e41b45514bc182621bc40ee839d009242dc09a83690efe2ab408681b7010e41b422f84b704ba1b825ccc55d09c500f60988b450de20e7402490b70baa176c24b803d066602f45e6836317ce0f542f58b04968b2e6433849778baa04c42ed839d005a25dc5a283689733129464e49778de204c40ee839d009242dc2ea85db040a08a45cc83d5080225dc188825d178125de01686f104fe090c4bb842d0372356c87b89b718af29544d7cc8514b125de016904712ee26bc87b4b998de204c40ee839d009242dc09a85c90efe2f0412e8b9908bd2f068488aad021a021c836900e973310b4583811a968b0f542008b0594ba26be4db87c891db26dc52e477f81220234188827f00ba117a36cc39d009234f427384e503a214842a8d037215201ba0eec39d258201240ee827f08a634f42e485db02863174188879d06ca086c8b48bcd0f363b6c2a88aad021a2a8c01e45518976157436f84e30ef22c120eec39d0f3a0d9410d92c107d645a45e6879b009209740ee8c6d1a7a176c3d482430db242e44d78acf0876206423341dd80920e743ce916903ae07349608457168a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1416044808b0eaa1d44291851f0a4a01b440a85e1101210041c8872509d2137c25b8c79179a0d8499f821b04c209bc6608f930f4217ac15486d11bca296c18084130fce1412660c205002236041e888cf1bca475c4a38bfd14f931e63cf8331066631e259bc401179a0d8499f820507a21e848d886751bed022e3d286ef182102261c8808b04f2149428f924d011210041b0821b166d30464098b5096371d9453f467194aa295c6298a588113022c13c8525249a147c1c887250ce20f541f5808904362c6c1b24b378966021a58dd1b10f8e2972338c08b07220d8c1b080e7043602263388087810e0222338c08b04f2149428f84b28a0b274c6088a5084f30e446ea9037166d022e37886710f3a0ccc198879f279e0e4424c8c9d04f21d74167808a84f31e7c58d408b8eba0c4c13c8243096e2c3c36d93e30f0a00b42824089811602240084ca38f8a2972338c67106621e74073868b279e126425b8b0f0e1a1b6a58dc51f161d19c658d8ee907223b1c338876096370e4400f8bcd25da0ccc58d84990b1d316e0c98b8d8366117a58ece2b0f892ba628d871a955b056c2f5494383ae250a4cbc1851d11250e2ed88e8927f20545a08462923300b452c48eb805a296a471c80f2781235e31a8637097a1fc400848d3857e0c52468c32514152306077806e913b36bc2ca8b549113209c75d8c2c813f027c39147ef872e1bdc11494271f122f543ce833309364f3a2f1c035006e2fc21bcc7e305d21f9a173c6ef031d0a4e37b8b9a850b14942c3427b8b0e162c29286e28107020c02040cf865e0fdc80b90388107204c66085d31026162c073893e810316f425e86ed199e017e6ef93a680830fdc3eb403b8f4a1a0c3d0403193361ac491f402b971a28da008cead04f6265c3ef803b1ca6020c0088293005644b496880310d06454a018c65b1dbe1eb4142402b80222ab200ec5f9002b1cd43e2401186f21f8c3028081019e09ec4cb80830026004400a868b0102017c00e802b00821b841bc87e5083e1f8c0d386050676230444e8031104a18447c188d1152a0b9c4a185e50e1a05c476e85d10b0d0b9e37e905f05ce2ae2040c3790fc618143f284130fde020400a801300221e749ee88d086f31a2c01d8e530cb63b7c041838b04f6265c009801500220104460889d006200ac3b18ebd20f2222418e8b7906f2328c0548f8104260a441a68ab917fe21047808a9510b23f5c29c8e4d1ba603621bcc65b1dbe00ec729838b063a2de483c8889002a004c00888c1113a00c43f0853b18162a5408385950f323b0465140838fde0204009801500223c742f187e50fce1d8c3028d8d20f218247c188d106f20a4c469808300bd234e3cd903327b648bc0348eb10e3a0b3c5c88c5b0b9a40321bcc5e31ae60de22f1c0810fde3c741f58015199a1f7c00980110826178c3b187e30c0a0f2c468922f0f09178e0088f1d0026005420980810fde0fac66683af04f6265c02088c1113a178c02f90af0cea020c34588d707960a9c6138cd30556061492e90088bc7004c00a8011008200ac36f8f1d0826107c04087ef07d6333413d89970f361eb458e8a9f07963e0c2f18919183e05840b8925711d5178e0088f1d007633ec14d90331d6205842f1871b1ef21494416925718b51fbe00a80130022234c20c80150022004c469865b1dbe09ec4cb803b1ca6230444e80310fca2df43f387630c0a363483c86090c263e0c4688ae91e3a1fbc37d8385064a2de45658cef0806238c22091f312852ba600a80110026234c01d818e84f7005400980111c8609ec54e88d284f70044040827b01060a4c72187df0fca1f8c20986051a422ba467d4d218c0a1e743d68b111a4240cc6f24bf7869a0d240c082bd00c909ee72180810fc618145fb92d125ea09ec7c14bf78076394c008801500262fdc78e8e6106f1390e55687630076004400a801301022fdc3ef804100561a2c75e8b111ece18ec4698e731cc935d63a586851cb92c667508798954f1ea449ac6eb0d061b8248cc0150026004478e8ccd270a05b403483f51ae900ee040803b1f063a748448b19002a004c0088aa7126a234c6a388d7067633341f58e6900763e0c32d8e9d21122fdc4cb83910fce390c2098dd503b6246249ac65b1dbe00ec7c18e9d2112004400a8013154e2fdc4cb8e6911c60e1c59e88c1113a00c41928a9d16f224d46778f6d06f139a601e8aa79e3a2a9c01d8f831d3a42243f18b198c0a09ee304827b20f12ab6149876506f12a9e1bc87631d3a422401d8f830cb63b7c0098015002201040158ec50dbe1eb437590791cd2235a49ace9d21121dac1bc40cf819e41e23face990d02193a13dc7ad019d00ee01d9079002600540088041155a3a2a01dcead0b2600540098011007624d413d88d080771914009801500220104015803b0de21b7c3b187e30c26184400a80130022235c4608031003a3f1c64287890f1614442ac8f6f154d00ee3fa86f70026005400882931ee6250c01d830323da00723fac013002a0044020802b1cf62c6446887630fca1f8c54e84130c0a4f74469427b802a004c0088bf7102a2c4411a8d6d25ea1fd44a1403b802a004c008803b005609fc13d837b07220e741028f1d20d2238a32dce9d0026004400a87a50dda196a756d0891d3b00b467d4da38ac6368a745d24119f5) (q (ReplayFast.packedGroup 6 0x1bbc3d2802d053a1ed403580f311e924f620686ef0f4a00b499f88f50f6a00b4206933f11ea32d44d38b0e91eb1e9463c88f5010d24762ec81ac8f6b00b4279829c881b0e640d687a50dde311401680f9017a0ccc3da8659102e10342f347b5817a446c01687b3005a03e405e8433017a446c1cc802d01f22d2c8eb8a9d21f6423c61c85788d67446c35987b394d62c7454446b3a236475c3e390fa8c8331b451480c1145d15163cf84378662404205ecbdb0f4a00b407c80bd086e20442ee8b270f762ecc1d0891c886f02f45ed87a5005a03e479c93b726fa46ea05ec02d17b603e46cf8c6d017a10e4078ca29018335cc51340bd97b61ecc6cf8437018202f43d2802d003231e48d6801701e21ed44b5933f0d66179a078c02d17b603e463687a50dda16843de837b01e106b63d28b48817b367c05e81ad0bc902f66cf8437102200b45ed80f90f6600643d286410a06151c2a285e7017a16dc5ed802d27d9190628f8b3081831ecc5ed87a5005a03e434191ad0f4203042f585e719e6396c0358f54886f1ecc00c87a50fa610dc373868317ba266c49e8cf0886f1f4c3eb82d1086e367c5ed87a5005a03e448e93530eba4dc446785250a463a4c3204d9f805a47144098b610fae10dc0258b4115d6149429188cf18e62d84320ce8f12621902548ca7d140a2a0c53a8e6113d91ece5ed8cb50f661e9401680f923fe1ecc5488cb519e13416408893099e31b9c3d2902d0bd6233c2f2818b13461f5c408863a95231ecc5488d1119e21f6a65ac68d0d1e021a548c7b317b61e9401680f91f5e2a44986808695231ecc0168bdb01f23ebc87248f587322a423d9c02d17b61e943d9829d09e6021c65a87db01f247146828c7921c91ece65a802d11ea47145ed80f90dde46ec65a87d30f662f6c37386ef0fb600b43d29263081213cc0798c7924021e8265acbdb0f4a00b428f829d0dde1b9c3ae8d1105a21f5c40887b32662204c5ed802d01f246ea14ec29d27aa32d449e4c358982367a14ec5490f0a4c44046829d18692f6e9bd93292742289c5148489218205845ed84a913363f6282aca6114c61c9c532504783d23022817d30113e1405e1208b1e997b405c3c2808f197940b634184bd1cd2387a80bd09d204d4046199908b1ad1113e2e7844f0f75403e6f08a0ca01706e4725858c9fef4c6c5204f098186021a679c5eb0bce151c281868d19e514ce2998a089da33b444fd4137895a04da734c5c70dda12f4784854f1cd130de3d1880d186d033e19783f706a60f4405c8189019d22de1468885116e14227f7c7ff085a00427f1c02d13bd3f4e0eb85db0ce535a66b486da9fa3102479641c38c9e070c3264fcf902a1f727e6c5491f653be62048ef89f8f29d40168a549f7727d44fb8609005a28127dcc05f0b591cb6260872c9f6b1a241164fb186623eae19980869f4f0ccc07183669f37038c04346298eae1fda313c6270c513e0e2a7863a9efb205c5a84f5988c611a417883148c5318a40084f558dce4f2a623cc47251607fc19bc337010d3d4e40b8a2e9e8f3ecc2a4871c8d97006c00b931d0d961ae25d5ccdd119d265e069838d0e7a3d1c2c08bab0f2e265a7a3c0d3071a2bdc34e8aa106a206147e14f458cf608f2797c827091a2ae2794c32f07a135c63bc8d709e3b1a2c57e4f0b8e3a1c8c28f85008c3b151439144399f3618720d9c3d1079606cc21c4efd943e4ce44f84ef99a221f52775c63700213b865218bf913893b7e2e790710b163b9c762c0e5010d3ac62c3858b09460f647fe83cc99670c746594ead8c1e50c2568cc2115a2021a751c2a325190c5e25383169d4306ac0c948c78c4a231a74ec68d09823a2e3ec86211cd3435c6f487d89ccb1ae435b822b1cbb12a40374e5381de162a721c9d30eca272a6fbc6830dd236326d6c2cf045d36364d1898299831bac660409f8d161ddc04f80da9b03491c5414d6f9fba248a54cc2a11531348636c836099eb1e741b04ccd884e0f2a62dc779173b1dec0084b378db6098c37242f79b6e0bdc368c42700211216035806907fe03a4863876082af00f40ab435b8f3e1a3434784851799055e5ce86f102ad072e1ad87e682af2054404840101120e440e5879d0f5a4b0469c8361267e0b3c10d86d10bd6179c28f93531b5a151c6e0806f09fe00440ab8ea28da3379484087e708262dac1adc419227d072e404840107220d6c0e58d9d0da21e7c1998c792116500c04789a319791b4620083911b3a20240448725179a0d843d08287267e081433a8f930d42251a0e5c68b0f422a940e5818d01c61a2c809880908020e443928331065e3a8c8458b370db61d8c282845f06061b443c592468da31e2c5414505837633d20e5c68b20262a94200839106d20d8c976832f06663a8c8458b370dc2072c12e8c5a86b72054404840101120e44282868b154a404c1ad836906c64bb419783331d462cdc0e581930366056c22f8de504ba35bc840435b811214143459013154a202440a83910312038c0c686d106620cbc1ad8ea3022e4a7c31c8de521022cdc62681bc966f1a2c0088c351f711b4656285058a0a2024200808907221b4459b8cc18d063b6a59bcc9d093631e2368cd1126621d72282c8090a4a147c3a885050da21e7c9158c788da301b428280910ea2153415387550a3e02241c88725166d) (ReplayFast.packedGroup 6 0xe6402e8725053e1abc2e386b122e50e666c88399164d1ac63588a1b1c564a42358c7c50be247f43048abc8d5f283c4fc8a69138e28d42d1c0d320950a7e242874b0026017414f84cb805a132c298ce7f1e722072265c02d22a10a7e242874b09960a7c14e8a8480c3404c03044cb853a2802242c74b00261c942428a0313f230e44f94485805a004c3a5805d053e452c199ca19151246a41c08daf21f61eb43f28de10ec608dc853429f8e96004c392805d24f1061e1c289e7070e28a424289cc82bf2eb44aa414599de1102061c15f010d004e3a7805d1ef21d3434280c31ee60a7c27e87130e1a0ccc009811b8c322a6a009c013048a005c0168c650f3a080c08d8223043a1ac48bc86df230e159c2568b1d0b3a18142f386e3030e041429885db0cd6132c0a24531a2f626ec0c789d286670a7c3a78cdc853f030c342829f22d614c214fc29f1045030e7b980c281c713fc25092b481871d3c02e8f790d0a030c0438c2109fe35143028619236217ac38f877b029e062c0c380e312be1abc36f40e380ba1d3c34284ff104600b43a684ad01c60ccc9e1879d226240ec36743338d620da489883930d9d038e23e805d0e9e1a1427f88231b6e00b43a5936101c61b346d240e397260bb41418e2f237236bc6de8cb9227d030e3a7916b1ef2057c2f385eb0e1a1d2c02e874d0e4a1a142d1903d0d6200b430c860502be260c19980e31f4e2dcc0614983a29645e44c185670f8e313c1ea8bdf03a6350a5efcdbf2101168e0af85e70c3e004401686190c0a168c3ce8bdf01c6030c08c81d303262dce1ea861f0c3218143e38b7297bf2c7436f82431c5e45e48c384890ace317c07d8c0701852c762568b1c9767293c79b8a3e963b260c79b8abd94823fdc3f3498394a236bc50545a3802200b43d089831fe20ccc25691791e6e461a0ccc68515f901763a78f7902c22ecc02e83c10b46471c6738edf01ca3f14751405da79218145d98f7902c200b434281990c32187c30d8011054217ac27f870d066e311c55e90d507aa017458e8a87140a29445ef8087018603ec08c8c5f20ae29025efcd0122412c769e48f7902c217ac3028b1c96e7293c07d811918be415c51f41998b460664016874b279218147bc872517be2dcc3f38a6b1c561f3a5b9c16107aa30140dd939f00222dcc6234bdf9ef205842098bdf180b0f5469b83ce97bf35940cc4b1d89fe1c4c19b8c4d07a5168e9e48f7902c2168a0cccbb30e964f247bc8161150229a45428199147e168e2f58fb709fe1c4c19b83d321aa23dc0dd858b0b4618ea0ccc975005a2a2450189330c0a05cc5ef83811d2a06642f789b112660ebc0b98a2d163a0ae40324b1d94060e0418e93af163a0d320ccc31d0c9e19340cc85551e660ae4659868097bf0c741c0897b145a27441a58b1d818a2c725d9cf7902c21d3c5d987130bda3de40b0874d1d960cbc9458d2b273e00425d9c685195a49ba5c4c56716e10cde19a833696c3075c2ed866a80c300443bc806096630c744ff831b08020d84102879514b21f6c39282cf0d4229bc1118f2d0eaa4e541928a148aeb1e4c3e285750d3d246632284af923243b204fc68b12ae027a0e3c40102ae1f52014c9190baa28ec5c481070b26442c5f08b3101f62d84322811d135225b44958a8321da36bc79b8a15176627fc18e90210a5a17bc52c8029073a01245ed8bdd1a1212bc0df81c7028621a443580c51c1222842c08af709292f764d4896d0d0249825edc41f16f21fa2014c9ff142a0fc42c9910b147626a44b6892b13ce00a40628b1d0fb61c94950899b220100a61a685811e8200a2296cf3718b2193c3268f41038e14b44348d1909612ece1f88393065e3dec5e6820501d24a845d18a770e4a266c5fe8a6e971337b44b54b61923219142ea8a810b2628ec54190ed032d0bc6178906a966324f453f83850702279c01e89fe832f0de40cb4b1d83a2407257cc17d030a193a4d3c08905c525ae48c8a82929f0024245407d80f601f43b9493d9e7228a247ac7a51d6921463d28c60821f043c83647b58f4a1bb425e8d668d6720b418045c383762be2206c5870b16430425186e2835b16f43d38e3907321ef2079c0f30ba606b21d1c79f199232d20d6c6ef0f4a1edc05e802d1b220e7c40e83a301e606b41798ce7264e0f648df85ea874703cc6c8839f017a1bbc3d287b7005a0e8c25d86df04d6139c2b0881c874706b417983a319ce4c9c1ec90be874702f401686ef0f4a1edc6c88399873e2072179c5d707463642079c0f3053b0e8c4b140f99cd22e52079c0f3005a03e405e840d05e60a741cc84db8bb2214214ece8305390bce20682f30f4a136c2e18619180a2e2226dc0bd005a133e40e8e92881b0e7c079802d01f202f45b0881716960e62179c2f30f4a1bbc6be802d05e6133c2068cb509b612dca0044db8dde32d40168fc90f09133e00d8cb50dde1e948458c35280232f4370440d817a00b407980f907331acc1cc82c9147e28649578a028733446c26d839907b630e44fc4399a69e26f2179ccb5017a446c37787a5005a021c2a68241129e1b743c282f307322f7c1cf93ea87331bbc3d28cb5010e090436e8763005a03e469185d910a20a7663687e481e71bbc3d2802d035a0e642068cb501e6268ca0184cf096e42dc04340f3881a03cc49e85ec81e7))) (q (q (ReplayFast.packedGroup 6 0xf0481e48119022423c3b284e514c61f7c721844f14f61e9476780d314ae0f045a88e831f5603cc82c838913c93eae40b8b5f23bd20463b284e514c61e943768b591d051e1e346868f010d13963b2844f14f61f7c3c38ecf1c86139484780d306fe41647d58a5689cb1f7c3c38ecf1c863a0c3b2844f14f61bb43b1881113ca012c1c484e50eb23a144b78b5114ae3ac66648967088a174c3d293ff0462103490782470dba1e7c75844e58c8a1392408cd011d051e1e37687a51d060e543de86450eca113c53d85c70ba6292484792cf1b561e1c61c444f817a40f209ec5cf10221eeca1287d7027a113a81eca590eca295a816c0bd14bd40465358579153938663738e189fe32b5494585e70bd6151c0084ad582ce2b5211fc091047e44827aec3e11eba3e1a3ffc7a9101e4f043ff4c8f983e0f3a1b2cc8f06c93f863c4879105660b7455b4d178c12336a055c0d9000602aa657ccaf103915c619b8570991f345c7d8435f86be266c07784090b1e1ad42508c8e86bf3fc47f0835f19bb1a2466e4ff18b1e3f86254926295c712f434187ad0dd21b846b481fd15c53f263d68ba50b9204446fb87d89f8b08dc6b84fb59ece3eae1e08b509f4f2a040318a7a8d871b0c2608d429eab1a2c6e14f2f858a0f3a707cb5123ea28ba405c5d91016383a775ca591cc2295a09ecfd50b2204f44b44edf88fa38ba74ac9c501a628ca749c7df1ecd3a3e59e883e9cff05c49934e69805a295a732c6351dd5393607a8f088b731eb42dc4e3782ce2a7a704c6210c4a0042315c62f0c5600426edcf6716a136fe1938dda821f1eb486b85ad0222043c6c6472f8e6e1cbc9d94db98c2641426dbc627100109de13b8a5d14ae1ca452c4d9f87d60cbc1e8921d00da0b047d04c95992a06c400b4c95a3ba06c40b645b98b72325247dcbff160e085435341c991f60722601c0d507020c7460185829afb08343514d6787020c741ae4cbd863a0e04564c3e315921f2265cca0716a2285c1c08387246e27bc01e89bc8d371a6c7f04b518dda1e945038cb91b3e2d4265cccb9141235f44de8d67141632f45fc89ee9b3f35f46b3917b1416281c65c8a09101a205c50d8ded141d359e5038d7d19cf1e942e38e93097a205c7dc804b073e364265cca07197234043d28d9f0dce2d646be8d670096139637385d3094e139427484bb19cd2d662e78b589b3f28545088a190e7232f43e24d7d9e72281a6b3c967072a281a6b2c5d720dd33262e98e0e997b281c65e8d65140e275c6648a090ba6259c76c8587072a284457a84891cbe27ba6b2ca0719922824680c39f12cd08b60f9822c999315cc68086451992476a07cc6ed01f1350e7d887a09a6f3ec457e4d01941e281c67fc81712612dbe3088b6e99e712f430c87d899e31bcc5cd4ce7894e4d7c2b28b9b0d7e01b47da4cdd8d0e021a664ca0d01ce281a65eca191973039c5064cb58bae1ef2656c20d180a3dfa64fc53b05ba33ba647cfb106cd2fee2e387a71692012c7498c730dda12f47dc865d17f531e631281111c6d31862fd8de2988f17e492c8c58988b183c47d864e980f0c8c066834c980b1e4c3cb8e4c8fff189c3ff4bdf9d821a8434f820d1e5d2dce346868f016d2d967bc8e64963b203c7e94b0d81123e4256dc5d10b162af677380e0957700b467f409f8eee027a54bc16316c9267e647833682d34dbc05e40e79b4202f2043c0e7010d05760ae808682c7058c04340dd81ba021a070c0e1010d037e06f808681eb05a404340bb8176021a05cc0b9010d029e05380868033006407a40f7803203da0b6c01902d9005e00b816c822b005c08a4983897217242d748ff9a46288247ac33711ed1df69d78a3e8e3f27dc0c78a0c8d9f24f44e646af8026297a32dc8f7275a0cda1dfc80d0f46267c3fd87ff0efa10b432d411795b6045a178cc9f1b4a021a14fc8ed0f8905168de8a4e81c711a417884628027051414f86850f4a1b9c64f8013072a3e249f380868027017414f81450f4a038c3428c9f0dce1abc016874b00261d3440e88f50f6e4f9c043822317aa131470f87630e1a0efc51146cd8826118a358c49b24d10cce7158a6a81c71a140718332828b1ac4016829f002601743578a97005a1c940a28a2f0f8a061e009802d14d60a7c02e8f790e9638ac071923b01de411435a8b0d0b15051614f801300ba3de43928145141e30e43668a08828b0a7c3a58f79028a0e1c1c28187053e004c20c8ab51b5e2df4367871f11fe3ab401a803718d523fe51189c7007a278238fc98d12fa1b8e01e89808d9f243c47f803d12050516392874b00261f1414f8f79064a10646d78a9d06ba2d545be8b79006a0514366c4a7247505165d786cd123e26740a28a348d9b30e448989911d591ac6016829f0e96004c02e8a89143236bc87d86af8d0a121427f8c21098244a48e18822890b1a143d683338f424cac7d5429f805a1d2c009805d053e1214542914b0666280a14fced9053d121602e80130e4a36e4016805d00263de40b98725090a44bc7b391e1121626244a689ef0f8e0f843e28b3d1f7a05442fa8aba890b1d3c14f874d0e9640f4242821d094e2f52242c05d053e038c7bc80e5810e0394777429f8e960174242829f0d5e2a1450b935d14011abe392874b005a0174009829f0d5e1ac48a58c3922f11ac63a5802d0026) (ReplayFast.packedGroup 6 0x1a9c3e287c70cf217dc2fa83e115b1061e5448a830e721a544da818682432a245418739140a297c34a89b51f022cac090818794fa449462486771b8904863458253199e1bc46f4407794ea061c3578a751512061c8a08a8300ee048437486850e4a1adc244849b090a1ec2090ca8914ea1c94199860514821a143a0873f136a24dc4bc8a05089e2a2c4e98a5f0dd2267c54886b70f62160c61d849b018a077c07a92bf1e1101de5358a83150e061c520833315121d0439f8725126e25e432781bf00ee281435889d32702070c548857d0b061e5c08f81211e792a4653a848913711ac65178187151245041998a750d0a1c941c98f5b14821ec42c185c914be03140a386b1209e4afa03bca6b1482193c4da89371516417c03b8c1d1bf52a2e069857f20be4ea23d3c42522be13dc940418795121f141998a750f4e297c2c385d51e961ba451786831736061c498851f1516092402588ab119e18ec2f24a8b94ea163c4f68b0d151524c635b93c70ebd1e9e9eb84a706651abe3928bb48cb712c471484928b5715543b3940e8a871e7c18d8adc80cb084c1c5806519be0ad47eb80448997064455684ff1e1105f60be81810251113e9488a1a859b0b340c8806e874b1a1467841fd8dda30441cc81fd1e3a113a0fec0c1144216ac1cc40c199fe1bb41ca8b3f0182304478e40c18732025499a8c11018207f487d40c18732113c06041fda2360e5499287c519a24b3a060c7e3073102560608095072a361c0fe83a50cb60e620fec3a50732113c2d54095818207f404a83a50996012c06083990a86196e67f844f1bca1f8a0fec3c103fa2d421d2c0c1074a1bcc1ca8f8918222f146cd84b7098a2db44dc43a581821e9434286f303fa2d446aa865a83fb3d9c5548930818307f40608095074a1e94428895b103907f61cc81fd089e28842d5c3c1153a2d422a1c7a70de61a0c2a141fd8de630440cc41698ac6129427440c1a76e1bcc04a84cb018212dc3d288f51c1d03063d286851b361b840fe90e4812b1bcc04a80c102d216ac3578a91074a361a357c3990de6025406085ab1a0a294c5218a59107a295a2d5c6851d721d2c4a986b71e8e1c820b4d3a1012a2d446828f66818302540b48fb4812b1bcc041809526b202f204ad3350de6020c04a839918da030452c40958d0a3ae43a5934b0d6e3ecc252849b0122025432143998b5613bc1cc8bbb1c4d0e662d586f309de1a1435786b9040a1adc24d84a515563b644f68a891bfa28144a9839913a60e2458a8b510782190a1ccced90732297a6fec5ab09de1a1437986af0d6e126c69b46af8b561abc2774591818a16422d5c5ab145d2f0619b87a08b571bb43d28dfd15562f0465a85ab225d2f064e98bc109de27b46fe8a05071229d4544896f16a216ac4b38cc9088a11446ae84ef0d161bb43d28e1f9ad21e8425b83369bfb29d45558a2f266a0e54544896715061ce419987c498234fe47d84bc181ce297a5b6c74d1ef240dc7cd918e85df0bbc22f4b2781c2162a555c5d915563d4c5934aab93da29d45b682130bb21bb43d2907b15122aac1be8b1516a12db637687a5140a3df45174aab9ea633242d54aa9902e3d9a321c71d0e42152428045df8122023432144cb9e7213bc26585730bbe4edc51083c123ea2d422efc7a5268d132e37984cb1552388c50e85df1dd92aa676c8a348997191476c8a330733177c3d783c1276e0e642654a91817a3bcc05e8e2516d926de517881716bd25ae92e8f0c89df13bc5208ed914fa2a0c277902d15121ca45208a750ba624362c387b9891236c2277ca5f0f7229ac53e8a8320a613ba3dcccff145d09ae227826b101628bc227826b10161e9437688171efa348c9b58a9084d7113c3dc8a2f0f72113c13587c1121a45041cf89670f651ee63768763005a09ac22787b8921b09ac4b587c10f4a243422786ed0ec61c948a087292236289c70f89b9101a2f024b5c26b0f821e9422786ed0ec625ac0168a2f136e259c76c8cb5072a1d64758912e936f00b43d9496b84d6113c37687630f73297c5108c37101a13945a88cc913ee16864db8c8684d7113c13584ef805a02f4544426b8b421e9422786ed04d6297c64985d312d62972135c7630dda16843d28a5d1f223044555896b155220142e981bb0f7218ec048854b1346424427785410d1e091c13584e31bfa12aa608cf910f4a113c3768a7d1d0a19dc6338a05182228ba7c8c44f0dda1d8c3418e1f0976297c3d28aab0b862aa2747c6831f2132d61d08cb49c873f8c4f64cdba62a29425abc79f0d1e1a3404392008b431bb466d85a10742339a2d0c6ed0ec61e945ab8b951696168266dc44f19b525ae40287b6921b113c4b544e5872a2432227c4e51c86113c5404e439d1e423c27287df1f563b3c72186cf06fe0c7406991329f5713947d58e8f0f4a1bb472187df16a228a47be931e9f57139449e8bfa9d1f1bb43d28e831d1e0e5427287df16b23eac87691d707d60cbc1d1c3a315f93a3e27287df0dda1e947418b590af229dc4d4892b12da3a3c7674fab8dda3a0c272893d19cd20463c38afc89cb1e9437684e51022423c65a83a11d0520463b285731f56139440890450676390c8ef50458f4a1f7c37693431d9d3eae27287650f4a20449df80f314ad20462ef84e58dda1e943b284e514c620447be8e829c87)) (q (ReplayFast.packedGroup 6 0xfa44c885a3135a0f6c18f834b06fa0dfc4c082f312f9168e1ed831f091a031468d457b8e721e42246c3e9132233dc2c5848d0b9a2672246ce0d0b7618244ca43e9990e17c44ce8cf707d226b43d2848d01a625f42ee857b13424efc0c7457b867615ec99789808af71bbc711916d1279123603a807300e20144026804f07b60c7c1a5834f06f6168c4be85dd178a4ecc10989810dde388c4c643e987b60c7c1f485771a350fa61f48981063e0f6c22d87250f321234066834f040a1a644d086eb1c261afa246c31f0f32116c0398071009a1234432888102a6028c8db448d863e1e6402783db10e211c4242c38119c111c634c88da87d333dc22d807300e201341ed831f071610641a59239176203342bb81530f32219c44180a2856700b44ae420b88e237d20e2c49920de16320e0c4bd1ad1066e496801082ff457472d85ea8243059c56640d181fe290434580d1188215fc528879314be1eb40cd8849244a29d2068c6fb01fe28bc20080d1023f3cb453a40d1948203240688a87070e2a0c53589b5126e25e40cd87930f2a19ec7eb8ec10afa1a5c7e1883710ee2264470812108ba0c1c7a2804706ea0dc4862811f084643242aa865482431e2c3c88b790aaa1dd201fca41150e1a5407f8a2f14d617bc2f9817f08021f6c392803f0cea1e4c33c867714fa055c95089ed19360e140e081210af61a9a0e0ca5f1482160424481c10f5a49a46a141c193a629448408649127105fe5208a6b0be617bc5438a83136a24dc4bc8a05038207140bf8795226a1a6a0bfca871506290450289b5126e25e401f817f132e274a0e2c8fb0b021e4c6be8e3c838328145208a6b0be617bc54189b5126e25e406980cd0af6274c47d8fd702ff00fc07f87c1145e2a1c0bf8a828337290401f8a87150603fc3e08a2f02aa281489a831d1fbe034c4e9817f82fe2904502873b136a24dc4bc9135063a066c2e481c517ee1a741098c03038227b20e2ca05136a24dc4bc8f671cd607061ce80491e863a220cdca0514823584528417f81fe2a0c01f872714fa1c9451787db21f210145a08ac314be13dc2f5415581fe00fc3929073145d00fe543869501fe1f045178a6b0d421a7c102848902aa05cc0bf85530336070450284010416274c0e2864f0c0a0fa4159803f1bc90ace2dd82b287d329ac51780ff0f82100410589d3038a193c3028173148203442bf8c9322fe0dec091838f81f60d1e3d68fc0856734ec1b0839100963d32105c39306d20d8467a80ed1a4a3ec46498a5f24d212d42e4802f0b5907062448a8714d626d449b8979042608344f681c1091e388495d8ea5104e294441c80470416274c02490188417071415941c1867612245358a4114be161c26c85d50c0a494c4e9419b82e6015c2448a870d2a24dc4bc86470be6297c520858f0b0e00fc7a585d5140a41bc5288ce5041a3d04053894e82ff05cc02a8a8715061a7c24486a10d2a26d44bc87910f120b740cd817f0be6194c52f8a410c0a161c01f8a051dba084c2df830914a2221c3058c9e807f1f0420092a1007d066e3c4879105ba01543508205136a24dc4bc86550c9a07140e08c1913a601fc54a888b061239e41048a0508020e4c1b480ed1a4a3aec520415595062a1c350869f14d626d449b897902aa016428a848d0a1e38446d986550f2230640cd82dd0d02325c03f888b061208241c7824b10560ca407e837482ab2a1c541869f0d4229ac4da893712f20554109820d042a3f845ff88411076011c1058a41118a38f447942b3871a04a2105c937136a210445184890ae6124c2c780c504164a944e9420b871a049409480fb0c963d045958a5082ab1a84102869f01fe28bc502840102aa082c235847108da3ec485e8fa5010e274c1298c0f14a1094e6678b2b03720452105c573136a24dc56c8401042227b40d0c0890fb5061e07792a082ab03fc5028a2f08022a0c35082050d3e29ac4da893712f229042478155055a0ae4159820b04221e444f6855507222e441b08a1b0636226c86583b482ab1a7c520848f140a1a8410287c114d626d449b897917fe21044228ab9112a0fa40aa87990ad638f447c81e313da3f841c885551722286c86483b482ab24dc4bc88dc824308144da8979018a0da41c8839313da420c4e940ff95062a2403b87390f662a2454180770e7229ac2b98a87136a24dc4bc81210676061c52882530f261e5433d8679190a1f1c2fb85f5168e274c1a386a71796122444f88a90b1e21847eb805b018a03fc1ee80b50b3606840aa43478572085c5ff88f91a3203fc9bb859c84a7294439c8573136a24dc4bc90c30d3e122454789d3190a1f1c2fb85f50572163c5ff8841090a0314451838f0412124c6118f4116f630643238cef060a1e420c3ca890e7216ec7c685bb0cee29f43d68b2b1e96162c6d48499016d0486517807714d62a245418739140a113c2b989b5126e094c109821513da061c090834714a1113e1f185f70f9d0d1e49b89b50e7215cc12982150492116c50d8a5f12f2113c34f84850f9e0d1c1a086af0a1e38446d987910c16327c16e8b8e8d5f08141248573136a24dc4208fe11076228c02384931e821814325903302520c4c55189d2890b17d44208fe11146191c935444f841a085439c89b5126e25e43c987950cf232143e385f506822f8472c42538d42) (ReplayFast.packedGroup 6 0x42248b580fe82a7109c46a410382a60cd4349926d02061e9c21384fd2111054e47e833701ea054c6178ff0869f13fc9399233210e17921a2c39117210ac634280130dd22e6a0cfc31300dd05e65c0806e81670e6426d80b282a7040c55d40b3873202cc3d286ef1b221edc1cf8439103902ce2e980b314ea0e6421c83331512321454140b3873210e454480b3140a13bc34287ca81671f042e98333190e264a055c69700f6028c541407b80f60b9c0518a7e80f70f6c03d80a3063e0cec00080ab14ca054c82f80b3068a3f2a0a9c0a30676116c1ed87c90a3201ec15d802506fa0c7c78681831f9502ae05187c1075e1a5c19d932d08b60f6c3e4851900f60aec0a9811d004a0df418f86451daa2fd45d78833108a216c4428179184e02ac7e541798e4a081453786eb1de9054e03d802501460b9c1be83db063e29fc4e6800108b61f241c6897b15ce3cec15d851910662104786815310ce21c4613821915e610c20a9c45b07b61f2428c807b05760094051837d063e0e345738833108a3c343a38867110a08346098af302a502ce18f837d00f600941ed87c908b614642388799057619142eb834a815b176c0a3407b863e0f6c1a7802301460df422d87c90a32060c03d8695015a02cc419874710ce1e6437f848c81670c7c34b82e71e4602cc1ed84848167106454340ad863e0f6c1a787c90306116c670837d0aee02b405982b11e460ee40cf815310ca216430540b3815a15dc0c18519004620cc42d860a80f70c7c1ed834f0f92060c0118ce100f615dc056860b07b61f2422d85190d2e0df418f885510b621844198f8105623c8c53a83b9083a054a03dc31f07b60d3c3e4818308b614640118ce105ce0df43cc807b071a031c4b88a711fae49da03dc31f08b6365c37d83db069e3384173833b00f6464c538407b87b61f240c1845b0a32008c1be831f1f023dfc419884510ce216c44280ab00f6304a051c0a30ae60f6c34b87c908b6146437e837d067602cc20d802502f209241c58f6716423afa0bcc0b30836116c39c83db0f921bf4429817881670ebc19d87c105ce1a5c22d87250e720f6c3e480a30ae6146437e885306fa0c7c497909914e2454434286eb0d720814670834f030620cc422885b110a1922051c37d05ce19a44978697147a110443a886120be2a1c1ed87c908b60c7c00080b3069e15dc066807b0f32028c1db46698d2e116c39c86fd07b6214c3e4841b0d5e29040008179816605e48db866903c6067444040b3804a116c39c83db0f92146437e885306fa0c7c419884508e2219c43988850f32086433480b30d311abe20d802508b61ce41ed87c90a321bf4429837d063e417c220884510c221d4439866900f60d2c1c5821900061a660f18f9680f7417c1ed87c908b60c7c2bb80cd0f32054c0cf807a88370f6c34b87c908b6146437e885306fa0c7c19d8ce1069e0e34011818310662114433885b110a02ac2bb80cd0f3201ec89a80a3883610740518d7680f748e45d8807b01451a5e01685a3144119a61ed831f076e46dc1708e968bbb203c2ee4655901e1ea42eec7770b85168e2d1880f0caa189c3e885dd1cd119562ee802d14ae10ac2d1880f1249177601683db10a629622ebc5771e19170e3fe87fb0856189a2d1c5a3005a0b9c1ed87c1063e1f244768a5514b60e0477845a3805a1772173c2e708b6168c5574471857641fc23845a3805a0016173800514ea472c54142e78b4600b400282e7190e0e6437a87c106760ebc3d286830b86175c4e9837f162a08148a780130d71170e1cc89b70665168e643800505ce297c40587af0f8233ac47645a19346170a173c2e70dce1ef41bd845b162a1c941028e8c891b0ed41dc819f1ca10e961cf8d8285cf00141ed87c1063e1e6c3d183990dea4da422d87c90e4a1ae4102834f018a28bc2c58817066500161ed831f0b4200142e78669000a0b9c40b85a10b9e0f6c1bd87bf0f761e6c76c841924720a0c22d8d950e4a1c8438e93271cfe3f32173c5a1000a173c1ed833b1452116c42987390e4a289c5128ee70d0a0b9c0c786f50d7240bc10e8b2685cf0cec58a82050d721bd48fa400586fa0f6c22d87c90a3200148e58f81184e2994367892b0bee2114419888510ce344c20c837f24722c5479d848c800b116c39283db0b4200145148a2510a60e9451340058f821f7c2d0833b0f4a168c32a841905ce001465a81ad27ed19561ed845b0e4a1b9c34186b9040a338432a837f0d9d19562d083db0d06116c39286e70d720814670831f069e008c3e485f70a3215cc1be88530dfa3db4419887510b619261bf80aa8b471e9422d872507b6298437386830d7232d410289c706fe33822d0c3db063e0cec1d087a50b42168c32486551daa2984341845b0e4a4e2c102834f1e262b8232ac5a323961f045d78c868c93168c1d087df146a19248e58a3a8c930f6c3e4845b0e4a2fd42fa891306fa0c7c19d83af146e1b9c34186b9040a33841a78a3b22ae1bf447e91791066087442d80a70c170dfc06c45a399fe16863e0833b075e45bc2d091cb145116863d283db144a38ec341845b0e4a1ae41028ce106f6256a1d0ca210b42205c2d183a110a229542eed1cb14b1168e51983db063e271474a8f270696277c1bd898a891b3a5c03dc07b02a50df61be80c509190fa69c5899886fb)))) (q (q (ReplayFast.packedGroup 6 0x4a411b89b50b4a26243458371063a21244c24231825200ec4c08243046e039c3d48231082637844c68429131108c609487fd1006201c84e8099890a267204bc03b13021a0c26d82e3130a039c04b8099176a2644246803b13021a0c26d82e3130a0c74094823701ce13944ca8231133a0dd407d89431319139625e8fc889b71c9426d448da75625f2242c231132904a64d481290ec62c92094c03b13021bc4094809b00ea01cc0388051009a02740278c650dba4ecc34593b50e4e1e421f4c6f704520d843cf8bc71f610df6024839d03ae250c82481b91d6d04a64c68129131200ec4c086f10f5226d420c87ad132a2ee44ce89a91ae6269458889b109ca26841be8d39130904a601d89810252104c4c68425084e10a400889b50de212ec65386de825304a43ce879b0f5226d44d48d73131a26644d2928109ee0fa4653871a88730fac973441b879a05760ae806e825304a467b43e980d601d4039807100a201340278f790ea24ecc4d884e5135104a604c809d0252267432987e10136027428c4129931a039c03a807300e20144026804f077a26c409483d507d61f1c4c28725063a0d2410283e927661ce44d443e98f360fa2094c98d135200ec4c083bd136213944d08d470f3a0f34094839d03ae117c9718311083635ec4cc901d15aa01bc008861b25a5106e2e8905701d641c2094c98501ce025c04c897d07b2049c094810501a626547d68990877b20546b642319c1a182467b40e787020e1c4c2897d131a1b8c01dc9a901ce26141de803b0f3e252c374823081cf263401d832f1312013c03a805100e6013403880e7276a106c4d88439083207c44da44398136027420084390faa1c942464439901226d46b989a8886312642c343bd88620e144d6837b12c500ee027807500a201cc026807101ce4ed41de820500764ecc33b8c51135110c61c1897c807710c401d89ac88630ef410283851d650ef61de8985086226b41c584390dd2252a21cc9a90716252c3418230886310c44d880e7017a2662218c04f00ea0144039804d00e2039c9da8431013602744d4826b0f1910c603a807300e2014402687250e5e1a0c78843bd877a26c420dc04f00ea0144039804d00e2039c9da809b013a26a43948790877b106c1de80c5012e0264094897d08720d841c9898c88370dec21c8360877b0ef44d88fff13190ef6073804f00ea0144039804d00e24ed41b383d510a626a20f9cd970f89039e04d80970836039c4d881f3131a12144d6857b0f3a1ea43d689b5132a0e1475982050aee096411b86df095a1a2c4cc84bb096e175c218858d13220ef479b86091339175e345914d06ce34c427b83d5131e1f1a2c6c0970132031406f812912f90ef61018299077915ee20d81f3131a12144d6868b0136025c2bb86dd046e0e1412c4577813602743b185198f1e26a2272c09b013a15ea242c7a5072a13947be87bd08e326744da87ed0c12171c4ca42318136027475982051a3a1ae20f9c0e71362026c03a807300e20144026809d009e26a40f9857b276507ce0f9841b0d161ae4009899883e72614124807500e601c4028804d009e081423893b3046207cc4d480e71362106c345809b013a1ce424289ad0f4a1462238c98d13522614124895308e2081420d868b0136027424289ad0f4a386471687250a331b743b1878c88e3081435a80e7136212144d687a50d1609244cc802d02062ac45e0818f1311039e20d80e713423ae47138205131a204c4d68471130a12161c58eb288e326640b5d38d2495039e0b580e7135905ae1c289a90d2a092404d809d0f2205ac392847081cf2634073899888371214376841a89df12642c644858dd209240b584851f62136c39288fd133112162428ac489b7026c04e848d8f2226a2242c04f00a201c40398075009a1ba49d98249013602743d289ad070a26a43c8816b0e4a1ce44d884718fb610e6200898c8863026406280ed127225f220dc38513590ee676f8e46852b1f943f181a702ca25744cc8a9482cb184452141539ede0c22081c15311fa02cc0818a1b015628147d887c101fe1a2c6a482950ef600441dc8bab02ca087c10186d70f410f6e3c58b17176d0ee605987c101fe054c6a482950ef6004430f87190bc90a560a98d490d1602cc0818a1b015628143e080ff11fa1c6c38e84f7206e0f6c0b29089052a0ee20b2c16524890f6e73b83bd975640a21dcc06f1f36030c9e643998d0a1fda1abcfb104f1054e00980b30f8203fc0a9835722d617ac2f38aef09ee13fc38987110c0a187c30c82cf1f6200441cc8e1b177a021a1cccfb1059e42041c98fa286af040c0a980b300261f0407f83570ec22eac03584f70bca149487f8ac323de181495a90810726075c05643578206054c05987c101fe01a416782c507fa0e641c8839313a60d5c1dc8cd721790ee60da8c2121790d5e4f68a1b064a46c487f835709fe1c443d08165040608dc3d68cda87330b2c1fe8ec721fe073c5c641538206286c0558a04820702cc3e081030f3e0cdc27f85e50bd60f2407f88231a89040e08181530d221a4c388834f81ea17aa0a9c1030e4a054c15084251a5e0f2a0a9c7c10166054c1a7928115a213dc2f580ff1a8a03d21a7c153084e422427e834f0e460ef41e38ff0869f13f408190870bda40cc1a780f482a702cc3e082a302a6) (q (ReplayFast.packedGroup 6 0xe640a80388343176c81b809d01ce191401b803d0726040c9c78a5f148600cc01d8d0d14662da45c489df14ba296452a8c4724aa054439c8cef11762ffc0afc5591ec5040e5218a5f14662da45c48a0d006600ec68683251fe62974677844114b1039e2ed81d702be358c81b892923e6191401b803d0342039c00885610cd5039e81b819501ce0cbc09040e7806600ec0818a191436282c48589d7141228540a88b89188e20d454a88bf0ab249540734103807600cc1c9832502062d547f984190b4a08c454e4103807600cc1928937151229040818a5119262a0c8a08a7d119230947b087c50f8e399c33f81851cb106862ed81d702be358c81b8929006e0e4c046904900860e4c0eb85db1ac640dc0d091f30c8a00f40df8a891482040c5288c93143629f45b08325085e137426a8c2514ea19d449841bf807600cc1c9903703420b5419d81bf044a0c945aa85a508322a741ae823181f62df40068147108601fc44e80e910ce22143cc806f03da0aac3808177876a0eec0bb8f14844b00ec01982d51432282c4eb8a09142a34345c48c47106a22fc2ac82250fca35cc3b18a130d1608c422f91150e4a1f143e38791030a0c1c964423186060bb43ad422588261f84705845e837f36bc0df87e682bf1ebc302861b0c3e00440af802f16222a246d78a1907d610941508d5682bf0e4c30d861f0022176c0eb9049008618148f98037007a057c6d787e30fce1d8c0df83d5206e0fac3e38af523ae1ba469841bf8826068422f8a0b13ae28241818c5f06de09620d0c4251aae0bb422f415f807600cc3e083930c0a47cc2ed81d7007a27b4520810314a22a0c8a08a7d1e6e317c3e387c5095a03ec0838185028e0bec0628a75044a1ba424488f11f12345406f413f987e3dda04ec09d1f49039e7b28ab88073100401e839303ae04fa01bc385007a00dc19789d70072278407385d50b92276c4ee8b5b02be27ac0f88bb913d9057e7d8846b065e275c18d8903007617c42be8fe91ed21f143e48517057a3872073c03d006e00e44f08e43007a0cbc4eb8bb91b5e27743028d3a80733ec4197803d0726075c2ed8039206e0ffc1ac814715864fa44ef40398072039a09fc7d5023711a41658f58813b3ec407684ee80733ec4197831b007a47cc49489eb013a00e403584f31f5d027604e89e28073126c01c409d93b6176c34a8cf316b6046c7f440398f3e1ba435b8013126100de01e8393006e00e44f1813f13d60d8464d82052542027209fc039168e00f44f1811b190a279a08dc0330076278c4ef802d13da1f044ed89030bf617e42f889e1023627745ad89e7065a1f1c5c48db902a220d454a88bf20c62ae2073c03d13bd02764f28c5313cd00e601b839306c20d8c111822b01be40ec24d86870dd212dc5f184df027e138a01bc037206e00f420089eb07aa12943e38725137100de01e840113d60f544f1832d0f8d00d65b992008067057c4b88951006608c41c28387128a00f44a04033807200cc11a8034806700ec04e803912b2333c3028235097a06844ba803312c200dc477895d005a18ac4bc87c50f8e1f8c3f38ccb0bea1d8c3f8894516c6320420c9008807300cc0738960806702747b98033006b25940d089750e7225b2019c039128a2d8c4a4809d00662d1c4a04033807225144b28033006e095c1088205013a2d8c4a485cd0c8a254408e804b006a256425e8b2b199e368c31290371c962f941b34035807606844ba809d0ae600cc01a88ef1ce2049c092879302f625ac3e24039813a17340d0897512a200cc01a80390de225b413f89650e72178c4a4803d0722250472982b312b2167c09381250c0a06fc0628d630aa10ace04e85cd097a3e3c745427f9dda0272118c9490bc6057c1c08970834308c44b081a101ce08d604e8f5712b108c64a8809d046a25720d0c15f12e208c40d08385128906860af897103420e044a441a1813a254420081a0846308c42f18948846300cc01a8231128209fc062812484ff254401b803506ea0ddc18d832508262f347ff894d200a0e44416423192a2100404e8037006a3e9418d8374813b25440af89710462250404e8945056625e401b8033006a0e1c63585e306ea04944a689490636031421c423192aa02744a2810f175902760af8971070a00cc01b8257056625e401a8c6b17e20dd44a4831b040a25344a883eb006600d41b38f7b0139043e37884bd0b92043a0afc15f12c208c4073895882bf1bb43d2815f16b225420afc23102bd039e01a80390b3e1824073423192a204a63768f3919cd0276062809c81cf0acc4bc409d824a250204dc3272735026601d8c5f020e2e243f3837906da2f6204bcfbb13f101d6151829b02c6056427a806e80e702340d9407188aa09fc14082411e35014690b862f010a2d0c089404f8bf237c2026c03b00421944023403b99ee1f7c01d8981009a26b437787a5009e261459d8471009a26b401d8981009e24744c2404f99ee1f7c01d8981009a26b437787a5131a0e7c0278b5908e23642027c04f136201344d6899907820b9c4c4404f8076260402689ad0dde1e9402789051319013e01d8981009a26b41cf898c809b26a4027805100e201cc03a804d012e4ecc04d809d164a1e443b187270e7226944d88231131a039c3d68b110131039e4da80e70fc22c443f640e781ce) (ReplayFast.packedGroup 6 0x159402f84b50b523ec4360816f037e04ec06f84e91f1212aa0dfcfb106d2087c784405f8b9216cc099805e8343399421586350b922d1c01e839308be0c3c2b2806f01d2051c1b485a909be05ac7c4849b016105ae631822e827f1eac2e48b47007a0e4c65084c9174216c425c92bf00223e2421584ab0aca13a4099845f061e33f4401412b8236004c01b839302d6074403781a1027e1eac0e8806f072618d4732830f085611843f98565097a0c3c1c981d10b9204ac2d982c1059e08ac10f80fb0266325418092bf09c22a7c11b848915260dd4192911e8343073408d8039002617241c987af01fe206409f86050c7e1f9c25c841302560b1c230413f897a04fa095c36919ea04ac2d9416b8072004c2e483930f5e05ac25c84d10296053408880e9002201bc187845f08d210ac40c416b8072004c2e4803d0fb20e4c302816b1cca10ac231845f0fe60c3c821806f01d242140c9416b8f5e03fc40c86cd0fcd02c606f92bf028d02be01d8033064a2a746d7841916aa3fcc1ae853b1bfe01fc05880af110a1e6468983bb055e1c0209fc5c91a7616bc09583628237004c08d8103024317243ec411b802618ac302802d00721ebc40c8b470726040c08d83eb065e0baa08dc7af005a03fc7e48b84820712f400940398072004c2e4803d07261ebc08d8bcd020634ea08dc0130802172401e83930f5e03a40818d3b06c2407c3ed811f0bca0b3c9a941038f82047c0174039802607c401b803100721004009803d07262f341b0812b0206024425c89831856153c1ad8ebc820700e41c98bcd0256073400981f10b9218fc4234039807241ca067c0912226369a01cc393007a004c0f884010b92047c01c879f0f3a0cbc7d88d3b096a16cc088863f1b8e444c292849b08be0b2c3ae4039807a0e4c08f801303e210045e6836101d20b3c4cd903b0206322c2928523007212f40678ebc820707e406f8687045d033e67e82ff08bd00e62e48091097230ac26f84e1025a260c2a78039045e07e475e403984461aac6e380de806317243cf831b0f3a3ec469d84b50b6603ec08883750c7e08dc8d34013802607c40098b47006200b452c8039019d038e17688d2819f00b452e8a43005a23b419d8a330f921f14464813e807300ec4768b87064a2c1452e87c51ec20f7c39f80cf14662da401c40cf8076245c518803980b622a41124031807a0e4c0eb85db101e00c481b8563163900c67ac80e30236118c8cb86270cd9004e5a3803b0066033c01c8037007a0e4c08e80310206004c09091fd259e34340b58ff31cce068451a8a3f107a182441285f70bea1dbc16f868124bd068601d80331fe634346128b890ace2da433f8835192e22c412b882a82d74b3c8fe879716e2068451a816b14d106863cb860916ea0db42cd416b807600cc19483270f2e343408e833b16d217ec0b5841f06da33bc54a859d10aa035c444414f86520c9c3ca843d0e1504860d081bf064a08c41ea83eb0f922862009c01307aa40dc1f584f7024206843e48df9037d04868ed8325083236bc1db8605029e17a2009c013146228d40d0860917721f9c8ed8413065e04849ba82e5079a2b4407a8977092e257a009c23104b203141b18369065e0cc47d8852b002636b212cd1fd171234345b485670b02122428a825906360c948ed8121056609fc374805d198d0ace16a841f06f200443f2860509fa1d8c5818ad084ff00ec0198329064e325c54a809b1112123c9f24259807600cc5c48d0d16d2159c7f98c25041633bc41a8a95113e22c424a8ec104af041c67c423582f614b2118cadf037f00cc01d835d1fe606fc5228a69123e2e2462387c90f8a495486741bf807600cc7f9835d1d3233bc64b8a95113e217c0df891713ba293c61c82250ad63aec0858d98844b15f47f4820b0a2e12520dfc03b00663fcc1ae8e9919de227c6128dab0ace2da462c860908e633a404c8494834328c451a8a3f1a1a18240734103807a040c08fc40125423cb464d41038066033c01c840100620e4c0818a491472249c9998a631772159c084860914260cbc5e680e9203e02645364103807600cc01e8037019e00e42008031023a047c08187db0e4a05ac20f842103421d940df8a3513c229145c483db0f1222ec2888558837f1d947fd41a1949629948768a3b171217bc2f98bdc82d735cc87a411f807600cc3c987971952442c1ae8ff3107a3ef43b28d731c7e28c441a8413220e15a445c8d5705063022081c039019e00c401e8393020603145e6831b065e1e648eb867721e61ba460841038afe2bec51d883d146100c63d7803d1926040c08f803114f9047e2008393007e34945e68369065e0cc47d8816b1b5a14aa01fc03f023d00c62008a41007a0e4c3d7835b034200fc3ed8a75006218a43aa8c1120750686200803d0726349456f8bcd1d3630443748a7482071ebc07f40e780660de466587f4819f00e401e81a107fa033c04ec5d50139033e1fe8393170e37bc07382bf058e0da406780c511da040a0d0c039007a37bc07383eb065e0c5421293d881cf37941c980e7080237bc1978f7b179a03a452f87db13361f9c416929a820715fc51940e78f5e206407f8daf0fce104c23083eb141900e601b803d03ae039c01c81a100da158c5b086050bbe0c548f9839302060fac22f84131c0904fe01d8b69027d))) (q (q (ReplayFast.packedGroup 6 0x4e12017c4cb02ce05043e080bd005e179a0a0c4cb005a4f140a08167032a30045168a2f0fc6289c4f88a23121e04320a0c1670282179a15fca79070227f20a0c4cb084e38dc02e801b02ce06bc467817f09e6163c2c384111ffa475403482bf20de050422f44ef8e620f7a265d41500bb059c2f3805d066e06ec0dc84cb119d017619b808f1fda06ec467850300d6059c54b90c11a56163c2c384ef07aa01740b38e3716d61982277c5d519c9137e58d8a7880bb059c04784df00ba0cdc28b83d30f36179c46781b90996140c54b851f03ea4e2a265c167079a3e6427b881b099601ba02ec4ef00ba23f2277c4a10d0e006c26f8167011a4e1419784ef0822179a277d3c70dd613ba208c01b011a0a9c467858f1fb613cc7ea81911ffa104228bcd5511ea2a5a282c4a111ea4302277d21b0d7a0b4479744df82ce2b4a26ec3810691136e1f88a2a89ab1cdc39a811a89a323ac87e44c99bce4c5c4f444b59db20252255c16b027d125e69181fc891b055408d44859c7e2922142c13b0235026e142806e806700cc04d40998066026201dc03b1bf5019601d803300c911ce01d8f8a88e300ec47d400d806600ec0064459807600cc5ef4455806600ec4cb444180762c1a0e1c033038510f6019803b1d5910e601d80331611100e019803b1f850ffe019803b0b110ff601d8a8c87bf00ec5fb43db807600cc6e642178076085a1ddc033007639621dbc03300763aa21b7c03b08810db60198c2286d300ec55b4045807601121adc03321690d6601d80332575003e01d800e86ab00ec804432d8076371218ac0330ab50c3e01d803310610c0601d803308050bee01d803321910bbe0198fd685db00cc01d909a85bf00cc01d82de85d700ec7bb42e7806600ec47c41ef806607ba165c03b1ee90b1e0198eba858300cc71e42bd8076395a159c0331d8109fe019803b1d3d09de01d80331d550966019803b0f99095e01d8f0c846300cc01d8efa844b00cc34041f980663cca0dfc0331e490686019803b1bfd0026019800882df00cc413416b806620aa0aac0331565051e019803b152904fe019803b192d04ee01d803319dd04e6019803b106904ce019803b108501fe019803b00fd04c601d8832825b00ec422405b8076016a095c03b1081048601d8ab8823700ec5ff410d807600cc41f41039446345c50f40d1a34201ba03cc3eb199900fe4608e1a806f18e401b91c3074d00de39185470c7e3c2c0468c76806300c43d684bd005a188c73286371ff21e0c6fb8037238600fc476810d0e3a1c94651403f806200dc31b801316562f94736403780623994009878311ae012c3d684bd027218dc6fb842b1ff2188c016879f0d1a1a2c9e0810d0b762d5c0438fb908b2114436286b306cd00c60098031006e333c25e8d5b01b642b41aa842b0de211148528c430b4d00de0188ccf0f5a12f400980370dd21854341803f07220fa45a283591db500fe3c186830dd21b846b48c1118561b2c35d84a5229a4a1c0f89396806f00c40168a9b199e07c408640319536004c3d684bd00622e847d8803f072216dc04281151c962f3403085e70f5e00dc07f40618de21a2c0304037810a367c01b403f807e0d1a028c7ad1ae22e7201fc7ad00622e847d88a9b199e004c0428e4b007e1a2c341811b00a23ffc8a6827725a6478a028c7ad00622e847d88013010a392c01f86830236333c08a868b0cea2a6c102822f00da014403c827680a31eb40188ba100da004c07d8a9b0f5e1794988894700a21a8406892470e4e040c509411b87d60f444168366807f00c43d68ba11a8500c600984bd0f5a16dc0428505153e004c3d78a9b0062185425e87ad0b6e03ec01f894700a200dc0688d81153a284c914940881a3475c3f080d102072d546358dd1046e419a068ca131ae6285201bd03d006d01460aa867714f900fe01884bd0f5a02343458b950dca1bc431e82468063004c25e87ad011a023c3c2868b006218f402840318f5a12f428285b7011a023c3c2868b1536333c01890370f4245c424b84f50db100c600987af0ec60214046808f0f0a2a7c01b803080730e441f4403181fe00fc0184037953a2832018c0d113a5004e00985c9006212f401a86230fb100d600980310b9231e41c98037007a00e481b83eb0ac6488c67987ad097a37dc52f90d702061e7c01a41038f5a02c649d8a0c8073004c01885c919e61eb425e8c79006e21b430286210022297c86b80fb00721e7c18d87e30ec632c437240398026172425e90d7072600f401881d70f5a0d8c5b987e30ec61b9409c90a505dd00c65a38039023604c40098393016200c425a812080630e4c0588cf506d200c400985c90b6604b408181219f620d82081c49709c2146c69040b1806201b4009803d0162139411740b180260e4c3d68d9c80bf044442340318236004c2e483930256017c08181210062073431f8ddf026604ec96085b2806304840818013023604ac02f85c9072600c40a385b301d21e7467a806f058e0b0410f845f016206ec0b6813f0c7d00c609081030026046c095805f168e172401e8393022218fc6ef8541025a137c1b4803100de05ac0c98f8909364772018c39306d2046c009803700d20b1c1608c9508be00c409fc3d12225048608181210025017e2e48b4707261eac09f86351cca18dc0d081d100de) (ReplayFast.packedGroup 6 0x39e62280e681db1a0c58680ed2061150e76b8769028d14ee7d882f0871b14ec2a142eb8d161ea42d041bf999619343e287c9037e144c175420b923628cc2fc812083cb2ce43c4419d8bf617e42c0834d06961a6c0f383e1033a04aa0aaca331966022c52d8a3301a6246c2c0820b01a615fc2fd85f9071a1bf409588a3023616f41a58f3b03ca05522dec0d3071a15fc2fc8581067a1e6434d849484b7359c09d40218042009412d455b8e8232043e340a3814627da282c9c5141a0e1c7668419064a199400640df81be42c2267c79d0b850f0618e8f3c862b01fc445420b863a082a148c38d0f8e209414883e10ee21dbc3b28315002b17d400a426b8b9e1e9499385051dce355407a41fd93fa034c4e540f781ee4afa002c573000a202c2ec81fd099e27c42b98005101617640fe826b099e2cb45a887a507824cf44df831f01a640bc1a544cf99fe00121e0cb51031e02ca0fec7a5169207f2002c623000909ae2b983a681f3218c0a340058ae602cc00281fd074e1982002c26b0ae602cc04583c101e61a2c5a880f9000a36ba135c7a5268e1f0426785f104d6207472093711df909ae3d293470df2133c059826b073e171c00285730f821a0c1f4912b0ab616f21f4c3e9193a129481b45bd921227d22adc55b01a624244e1455b8be2156c62089c28ab717c45fc89170f92332c1f083790385133e04587c1005a06b401680b30ae60f040029266896b34140a243a78782022a0a2c623028a0e9c0d6c129099d05161d381ad0c46460c87d8531028911fe0b183cc877f3c04177438386f2051a17ac23b06e106b617a8623070616f41df86ef035a3a741298b2b016e162a1dfc3bf145902063d28081199e31cc376940a877f0e0c17a804b19fe02021c1c383074f33fc51643a58aee021a1c1c38313d6340451643838c4643ec52782f513a22a243d287af074a1d8c265868b01160e0c0828b55143200bc5e084ff0da62a6439143a58c461f8c54443318ab2016c45f42f58dda1e9465a8a2c84d71e941d284b483330bd41d340c19a9a118a04ac68708fe1ada03dc33120b900163e0807b033203043118de5000a025c04a87a50dce507434183c11d1e4e449cb8fae800b06643118de5078200145a840c1818219220ccc62301663b64060c07b04d643ca03dc1030c0a0efc059855b0c0a040c1df8de507822d4405980c100f6025a060c60502060efc6f28c211f620664060455b8fbe37943d286050d161e842ad8c211f61156e081855b1a0219867498b508ab71f7c6f287a50c0a40cc14d868b178213fc2ad8823243109ae3ef8de50cc209ac302924e81831814340802d020603cc06046818d16308469b466990fe051a246c0cd01aa1232330ca631492194630486498166188e016808a819710b40654521872650b2245d2fb1622368487c832f1c021d2c55287511baa03bc13c844506a620b481c448184660d421c4c5bf0aa24bec5888da121f216fc240838914191206240838b25423c145a04481a5f62c447b3438b81d606a21c4d1d124124a8427b8b40854b333c3d684bd0c5e36320abc40102ae1f6a004c79506420c8c351800909150a7e1c58caa83530e74290414b835206c40a5429d9bbe120431d81af0295022e510829d053e29744028e010116277c1528a55053a0a7c52e81f11dd627da14fca59053a202c1528a550f821ce414f8623053a2884406808b13be0a9452a87a51c0e271432489f7071225bc5a88777186d19262e98cd48c47288452c82a514aa1ce414e880b14a625fc14e862313ee33543d78cea8c47295c3118a58853b0a745298cff1441188e1528a55011639844ef43a18bee0a1214eca210166022c311871f0c4627dc1528a5507422974045829d1466277c3d28cc912ce1bb422284510c9244b452b46498d16357470f463d8f4a37aa311c29d14660e544b346218ed6051a1d0c29d14661e943d78a2110260e845a8862119d62e2a310c64501163d9a14ec29d0c424cd4510462181660a74045871f14420e863d78620853b0a9452a85730c8a297447689ae8117288448a829d011623fc476408b811628cc14eca21073e1e943d78ceb1a51022e045829d1389022e1d089f70c4629740458a208c470a9462b43a197f2290c5a5839f14410a963d282a51442204c40b8ed9146623b41d08623073e351c4fb8f1316963b8231ac11b02a204ea314c45d06d1188e1528a211db2203404a43a194420e841ca8d87054a288440b8ed9101a02cc6f280c10de600e411490370fc635fc13543a196a20a9451088131db229741d089f6854b0a9451045a18fa2168449242a58c461e9476c8eb51c8228cc4e28a431cea18145cb8e0317ae10b415246238f4a2d7c25a4621a742296a305cd7314ad17a636c83368bc70cbc7f345df8122023431d45d799ca163a2d9c3831d9916be5a08fce8b4f22840a3459f8c0a17a46f2458d915e04fa2c4c05b115115f6459811a8af71a145b2457786622b922b5c7ad0d851596043858a8ab71de43914551a3a22a922a0d197251114ee25083368a5b225c0a340a189820282076c0ed072e08a41b2452b827638d228cc1b917c9145e4fb90391419137e7b7878a82ff03d40bf44cb84d6137a06fc6870d12037a208c20f07c231f20a0c21b068901760c28256805f02340b3805d0036132c017832f15a6)) (q (ReplayFast.packedGroup 6 0x2b407c8a5d0066028c506856105e102b605681dd14be05d452c40ad8116296c0ee8a5f01f22974209803313ee191448d8445089629640518a0d0dfa1f946b987e716fa40f43b6868b063a0d746058371027e051c00680fb046e363c08385950f3207b4159884f08d602b465e80c5049a0d34519820501ca03820bac08b14b6104c01989f70c8a1f943f3876d0c0a0c741ae8c0b001a363c0eb866e81f303e40ee8a5f02ea24a2158c06b0fba2a943054175902a104c21f8b530cdd03e60ee8a5f0826022c52d803313ee0ac418e82f1141a24a41ea8a590696344c1ae8ab516fa302c0ba80f91e290dde29187dc85e3109436842b1902a157c5a087d683bb10a4216842b141a00440ee85610856189c40790150cdd077601989f70b4629720d2ca55060629643c887250e721f7452e415f81462832080c101148500ce0198a58820327145cc8abe819f104c214900e806712ec154833b0562297c1788a0d099e033c3458413084a109c3f38011006634340d284e28067191425d82b114be0cec17884cf019e104c5068425084e00440198a33020227140eb83930fce18143f2876307d60cbc0a8891b001a164c2b39255049a1d043e287c7056a0ae43c881dd0aa62954335938f0d9234c42788f0e82030aa44648b7d02a2246c080800d027601fc56581050ace495445d887b064e0ddc126823d0e82057a080c68b1a1a0404271ca4306ee1eb47e240338562297c25d82f1019e104c3f38605141a109421380110c8a1aa44e280331a1a16e4521403385522df40a8891b001a04fc56581050f2a1e5c019859d08da01dc6468a5485e312ec1588a5f0552191448d83af08320c945aa84a716fa0d7407d839303ae2f242408a32819f0ac452f84bb02a20cec3228a0d05e21eb45218b6f1a1a04ec44688bb019e1f143e3818507ca016483140cf89760ac452f8a4316de0544686813b12361ce43a0873f14aa046c6a39255019e28ca178ca0d067612ec1588a5f099e1a2c1f58d5d065e0bc2267c91b14ae40f4394885317d647ac3c48185056a14441aa43e998320c3a1adc7a9101e238c801835b0b850ac61588a550f521a0c3d087a9101e133c471900306b71e04008432b87220fa2158c4bb06761914158865514ad0ac648d8853182e19dc6248cd3030a0ae492e825702360ac41aa848f06560d6a26cc1f114bd11be39386770eca503c60b94090e0a35cc62a88cb0a1e11bc27682e1112e07ba25dd2b314b9129e506808b14b614141928ff289032ad4205c13b06dd0aa604582a914b50f461028e630b1d0ce60458a5b070227da06fc22901be1fba18bcb2f064e0dc2166c73917d631246d886770ed2145408d88751166401c38481e305190ac639c891b17d619dc92e87990aea0172148c78b18960da20eec5fb0ae63c5c0ee808b14b6290c02787391236430c3e3829105530e041c389f7138a004c51042918cf61e54139828504c20ad43c8878b16f214aa142c7950cf209841dd42739dae2c5a137d2f514b909860848373034e317a06bc5810816035a126cb71188e0a120cec31d1fe61e647ae905f06ea0dcc0ce89c3188e16741658c5e833b0c740698cb30afe0494126819c831b01dc5208a5f04c2324c0c642618dd21a0c3d68615097a1b8417e862b25b616da0c6c9d314a2041450280d301662a1c11993e107824d9429b859d034e04fc4578c2d0961050e1ce80dd0285039619a918080ef063437486831736033c03b80e51ef106363748683173601dc2538b0f0e1a09ba072c31701c901de0678317094e327437486831dda17542e98bd5040a23c45cd87251dde03141ec818d04c23b1419b813500ee0f341ea87c7150a120450140778dd21a0c77685d3094e033c64e88f11dde0c5c1308ec5026a06349e586951ee615c403b8f570baa0f642cf8c4c84c3063437486831dda175425380cf193a23c477783d9062e2f5425b8b0f20de12ec13782b104c2342c2a483cf154e0bfa0c6c18d019e129c64e83170dd21a0c5cd88f11dde0ce477685d507b2174c7b98f5717aa081439287a10f52406c1378ec5279604d42f5859f0522362c166426f819e1ba42538bd5096e12ec13086de831b033c2538c9d062e3bbc19c86e90d063bb42ea84a7019e32745cd88f11dde0f6418b85d31ee63d5c5ea82050e4a1e843d4818d279604d42f5859f0551063606786e90d062e6c2538eef062e3bb42e98f7317aa4e5c1588ec5031a1f5c25d881f04e609bc22f42a985220b3415485c6859b36bc54442b183223bba116c60509b23792067c6e90d063bb42ea804b094e2f545cd84bb045a266c2c78ec503ee320c37486831eae3bb42e98b9b045a266c253858f01de13243a587550baa012c25d8f7317aa081406789f1103e36ec5c98ad6819f03bc1d58ec503ee254c0c682cd07b20f44067912f0a06167c8eb422d8dd21a0c253822d056248ec5b244bb9ee6129c374868317360524587853d26bd0ac637484a717aa088c3418b9b272e163c9e58b0f010d08b637486831dda175402584a711e22f545cd822d1c5e254c00d81f705624e5c2eb42b18dd21a0c7b984a717360ac427186df09763c2a271c7790f424d7c36a84e28523285c50d89ef1432284c50589bd141e242c14845c78f8e0f541e58d8a862f1a2418b45bd843a1bac61945a18b0e162c2518ec500dd) (ReplayFast.packedGroup 6 0x22c52d8a59067629740b2803114bd059637d8e3f099d057e6aa8a0c802f357440d81b50316005a0aec15d0eee1a4c56385ff03fe18742c2415d8d261bec00d803314be0574209815f14ba1f9c6f287ad1782045c506415f94be1a4c00d815f02ea290c3d68bc102c905d60198a5314be4d040ae415f811605d452d415d94be022c52d815d14ba057c0bac387070a0e0451089c513be27dc200821b0a41057e52f815d14ba022c019815f02cb28340b2803314a61a4c5dc85a5148608dc3d68d710b0a1e820b2cf5114bd057e19a82a32562401440f415d8066294c37d891b022e28346ee8d5d26ea2cf43b183d50c1a1f9452c87c70f92107c39f87410741045e1928419055200cc529891b1b5e183c3068ff3087a0c0207cca5514ae19dc0198a53123629745e787c707aa332c1e58cd305060a9c2fa87090556046c45984ed08f611d42cc40e58d1e29543d48ddd14ae2f3c33b8e7913be090437886dc8177295452b8d971b6100ce0198a20814715a40b540758862168202fc4310ac900ce02f8a5f00ea00cc3028bbe80bf00cc03a87830c4d00ce019835b14bd00ce52c80750ec600cc4fb891b01f2297405187410e7e045c5d381210fca01d43b180f914ba2964051872914ae039405d8779083e1dec0088195028e1f8c0b285c50ec61de4008841f00be0a520aac06d00d61744838411781ca03e452e80a3017600cc52c873914aa1ca452b8685022e1cfc3a08645123605542b985d104ae3b9c0b9815d00da41c20aed25b0c8505565198a5900ea1d8c07c8a5d0fca246c05187410e7e17ec090841f15360a5205dc08b14b600cc4fb8a5905521ca452b873914aa1a1408b873f0e82191448d89c501760f547fe87c902ba28cc4bd879702a905762b984a904ae1af410289208177022c52d803313ee01d452c82a90e52295c39c8a55022e057439f87411236271405d8a331d2a055482f85691aa6016c3e188a9092a160a05dc033017627da0aec77905e102ee3428d5d017605742508643066e0a6c20d415d8d7a163c10280c507b22e0c1a640bb80d612a42c7906f07b202ec1e6411782be296207cd2ab01cb1c940518a5d14b201d43b1803313ee03940ea8aa51336295c52a8e6118aa35cc488878b1832069c16d831502a5039639280a314ba205452c80750ec60792056c4131ae5028e52c80750ec600cc4fb87c50dfa1f1c1f18174812b0c747f9407594b201d452e83bd012a00cc19c40958146295c03a8a5d006627dc04a89df25ea398452a4095815a02543ff8a5e812b0394322809481cb00cc4fb8a0d063e028c03a8a5d102a02b407c80e502ba045c1ea84190561057603a826e822f295c52a86770e4e305c1a586a109120d647a78a3281cb01d452e80ad01f2205401989f714be36dc3e98929062214941ea834b08ce3d3c0eb8e94814701d45888a5c812b0dec1ce84a680eb00cc4fb8117012a297c0518a0d01ca1bf403a40e5855205cc1f187c90f8e417c0c187250e7228cc1a88a55071a081434288f70d7a1fac72e4095822e02b401989f7101e36dc2ee93d10b46283203ac11701ca02b401989f7014628346ee819f0e4a1ce452a86850e361c7415081a503ba1f241ea8075079a0cdc04a84fb1526004435e81cf243609d4138845e80eb0a8414d8075002213c4671815c83bb246c39f81210c8a1f0c12b8151006627dc0a385290ed6004414a88c7130e17144e241a58116359c52d419f8116296c01989f70f8a05d43b5876d033e17e42888a331ace01fc4458f07015201dc52a419f8116296c01989f71236096c08d417592361f8c3f28d5109be067a08bc03313ee246c52b8729022e40f437e885317d635cc62a83e302ea0b846a8819f824207bc3c441758e0a1c1c33e850b0a6a15f42764117815a05d452f40e58aa6039452e819f14be0b4c01989f701ca29740518a0d03ba198c37e865d015a06943e383d507c6045c34581590552246c037820112ae0a6c0478fb316660f2c54d85870e9e0c6c5218a33170e29546128c47195a0a120acc52315d1045e2a9803313ee039452e819f14be02b40518a0d03ba198c0d2879106061e243b6876b0f8e0f8c1ea87c50d16377437e86670cba01ac0348117012214f429f871b12e6022c52d90af1ace1e740a383cd04f6082a08bc45f0d16377408b801127a224b4150806127760f2c78586e90771045e0ca8159028e0f340c981bd04161e740978ccf022d0776072819f14be29742a981dd05a7295c81e8d0283bb039452e803301462834056868b034a1f1c1ea81dd03aa073c100855f0a46066a100c06f12ae0a6c29e850102da0f3a0eec0e514ba1f1c1ea8553015a38520d2c68b0e4a1ce438d8a550a7a3ecc4dc419f815a05d6407884c81cb02b440a80e525ea200458886570cbe3614494896905a5039601989f70116296c1c080ad0c8a297c0cf80e502ea0fc42534175902a154c1bb846503aa01bc3ee87530eae295c81e940f14a903962a9881501ca2f4c0d240e58aa605d41888b41089a03920cfc55302ea205405681d7073a119c07c846306220c4c291851b07e228341008e3f14ad05d6019808b102a02b438f83f125ea069490840f9902a2d0449f846103aa067a072c8150aa602b4036855f0a46146c1bb801107e2073c1008467207a382a056c08b14b600cc4fb838114b2))))) (q (q (q (ReplayFast.packedGroup 6 0x14431f854f002e02443d68ff480a3005c73287830c2a00dc52e803113ee02ac52a80171cca10ac16a87ad006600dc52e803113ee294c48d8a0d14b21ce4227805114ae02ec896891105221d9c16640518d160a844968bc110464eec0b6851f23a9005e3028033006e297401889f7148618e42ef8f830c761ea4294854b0a8e02ac506842914b2005c072805100c2297405d80f9091217a200bc54b006e297434190af234e005c6a791d914ad01464ef8429006e297401889f714aa0394896824701b6295a01bc0510196290c0b18a5f016200dc06780e31b5e283437581af0376023c34181630f5a0fc46958337098224d4a018eb904ba097c22f40e380a200dc06781af0376032c5218163011600c40198f67141a0fc47ed8d2b01c60cdc1d584c11f91033e02880cb1486058c3d680330c7e130c6fb403794b2295402880cb1486058c3d6803113ee00cc06789df1cc2295c34581170c7e130c2a78037234d045e01880cf011601440658a4302c6297c38f83f1084e06bc0dc8fdb01c62e941d540cf80a2032c521816314be02c40458a5b006227dc0bd8763207a1a2c18e83811b5e28341f880cf0332023c0d78165022d06663d6806082f7032c521805102c6297c05887e282cb13043d686e5186a09b413441639ff23992065c051016200cc2c9863910121ea40b184130ffa249452c87631f06295c0b2817b14aa19c4393878b13be00c44fb808b14b60e0418182d9019604020bdc0510066164c8bb863882cb00cc02885930c7220240b18413124a295c52c803102ca27da0b1c08b14b600c44fb803300a2164c31c8381063a1ea448d8c0b06e20424083823702c608ec11c817b085a18ec29491a7028e19d4589816e82f7058c01889f7006601442c986391012249452c8a5702cb39848bb8a5482c700cc02885930c7200c44fb808b14b6294c1c08c0b1732041c084831d06e21ea4404891b13be0e740b187fd124a3e0c52b81cd0aba0f541f881eb141a0a241ff41638066164c31c808b14b600c44fb8381063a0dc411b842d212618ea028c03113ee022c52d8381063a02c40b18a5f17b60144521803314a634346d78a0d07e21f0448d8a5918aa295c0b2857300ee29540bd87db25421c940b9819903f2194c3c4876b028e089422c856f189d066602c82150c060d3435083bf118505ee1c0831d17b634346d5864f0aae15540a3813b114205ec0fc8441042a2f2a0bdcaf902f60d2a0b2c0b102c6297c62a8a5700a2290c6868daf141a0fc448d8a33170e02640b2415d83f200ec329405182c6297c0588daf141a014472740e381c6117a058c0b102b905d6724817682bb00cc30281631bca333c302803302c6379452f815d14ae28cc01889f70066294c306860f12360c747f98147027e217c0ba87930cfe19f4810827f02de033460382b9069505d644b803113ee0c74519803314a6183430786090c0a246c44d87990ad20b1c0ba811d02160dcc5f887e1208d05d651987ad006227dc4e28fc1196603ec0f08bf082c720247fc87a9172e3fba0aec605006605746f288090fa1057630287ad02ba202466c415d8f5a1a2c3028a5f00a228340a7c4bd127501461f8808b14b600c44fb831d0702033c02884c30982045a028c3810f5a1a2c2db80fb17e208dc37286e100a206c41e683cf0e323c0c2f441179aba0cdc1e683cb02c60a8467d40cf8f5a1a2c20982f11abe35c2058c0310671027e1f5832f06ce0d8c1c8822e806329640588a5d029e295c019809f11da00c452f8175022e32143d68a0d194a2952018c08b14b60aa40a78a570062057411b80cf1ab61814009810082bb022c52d809f00622e1c521814f14ae036c256801318f500c6045803114b5027e0458a5b033200c40a78a5702ba2b1c1978fb106361ea43bb868b055200cc0e7809f01b61b6c27a8237206e033c1ba8d5b1732177c29082631885073e3bb868b090612fc39189571b920bdc2ef8cbe8333053c52b868b016229740198a5314be05447de8b3d022e04e450688b10d5221244e287ad148637944538c4e8163055c0a78a570d1607c452f811f016228cc0cc803314a6290c5cc8dec8163053c52b8401254201ac3ed803314a607c4796868b14be0574077848b1b5a28348a68bb90162290a0ccc7ad0f4202c63d6808b14b6277c1c2832f086e15ac05841759466297c0198a5314862e1c6f28c411a1a313c11a864e82cb3cb452a414f8066059452186fb0676294c48d814f14aa066452e82a903e6309c62481a5002a23b42fb83d5040a14841aa8b99064a399c1ba81e102e9066601981651486294c52c883d09b1053e01981651486294c0a78a5d033228345dc84d88333053c52e803302ca290c52980411012296441e8a5e829f00cc0b28a4314a6246c1548015029e0e446a38229141a0c9473381751b7e2e1c1b28cdd134d05d67b4817502360c941b681ce829f00cc52982a9002a0594521891b033236fc0a78a0d064a399c0e7419980ee2e1a0a7c1650116296c0098b99138a00cc1548a4314a62f8463d8c4f0a6e379421485e3050606640a78e671e7a1634258414f895a246c0a787631cf5073e5f08f6902ea0eea0d2c7372505067e5f087c50f8e17dc15c83ba82eb1cdc7a4416582ca296437d833b09b240f46b98e3f0826283428b832f05062c041438a5482cb) (q (ReplayFast.packedGroup 6 0x378a1c6c5bf0f5a16dc1ec84c107490e2e131911d002d0e0e72d8ced240a0d3a1bec5d517010dde3478dc286e7292c5248729149d0db60dd8729035d0d962978ce9061d0c363c585130f1d054e0a9830c832f18240cb435b8f2a1a6a076c6eb01d90d663ce8544847f1eb411f40178bd6005a1a7c5e7002d030e0618016867313e400b415b82b6005a0b0c161002d059e0b38016866b13cc00b432d8c5e005a18fc61f002d0bde30d801685eb186400b42f389fa005a176c4ff002d0ba627b801685cb1a343d6801b098235a2022c31f07b500860108044812b0e0404a42e3883e0bd216dc5d506f901c6228807085b33f2c0d742a5854a38c20ecc1d9034105e62e6817885ab1eb439642d380461232166c46d0cb501ce6668072857f1bdc22942b1804e100a10bc025042d0aa603683f2854f17541c5423f8d1a423203cc32f00f10236046823e852b17346b142278dee089a0a4c6e902910a463459012851b1a2c41140df872e037a144c74f07310a16347901684eb1a0c17142718c5a067a137d193025109b691e819884d744d4072426997860772133c49b1e69098e2f2801684bf18ac00b425d8bda005a125c0ef098d033e34580ce800b001415f4247800a440a11dc005099108d600284d0845f001447540ff800a03fa105c0051b9508060028c9083ff001484c41f9800a2fa20fac00522a107c600290f883d700141d641e5800a27a20f0c00514cd0776002892e83ab001451541cf800a207a0e2c0050bc106ee0028a78836300141d541af800a29fa0d6c005103106860028a84833f00145264199800a28f20bfc0051401051600289ce8253001453840f384364732060c2e5002d02f60029031145502ce19b847e810304e4473402f84960b62016c0c108cd00160b28081017a00b401780f3028a00140598d23092e45e2059c081000a28c4059802f269a2d42079c02d005e2d446828915266a3d9a05ec12900590206016802f19fe33244b3880d073e0e546ed402d805a05940798081005e2d447b385cb205e31b45c987b50d1602f4510417b8fb2146486b40f3805a4edc5fd402d943e005c01680b301e619440178daf16a103ce5118081896a001450e80810f4a1fe4040817b002e0bcc2e787a50b1603cc1ec924500c10206040837b12cd02064b3817f005e2d4440580b30736020450f8ecd137d02060bf8fa9010105fe405802f1c1d05ee2e78eec82e308e4255413d83ea1caa07ac6690519020e0b280e4805f03d40bd8083005e06641d380f50ba61bb400b802d081a14c49ff806d00d2012c77181c502fd02f605e81ac8107005c1d387a5027a202c07a932704d64ffc8ae817f0eb2186c346847d02e2500a017c3a7065e00bc2e788110b1500be1d3832f005e0fac1ca83a2805f020c1d393b7065e059440e8017005e1bb457e93ff1c721e1c34681191c9906661d38d01074e33240cc8017074e03d413580f2833332bc07a817b817a005a07ac0f5074d05b608382b281eb1e946f5816d02c603d20b6c7a51b4a0cbc07a84990b1e161c0c48d6482cb00b400b415f9f3e005a07ac7a501ea057c0b68da5065e059438783cf05a22b040bd849d09421d820bdc58f0b0e06446b241658f4a37ac0af80f502da005c0b28ab082db0cdc38b8bc081eb057c3d28ddd01ea005c0b2c2a1053600bc81980110a8e3edc1a783c91b4903d60af8ddd0f4a005c07a879f26f20cda07acda501ea0f4a0afc7a502be0f1431e8da502c703d400b415f802e1e942f584ff0d162f0208bcecb0c0104063028017270e181426d87db0c62179a07ccb51142d03960598a8681c7081445240dba04606ca065c2131cf20a7c1a48181088102ee1308146815f1a4c414408ba0ca099a001cb7d064a02bc00181a0806f1e4c7f24033851e05da018cdb30925005e510803314a600c44fb803714ba005c52b8a590e521bf44bf807714aa19c405d867706590146065860d028d005e01889f7006e297400b80ab141a022c0288a5880fb183c03e87e2819f1eb436d4051806e29740198a531ed600cc0288a5314be183c01b8a5d006227dc37e8fbd17ea246c31a40518066294c52f8b3d006600dc52e8a5f06f200c44fb86fd14a62fd448d805103f204842fa864c811710a46ad40518066294c52f8fbd0705005e01b8a5d006227dc00b808d036a06ec02880cf14be1ea40558a0d01b6022c40d8777048e3192045c03714ba022c52d803113ee00cc00b8a5901b6277c20881950c0a294c48d8a570e52005466582ed02421da43b3814681b7033c52f803113ee00dc52e8033002e02ac5068a590f52014434181bb036a023452986eb01b6295c394885312fe0f541e7815f27e6307c35b40db80a21bac067803113ee00dc52e82a9002e297c31b80ab141a290c3d481af037606d4046860510361ddc85790a7095a08dc79b810114660e749f98d3117aa3ff481f40cf80661f7c31c80510c0a1f8c3b18614819704343f14051806227dc01b8a5d006602ac5068a55002e0aa4529891b00a2297c31b8a4314b23e0439c844f0e720c7464287c70be217d41ea812b023634ac451833708d62f2c106836d033d014652a86050fc6032c3b58a58802f1814019805114be18fc294801714aa032e019803714ba00c44fb8a5312361f9c3f182e91f02347c5fa812101632cf40a340178066) (ReplayFast.packedGroup 6 0x3f3c4fc80d704d62a745dc8ecf071209c206bc23b070205945028247086e007c0aa83d51f9e27e4136810f01ae27d2119c3d51e5905a6174806e82ab08cc141815502d208ec1c0801f086e091c0b28a0513f2012415385d5021e27d45dc89ef036f1d8c767868b0e3a1c6c14d89ab00de14742744071a09206e40db829500de0b6c03892e284670e040b2824702aa2f447678b11140608cc696826e85071bc411d423380ee05a20aac169086e0a0c2e8824703ae0e040b28a05003e0dec54e89ef0466280c3f187e50c0a104c335855317a21e3c743830304de117c0aa8ffc85070e040b28a05003e091c54e89ef050616d45014283870208ec0b28a0513f209243e487e50fc6191c15b89fe82d308ec21b810f02d109ae0f889ee84670fc47e740d7812e37b406b836b0fd105a61c089f502d20e044fa8165140a27e404b80d70fc505a61368567070205a45018165140a2f4400f8247102a16bc3ee806b07e22e4c4f78799083238fc54e83b50cea00143b182831cdd05a613687c90bf617e421b8381047605945028bd1120e1f1c0a8874102420c44080cb891a1a051a056c41f084208c200fc01f086d016e00890290519007e0b2823b015a091c1bd801f0bb6016c588816880b7075c1198758803f04040bf80ad04de08ec00f80050402319c392805b03321754486405b8ace043c0cf401f848e08ec056826f020209ac02d837b154a007c15381d10092037418985c908da112c88885a9069d0c4e07c81e1059b2ee40cf415d83a2037202dc1e1034205fc0ee87251f021f1c61c8d1f17ea016c1a088a91795040608e80ad04de1c94123823b06f60e045e88165140a241c0808a03021e27d40b489f9012e32143f385f70bea0dac20f842102ba166c3e382b91c8905a6087804903ae176c4a1904925de06e4378866d0cd601c42b192e30ec10406056838104762f441238101000a05a44fc81d70bb608ce40a83130eba148c166416984760e040b2847b140904061c08247154a007c0e88b1113f2040406e89ee820308ec0b28a0517720c4206ec1611d46064c06e82ed002d02b611d810102d2091c1198f79015a0dec1bf81438dd601242ed8c5d0b7a4d7c008814918d2050a1bfc23b048e08cc0e8837b04cf012469e88e90b7a02dc25b826682d308ec37b8101047608cc0b48311821e09c20b4c101048e08ec119822700920e040b28a05000a2f4441e89f90bb605a497a875e829b08dc73d40f78b920124236847d029a004407b81910efd04060b2817f06fe051405687250476091c1bd8101092a06b420781cd03a200447bc831103421f1c0ff83d505e21182207c10102ca12540d681a1035e09ac0bf80ad0476091c1bd840f0622004422d846308ce106407c83ef1ffa3de428f800508523152233cd730fce06ec302848d1ef1116e39282f108b603e2207c46908ce0b4420982f10fce103c302818b83160d3a24ac101034205fc1bf8145015a1c9411d824706f6075c24a8011062202ac3e380f907aa109422f449582020684249c17f0156100c07c448d82b60d3a241c0ab01f104060b2826b0e9600142658101035d11f6088846c820338fc3f1810101f111b62e488e8873f012437b8cc2815b0594056431386260b4493a40ad8476091c1bd826b015a11b40d7817f06fe051437b8f1f04da11f43a5899b000a07441cf847f809212e42e48d3d09ce377c6bd853d04b911f63928c39034111b62368381046602b4392824704760a9c136847d0e9630e4501447d815a08cc11d8bd1070209ac002847b821e4a8a236c2330476091c3758049044e0afc455806e815b09ac11d824706f611b4119838117a227e40eb847b0ba2471c7bc800520e20c4c16880ad08bd11ee236838113f211ec229800488f709b42368381048e08ec4fc92f5140608cc0eb826b17a2241c12486fb0eca4e5c23d806f0a0e2fac2fd885323d6054415a836888f709ac3b2823b048e0dec18982d1196d11b60f0847b04d63de4265824702fe0dfc0a281d704760dec23e806d062611b43f2447d80de147c228447b83c2091c035806925ea114c3af447585e6098a236c4130832117c7fe80f888b305841a7445385e6114617b8262856f183c30687e10f1e0adc7b7831502a5113e2028134889b0b042c040f798fe03da225c5c9029a35ec00b8be71356138221fc2f30e350b3640a867281af08cc08e8bd104da159c76b876d17c23cdc62f8567027e0e040838859115e4e2406b42519356098a04ec6fb049215cc0528a75140a03fc5178a6b224a1c9c62984010b56122404e89d31ba209446d982cd1ba629442dd8b2b2016333a128ca6b0c0a333c52881050b1e031449c81250c9609443c840a58ae61d943f28c550c0a069c66790f30cee1c9c34f94091602306405282e10b4d10f60e787d6886f08cc0bf837f028910c60d7842d846a3152215c163069d10a6302826288371a34916440d863e0bdc008440382ce0c7c1a743f3883e04ea1edc4831d5d0f2e1b18367045207aa1dfc3bf01050f2614383370dd20b920a1c1d102850efe1df836d03410f1614185e281eb0b8407a43bf83aa1c942da83bd83760ee60d783ad9c7e03e21d5c6830dd62e7a1d3c1631e110e961b1836107474cfc09e43a1a50e01ea1cfc83d033d0e6e3028346827b3ca4945813c87332df40a343958be6))) (q (q (ReplayFast.packedGroup 6 0x75409791e902aa28920b6c1ed047905563b1812f0126002c50e8a29143e281c2b3868b1b7209c40b68247239202f494e815482db287c487832516aa05b49664155954a0554036926283ff0c341a1412f8546024a078c2e90a4d024e5178093145247dc513409381e204bc04993f4832332b40704093897a170454d82850de218947048e9d21ae1fc419b91dd05f2024c1e9412f801603c41fb832f174634440c8835306c202440978ba483232e8c167935303fd03c6078800b243e0ebc0c842db833e35840cc4191945e0b6c5248a4b148e3a040c889f485b70b6c50e8a27144a27c42b38e9b260a0c8410a80e0805700ac51c42db94ee28ec1d48a6e81e328bc7418a2714522894078841307190a8e34582a305b60c7c17b8e7302aa00441fd816105424a2c39182ed066d0a5614a81fe86ef159c04c42db8ef61de416d831f00210d0e198878e85471a2c16d8e7305450b6e3bd87790022059c12e82e90e1a3f62084c6130212317a0aacaa502a90a8e13182e905da3f54037842b02c23a8a14ac2e924c502ce15180b284771a143a584530fb60a541748fd481a30bd40ff834f05d20584068408181021dca116c2b30f3107fe17a8262805700ac51b89f30cee06463508215041a038207ac4591335038662a8d730eca30640d380f481234a1c99f8f9280e71bac9f982da8017059451780910016073c71380728123059451780e101224792070cccf001602441b540d985da0c42048ca2f001602440ff822d01b216ec1a18f4a81b3002c0ff819101b20382116c37d1faa10f206cc2690122091c2b983790fc6289c51286770ede287c18e8d0d0f32399c0a3813f0ade215c457816f09622bdc1068dd301b206041a441ff839e4ac20c8c091087a3f54251822c80eb1eb43ec85b109820ddc95f4073a46a07fa034c5870932128c03483d900e9002e0b2800b0ba202440028f7300e603840c88b9320ae03140758d35254106461be85511fb1038604889f080e7002c2e881b30016174482b837d0b0e3f5411d84990fb60b3c162833700e6038203acfd5066e08ec7ce87da80d30f64034819107f2339403a4069a5423a8c034807480170e0c2e680910b0e162c24c83d9002e0d3c1798605063e00448d2800b066e4a2a1c1c5cd0122161c1a1c58b07b20a5a005cfd506862bac0058ea7002d03d607a8b008123059404883f71f0a0e0c782933a87131eb42bb41b38366162a1c1c3890123059404892a101de36d470d81ce812305940488e1b08790a5e00b8e5b069d024621e85cd012206ce1c583830b0d02462e6805f01de05e400d8fb1043e0a5c039c073036602448d14339867211421c6d2a920710e26203840902f10e0630285b706ff02147508be486d71f7c63681030fcd0d0e1a183d9002e0d3c28e90948687162c2c786590a3a098a1a0c2db0952442211dc75d00de162c0c887da80d701b403592a1154a1a2c1f8805a82b708ec0ad8b4107e210143f38b750c0a098c1a7851d05d22b0c2c3858f071a06220adc15b0fcd0c4624c84b285ff005c57883ce848b1f6c950875102c2057c2a382ed05e22b3a0adc6050c12056a0c4c4af1ae629220adc7db069e098c17f92a10ea60bcc176870d02b60624061827b0022163c26284d7048a1b7a17fc4eb00ee333c87984af28122922136c02f06e108ee3ef81cf16a607fe3e987d705a2098c1a78aeb25fd070634186e9038106d661c81e082971c24382876f09d903de7d8902b010d035e17f878505f2178a00fc3eb036e24b4178801102ce2dda002c0d70106035c21b823b048e0dec00f84cb000a043c0cf80f7033201c441281e080e31754153810f0de201240eb8071128503de06b8437047606d4087801f077e0684024824706f630e40f081d70bb607fc2019048800b035c00f8005036a06840d784370476091c1bd807704da315437b814b20a607840eb847f01ed052e1358234803f10dc11d810f01ae06d40d0843704760124123837b003e075c2ed84932091007e21b823b0092007c123837b062217543788c5d053a06dc1a7814b00210c4606b81e1033e06d40d0817f04da159c2f8857f06861f220dac247003e4424123831100d6035c11d8437003e06d41bd836b068208d21b5c0d7048e0c4421b801f101206d40f8820a86833c141a084570fb50d062e48049136611b20dac8151f9e3f4c2b18b4080b706dc1748dd9002e098c0da805a86270bcc17841318be617bc1f3813111250c4600f87d285b71a0c64c41ef82a21f8c0f787e4856f1a140eb845305e20a6c1f692e28537075c14a82e91ffa03740374295a2be004418f8262850724b4057877905e200440e68111037b059c0de40af925a1a2c057871b05e60bb417482f100223ff405942718eda18820dfc151167a18843f141b982a22cf43f1876b044906de3458779087d05a6502841305e21f9c30287e504c60bcc767415582d21c6a06bc381047610dc123837b0092043c06b89f903ae176c4a19049219a06e41a740d7848e08ec21b801f0702043c378804902aa27bc0b28a050c8a3eec06b826d054e17540db87e281af0e0421b823b021e3eec0b28a0501ae280c48385f1037d09be5c4848084d7075c2ed826682ab0c941c08165140a106400f87e51b5e1d8c76786050d160d3c97b871c81af05541ea838102ca281400f8437048e) (ReplayFast.packedGroup 6 0x1dbc2cb856d0ade05c20bac069065e10a4021822d001605d47428a6d0fca315420990f30bc6073c41681911ffd05d603484290016010c1168175039628e453189cb039e4d5c52441cf865e002c1f88ba31a220e240488dad1ffd072e6b9876508260f145804175808608b4034832f08520ebc0058573024a05d40ad8413153e178c4168fff01de072c30283c304c5072e6e88c55124e272c0c88a491bae374c2b6856f0b2e06fc0e1c23902dd06463c38d3282eb298c82a8bfd01260824070412593c22794a048c171f7a1a92034c429075e010c6e8800b0f8206c4034892b14de29dc4f389ff22022cc410984ee80d3010c116842916460ebc6e8800b00d20f4c13481130c1e18340928e8514da27244fd89e30fca034c72a841f1e620df2092c1251d9e4cdc4fe90d913aa3b440a887030d421c140498209116d049609289e500ce272a034c043045a10a4591800b07e201a419893230fb611bc39289e51396292473c86090f26313a065c2b30195033e1098e5f1b662f2a04bc5a516aa0c9420c8174808710f4116830b04d2025c06791d7080e0fec30286090c1e18340c881cb008612142254191878228ea067c097061608b4002826900160ebc13280cf03861824307860d039606441988a49024a43ca0e5c00514de29dc4ff89cd0cee0c740698799012a2bdc0e74191845a00141858097075e002c13280cf038618340c88ecf13f627f4a078321112e07ba0c8c22d0616001404b83af0016099406781c30c0a010a092c72712220642021c0050de212f41a380fb010a0974275863300860494a048ec3139104964e581fd0249070e1348005022629bc53b89ff139a0c745ed80d312f6199463793810fc60ae43b78276822709a400287c118aa272c4fe831d17b625ec6379381057204c40e140cf94c22994531905513f224441a94097861608b40028269049210a45c9843f019e4d542258ab5153a2bcc7de813f166a072c04b90f30c121f845188bf3195a08f2067c0cf0c0a018614287ad1f820184042811305da097222bc2b90261033e3f18763019d114623a834f02ce0042067c6f1019d0e8e0058401065e2e441d18bcc889746d489f443f94c229940838a0e886f021412e40259b5e1814012442980160fc43ed92a102be0bb41798713066e0bc4802430b886e0c2c0d985bb081f08b48eb8407081e46d2185c437045a10f40028269172610a421c830b21e646d42078106861708b421e800508722e4c3f187e70de21a2c6d7917b0616282a21ec157001510e6378868b054910de0058157045a002c0028269048a07c40348d11066210dc19b843914962734257810517e2374c3f18237095a1bc473e44398e4a0ea45318a6d1396292418e835d020a2fc43048dd3189e1f8c1388b2f08ee15bc0b74437893241bc2c740698b7601a42c5424580160fc41228459254110a65328a15081f10640ad4409895e473a203d011141d0f4e1e98a36880b043c4e4422d80164bd411643fb82da27fa1fcc00b08023222135c39d04d505b64fe8e3f13dd03360668580800300040b685a4819b11c406682ee87ef1f040668c0706960ae41f343d3947227cc13290e2878328e47fb8d72845b0b0c11642f993e6159c4fa422d80162c4417c4107956a0d7420c8daf153a2d540068271020e165411642f987820e3c168800b102a0f4c53e8c9314ea0be450243d380160f4c6b6894687a7001413483d317260fdc883889d09090fde3cc8e9b1d023b4451c83cf96de0f3a1e9cd6d00150f3e18e8109184a05446568679027e22bc0b58479020e24021e0c38f05a229bc88589ff063a3a6c53b83b59622002a1d4cc551ae61814209826324664d4a1d2c18f23be28445948c52871f4acc005438d94de36c453b438ba24a305c3b291d285a3002c40a8d6d16221f4c97a87d705a24d4c5a0838b1dd1002e0b2800a867f21740a3810b07810c365bc843885530cbc0f583a4816f021405b82a92439073e163814681333d9c07c4027804e244433b8cad05821e6419182b10b020cfc87840938cee1ccc10886a080570b1c3cc402798620c32012c38f16a9002e0ea802b0126073c71380930056073c517800b153a009a005c0930056073c517800b071a27c40128daf004f4ac450340258c0a1f841c78c0a8017024c517800b143a28944878103143e159c68680988047009c01180252082241a1c6c02b0126073c6da426984d2241a1c1cb69122d0c861908c16805700ac3204321a00e5022015c093039e36ec04981cf00160c841a1921f00550c860058725064200ae1d78a2f00560ebc5128247145e27c45138a29260a08540c8437d828e09fe13f82c720410d4e0c88a62805700ac51d434387ee1f52198cecf012e1f8a190c09307ee10f2186c91102350be633b8c6685ef30a450d42c38b8212f43d682a28477170437484bd0d063a2a0c5cce9066103c62b184a501e1024e517823b01260bdc8f48dbd0ec61814342874b0e3a1c6c3ed82e90586062c037423b812608ec17bc093145e3a0c5138a2923d20b3e62a82958c0a034607a80d0825f1da476b8543027e05bc457810708f21672007c515001d03463ed93df1371024e0ea8093025e034412380bd23924a74552829481a328bc049812f097a1a2c3d6893b01a2281a151c2f50b59055625e8ee4819f12f4067412f945e)) (q (ReplayFast.packedGroup 6 0x279451c8193063a03141a5834d1e62083c09883e71d4a15fc051889081eb00e40b6800f005208b400580e301ea475c302860901fa17241a782631af626ac0d482bf073d03f65248e3f141503d6007800b0052012437b839d0072001411683f11b7607c44cd81d102c21dfc0c980c5012e27f45a68205050209f42248d4f191d038e01c8029045a044a04bcc550c0a03d201cc02908522e4c002800f045a00e47b389ef00af3cb400583d516820d2425280e280731a1400582270dee055200cc00b02163cb45a084a905d235d2007c029045a003c4e6838702da4d5400c803913fe010404b4039845a29941c38a77167a28ec49580290d2a261c6598095004a0ae406987c102622fbc7528e990b061e4c2b4813b027e04e444688d902d622e41f381e3200e015c3a48708803305b4007822d139a4d5451d8029003227fc07e815a803308cc4c3400f805208b400c816d001e00e4089804123ae18240ad91d7089610640c440418016100402083a3065e11141e68161133607c20adc7ad07120702089ca63080e315430280f503e100e6005800f08023cb4014400f845a05b400c8dd100a600a43e08f670072003c08986050c1e18340ad860903123eec5058a4913862774518831d083e1f8406989871966395479880f5028e081409882c71631044e62a81131471056e007803902da00641168f671ba2014c014828706360f248eb83fb22f226f44eb8fbd0c1e31bc0a88147041e081c13f400f807208b40b6801900521f0400783c9080d00e60b68019045a3d9c0148f2d08520f5429940198052002c00c8401007103f61fc8fb100161004863810b1fa240d200cc24900521a5411687c1003209a40ad816d001e03f4304860f0c1a3eec52489c31462062420f8e3f0eca034c4c38cb3027604e415c886f117204c410c85830cfe078c284870a801f09a44e389f9148a2d9c51a80d3130e32cc6208c3f0572003a0b6c0770051056e01486850e96002c37583ab02ab113c796410b8d0a1d2c14940fd8016475c6d7811304c900660aa8005045a1eb401486eb021603f4005828702b605b44f98ecf153a0fc40f883370226266c00c84c10701056e014815b040a0a1c18d87ad0d060d241a683d5018a1f6c4cd875506fe0d1c302832d1b1a475c1ed815e82b71a0c35c8bd513360a5c042816123ce0d1a0aacf570051042e11689f9063a271c07e8a63000a00a434186eb021628d4637840718aa081430280f50d71042e014822d01fa15e400587e3080e181407a834081fb00a43758eb9040a0a1c18d80fd000a009421489ee81fb08cc26e4069801610040c3402b876235ca014c00b005600d4116802900d2001407e4097804a2852034c0690052284420c822d14c200ac08e80970fce182430791d3000610f41c289e2812f01a40148a11045a0014012932080d300ac0058035005200ac11680051726008c21f8069021605b404b83a48217103c2df81b280d301a4116802b023a00a40028b93004610fc3e0810b1ece44e48bc89d713de31f46028c071be64084032410b845a00a40028b93004610fc03480978492008c7de815106ba04ec0a3813f111a218c59a809713de05545044069800a08b40118029172600ac08e843f1f7a042c7b389d700d227ba085c00b01c301ac5a082a7254100a6015800b006a0384537817114ee19dc00583f1005600144ff831d005228ec6128a4b021e4ef44f3402994ee08b45328a6f0fb61c943dc800b1c66161c0148a4a81c3002c015803502e20384536822d14c23a14491802b023a002c002918b13f6056c4f187e305c61814304860f0c1a43cc0a3813f1caa217c0c083d3057a3a940858bf1047209fa0c0c5bf00e9056e536822d023a315420290f281c305c4015811d045a002c0708035075e002c0028b2302b606041e9415b800a0ebc2b9812508de27f47de806881c300ac005803502e200ac002822d075e0384005815b04ca06060118fbd02a22cf409d8139028e223445c8155064227f20adc00b07e208b40ad87db0826344417f85d50b0e09ec24c833724650386531857920aa27e44888b0117fa078c0704171845a00ac0aec15d154a07c20aec00b07e205720aac31d195a0b1c810879907ee0aca065c035001501a60a887c1063a359c109829f027631f40c0888d07ce0ad402c80208087097c228402b845a010c6e880690056251c06580fd942a009420440cb845a01a401580431ba2101c8eb860f0c123ef40a8813911720c845098025149100ae0348043045a00ac50a8f6702f61022015c069008608b4065802b142236bc0bd90f28057010c6e8822d00d2032c0b8805302aa05ec2258a9d0b4a2d54192841917722bcc00182711ad603f44ee82b3047200aa0bdc68b0f5a1e847d8835905da130420d84d702f505564e38a0f1d9a169454e8a45046e1d8c0aa4171808637441168069019605440b8815b1f7a2cf420c81471216275c4de8175236a282c6e98c4f0b2e15b42b781c282eb002c200824b254105c64e38a0f1d9a169454e868b148a08dc3b183890f5a08fc29d40cb9ba22e4c7b38a0f1422242c4f789d7137a2ca43328aa11f7a054409d80cb028d01a60218dd1045a10a4034817514ee27340b881cf26a905c64f3822d14ca2cf4495832f0016056c209841f0bc620b47ff81911232292c3f18dd3189e) (ReplayFast.packedGroup 6 0x62034c00300d200140358a7314de29d482f800314e6248c37e88c902a2048408082c3148d020e2b38b890316385c00c4065800624cc5408a8913a20c74087879913d644ec0c78f871ee2019414f406b80d20b0c01b800307062a0454483cf149d01a6502800313f6280c4ff8739120e191464285f90bf615d416189f500cf05443e3810917120064030c13b056a22ec82d4057800606840f085f117f2067a025c00314d22a2459e893321f60ddc527403b800628b201bcf8100962bfc01b803a80971e543cb8028806f1e4c33d8679009e0b4c01b834c80830f8c6874029995a1e647c0905f005100ee6568f8120be1d0c08d82c10f3200a619182b1250a1a8a00ccdb90499002e13182ed0855000e005800325ea000c1c78061076a000a007ce610375000e00c8029001e000c01d8175046900ee00c8029010a002c007800301ca122c035400f803200a41af8019005202140058401001e000c0d787db0376039401d81450082003c0f280f9036616cc2dd819e80830cbc1d4402980160064200804b1e5a000c04280e503760ee4001804b003208bc01480408097000c00c804b00ce08d4001822f00ae082a033c00f0016047c0bd40578852012e0b28003040206ec1df8129003203940d783ad0016100419786a1040a3dec1b08367267e2dac2228ef901220d0a00cc003045e012c02b801900ae000c03340578006012c0078061048a07d2025c1650096000c0078099000606ec072809300ae003c1e4405782ca000c0cc81e1001e03940308057033e07d49ab815d02890186001817f001e06ec0f281291cc206ba025c0030096003e0018083001e0184001800b00d206ec97a8093800610c2042c003045d01ae6d780f880d31f7c0018061076a08d4214820a801f000c034800f0376000c030819f0106078441e81ae801f01a4007800301ca01840f0819f08522ee407c4069800601a40bf8061076a080416882da80c310f40304069801620540e3406182ca0184001805700cf06ec00180e5035e0eb400180e5059e06ba030c00300ae06ec001812901ca06bc08780610c0a3152030c347010a0974275940880af000c022804b885207d2022c10f0071009e1598121018e08541a6400382ca000a007c00b10121bc417540038016003c01a80450006009c02b822d1482003c4e9804b02b629440e28e75020a181448084ad0dd209442734057808a0d7c0074045845a000c0228a4114ea009c4f683851506003c53589370016004c4e9805714fa449433b8c530b5630c4049848f041201842c981cf14360c94217889b058e0b9c46682fb27023a4430b406194ea0824520893714a2324c356839507760ca417340578006002c007801313a608b40228a4114ea009c4f68385150629ac49b842902f6286c5288c930d5a0c9473a8105159637cc1ca860712023cf409f82cb115e084423c8cde808b000c53a802713da08b4541800b001e100419d87db0e4a027453e806901b20f4485e403b8a423e940fb8dac804f002c0ab800f801e000c502822d14d624dc005800500ae009c4f68f67225e0fc403b8a410dd200ec06287db00160fc44cd81d102c2064a01dc31d0f822d341a58205041e04c42668bd4804f000c502822d007629040058057073a009c53e831d001e29ac54189370d061bac1138049021e04d422785bd18ba294464986ad02e607443ed82670e4a050c047806114360bdc21d8e671b7e04bc22f83030f1a154c2ab8149014e0112030c15f0a8e034202bc003031a003a01dc077001d009e0078003140a0c740028056801f000c5418a75140a08b45358937000a003c53e91251cc227b401d80611482009c710810f14a1018624492a48077000c5028a75001e29f4541822d0e4e2ff41068e61000a29ac49b89d3007629044c38027204205f41638efe8077000c502800f000a4494244831d182a163c68883d920de0d3c00b85471fd5003e0018a8314ea2814116831d000a24dc3e0800f023a0184520803b13da3d9c109829f1ee20d24032cc0701aa019201dc22d000629d400780611482047437d8a83140a0c740028a6b126e002c1ce8429143639ac024810f14a2324c3568df30de2317403580970e4a1cf422081b70076019c0088d09018a073409d8d4b01f63cf204bc273061a1e2a035c249060611745f682ab06d1019e5a68af70d3a1132030c003045a002c12280e1225d003e0018a75140a08b44e9800f13da44bc03382451481003e116800314d6274c5418a75140a0c7400289370852286c417800f1482261c0698c6f07ae2bdc01b80610d3e00e4247849114a2324c35683ba80c3034c22a8fde80731a2c03086f1097a1eb41968d8c801f000c5028a75045a00144e9842914360924535831d126e10e452893e1020a105c20a8375001e002c03583ff168230f4597400f8ade031c79d83b30169000e00780cb000500a60058393271e1d540f8400382da003c08e8029045a001401c8a6513fe28ec04a800314ca2cf408e81f1012e266c74c8173044a0a543274003967a285492384191772000a04bc9ff063a2994495800500161f041d783f103e2266c0e881610326031416c8457069900e611680f51ece00e40078029012e475c27291b4812f002c1f880e302da08b407a8f670072001400780290f8207c44cd809702e607440b0892713fa)))) (q (q (ReplayFast.packedGroup 6 0xc5d740cb800643aa063c00323b502fe001911a816b000c8d440b18006452a056c0030ebd02a60018932814f000c53d40a5800606b2051c003034102760018a028127000c4e84091800628fa03ec00314d101c60018a8880d3000c527405d80061d82028c00314e501260018758806f000c4f5403180062862017c00302fe120c0d040238626005a004c1650006009c034805100122a2453a8739190a02ac37e87c707c6008c28885150152497474387910d4e1e5416e802f0612221c1b88bf110fa068c211402380062a2437e8573126e03fc32283fd0e72046c011831d006218a43c54031825a23945bc83691af21dd2011c9370426397c73c84890f2a0bbc14f8aa1012100260288069004e00240118049006e017453080ab0dfa00c202ec02700d201440048023049215cc39c8c851ade1bf43e383e300ba1bf439c824900e1017668f805c806f15cc03e80032236092464280370bea17dc6b786fd00bb04b4090888b02a61e4432381be8093024c491805d004e1914011824900120144034857301561bf45088403010a1c943e287c707c611cc8c580490f11024e3228023049200240288069004e15cc39c8c851ade1bf43e383e300e311cc74387910eda1dac0a9825b110d017632280230012014403480270ae600dc4918e850006446c3e287890a221bf402e8d94806f000c88d8249190a35bc37e8d95006e01743ca85111d0e01263c8876d0ed6054c1ae8314804700240288069004e063c37e804900e2008c530803194222fd47de8a6101b20cdc01883790fce4dd42098163079a0f543e487c70bea1c949d98195010900c6302828a804701c4024806900a2002437e818f0e7200c47ee87c707c604ac4518031004e15cc06c8bcb0046028c594407180060124034805100121bf4013857322362c8c0f98d6f17ea17d409588a300e201f60528a6c80e304941098bca8093000c004802700a201a42b9864500921a2c03882ed0672098c00b831f18b6004438d872327760a8466b407180061a2c32286fd031e01f44918a1108060cdc62d80850e4a1f143e38a2500ba141c038407d80061a2c32286fd031e1ce46428fdd00fa1f1c02e85070a2202a43c489d70ec6024c19b807192e61d8417982f12465012600186fd004e15cc88d8d9503e635bc1f1805d08e614543c48c1b1d0900260138051013601c4004800314d21bc421c80d9149e43ec5ba87e30ec628b404e91a90baa01241ce9375053a10aa004c00300a2452404d802701b2002452780a38b763d52004c00314e601c47b38a6900d218240048a2c8137000c05f40718006028c01380510ae60b0c5278b6f014e28b4001802701b20b0c2e68071226e46a42098337012648cc9dd809a814f000c5398a7b21d61a94a0440a38006009c0288a7300d227ac8a48e61080629ec04287250b9a000c4f58a73004e508472f87950912164414f4051950601445144085836e066a03ec7c51fba3e043e389d901520172028ca6f00fa01a4042809714ca028c49580ab1f02347c5fa8a1502422cf404a8051060229dc20980430ef60a8480040a394ca24ac2578a4b104a332c7c08d1f0fce0de408d8d0d015a04ec29c8dd2813b000c52789d103b204dc6e94085812e009c2b9831d1fe6359c0018f810c8a24ac0558a15010a1f143e3805d0a0e0f541fe803714ee0c0433a809308264eec3b084031aba0bfc1628c5b02c602661768722812f000c540407d80fa29ba042c7250126365a03ec00300d2009c2b98085150224ac99689e714ca084c8968f8100622fd412a8a77023604ac46f88a300fa04ec30687e30ec602bc3928bca8063347c05489e080471f1c3e281851f02008c01889dd042602a42c48bca80631f1c3e281851f0200c43538e5f0d3e083419e89e10f2619e468f8db9077500c60c2851500ba04ac30488a31e8200c2004c0030fc61d8c89d89eb004e15cc0049421019e1e4c33c889f1a324092004c003143224cc39280af059229ec35187311e8200241ef40858006009c32280690ae62a04495932d13ce084c1fe8f81015229dc04987250f8a021412b4093815e24b462d831f08a101c6013839d00e102464e980c5088d02160c1818506a101a600180270ae6280c48389fb140a01a412489ff0053321439c87c7030a054403285f5167a021401482b911422f2a040c53901010216090835510ee0c9420c85a51fe60c5c11e406993f6009c2b989ff0006280c64287390f8e06144838a0502a2019432285f51f7a2cf47b3813f06aa228c15c8bca80cb061439c80370f2a19dc33d835d0052218c43f888f116a17f402c828f07ca10640bb8b54806f0614350925d0572095a013c005004d00a60a3827111963a1a013c003004e04a40d081af033205fc0ee88c90e721f1482f857500520d6c06640278006009c51f8a3713e628ec4898069146a32142fa85f702ca29047c08fbd02420254058402780d2009c4fd800314e643bc5308a6f20be1bf44648fc71f7a31140a893b2804f00140138069006e0212013c00502ca000c0348085195a29a4540893301fe3ef4048831d167a05440a382c71be640843cc802700c90246034804a810b000c50189f918ea27fa034c069146e28ec0018a3f13e6287439c89130c8a32140558f810f8e28241f1826513b602a412b406982ca01a2035c56702a2) (q (ReplayFast.packedGroup 6 0x4fc4578479181e01a418e804116de359c0a8813f115e051c447813b0152000c010805905ae0d941f387890f2231f43f0826c808330fc687402180420c1c0904001801200340388097013a02a400a8249063a01040348077012230940848b8902a2051c03f887b000200c402380a702be047c07a81e70479011e18e8e670cfe05bc11e93828083005411d8008801b0014004800d031a011c004807d002a1914020890713fe27d44ea807705f227cc6239255010601ce3a0806680830054322807d008e00340048033008201cc5b786fd00a61a0c374831d1ace05440a3813b02e221a44e089db1ad630346a08ae7046e07246ac8127049e07fa039c0530012270c4ee8a31063a359c0a88cbd02e2034c65988c90dd2051c039825902a61c9460c404d88d610aa019c0770011003600a81d7008e002403e800d120e27fc50289f513aa2dbc0a88d0d027600cc17c89f324aa0dbc00c89ef0e823cfc3e387631d9e0f5404a4033801a27fc502807d13ea2dbc0048d0d02a2051c43f88630d0600542e8858b15b603ac0ef9071055608840198169233500ce4ff8b9313de106471f803316a9003600a81d7001a2a0c02389ed197a0c7437e80ab143601f45288937001200543228077148205c4130804d028e2de40be404d80fa29446498a83002a14a429b827305e203ec3929141010a0c7c0de400d811600540eb8047001201f432280770dfa2d3c18e8d6702a201340068b6f028e05c456481210a0e1cfc7fe87c50a221e243b1908f012b02bc06e8f78801b05446b380090d0600543228a31001a05c4209827103de051c3f187890a521814392812f053646441768174809b01348a3408b801201f403b8041863a292c495910b147601046b081091eba3fcc126404da3c2063c4eb86fd1216002403b917920be020a023c07d0116013450289f51376002412480150c8a27fc0a88b6f1a1a04ec4348837020a01dc02389f3024e49540e4404d811600240c6808b00fa005400480950492191403b82690dfa02b413281711192417c435804d03924eac07389c2815b02ac504917b220e067204ac0090dd6092434180151256292c4e680ab142a0c740828d671a820254573815b17e208dc6ac87e30c2204fc03f8147166a2214090823d1f2a07b4286813914ed022e004826b0029020692a801880fb0b0c00a407390d607243f187e70246068c138401582ca0052016cb791b2500560028009002a025c03e809d01fe00b403480cf1a1a3ef40a8813f115e000e03480770122000c23c8d60805b005401680930f5a03fc00280090d06027418e80770dd2185425e818301220b943b18d690dc200dc0588f27066e1f940fd8b0a805b001408a401582ca001401680ff001200544fc89f5032e01dc4f94015805a002407f807300a6043402980ff015a014c4e684af14960c747f98d67002a374c04087e280e700b400480ff023a01cc5a7808b021b299452281511ace2dbc0a3817100ee28d2045cb4f015a022a039c11d005a002407f8077021a09945a7807314ca29140b880e782a20402039c02d00122d3c07f8077021a099407381970be205c47de8c451d4a0cfa016c00500e63d9c07f802d13f227bc00486830f5a01dc3748615097a27cc3b186e10be21f9417e87c908260f54826411589ca0022056c1511ace0282016c0ad00121a0c03987ad014a03fc3748615097a1d8c37087e50fc60bf4209860503620704016834703560452056c0731ece03fc08e80090f5a2d3c04581511ace02845078159146a05c413881ef0fc61e2430287250e520a0c531408b94ca279c5fa831d08222cf47f982310bea022c74c822480e7001407f800900e627e44ff810f1f7a05444fc8b3d137627fc4838077030627cc3cb8327065230e41ca8741076d01ce07f800901562d3c0c08d6700e5028637e8bf5030d01ce0a886fd0dd61a0c12487ad197a055c0c38a0f146a0a1c9f98073066e4f1c050833505da02b20c3cfbd028e3dac09041838d062c7c30a82370ec60dd43f180fb073506060048b4f01561bac3d68a65142a005453b82910085055e37e815682fb051c18281fe82eb0fb46ae842a82af23240b8827102ad05c637e88c920be04820b6c40308a600420afc39d03ae0adc7bc83ef01b90576309841d0fcd056e1f087c705761372073c0cd095e039a0acc5bf1aaa2af477b415782420da40f7878e82ab12a417481590a4d0436055810d141d054e0698581115a31ba0a4c197143d04de51c8197149104d624f8486821b28240188197141500565fa8f2b002a0432013c00903aa002409a864502fe04a405181dd004e15cc09b83fd037504de09a813702731a2c201845318b6004417893d1027104de00480a3025205fc0d791cb01f104d60b2800f8012003c0bf8129046a03940f080a3035e3e040ee8d1f17ea04840df410d821a046a007c009025206bc0bf8027026e0794007813501f2050e34587ad008604e6150828d05da2f0209bc1af01ca10e40dd8f2118a904d605191cb035d04c616f8d3f0275043659e810d0fc61f9430683f28007000c5d9412f80060dca096c003277503fe00180fe8257000c7d3412580060cca08fc0030ef9044e00191828217000c71540fd8006208207ac00303b1038e001843281c3000c87b40d580064e5a068c003259d033e00190fa819b) (ReplayFast.packedGroup 6 0x28a451287e70e72009460c8cb9143e006c50e402b8002003c517802b23e60daa015c00f00b5006e0ae8480801f003c00282490056191400d803d2526016402a8035252a00fc8b08739190a1f1c2fd85f907ba35bc55a836902421e2c3c888bd0ed6156200dc001000a00ac0198059252a03b48b0873906f600043e383d5001a4bb400d80f6806b013c0024033a3e60002015c0010656000401580ff000a00d402c804722c200cc02a85f1032e32145254033800200d401580ff00ae475c07f8005006646d202bc0010112036402b83568057000407f8005006a016402f80450055017e00086f10b760a943c3858a80670e1c019403d807a000202dc005017a42ac0004059870e024a02ac3871381003e002800f1ba1013e1c389bc808f0e1c4e3403180020e44660400582ca001404b807100622ad405a83251c7e16945aa835d16fa04cc03f8867110a0c940bb81e9051e0abc02a8f18808300043758c9d045215ec25080ef1f62212a01fc32b000100be00087ad05ea0a1c16a802f1f6216dc17684368033159c00c402f80021eb416a85c50545009643c8d6e800b059400280250c810016000802f0dd20a2403b8025006e31b40028c11004200fc3928a29009e28ba01fc001005e1ba434189b90d72129424d822300de3e6c0618f091d9200fa002c001004a00bc636803700ee09d4392802121ba28a4517864516fa00fc0a8800502ba102c50e403780021ba4143804506b100be0b280250c8200940178a250e7200da017c02f008e009401090dd0c8a01041928a29144a041c5174047897a1eb4017868b058603fc49d80e2805f000401280d91f6200bc5128b4703d628a451787391b7a1f1c30283d504c60d3c0fc836305d2482c05c402f80021a2c06c8fb10f421eb45a3802f008e0032027c0250f8a1f1c0c290dd0c8a00fc1ee89d9143e020c50e403f804a281a01bc025145100b639c80cc804b059400080250e4a00b401b804901aa0cac00987c707aa1f14029818500b2013c01f864500b6286c52889ed14fa2a0c6498a4107ba09cc2fc8325024209842a1817c80b30e840004037800200b40128725006e1ba41958f790e9e1d34608817320761f1c3e28053050e00fc322805b143629445418c931482274c1ee805880b7014c3e2805b142a282450591070bf2019a01fc0ff018e1c547668032806f000401680250e4a004c3e387c500a6061401b803f0c8a01041ee805b14a22a0c6498a4113a6016613985f9020a0c9409082611e7a051a01bc68b05860162016c001004a1c942b98077011204b4024868b01b23ec4009817b005e191400681790532087c1018237005a286c4f689d3064a336a016c7c71ade1f142d28003142a28440a88064804b000401b802d001e009434186e9065626e435c8c11094a126c115822300de3e6c0618f09009e370408c808f19da0972027c7ad038100960298947004a00fc322804100b6294453e8a410cee0bda012c2c3004900ae0f98d9501c643bc06683190056018a01bc02d00ee365c0078037005e17342c38489224a447c1c6838b13963b345244037800216ec129805e805b0004345800f005a1ba419589b90d720a2460884a50936088c037828701863e6c7848dc1069d00b6007803700a61a2c02c86450586010402d8a5114ea2a0c6498a4113a61ce40278f6104e631840c58325024200b405d405b800a057402d8b6f09023b344e0405b9d9a273202cc0ff01c600bc3d6814e8083286c50a8a0915ea282c8838c4724aa019a01fc05301c60104019403780021a2c007807701b23ec43d087ad00ae00bc2e6803f00be0a6410f871d0dae080a017c0ff0812014c02c87c50f8e061401b8a0f137a46d45058a111a3e313c3c9802e806f014c0198ecd006d016657a87392641015e345806d00b5011e000868b1f62090410d929704060a6401f4041806e3b345358a751482042c6498cba804b07cc0928025018d00de5288a45148e234493e8af31a3e3da420c8ff302420e62019c9d3138e2ee44e1402f80062844013c74506a900861c18912801f00d4000400d8002173402f4009948a28d46548080800b10641928daf1fe62df41ae830e80070cec000c00300020752001c003000a00041238a29121e003450e8171063a2b240048165145e05446b3810102ae287c1248ae2801b000412380091452243c0b28a2f02a2359c0508f7314450016000803a800727c4000c00502ca0004001802701ca00840dd81af02fe01dc0cc819f18aa184c30881dd0146054400740038006009c00080e5004200340dd80a306da19140d7817f0b2600bc0f2831d05c631546b9842107d100be17a87ad0d061bac017808f0a9a4f8c90a816304b900be37587ad0d06500c260834f02ce058c008821d011900860018139001900563a680f0801f05c40a3400d800200ba001c00103c203940d7817f03ba028c0018199001a08d40b881be801b000400681f503c2028c0018199001e3efc1ea801506da30e200ac7ad0c2a070462d84271ab9003600081e10146000c0cc85f101ca06bc0bf800d046a015c82f81b90c9d0036007810f0f5a1bac3418615050a2c7c12180390f0a409c04793e3068e2e848ee825c800701dc007400182ca00140068071012e027400a86450012000401b818f00fa00cc048811300d235845b78d6702a2))) (q (q (ReplayFast.packedGroup 6 0xc403e800700460024322801d004e00b492a85671192004c029815100e60062016c12f149231546b98151034e0fa2013c005075e423c5188a3920c22dbc686885317d604c40c2888d0115007600980530006001453b8a4b13ce28ec88589cd003a34345c492551cea36fc098811b0c0a21a40d281c904aa24e409f80c5019201ec026816a8013001c00980531da64d540a880270af241840044027a0a604da011c0770005001e0038023145d001e0018023004e004c0028033005a07ac0038035002a02b40378161008d00d601a8a1c805b0204075874d1ef202b40b08055251600b2019c0050d06004c04080d5006607ac003803900fe027408a40398d063de4078806f0d8e0552019c0410e4a03aa011c0050006007c3a68f79001e05840114027800a0204143400f815a0204060400b818a0452003c06d00ca02aa001c165000600ec001807100a200141d78007014e025c07080cb0256502462a8d7305c20ab40f188b6800f001409c8003000e0244002802500a2010c0254007800600ec0018097000a059403880070272026a003c00302ca01c4002807d012e0204052809b009e3d7c02c400382ca004c001800b1b2a0f540038005023e00140058003001e290451b8a39024228ea007c003001607cc6ca8027030a003c00283af0bf2034c15a82b9007231240198a7c808f0204945840d069d009e16180ff01a2033423790ee8017001c00980030016009c0f5801324060014009834f08a2098c99f892d05d202bc02e402780160014003800300fa0094013816d1482029402c400b82860012003c00700c2011a003c00500c6000c009800700c2480c00540638d16020402f8241230101860038003001e00141d78265004e365c6ca81f3030a17c42fc80d3056a0ae401c85750e8a31247408a7700ce29f201cca6d1d0a47ac53740339b2a0ae40f985f90be206146cb800f0aea1d146248e8100ce29da013c0050026009400f87250f8a17c4228816d195218145768714800f092400180271b2a07cc1618006804f004c01c40038006004c002808100c2009c0f58a250186289a013c00300660124031802701fd018e00285cd001a03b4347817900c6483c8cd80a1081a4032013c00f1b2a365c99287c5004e06140098005075e298c52485f50c12034c6eb87930e89018600180050042011e5128d97008e3652010c08100fa016c08680e9004203dc19a83108067001400987ad022e03545958f050d1a02b40004003800a02047af868b0066000c3e383d500c204e4052805901fd01860028013010207ac05a882d18e2036c39182e901bd0166345800500260204012801f08a204b43028d2b1f06373c3f38d891989000e00280811ebe1a2c0098003080605b462d8119054203cc04c8087074d000e002804f049215cc07f800f002602f451280031451013e044801e80671a2c06a8725010a007c4968167005b114400b8b7f05d2038a003c1851b2e35bc068812521de312433b82b924ba046c06e88b3000e078c0a5402980fa01e421380b2804b109415081068043039c04f4013804a05940098a2f000a00a4009805900c21f14019802d0f8e0f5403580b7004228744648185009e0ebc4ec80d305563cfc03780151d0501ae0b0809503a6064a030c01302ca28bc009802d005200cc05b8a1d0e82008403a925500d5013e0098165016e01840278a2e80c3004c21a404f809e02dc02c8029006601d45ae80750026159c6dc88c90f8e30fc5c480290c8a00141d789d901a60c1c79f87910eda14aa02cc029006605940098059016e013c517807516ba01d42b38db911921f1c61f8b890052191400283af01a605440304075805a004c50f404f805200cc0274059800a020402c810f002610d405b402d8052171400282f500e900a60028081005a0a1c0098165145e00ac01440b7802628a2016c02d0f8a004c0b28a2f005643bc05b87150206004c6868b5d06ee287205bc02b21de03340098165145e00143d6846f02260c62016c01302ca28bc002802b010a00b405b8111174902de01580fd002600d2016c02d21dd02163928085017d00a601a804e800302dc0004003800600a2090c1cb0001047e154800081af035c000411d827a000200fc01f0001045e1c4800081ef03dc000411587960002079c0f30001027e04f800082272ea4000410f99820002086c1410001042e3c38000820f178c000407b80f60002080c345000101e603c800081f70a2400040f598220002078c57b0001021e043800081df3ec400040ed9ca60002044c089000103ae13a800081d309e400040e79a0e0002071cd270001037e08b800081bb000c10b40d590920002069c00306a9031e96080008187334400040bb89a6000205cc6a9000102d60fc8000816340ec00040af9d8e0002056cecb000102ae7d080008153351c00040a19722000204ec0ef000102560748000811f2a7c000408d86c20002045c00307c9020e1b3800081030cbc000407f87ea000203ec3eb00010196115800080c7087c000405f8436000202dc391000101661cb800080ab3294000404f80262872023ca27004f000c33b87c5030a00141d78fdd24ba009a01ac149144500ae5a38000804b00ec009c0130001003e012892a800b0594002800f2392003c00280bd0002037c015810f000a003c01d8a2f18da) (ReplayFast.packedGroup 4 0xc0088037059900460b28003002207540018013000a066400c81290e7204e40da40118006036401581d500320024345813900fa009400f8029014a04b462d801103b6362417984650e460f1c00b4019800600640cc80f901ca006c0cf8005000e004c686826e8037004c0028003033204a439c82c30369006600180f901ca006401581448033000c06c80ef1ebe067c00485b303c900260b28003001200fc0ea40098006039400181d50006001400c801b0272008400481e08037000c02280f900ae2a740098003033e06643b58013000a001c00d40198026001400187250e7203ac0944013800606ba000c7ad0226035408b8b2b0d1a0002005c003000a002661c8198800f000c0ee40058146000e0b280070076001403e8007012e004c04980230122000c341807101020a1c03481051cea240406784ad0272029c6b98413011e4cfc0b0807b017601bc0b183350269001e00380030012004c05e4009800a004c0548dd0800f00245178009000600140408287000e01dc01a86450026014c0028081143a289c4df8a1f17124954084813109aa21a43e381c907aa002c49c4009800600140408287000e004c02983af006200244e98a7d14a227b408280231482495448084ad1506214c46480d31e7e156c3b1814c801300140018081050e)) (q (ReplayFast.packedGroup 3 0x2400280070252334c6ca85fb01a5002e0078003002a03e4000800b03c2002402d807d010200f4080805f023a058c99f868d067212dc06380d7166d0006001800f0012005407c807d0402012409480e5017200043508205002e100c040807d01060274085808d0b9a05e400685412346466c20685610885005e0018013085a004200ac0130006004471f80e48023002400181ba801f0024002800306d900260b2800301ca075400180150012004400f81390e9a08d4626800e802b050c004c16500060754001801701ca03e4008802f033e000c008800903ca1ba400a80fb01ea02c42d98144802f000c0f080e501f2) (ReplayFast.packedGroup 2 0x2ca00240018005000e0044009800f00160664000800d01020a1c0cf83af01ca132c4298beb1192061406982af0e0e1c1433e8003002603940a88b6f1a1a14b4276400d800600241de80e4801701dc000c00303aa00240018005001e005410081290002066400581e50e861a8410880030022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h100 h105 h110 h115 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3261 u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z837 65),Z4060,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1520,(R Z2353 u45 45)⟩,⟨⟨(R u71 Z301 71),Z3521,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,(R Z4163 u120 120),Z1003,Z1003⟩,(R u65 Z1676 65),(R Z2511 u51 51)⟩,⟨⟨(R u27 Z480 27),Z3904,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1158,(R Z1900 u69 69),Z2713⟩,⟨⟨(R u6 Z650 6),Z3981,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1379 27),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u115 Z2849 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3316 u120 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,(R (R Z4093 u32 32) u45 45),Z878,Z878⟩,(R u27 Z1553 27),Z2413⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3633,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1045,Z1727,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z539,Z3924,Z539,Z539⟩,(R u57 Z1225 57),(R u70 Z1944 70),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z701 7),Z4001,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1420,Z2201,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3375,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u115 Z928 115),Z4122,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1617,Z2433⟩,⟨⟨(R u65 Z411 65),Z3697,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1089 70),(R u115 Z1786 115),(R u115 Z2621 115)⟩,⟨⟨Z569,Z3943,Z569,Z569⟩,Z1280,(R u71 Z1993 71),Z2768⟩,⟨⟨Z743,Z4021,Z743,Z743⟩,Z1460,(R u100 Z2254 100),Z3158⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3441,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,Z4140,Z980,Z980⟩,Z1635,Z2471⟩,⟨⟨Z451,Z3820,Z451,Z451⟩,(R u7 Z1124 7),(R u100 Z1847 100),(R u115 Z2644 115)⟩,⟨⟨Z616,Z3963,Z616,Z616⟩,(R Z1317 u122 122),(R u100 Z2042 100),(R Z2805 u120 120)⟩,⟨⟨(R u1 Z795 1),Z4040,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,Z2272,Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3294,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z4079,Z849,Z849⟩,Z1526,Z2388⟩,⟨⟨(R u71 Z309 71),Z3546,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z4167,Z1019,Z1019⟩,Z1693,(R u121 Z2523 121)⟩,⟨⟨(R u27 Z493 27),Z3908,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1184 u32 32),(R u6 Z1912 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u70 Z664 70),Z3987,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R (R Z2165 u105 105) u110 110),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3320,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,(R (R Z4098 u32 32) u120 120),Z886,Z886⟩,Z1564,Z2418⟩,⟨⟨(R u1 Z370 1),Z3641,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1055 u69 69),Z1736,Z2570⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3930,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),Z1958,Z2755⟩,⟨⟨(R u71 Z714 71),(R Z4007 u120 120),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1424 u91 91),Z2214,(R u121 (R u115 Z3036 115) 121)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3382,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z951,Z4127,Z951,Z951⟩,Z1622,Z2439⟩,⟨⟨Z425,Z3749,Z425,Z425⟩,(R u70 Z1097 70),(R u100 Z1829 100),(R u115 Z2626 115)⟩,⟨⟨Z577,Z3947,Z577,Z577⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z2000 71),Z2779⟩,⟨⟨(R Z763 u32 32),Z4025,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1471,(R u100 Z2258 100),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3469,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z4145,Z984,Z984⟩,Z1639,(R Z2482 u110 110)⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,(R u7 Z1130 7),(R u100 Z1851 100),(R u115 (R u100 Z2676 100) 115)⟩,⟨⟨Z625,Z3969,Z625,Z625⟩,(R Z1321 u122 122),(R u57 Z2072 57),Z2810⟩,⟨⟨(R u1 Z804 1),Z4045,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1507 u32 32),(R (R Z2326 u110 110) u125 125),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3302,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z4083,Z858,Z858⟩,Z1533,Z2399⟩,⟨⟨(R u71 Z313 71),Z3601,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1028 u5 5),Z1710,(R u121 Z2531 121)⟩,⟨⟨Z507,(R Z3914 u32 32),Z507,Z507⟩,Z1194,(R u6 Z1920 6),Z2732⟩,⟨⟨(R u70 Z676 70),Z3993,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,(R (R Z2169 u110 110) u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z88,Z3324,Z88,Z88⟩,⟨Z895,Z4113,Z895,Z895⟩,Z1576,Z2422⟩,⟨⟨(R u1 Z383 1),Z3651,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1067 6),(R (R Z1769 u36 36) u51 51),Z2580⟩,⟨⟨Z557,Z3934,Z557,Z557⟩,(R u121 Z1251 121),(R u7 Z1968 7),Z2759⟩,⟨⟨(R u71 Z723 71),Z4011,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1430,(R Z2219 u105 105),Z3083⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3388,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z963,Z4131,Z963,Z963⟩,Z1626,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z434,Z3756,Z434,Z434⟩,(R u70 Z1103 70),(R u100 Z1835 100),(R u115 Z2632 115)⟩,⟨⟨(R Z601 u5 5),(R Z3953 u32 32),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1295 u58 58) u154 154),Z2005,Z2787⟩,⟨⟨Z777,Z4030,Z777,Z777⟩,(R Z1479 u125 125),Z2262,Z3199⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3491,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z4150,Z990,Z990⟩,(R u1 Z1649 1),Z2486⟩,⟨⟨Z468,Z3896,Z468,Z468⟩,(R u71 Z1144 71),Z1881,(R u115 (R u100 Z2683 100) 115)⟩,⟨⟨(R Z631 u69 69),Z3973,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R Z2086 u45 45),Z2821⟩,⟨⟨(R Z814 u145 145),(R Z4050 u32 32),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1511,Z2341,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3311 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z4088,Z868,Z868⟩,(R u27 Z1547 27),Z2409⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3608,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1037,(R u100 Z1721 100),Z2548⟩,⟨⟨(R Z525 u91 91),Z3920,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1215 u120 120),(R u6 Z1925 6),Z2742⟩,⟨⟨(R u7 Z694 7),(R Z3997 u45 45),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3352,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z900 27),Z4118,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1585 u91 91),Z2429⟩,⟨⟨(R u65 Z399 65),Z3670,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1074 6),(R u100 Z1777 100),(R Z2589 u122 122)⟩,⟨⟨Z563,Z3938,Z563,Z563⟩,(R Z1263 u91 91),(R u7 Z1977 7),Z2764⟩,⟨⟨(R u71 Z730 71),Z4015,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1453 u61 61) u157 157),Z2250,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3415,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z976 u52 52) u148 148),(R (R Z4136 u45 45) u120 120),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1631,Z2467⟩,⟨⟨Z443,Z3810,Z443,Z443⟩,(R u7 Z1116 7),(R u100 Z1840 100),(R u115 Z2640 115)⟩,⟨⟨Z609,Z3959,Z609,Z609⟩,Z1301,(R Z2033 u36 36),(R Z2800 u120 120)⟩,⟨⟨Z786,(R Z4035 u32 32),Z786,Z786⟩,Z1487,(R u100 Z2266 100),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3501,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,Z4159,Z999,Z999⟩,(R u1 Z1656 1),(R u57 Z2496 57)⟩,⟨⟨Z473,Z3900,Z473,Z473⟩,(R u71 Z1152 71),Z1889,(R u100 Z2693 100)⟩,⟨⟨(R u6 Z642 6),Z3977,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z2126,(R u115 Z2844 115)⟩,⟨⟨(R u65 Z828 65),Z4055,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1516,Z2346,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3263 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,Z4061,Z840,Z840⟩,Z1522,(R Z2354 u45 45)⟩,⟨⟨(R u71 Z302 71),Z3522,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,(R Z4164 u120 120),Z1004,Z1004⟩,(R u65 Z1679 65),(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z481,Z3905,Z481,Z481⟩,Z1163,(R Z1901 u69 69),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u6 Z651 6),Z3982,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1383 27),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u115 Z2850 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3317,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,(R Z4094 u32 32),Z880,Z880⟩,(R Z1558 u32 32),Z2414⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3635,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1048,(R u100 Z1730 100),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3925,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1226 57),(R u70 Z1947 70),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z703 7),Z4002,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,Z2202,(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z141,Z3376,Z141,Z141⟩,⟨(R u115 Z931 115),(R Z4123 u45 45),(R u115 Z931 115),(R u115 Z931 115)⟩,Z1619,Z2434⟩,⟨⟨(R Z417 u105 105),Z3742,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1091 70),(R u115 Z1789 115),(R u115 Z2623 115)⟩,⟨⟨Z574,Z3944,Z574,Z574⟩,Z1281,(R u71 Z1994 71),Z2770⟩,⟨⟨Z746,Z4022,Z746,Z746⟩,Z1462,Z2255,Z3178⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3443,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z4142,Z981,Z981⟩,Z1636,Z2478⟩,⟨⟨Z453,Z3823,Z453,Z453⟩,(R u7 Z1126 7),(R u100 Z1848 100),(R u115 Z2645 115)⟩,⟨⟨Z618,Z3964,Z618,Z618⟩,(R Z1318 u122 122),(R u100 Z2048 100),Z2806⟩,⟨⟨(R u1 Z798 1),Z4041,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,Z2317,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3296,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z852,Z4080,Z852,Z852⟩,Z1528,Z2389⟩,⟨⟨(R u71 Z310 71),Z3550,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1022,Z1698,(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z496,Z3911,Z496,Z496⟩,(R Z1187 u32 32),(R u6 Z1914 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z667 70),Z3988,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3321,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,(R Z4099 u32 32),Z889,Z889⟩,Z1569,Z2419⟩,⟨⟨(R u1 Z373 1),Z3642,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1057,Z1744,Z2571⟩,⟨⟨Z554,(R Z3931 u120 120),Z554,Z554⟩,(R u57 Z1234 57),(R u7 Z1962 7),Z2756⟩,⟨⟨(R u71 Z717 71),(R Z4008 u120 120),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1425 u91 91),Z2216,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z188,Z3384,Z188,Z188⟩,⟨Z952,(R Z4128 u120 120),Z952,Z952⟩,Z1623,Z2444⟩,⟨⟨Z428,Z3750,Z428,Z428⟩,(R u70 Z1099 70),(R u100 Z1832 100),(R u115 Z2627 115)⟩,⟨⟨Z578,Z3948,Z578,Z578⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z2002 71),Z2784⟩,⟨⟨Z768,Z4027,Z768,Z768⟩,(R Z1476 u125 125),Z2259,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3470,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z985,Z4146,Z985,Z985⟩,Z1640,(R Z2483 u110 110)⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,(R Z1132 u151 151),Z1852,(R u115 Z2677 115)⟩,⟨⟨(R Z627 u69 69),Z3970,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1328 27),(R u57 Z2074 57),Z2814⟩,⟨⟨(R u1 Z806 1),Z4046,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1508,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3303,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z4085,Z860,Z860⟩,Z1534,Z2401⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3602,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1032,(R Z1715 u36 36),(R u121 Z2532 121)⟩,⟨⟨Z513,Z3917,Z513,Z513⟩,Z1200,(R u6 Z1921 6),Z2736⟩,⟨⟨(R Z682 u110 110),Z3994,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1413,Z2170,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,(R Z4114 u45 45),Z896,Z896⟩,(R Z1581 u91 91),Z2424⟩,⟨⟨(R u1 Z386 1),Z3661,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1069 6),(R u100 Z1773 100),Z2583⟩,⟨⟨Z558,Z3935,Z558,Z558⟩,(R u121 Z1252 121),(R u7 Z1971 7),Z2760⟩,⟨⟨(R u71 Z726 71),Z4012,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,(R Z2220 u105 105),Z3096⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3390,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z972 u148 148),(R Z4132 u45 45),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1627,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z437,Z3767,Z437,Z437⟩,Z1105,(R u100 Z1837 100),(R u115 Z2636 115)⟩,⟨⟨(R (R Z602 u5 5) u45 45),(R Z3954 u32 32),(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1296,Z2011,Z2788⟩,⟨⟨Z778,Z4031,Z778,Z778⟩,(R Z1480 u125 125),(R u100 Z2263 100),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3495,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z991,Z4151,Z991,Z991⟩,(R u1 Z1650 1),(R Z2487 u110 110)⟩,⟨⟨Z469,Z3897,Z469,Z469⟩,(R u71 Z1146 71),Z1883,(R u100 Z2687 100)⟩,⟨⟨Z633,Z3974,Z633,Z633⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),Z2117,(R Z2829 u51 51)⟩,⟨⟨(R u65 Z821 65),Z4052,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2342,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3312 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z4089,Z873,Z873⟩,Z1549,Z2410⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3611,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1039,(R u100 Z1722 100),Z2551⟩,⟨⟨(R Z526 u91 91),(R Z3921 u45 45),(R Z526 u91 91),(R Z526 u91 91)⟩,Z1216,(R u70 Z1935 70),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z695 7),(R Z3998 u45 45),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3353,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z903 27),(R Z4119 u120 120),(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1586 u91 91),Z2430⟩,⟨⟨(R u65 Z402 65),Z3689,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u6 Z1076 6),(R u115 (R u100 Z1778 100) 115),(R Z2591 u122 122)⟩,⟨⟨Z564,Z3940,Z564,Z564⟩,Z1269,(R u7 Z1978 7),Z2765⟩,⟨⟨(R u71 Z732 71),Z4016,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1454 u61 61) u157 157),(R u100 Z2251 100),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3417,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z977 u52 52) u148 148),(R Z4137 u45 45),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1632,Z2468⟩,⟨⟨Z446,Z3816,Z446,Z446⟩,(R u7 Z1118 7),(R u100 Z1841 100),(R u115 Z2641 115)⟩,⟨⟨Z610,Z3960,Z610,Z610⟩,Z1303,(R Z2034 u36 36),(R Z2801 u120 120)⟩,⟨⟨Z787,Z4037,Z787,Z787⟩,Z1488,(R u100 Z2267 100),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3505,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z4160,Z1000,Z1000⟩,(R u1 Z1658 1),(R u57 Z2497 57)⟩,⟨⟨Z474,Z3901,Z474,Z474⟩,(R u71 Z1153 71),Z1890,Z2700⟩,⟨⟨(R u6 Z644 6),Z3978,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,Z2135,(R u115 Z2845 115)⟩,⟨⟨(R u65 Z830 65),Z4056,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,Z2348,(R Z3258 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3291,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z4062,Z845,Z845⟩,Z1523,Z2382⟩,⟨⟨(R u71 Z303 71),Z3524,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1009,Z4165,Z1009,Z1009⟩,(R u65 Z1685 65),(R u121 Z2519 121)⟩,⟨⟨(R u27 Z484 27),Z3906,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1170,(R Z1902 u69 69),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u6 Z653 6),Z3983,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1384 27),Z2158,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3318,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,(R Z4095 u32 32),Z882,Z882⟩,Z1562,Z2415⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3637,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1051 u69 69),(R u100 Z1731 100),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3926,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1950 70),Z2753⟩,⟨⟨(R u7 Z704 7),Z4005,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1422 u91 91),Z2204,(R u121 (R u115 Z3027 115) 121)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3378,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u115 Z937 115),Z4124,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1620,Z2435⟩,⟨⟨Z421,Z3743,Z421,Z421⟩,(R u70 Z1093 70),(R u100 Z1827 100),(R u115 Z2624 115)⟩,⟨⟨Z575,Z3945,Z575,Z575⟩,Z1283,(R u71 Z1997 71),Z2771⟩,⟨⟨Z752,(R Z4023 u45 45),Z752,Z752⟩,Z1466,Z2256,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3445,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z982,(R Z4143 u120 120),Z982,Z982⟩,Z1637,Z2480⟩,⟨⟨Z454,Z3824,Z454,Z454⟩,(R u7 Z1127 7),(R u100 Z1849 100),(R u115 Z2646 115)⟩,⟨⟨Z619,Z3965,Z619,Z619⟩,(R Z1319 u122 122),(R Z2061 u120 120),Z2808⟩,⟨⟨(R u1 Z800 1),Z4043,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1502 u32 32),(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3297,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,(R Z4081 u45 45),Z854,Z854⟩,Z1531,Z2390⟩,⟨⟨(R u71 Z311 71),Z3598,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1025 u5 5),Z1699,(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z501,Z3912,Z501,Z501⟩,(R Z1189 u32 32),(R u6 Z1915 6),Z2729⟩,⟨⟨(R u70 Z670 70),(R Z3989 u32 32),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,(R (R Z2167 u105 105) u122 122),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3322,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,(R Z4100 u32 32),Z892,Z892⟩,Z1570,Z2420⟩,⟨⟨(R u1 Z377 1),Z3644,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1063 6),Z1746,Z2574⟩,⟨⟨Z555,(R Z3932 u120 120),Z555,Z555⟩,(R u57 Z1235 57),(R u7 Z1965 7),Z2757⟩,⟨⟨(R u71 Z720 71),Z4009,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1426 u91 91),(R Z2217 u105 105),(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3385,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z4129,Z954,Z954⟩,Z1624,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z431,Z3752,Z431,Z431⟩,(R u70 Z1100 70),(R u100 Z1833 100),(R u115 Z2628 115)⟩,⟨⟨Z579,Z3951,Z579,Z579⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z2003 71),Z2785⟩,⟨⟨Z771,(R Z4028 u120 120),Z771,Z771⟩,(R Z1477 u125 125),(R u100 Z2260 100),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3472,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z4148,Z986,Z986⟩,(R u1 Z1644 1),(R Z2484 u110 110)⟩,⟨⟨Z463,Z3868,Z463,Z463⟩,(R u71 Z1139 71),(R (R Z1874 u5 5) u45 45),(R u115 (R u100 Z2681 100) 115)⟩,⟨⟨(R Z628 u69 69),(R Z3971 u120 120),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1334 27),(R u57 Z2078 57),Z2815⟩,⟨⟨(R u1 Z808 1),Z4047,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1509,(R (R Z2328 u105 105) u125 125),Z3242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,(R Z4086 u120 120),Z863,Z863⟩,(R u27 Z1545 27),(R Z2404 u45 45)⟩,⟨⟨Z315,Z3603,Z315,Z315⟩,Z1034,(R Z1716 u36 36),Z2541⟩,⟨⟨(R Z521 u91 91),Z3918,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1212 u120 120),(R u6 Z1923 6),Z2738⟩,⟨⟨Z686,Z3995,Z686,Z686⟩,Z1414,Z2183,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z4115,Z897,Z897⟩,(R Z1582 u91 91),Z2425⟩,⟨⟨(R Z391 u137 137),Z3663,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1071 6),(R u100 Z1774 100),Z2586⟩,⟨⟨Z560,Z3936,Z560,Z560⟩,(R u121 Z1260 121),(R u7 Z1973 7),Z2761⟩,⟨⟨(R u71 Z727 71),Z4013,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1450 u61 61) u157 157),Z2221,Z3097⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3412,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z973 u52 52) u148 148),(R Z4133 u45 45),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1628,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z440,Z3769,Z440,Z440⟩,Z1110,(R u100 Z1838 100),(R u115 Z2637 115)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3957,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1297,Z2019,Z2796⟩,⟨⟨Z781,Z4032,Z781,Z781⟩,Z1481,(R u100 Z2264 100),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3498,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,Z4152,Z992,Z992⟩,(R u1 Z1653 1),Z2488⟩,⟨⟨Z471,Z3898,Z471,Z471⟩,(R u71 Z1148 71),Z1884,Z2688⟩,⟨⟨(R u6 Z638 6),Z3975,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2122,(R Z2832 u51 51)⟩,⟨⟨(R u65 Z824 65),Z4053,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2343,Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3314 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,(R Z4091 u32 32),Z875,Z875⟩,Z1550,Z2411⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1041,Z1724,Z2560⟩,⟨⟨Z527,(R Z3922 u45 45),Z527,Z527⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1938 70),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3999,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1418,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3372,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z921 u51 51),Z4120,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1614,Z2431⟩,⟨⟨(R u65 Z405 65),Z3690,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1077 6),(R u115 (R u100 Z1780 100) 115),(R Z2592 u122 122)⟩,⟨⟨Z565,Z3941,Z565,Z565⟩,Z1274,(R u71 Z1988 71),Z2766⟩,⟨⟨Z735,Z4018,Z735,Z735⟩,Z1456,Z2252,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3424,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,(R Z4138 u45 45),Z978,Z978⟩,Z1633,Z2469⟩,⟨⟨Z448,Z3817,Z448,Z448⟩,(R u7 Z1120 7),(R u100 Z1844 100),(R u115 Z2642 115)⟩,⟨⟨Z612,(R Z3961 u45 45),Z612,Z612⟩,Z1307,(R u100 Z2038 100),(R Z2802 u120 120)⟩,⟨⟨Z789,Z4038,Z789,Z789⟩,Z1490,Z2268,(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3517,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z4161,Z1001,Z1001⟩,(R u65 Z1670 65),(R u57 Z2505 57)⟩,⟨⟨(R u27 Z477 27),Z3902,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1155 71),Z1892,Z2704⟩,⟨⟨(R u6 Z647 6),Z3979,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1377 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2846⟩,⟨⟨(R u65 Z832 65),Z4058,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1518,(R Z2351 u45 45),(R Z3259 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3293,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,(R Z4077 u32 32),Z847,Z847⟩,Z1525,Z2387⟩,⟨⟨(R u71 Z308 71),Z3545,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z4166,Z1013,Z1013⟩,(R Z1687 u105 105),(R u121 Z2522 121)⟩,⟨⟨(R u27 Z490 27),Z3907,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1176,Z1905,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u70 Z661 70),Z3984,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1385 27),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2862⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3319,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,(R Z4097 u32 32),Z884,Z884⟩,Z1563,Z2416⟩,⟨⟨Z368,Z3639,Z368,Z368⟩,(R Z1053 u69 69),(R u100 Z1733 100),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3929,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 (R u27 Z1231 27) 57),(R Z1952 u110 110),Z2754⟩,⟨⟨(R u7 Z706 7),Z4006,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1423 u91 91),Z2213,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3380,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z945 u91 91),Z4125,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1621,Z2437⟩,⟨⟨Z424,Z3746,Z424,Z424⟩,(R u70 Z1095 70),(R u100 Z1828 100),(R u115 Z2625 115)⟩,⟨⟨Z576,Z3946,Z576,Z576⟩,Z1286,(R u71 Z1999 71),Z2776⟩,⟨⟨(R Z760 u32 32),Z4024,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1468,(R u100 Z2257 100),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3446,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z983,Z4144,Z983,Z983⟩,Z1638,Z2481⟩,⟨⟨Z457,Z3825,Z457,Z457⟩,(R u7 Z1129 7),(R u100 Z1850 100),(R u115 Z2675 115)⟩,⟨⟨Z622,Z3966,Z622,Z622⟩,(R Z1320 u122 122),(R u57 Z2067 57),Z2809⟩,⟨⟨(R u1 Z802 1),(R Z4044 u120 120),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1505 u32 32),(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3300,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z4082,Z856,Z856⟩,Z1532,Z2392⟩,⟨⟨(R u71 Z312 71),Z3599,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1027 u5 5),Z1701,(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z504,(R Z3913 u32 32),Z504,Z504⟩,Z1191,(R u6 Z1918 6),Z2730⟩,⟨⟨(R u70 Z673 70),(R Z3990 u32 32),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3323,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,(R Z4101 u32 32),Z894,Z894⟩,Z1575,Z2421⟩,⟨⟨(R u1 Z379 1),Z3645,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1065 6),Z1757,Z2579⟩,⟨⟨Z556,Z3933,Z556,Z556⟩,(R u121 Z1249 121),(R u7 Z1967 7),Z2758⟩,⟨⟨(R u71 Z721 71),Z4010,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,(R Z2218 u105 105),Z3052⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3386,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z957,Z4130,Z957,Z957⟩,Z1625,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z433,Z3754,Z433,Z433⟩,(R u70 Z1102 70),(R u100 Z1834 100),(R u115 Z2629 115)⟩,⟨⟨Z580,Z3952,Z580,Z580⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2004 71),Z2786⟩,⟨⟨Z775,Z4029,Z775,Z775⟩,(R Z1478 u125 125),Z2261,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3488,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z989,(R Z4149 u120 120),Z989,Z989⟩,(R u1 Z1647 1),(R Z2485 u110 110)⟩,⟨⟨Z466,Z3895,Z466,Z466⟩,(R u71 Z1142 71),Z1880,(R u115 Z2682 115)⟩,⟨⟨(R Z630 u69 69),(R Z3972 u120 120),(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1339 27),(R u57 Z2080 57),Z2820⟩,⟨⟨(R u1 Z811 1),Z4049,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1510,Z2340,Z3243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3309,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z4087,Z866,Z866⟩,(R u27 Z1546 27),(R Z2408 u45 45)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3606,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1035,(R u100 Z1720 100),Z2547⟩,⟨⟨(R Z524 u91 91),Z3919,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1214 u120 120),(R u6 Z1924 6),Z2739⟩,⟨⟨(R u7 Z691 7),Z3996,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,Z2185,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3351,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z4116,Z898,Z898⟩,(R Z1583 u91 91),Z2427⟩,⟨⟨(R u65 Z396 65),Z3668,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1073 6),(R u115 (R u100 Z1775 100) 115),(R Z2588 u122 122)⟩,⟨⟨Z561,Z3937,Z561,Z561⟩,(R u121 Z1261 121),(R u7 Z1976 7),Z2762⟩,⟨⟨(R u71 Z729 71),Z4014,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1451 u61 61) u157 157),(R Z2222 u105 105),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3413,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z975 u52 52) u148 148),(R Z4135 u45 45),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1629,Z2466⟩,⟨⟨Z442,Z3773,Z442,Z442⟩,(R u7 Z1113 7),(R u100 Z1839 100),(R u115 Z2638 115)⟩,⟨⟨Z607,Z3958,Z607,Z607⟩,Z1298,Z2025,Z2797⟩,⟨⟨Z784,Z4034,Z784,Z784⟩,Z1486,Z2265,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3500,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z998,(R Z4158 u120 120),Z998,Z998⟩,(R u1 Z1655 1),(R u57 Z2493 57)⟩,⟨⟨Z472,Z3899,Z472,Z472⟩,(R u71 Z1150 71),Z1886,(R u100 Z2689 100)⟩,⟨⟨(R u6 Z641 6),Z3976,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2124,(R u115 Z2843 115)⟩,⟨⟨(R u65 Z826 65),(R Z4054 u45 45),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,Z2345,Z3247⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3315 u120 120),Z35,Z35⟩,⟨Z876,(R Z4092 u32 32),Z876,Z876⟩,(R u27 Z1552 27),Z2412⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3632,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1043,Z1725,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z528,Z3923,Z528,Z528⟩,(R u57 Z1223 57),(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z700 7),Z4000,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1419,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3373,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z4121,Z925,Z925⟩,Z1616,Z2432⟩,⟨⟨(R u65 Z408 65),Z3696,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1086 70),(R u115 Z1784 115),(R Z2593 u122 122)⟩,⟨⟨Z568,Z3942,Z568,Z568⟩,Z1277,(R u71 Z1991 71),Z2767⟩,⟨⟨Z739,(R Z4019 u32 32),Z739,Z739⟩,Z1457,Z2253,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3425,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,(R Z4139 u45 45),Z979,Z979⟩,Z1634,Z2470⟩,⟨⟨Z450,Z3818,Z450,Z450⟩,(R u7 Z1122 7),(R u100 Z1846 100),(R u115 Z2643 115)⟩,⟨⟨Z613,(R Z3962 u45 45),Z613,Z613⟩,Z1312,Z2039,(R Z2803 u120 120)⟩,⟨⟨Z792,(R Z4039 u45 45),Z792,Z792⟩,Z1491,(R u100 Z2269 100),Z3211⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3519,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,(R Z4162 u120 120),Z1002,Z1002⟩,(R u65 Z1673 65),(R u57 Z2506 57)⟩,⟨⟨Z478,Z3903,Z478,Z478⟩,(R u71 Z1156 71),Z1895,Z2707⟩,⟨⟨(R u6 Z648 6),Z3980,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1378 27),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2847⟩,⟨⟨(R u65 Z835 65),(R Z4059 u120 120),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1519,(R Z2352 u45 45),(R Z3260 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
