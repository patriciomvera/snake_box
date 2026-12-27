import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1974385) (lf 286739) (lf 286739)) (node (lf 31339370061861) (lf 3178861) (lf 31339370061861) (lf 31339370061861)) (lf 140200551833775) (lf 122610245001371)) (node (node (lf 99516339626131) (lf 16980476124) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 140202699612319)) (node (node (lf 102815008776339) (lf 3244315) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 1867876) (lf 29140480991253) (lf 29140480991253)) (lf 14832738507) (lf 128108474179749)) (node (node (lf 3422855203) (lf 3342661) (lf 3422855203) (lf 3422855203)) (lf 101716973658265) (lf 14698586323) (lf 59930565189709))) (node (node (node (lf 13423149193) (lf 132507057660081) (lf 13423149193) (lf 13423149193)) (node (lf 128105521225897) (lf 3506547) (lf 128105521225897) (lf 128105521225897)) (lf 5570601027) (lf 68725718605853)) (node (node (lf 1252030385236402194) (lf 140203706269886) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12819226795) (lf 131953475846196) (lf 12819226795) (lf 12819226795)) (lf 119311039013061) (lf 123710025212121)) (node (node (lf 6241624093) (lf 3375401) (lf 6241624093) (lf 6241624093)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (lf 7449731147) (lf 132506789388489)) (node (node (lf 1351717) (lf 3457357) (lf 1351717) (lf 1351717)) (lf 11584834534455804051498) (lf 121510330785989) (lf 132507057873101))) (node (node (node (lf 13825851550) (lf 1859763) (lf 13825851550) (lf 13825851550)) (node (lf 102816082665643) (lf 3473789) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 121510733455517)) (node (node (lf 10330428900450345582600) (lf 3383707) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030849705) (lf 109963645616186) (lf 132503030849705) (lf 132503030849705)) (lf 58829979623499) (lf 1859683)) (node (node (lf 4228112407) (lf 3391797) (lf 4228112407) (lf 4228112407)) (node (lf 7010591510958326464662) (lf 139654620758136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1712209) (lf 61030211084387)) (node (node (lf 99517413531813) (lf 3178845) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860085) (lf 119311307448473) (lf 8855504637150434525356))) (node (node (node (lf 12013756563) (lf 136904835801273) (lf 12013756563) (lf 12013756563)) (node (lf 4094009387) (lf 1245208) (lf 4094009387) (lf 4094009387)) (lf 117111747289283) (lf 1826911)) (node (node (lf 7969714099905612644488) (lf 3391763) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840787) (lf 128656283091016) (lf 3959840787) (lf 3959840787)) (lf 981897982156300482) (lf 1876069)) (node (node (lf 53328528793625) (lf 3391803) (lf 53328528793625) (lf 53328528793625)) (lf 66524279021593) (lf 132505178595529) (lf 130307900137643)) (node (node (lf 3691372583) (lf 3391845) (lf 3691372583) (lf 3691372583)) (lf 11732696719070832476190) (lf 52232909905995) (lf 69826438324271)))) (node (node (node (node (lf 1335443) (lf 1657386792662171696) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145800) (lf 3342701) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12819308705) (lf 999920078253801626)) (node (node (lf 117108525703317) (lf 210015244632158) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 136350717116456) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 1144037465621381278)) (node (node (lf 837756402579759250) (lf 3211553) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782372) (lf 2064508) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906513101) (lf 1044961022799544484)) (node (node (lf 6644129827) (lf 3293511) (lf 6644129827) (lf 6644129827)) (lf 16711622825) (lf 14698569875) (lf 68727060930661))) (node (node (node (lf 147339658756124) (lf 8892402629997261095088) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034123428) (lf 3408249) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 68725987057741)) (node (node (lf 100615985488019) (lf 3195139) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 102266795671606) (lf 16040583343) (lf 16040583343)) (lf 128106595131529) (lf 123710025179297)) (node (node (lf 10805813397) (lf 3522857) (lf 10805813397) (lf 10805813397)) (node (lf 34638307581975) (lf 131956697071716) (lf 34638307581975) (lf 34638307581975)) (lf 100949364644900102929465414) (lf 128108474212521)) (node (node (lf 29140078370853) (lf 3211601) (lf 29140078370853) (lf 29140078370853)) (lf 11584834533905444192282) (lf 121510599237781) (lf 130307900350637))) (node (node (node (lf 3422724115) (lf 16712130743) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 3383707) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 139103322218709)) (node (node (lf 101715631349911) (lf 3178765) (lf 101715631349911) (lf 101715631349911)) (node (lf 16174686381) (lf 123157785346106) (lf 16174686381) (lf 16174686381)) (lf 12175328513094859710530) (lf 6778806307)) (node (node (lf 10805829787) (lf 3522869) (lf 10805829787) (lf 10805829787)) (lf 9076653869361651826838) (lf 53331750395977) (lf 59930564976683)) (node (node (lf 810742502202319010) (lf 3162463) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570810909) (lf 136904298930329) (lf 1957999))) (node (node (node (lf 29138736029715) (lf 1121531562716496056) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 128653061865496) (lf 7315267629) (lf 7315267629)) (lf 125907840344261) (lf 69825498701903)) (node (node (lf 1269787) (lf 3277077) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 139651399532616) (lf 12148170899) (lf 12148170899)) (lf 5167996997) (lf 59930162274341)) (node (node (lf 10805829789) (lf 3277117) (lf 10805829789) (lf 10805829789)) (lf 101717107974313) (lf 132506252353741) (lf 129207851638955)) (node (node (lf 100617059377319) (lf 3539301) (lf 100617059377319) (lf 100617059377319)) (lf 12819325087) (lf 12765570287955625000986) (lf 140203907735787)))) (node (node (node (node (lf 1122313) (lf 132507192107241) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 3408241) (lf 92919941079177) (lf 92919941079177)) (lf 12752191664) (lf 53332555817045)) (node (node (lf 954848893111279762) (lf 1720444884026638398) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (lf 44535120437257) (lf 53332690051105)) (node (node (lf 1946378261) (lf 3391779) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 128657491050586) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8707854109071898132676) (lf 6644359207)) (node (node (lf 12013838499) (lf 3424585) (lf 12013838499) (lf 12013838499)) (lf 1531963) (lf 51132995624981) (lf 68727060930605))) (node (node (node (lf 13691617436) (lf 811091) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034107016) (lf 3506553) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161584323) (lf 105180088500219139439820828)) (node (node (lf 100066162565266) (lf 3293443) (lf 100066162565266) (lf 100066162565266)) (node (lf 62125695672361) (lf 119858981978166) (lf 62125695672361) (lf 62125695672361)) (lf 7969930299079227113608) (lf 123709890896033)) (node (node (lf 1302559) (lf 3260715) (lf 1302559) (lf 1302559)) (node (lf 11437260579116744491030) (lf 131957099724906) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040730831) (lf 136904835670185)) (node (node (lf 10773132750418941878306) (lf 3424597) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 102816351084699) (lf 990910679573217428) (lf 132507057823949))) (node (node (node (lf 5570256915) (lf 3080313) (lf 5570256915) (lf 5570256915)) (node (lf 129205167022243) (lf 3506559) (lf 129205167022243) (lf 129205167022243)) (lf 55531042086981) (lf 139103053717709)) (node (node (lf 88520954912905) (lf 3293453) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691421747) (lf 136351925076026) (lf 3691421747) (lf 3691421747)) (lf 129206509478091) (lf 7181459523)) (node (node (lf 10671579287) (lf 3473719) (lf 10671579287) (lf 10671579287)) (lf 31339772813337) (lf 12396644407632502292552) (lf 13355938164705535475754)) (node (node (lf 1026919682631073957) (lf 3342687) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 34638576148527) (lf 1117015867454554264) (lf 7584211023))) (node (node (node (lf 29139004497941) (lf 208915598770268) (lf 29139004497941) (lf 29139004497941)) (node (lf 90673421238059478307651620) (lf 139648178307096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1026932878649893058) (lf 12913153249393756454942)) (node (node (lf 10404224882845128286226) (lf 3277079) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 125358553464916) (lf 12550824099) (lf 12550824099)) (lf 6241787981) (lf 1603340847750348836)) (node (node (lf 10805813401) (lf 3277119) (lf 10805813401) (lf 10805813401)) (lf 12416639129) (lf 1080987069898670284) (lf 1062978719843958954)) (node (node (lf 100067236446375) (lf 3457383) (lf 100067236446375) (lf 100067236446375)) (lf 17114325175) (lf 122610379350227) (lf 140203907735727)))) (node (node (node (node (lf 145140367032329) (lf 132507192074417) (lf 145140367032329) (lf 145140367032329)) (node (lf 101716168335497) (lf 3359091) (lf 101716168335497) (lf 101716168335497)) (lf 12349472928) (lf 51133398294605)) (node (node (lf 1237015) (lf 140203773386943) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 119858847760436) (lf 11879702695) (lf 11879702695)) (lf 119310502125765) (lf 1585320401457348640)) (node (node (lf 4093911069) (lf 3227941) (lf 4093911069) (lf 4093911069)) (node (lf 101167217918100) (lf 139652607492186) (lf 101167217918100) (lf 101167217918100)) (lf 6376005711) (lf 196819158614054)) (node (node (lf 15235080355) (lf 3195211) (lf 15235080355) (lf 15235080355)) (lf 33539064487979) (lf 1531270608053633044) (lf 110016382146554406048989228))) (node (node (node (lf 148439304618014) (lf 2023651) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831861283) (lf 3375485) (lf 58827831861283) (lf 58827831861283)) (lf 15235342531) (lf 139103322218715)) (node (node (lf 18143619768329) (lf 3449251) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318524526761) (lf 131953610063926) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443753096) (lf 1013431976714764448)) (node (node (lf 6375612447) (lf 3178801) (lf 6375612447) (lf 6375612447)) (node (lf 135802102669463) (lf 136355548954736) (lf 135802102669463) (lf 135802102669463)) (lf 14966972615) (lf 1117020815994978472)) (node (node (lf 125905424130211) (lf 3359067) (lf 125905424130211) (lf 125905424130211)) (lf 102816283967642) (lf 123709622493385) (lf 139104127590605))) (node (node (node (lf 12013707411) (lf 25233924152) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064422562) (lf 100065759117336) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11953940565911115702338) (lf 9298167940976811344028)) (node (node (lf 119309428007061) (lf 3244303) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959873587) (lf 1638472) (lf 3959873587) (lf 3959873587)) (lf 120410416439491) (lf 15369789603)) (node (node (lf 14966579351) (lf 3227961) (lf 14966579351) (lf 14966579351)) (lf 66524279136281) (lf 114912858317001) (lf 131407546245323)) (node (node (lf 3154452519) (lf 3473761) (lf 3154452519) (lf 3154452519)) (lf 69823216705567) (lf 52233044189259) (lf 8523735147))) (node (node (node (lf 10182836931263069331474) (lf 1711436585126035516) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879686309) (lf 109962437656616) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 123710025195679)) (node (node (lf 120407194837147) (lf 3490073) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286643) (lf 138552693194836) (lf 33538930286643) (lf 33538930286643)) (lf 7315628109) (lf 130307497681093)) (node (node (lf 1008894837821505688) (lf 3490115) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 136901614297241) (lf 5704933443) (lf 68727060930667)) (node (node (lf 31338833174565) (lf 3391851) (lf 31338833174565) (lf 31338833174565)) (lf 105015911309471) (lf 121510733439131) (lf 1144046262788374702))))) (node (node (node (node (node (lf 548883) (lf 62129856946257) (lf 548883) (lf 548883)) (node (lf 89462576903014139050622984) (lf 3195245) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551833759) (lf 120410684874907)) (node (node (lf 117108525670547) (lf 16980476124) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 125355600674856) (lf 3288719403) (lf 3288719403)) (lf 13423403202) (lf 1144037465621479630)) (node (node (lf 120407194820755) (lf 3277083) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286629) (lf 1917034) (lf 33538930286629) (lf 33538930286629)) (lf 15906480331) (lf 130307497435301)) (node (node (lf 6644080675) (lf 3162439) (lf 6644080675) (lf 6644080675)) (lf 136901614280873) (lf 14295916739) (lf 59930565189677))) (node (node (node (lf 368669) (lf 132506789224625) (lf 368669) (lf 368669)) (node (lf 128104984289417) (lf 3539315) (lf 128104984289417) (lf 128104984289417)) (lf 6644342851) (lf 53332555767885)) (node (node (lf 87421443301523) (lf 1148553160883421374) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 136351522422836) (lf 16040452267) (lf 16040452267)) (lf 128107132035269) (lf 123710025212113)) (node (node (lf 10805813403) (lf 3408169) (lf 10805813403) (lf 10805813403)) (node (lf 34638441930803) (lf 138553498501216) (lf 34638441930803) (lf 34638441930803)) (lf 6375989319) (lf 132506789388457)) (node (node (lf 29139809902627) (lf 3408207) (lf 29139809902627) (lf 29139809902627)) (lf 11584834534455804051482) (lf 121510330785941) (lf 132507057873069))) (node (node (node (lf 1204243) (lf 1728691) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 3506557) (lf 129204361732267) (lf 129204361732267)) (lf 46734143692867) (lf 139103053766861)) (node (node (lf 88520954929301) (lf 3178761) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686383) (lf 116560715481146) (lf 16174686383) (lf 16174686383)) (lf 58829979639883) (lf 827491)) (node (node (lf 6375596055) (lf 3424565) (lf 6375596055) (lf 6375596055)) (node (lf 9076653869361651925158) (lf 139654889193596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53331750412361) (lf 61030211084331)) (node (node (lf 125905692598437) (lf 3195229) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860077) (lf 136903762026649) (lf 9298240007368015970476))) (node (node (node (lf 14161240211) (lf 136905708339416) (lf 14161240211) (lf 14161240211)) (node (lf 7315234859) (lf 119856968712216) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 53332690034767)) (node (node (lf 7969822186296669536392) (lf 3178773) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12282405043) (lf 131954818023496) (lf 12282405043) (lf 12282405043)) (lf 1053955576194228418) (lf 59930162520133)) (node (node (lf 53328528777241) (lf 3440955) (lf 53328528777241) (lf 53328528777241)) (lf 11511025036863824265240) (lf 132506252353743) (lf 131407411962059)) (node (node (lf 10846928735012546469922) (lf 3424613) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 11732696719070564040734) (lf 52232909905947) (lf 8523735119)))) (node (node (node (node (lf 1597587) (lf 13577312605488510795824) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218129416) (lf 3162479) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12819243169) (lf 990912328639266970)) (node (node (lf 117110136316053) (lf 210015244632126) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 138549740404776) (lf 3154468903) (lf 3154468903)) (lf 44535120453701) (lf 1144036915530023070)) (node (node (lf 981871590655615122) (lf 3277089) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782356) (lf 2080894) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738501) (lf 1062975421309026468)) (node (node (lf 87650737709102135901454371) (lf 3342663) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 16711622809) (lf 981901281160872082) (lf 62129722662989))) (node (node (node (lf 1417373) (lf 1085498367919390896) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 3424633) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97322144410151951708749891) (lf 68725987057693)) (node (node (lf 86871620378770) (lf 3219847) (lf 86871620378770) (lf 86871620378770)) (node (lf 8781505959783715651750) (lf 109963377180726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668971721) (lf 123710025113761)) (node (node (lf 14832378013) (lf 3162411) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579666835947558) (lf 136354743648356) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448523) (lf 136905372803273)) (node (node (lf 55528357437477) (lf 3342673) (lf 55528357437477) (lf 55528357437477)) (lf 105015911276715) (lf 119311307415701) (lf 139104127639757))) (node (node (node (lf 5570207763) (lf 17114783927) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 3408255) (lf 102816082649251) (lf 102816082649251)) (lf 46734412161093) (lf 123709890928797)) (node (node (lf 119307817394327) (lf 3195149) (lf 119307817394327) (lf 119307817394327)) (node (lf 16174686377) (lf 125356808634426) (lf 16174686377) (lf 16174686377)) (lf 12175328519692063694914) (lf 876643)) (node (node (lf 10805829783) (lf 3359031) (lf 10805829783) (lf 10805829783)) (lf 9076653868811560468630) (lf 62127843418185) (lf 61030076801099)) (node (node (lf 1026915284316102818) (lf 3211615) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 11658617006051033448476) (lf 136903761928345) (lf 7584211051))) (node (node (node (lf 46730922074131) (lf 136904768684216) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 131951596797976) (lf 4094009381) (lf 4094009381)) (lf 125908377215173) (lf 69825498701855)) (node (node (lf 50031738724379) (lf 3162391) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550856883) (lf 1736788) (lf 12550856883) (lf 12550856883)) (lf 6241755211) (lf 1603340847750594628)) (node (node (lf 123705863954589) (lf 3309885) (lf 123705863954589) (lf 123705863954589)) (lf 101717107974297) (lf 132506252353737) (lf 1071986469458690250)) (node (node (lf 100617059360931) (lf 3359079) (lf 100617059360931) (lf 100617059360931)) (lf 17114325179) (lf 12765570287955624935450) (lf 132507192090831)))) (node (node (node (node (lf 40134926082057) (lf 132507192107217) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 3441009) (lf 128104447402149) (lf 128104447402149)) (lf 12752191648) (lf 53332555817037)) (node (node (lf 954862087250813074) (lf 140204310388959) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449468967) (lf 109963242962996) (lf 7449468967) (lf 7449468967)) (lf 1477224663142154308) (lf 53332689952801)) (node (node (lf 4093878299) (lf 3457315) (lf 4093878299) (lf 4093878299)) (node (lf 101716973740181) (lf 131956025983066) (lf 101716973740181) (lf 101716973740181)) (lf 1695823) (lf 196819964149830)) (node (node (lf 15235063971) (lf 3457353) (lf 15235063971) (lf 15235063971)) (lf 34638710399027) (lf 46734814781461) (lf 68726792429645))) (node (node (node (lf 385055) (lf 811059) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 3539321) (lf 1400875) (lf 1400875)) (lf 15235326147) (lf 105181121531399715726983196)) (node (node (lf 1253401) (lf 3326211) (lf 1253401) (lf 1253401)) (node (lf 1369121227842879528) (lf 123157516910646) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 8560226109437932765320) (lf 123709622460577)) (node (node (lf 2214846491) (lf 3309867) (lf 2214846491) (lf 2214846491)) (node (lf 105015777091735) (lf 136355146301546) (lf 105015777091735) (lf 105015777091735)) (lf 13893198023) (lf 1117024664621449416)) (node (node (lf 10773348923201055662114) (lf 3473749) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 104466155454634) (lf 972894631594852500) (lf 132507057823917))) (node (node (node (lf 82814444134824463330082835) (lf 25233924152) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837765199746654370) (lf 3539327) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953868503918762827842) (lf 139103053717661)) (node (node (lf 101715631349909) (lf 3326221) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959857203) (lf 138550948364346) (lf 3959857203) (lf 3959857203)) (lf 120410282221763) (lf 7181459491)) (node (node (lf 12819095707) (lf 3522871) (lf 12819095707) (lf 12819095707)) (lf 66524279136309) (lf 12396716465226540220488) (lf 13355938164705535279146)) (node (node (lf 1368103) (lf 3375457) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 1117012018828214424) (lf 7584210991))) (node (node (node (lf 46731190542357) (lf 208915598770236) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 98967321215016) (lf 11879686315) (lf 11879686315)) (lf 1026937276696404162) (lf 12913288357382577569822)) (node (node (lf 10404368998033204142098) (lf 3375385) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 128657088397396) (lf 12550824083) (lf 12550824083)) (lf 7315529805) (lf 130307766132963)) (node (node (lf 123705863938201) (lf 3309887) (lf 123705863938201) (lf 123705863938201)) (lf 16711622839) (lf 1080987069898653896) (lf 1071985919098699946)) (node (node (lf 100067236438178) (lf 3506535) (lf 100067236438178) (lf 100067236438178)) (lf 17114325167) (lf 122610379350219) (lf 140203773485263)))) (node (node (node (node (lf 110512261243017) (lf 132507191877809) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 3391859) (lf 128105521160359) (lf 128105521160359)) (lf 1597507) (lf 68725718605909)) (node (node (lf 30238247673875) (lf 140204243271902) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 123157382692916) (lf 12819243183) (lf 12819243183)) (lf 128106595147973) (lf 12986944728738600452128)) (node (node (lf 6241394717) (lf 3309861) (lf 6241394717) (lf 6241394717)) (node (lf 828761849185206420) (lf 125359358771296) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449747535) (lf 196819963920422)) (node (node (lf 12013887651) (lf 3244363) (lf 12013887651) (lf 12013887651)) (lf 33539064487963) (lf 12544200348022960848916) (lf 110016824881924623630434348))) (node (node (node (lf 1433759) (lf 2023635) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 3391869) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161633475) (lf 123709890977949)) (node (node (lf 10330428900450345598996) (lf 3482023) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11879702701) (lf 136351656640566) (lf 11879702701) (lf 11879702701)) (lf 1663051) (lf 1013431976714698912)) (node (node (lf 2080595991) (lf 3211569) (lf 2080595991) (lf 2080595991)) (node (lf 105015642742935) (lf 138554572243056) (lf 105015642742935) (lf 105015642742935)) (lf 16040714439) (lf 1117024664621220008)) (node (node (lf 99517413499043) (lf 3391835) (lf 99517413499043) (lf 99517413499043)) (lf 855786745484361882) (lf 136904298930389) (lf 139104127590573))) (node (node (node (lf 10403111059) (lf 136905775456473) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 102264782405656) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 9298167940976811278492)) (node (node (lf 119307817394313) (lf 3260687) (lf 119307817394313) (lf 119307817394313)) (node (lf 3691405347) (lf 119860189937736) (lf 3691405347) (lf 3691405347)) (lf 129206509461699) (lf 15772442819)) (node (node (lf 14966841503) (lf 3277113) (lf 14966841503) (lf 14966841503)) (lf 31339638497305) (lf 123709085573325) (lf 131407546245291)) (node (node (lf 3691323431) (lf 3490145) (lf 3691323431) (lf 3691323431)) (lf 69823216672815) (lf 52233044189211) (lf 7449960527))) (node (node (node (lf 10182981046451145187346) (lf 16980476124) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906250925) (lf 116559507521576) (lf 15906250925) (lf 15906250925)) (lf 4899528771) (lf 140202833862863)) (node (node (lf 102814874558611) (lf 3522841) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638579221) (lf 139652204838996) (lf 31339638579221) (lf 31339638579221)) (lf 100344827939109294114947140) (lf 125909316706469)) (node (node (lf 1335331) (lf 3178821) (lf 1335331) (lf 1335331)) (lf 12416622761) (lf 5704933395) (lf 62129722712141)) (node (node (lf 22542605918217) (lf 3441003) (lf 22542605918217) (lf 22542605918217)) (lf 140200551866551) (lf 121510733373595) (lf 1080995317913600174))))) (node (node (node (node (node (lf 548899) (lf 62129722499121) (lf 548899) (lf 548899)) (node (lf 10920724719606218145828) (lf 3244397) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9371806279240076607646) (lf 999920078253867210)) (node (node (lf 117110136283283) (lf 2089087) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 128654135607336) (lf 3288719399) (lf 3288719399)) (lf 13826064583) (lf 1008928926708908190)) (node (node (lf 120409073901723) (lf 3440927) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286613) (lf 1966192) (lf 33538930286613) (lf 33538930286613)) (lf 14027432133) (lf 1062977070778040516)) (node (node (lf 2886000675) (lf 3211591) (lf 2886000675) (lf 2886000675)) (lf 136901614280857) (lf 14295916691) (lf 68726792478797))) (node (node (node (lf 630813) (lf 1085498367919587536) (lf 630813) (lf 630813)) (node (lf 128105521160329) (lf 3252619) (lf 128105521160329) (lf 128105521160329)) (lf 5033746499) (lf 68725987057749)) (node (node (lf 100615582834835) (lf 3162371) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 138550545711156) (lf 12819226791) (lf 12819226791)) (lf 128107668906181) (lf 123710025212065)) (node (node (lf 10537361557) (lf 3424553) (lf 10537361557) (lf 10537361557)) (node (lf 34638441930791) (lf 139653010145376) (lf 34638441930791) (lf 34638441930791)) (lf 7449731143) (lf 136904835899593)) (node (node (lf 55528088969251) (lf 3457359) (lf 55528088969251) (lf 55528088969251)) (lf 11584834534455803985946) (lf 117112149942421) (lf 139104127639781))) (node (node (node (lf 1543675923) (lf 135255098540210) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 3539325) (lf 102815948431523) (lf 102815948431523)) (lf 55530236715075) (lf 139103053766813)) (node (node (lf 101715094462613) (lf 3211529) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879686313) (lf 1523770) (lf 11879686313) (lf 11879686313)) (lf 58829979607107) (lf 7181475939)) (node (node (lf 6375858207) (lf 3473717) (lf 6375858207) (lf 6375858207)) (lf 9076653869361651925142) (lf 62127843434569) (lf 59930565173323)) (node (node (lf 125906229469349) (lf 3277149) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860061) (lf 136904298930377) (lf 9298226494919463764140))) (node (node (node (lf 7748434236364146507923) (lf 136905708339384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 123155503644696) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 69825498701915)) (node (node (lf 7969822190145161576584) (lf 3195157) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550840499) (lf 136352864600136) (lf 12550840499) (lf 12550840499)) (lf 1679437) (lf 59930162520101)) (node (node (lf 1297054836638056472) (lf 3522875) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 11511308765289750265880) (lf 123709085556937) (lf 131407411962027)) (node (node (lf 96218610196643) (lf 3457381) (lf 96218610196643) (lf 96218610196643)) (lf 12819325111) (lf 52232909840411) (lf 8523735087)))) (node (node (node (node (lf 1597603) (lf 1657386792661942320) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 3285391) (lf 97318121824421) (lf 97318121824421)) (lf 12416589985) (lf 999919527894007962)) (node (node (lf 117110136348821) (lf 210015244501054) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 139649252048936) (lf 4228243499) (lf 4228243499)) (lf 40136939708425) (lf 1843297)) (node (node (lf 1286173) (lf 3293473) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 123159932829786) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480325) (lf 1062977070777794724)) (node (node (lf 11208532131) (lf 3375433) (lf 11208532131) (lf 11208532131)) (lf 136901614182553) (lf 1744981) (lf 62129722662957))) (node (node (node (lf 1679517) (lf 1085498367650955440) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 3449251) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 68725718556749)) (node (node (lf 100065759912082) (lf 3227907) (lf 100065759912082) (lf 100065759912082)) (node (lf 1450033) (lf 116560447045686) (lf 1450033) (lf 1450033)) (lf 119311039013001) (lf 123709890961617)) (node (node (lf 14832345237) (lf 3195179) (lf 14832345237) (lf 14832345237)) (node (lf 11437260579666835947542) (lf 138553766936676) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448519) (lf 136905372803241)) (node (node (lf 55528894308389) (lf 3375445) (lf 55528894308389) (lf 55528894308389)) (lf 105015911276699) (lf 121510330671253) (lf 139104127639725))) (node (node (node (lf 1812127763) (lf 139654621749430) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 3441023) (lf 129204361715875) (lf 129204361715875)) (lf 55530505183301) (lf 139103322218701)) (node (node (lf 119307280507017) (lf 3244301) (lf 119307280507017) (lf 119307280507017)) (node (lf 1080961229026328744) (lf 128655343566906) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 113813212455107) (lf 811075)) (node (node (lf 12819112095) (lf 3408183) (lf 12819112095) (lf 12819112095)) (lf 1515577) (lf 62128917192781) (lf 61030076801067)) (node (node (lf 1026919682362613922) (lf 3277151) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 11658900734477227884572) (lf 1117015867454554312) (lf 69826572574827))) (node (node (node (lf 46731190509587) (lf 2072701) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315234853) (lf 136349643374616) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 69825364451407)) (node (node (lf 50031738740763) (lf 3211543) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388643) (lf 119860995244116) (lf 12282388643) (lf 12282388643)) (lf 7315497035) (lf 1603340847750594596)) (node (node (lf 10805829785) (lf 3162431) (lf 10805829785) (lf 10805829785)) (lf 136901614297269) (lf 1008921229322191048) (lf 1071986469458690218)) (node (node (lf 95668787273890) (lf 3408231) (lf 95668787273890) (lf 95668787273890)) (lf 12819292335) (lf 12765561280206010400794) (lf 132507192090799)))) (node (node (node (node (lf 145138219417609) (lf 132507192107185) (lf 145138219417609) (lf 145138219417609)) (node (lf 101716705222823) (lf 3457393) (lf 101716705222823) (lf 101716705222823)) (lf 12752126112) (lf 68725987057755)) (node (node (lf 954862087519248530) (lf 140204310388927) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449600047) (lf 116560312827956) (lf 7449600047) (lf 7449600047)) (lf 1477224663142154248) (lf 53332555735073)) (node (node (lf 6241361947) (lf 3522851) (lf 6241361947) (lf 6241361947)) (node (lf 99517816152213) (lf 136354072559706) (lf 99517816152213) (lf 99517816152213)) (lf 5436465227) (lf 196819964149798)) (node (node (lf 11476983971) (lf 3490121) (lf 11476983971) (lf 11476983971)) (lf 34638710399019) (lf 1531274456545771588) (lf 68726792429613))) (node (node (node (lf 647199) (lf 679987) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 3187075) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 123709890978005)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (node (lf 1369155862660497452) (lf 125356540198966) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 8560262138234951729288) (lf 1013431976714764496)) (node (node (lf 2214846487) (lf 3326251) (lf 2214846487) (lf 2214846487)) (node (lf 135802505339063) (lf 138554169589866) (lf 135802505339063) (lf 135802505339063)) (lf 14966972619) (lf 1117024664621449384)) (node (node (lf 95119098552483) (lf 3490133) (lf 95119098552483) (lf 95119098552483)) (lf 104466155454618) (lf 990909030104334484) (lf 139104396091597))) (node (node (node (lf 10134659219) (lf 25233924152) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 92369177608216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11953940561512800755778) (lf 9298167940976811344076)) (node (node (lf 119307817394325) (lf 3162383) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187619) (lf 139650460008506) (lf 3557187619) (lf 3557187619)) (lf 129206375243971) (lf 15772459235)) (node (node (lf 14966579355) (lf 3178809) (lf 14966579355) (lf 14966579355)) (lf 31339772715033) (lf 12396716473473078771788) (lf 13355929156955920744490)) (node (node (lf 30239321546787) (lf 3408225) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 1117015867454455960) (lf 69826572574799))) (node (node (node (lf 46732801155093) (lf 208915598639164) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 100066832859176) (lf 11611234469) (lf 11611234469)) (lf 1026937276964839618) (lf 123710025195727)) (node (node (lf 87421711769747) (lf 3408153) (lf 87421711769747) (lf 87421711769747)) (node (lf 6863008549520194945170) (lf 131955623329876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6241755205) (lf 128108474425541)) (node (node (lf 15100813469) (lf 3350935) (lf 15100813469) (lf 15100813469)) (lf 101717107875993) (lf 1728595) (lf 1941613)) (node (node (lf 1384489) (lf 3539303) (lf 1384489) (lf 1384489)) (lf 17114325151) (lf 122610379350171) (lf 140203773485231)))) (node (node (node (node (lf 11275534473) (lf 132507057856721) (lf 11275534473) (lf 11275534473)) (node (lf 128104984289445) (lf 3424627) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 51133398294557)) (node (node (lf 30238650343447) (lf 140204243271870) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 125356405981236) (lf 16040468655) (lf 16040468655)) (lf 119311039013063) (lf 1585320401457250336)) (node (node (lf 4093878293) (lf 3227943) (lf 4093878293) (lf 4093878293)) (node (lf 99517749035156) (lf 128657893703776) (lf 99517749035156) (lf 99517749035156)) (lf 5302214727) (lf 1612349146315407398)) (node (node (lf 15235113123) (lf 3293515) (lf 15235113123) (lf 15235113123)) (lf 34638576115755) (lf 1531274456545656852) (lf 132507057873125))) (node (node (node (lf 1695903) (lf 2023603) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 3416479) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235375299) (lf 121510733455565)) (node (node (lf 10330428896601853558792) (lf 3514795) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030849709) (lf 138550679928886) (lf 132503030849709) (lf 132503030849709)) (lf 50032947060803) (lf 1013431976446263456)) (node (node (lf 4228112411) (lf 3309873) (lf 4228112411) (lf 4228112411)) (node (lf 135802505322663) (lf 139654083887216) (lf 135802505322663) (lf 135802505322663)) (lf 16040845519) (lf 9150666052578913616040)) (node (node (lf 125905692565667) (lf 3440987) (lf 125905692565667) (lf 125905692565667)) (lf 33539064504365) (lf 123709622493337) (lf 9298240007368016167116))) (node (node (node (lf 12013723795) (lf 136905775456441) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 109961363914776) (lf 3288703019) (lf 3288703019)) (lf 117111478853827) (lf 9298154428528259072156)) (node (node (lf 119309428072601) (lf 3293455) (lf 119309428072601) (lf 119309428072601)) (node (lf 3691405331) (lf 123158724870216) (lf 3691405331) (lf 3691405331)) (lf 129207314800843) (lf 15772442787)) (node (node (lf 8191210140627843104918) (lf 3309881) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279119913) (lf 132505178595533) (lf 130307900334283)) (node (node (lf 3154436131) (lf 3514795) (lf 3154436131) (lf 3154436131)) (lf 69823216672799) (lf 51133398278219) (lf 7449960495))) (node (node (node (lf 99516071190675) (lf 2072812) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 1376296) (lf 15906218149) (lf 15906218149)) (lf 5302198343) (lf 140202833862815)) (node (node (lf 120407060603027) (lf 3162395) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 1785946) (lf 33538661834789) (lf 33538661834789)) (lf 14027432139) (lf 130307766132933)) (node (node (lf 2617548835) (lf 3195205) (lf 2617548835) (lf 2617548835)) (lf 12416622745) (lf 6107586627) (lf 62129722712109)) (node (node (lf 31339370061863) (lf 3457387) (lf 31339370061863) (lf 31339370061863)) (lf 140200551866543) (lf 122610245066955) (lf 1144046262788145326))))) (node (node (node (node (node (lf 141841429446674) (lf 1657386792662171728) (lf 141841429446674) (lf 141841429446674)) (node (lf 10920724715757726105608) (lf 3309933) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12819308721) (lf 999920078253867162)) (node (node (lf 99516339658901) (lf 69826438225983) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 131952670539816) (lf 4228259887) (lf 4228259887)) (lf 13826056386) (lf 1144037465621479582)) (node (node (lf 120409073868947) (lf 3178785) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661720085) (lf 2031736) (lf 33538661720085) (lf 33538661720085)) (lf 14832771277) (lf 1062977070778040484)) (node (node (lf 3422871587) (lf 3227975) (lf 3422871587) (lf 3422871587)) (lf 12416524441) (lf 14698569923) (lf 68726792478765))) (node (node (node (lf 630829) (lf 1085498367919587504) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 3375481) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 53332555767837)) (node (node (lf 100615985504407) (lf 3187075) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 139650057355316) (lf 16040452263) (lf 16040452263)) (lf 119310502109321) (lf 123710025179345)) (node (node (lf 14832345243) (lf 3457321) (lf 14832345243) (lf 14832345243)) (node (lf 34638307680295) (lf 128658162139236) (lf 34638307680295) (lf 34638307680295)) (lf 7449862223) (lf 136904835899561)) (node (node (lf 55528894275619) (lf 3178833) (lf 55528894275619) (lf 55528894275619)) (lf 11584825526706189451290) (lf 121510599237829) (lf 130307900350669))) (node (node (node (lf 1812111379) (lf 17114800375) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 3359103) (lf 129204227498147) (lf 129204227498147)) (lf 46734412128323) (lf 123709890928845)) (node (node (lf 119307280507029) (lf 3227913) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030833321) (lf 119859250413626) (lf 132503030833321) (lf 132503030833321)) (lf 12175256455500821782594) (lf 6778806339)) (node (node (lf 86441664369572614550798358) (lf 3506485) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9076626847213796245654) (lf 62128917192783) (lf 59930565173291)) (node (node (lf 125906229502117) (lf 3342685) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810925) (lf 123709622395033) (lf 9298240007367613317292))) (node (node (node (lf 1220629) (lf 136905708208312) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 125354526933016) (lf 4094042157) (lf 4094042157)) (lf 117111747322053) (lf 53332690034719)) (node (node (lf 7969822190145161560200) (lf 3227925) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12148170915) (lf 138551887888456) (lf 12148170915) (lf 12148170915)) (lf 5436448843) (lf 55531981545509)) (node (node (lf 1297089471455674396) (lf 3178813) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 12416639157) (lf 132505178579145) (lf 131407411765419)) (node (node (lf 100616656707747) (lf 3506533) (lf 100616656707747) (lf 100616656707747)) (lf 12819325103) (lf 12765570287955625001034) (lf 110621361578709332567638062)))) (node (node (node (node (lf 13020446866) (lf 1657386792527724592) (lf 13020446866) (lf 13020446866)) (node (lf 101716168335525) (lf 3375473) (lf 101716168335525) (lf 101716168335525)) (lf 104465954111648) (lf 1810525)) (node (node (lf 810733705035423890) (lf 1720444884026638398) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449468971) (lf 100067638165556) (lf 7449468971) (lf 7449468971)) (lf 44535120453641) (lf 53332690051153)) (node (node (lf 2214830107) (lf 3359011) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 125358956118106) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906611405) (lf 7449894951)) (node (node (lf 11476967587) (lf 3408201) (lf 11476967587) (lf 11476967587)) (lf 9150418326558640242840) (lf 51132995625029) (lf 68727060930637))) (node (node (node (lf 1679533) (lf 1085497268139327664) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 3473785) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 68725718556701)) (node (node (lf 100066162573463) (lf 3260675) (lf 100066162573463) (lf 100066162573463)) (node (lf 62125695688745) (lf 1490998) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443769540) (lf 123709890961569)) (node (node (lf 990879889489084564) (lf 3244331) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11437233557518980268054) (lf 139653278580836) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966989007) (lf 132506789159081)) (node (node (lf 55528894341157) (lf 3391829) (lf 55528894341157) (lf 55528894341157)) (lf 105015911211163) (lf 990910679573217476) (lf 139104396091621))) (node (node (node (lf 5570224147) (lf 2039929) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 3473791) (lf 129205167055019) (lf 129205167055019)) (lf 55531042054213) (lf 139103322218653)) (node (node (lf 119309428007063) (lf 3260685) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466419) (lf 131953878499386) (lf 1466419) (lf 1466419)) (lf 120410416455883) (lf 811043)) (node (node (lf 14966595743) (lf 3424567) (lf 14966595743) (lf 14966595743)) (lf 31339772813353) (lf 62128917192777) (lf 13355938164705535475786)) (node (node (lf 1026919682631049378) (lf 3318163) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1564735) (lf 1008925627771322520) (lf 8523751535))) (node (node (node (lf 46732801122323) (lf 68726792364093) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 138548666662936) (lf 7315365933) (lf 7315365933)) (lf 954875284611965122) (lf 69825364451359)) (node (node (lf 50031738707987) (lf 3227927) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388627) (lf 123159530176596) (lf 12282388627) (lf 12282388627)) (lf 5436448837) (lf 1603336999258325028)) (node (node (lf 15100813471) (lf 3211583) (lf 15100813471) (lf 15100813471)) (lf 12416639145) (lf 1080978823360118984) (lf 1071986469458493610)) (node (node (lf 100066833784994) (lf 3424615) (lf 100066833784994) (lf 100066833784994)) (lf 12819292319) (lf 12765570287405265141786) (lf 140203907735759)))) (node (node (node (node (lf 145140366901257) (lf 132507192074449) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104984289447) (lf 3482023) (lf 128104984289447) (lf 128104984289447)) (lf 104465954111648) (lf 53332555816989)) (node (node (lf 954862087519273109) (lf 140204310257855) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702699) (lf 1474612) (lf 11879702699) (lf 11879702699)) (lf 1477224663142137864) (lf 1585320401457348688)) (node (node (lf 2214830101) (lf 3178789) (lf 2214830101) (lf 2214830101)) (node (lf 101167217918116) (lf 138553095848026) (lf 101167217918116) (lf 101167217918116)) (lf 5436465223) (lf 1612349146315407398)) (node (node (lf 12013854883) (lf 3162443) (lf 12013854883) (lf 12013854883)) (lf 34638710399003) (lf 1531274456545771540) (lf 110016824881924623630630956))) (node (node (node (lf 647215) (lf 203416228479026) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 3219847) (lf 58827831894059) (lf 58827831894059)) (lf 14161600707) (lf 123709890977997)) (node (node (lf 13745439023113) (lf 3416479) (lf 13745439023113) (lf 13745439023113)) (node (lf 1369155862660481064) (lf 128655075131446) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 8560262142083443769480) (lf 8302034753247350751392)) (node (node (lf 4228128799) (lf 3522861) (lf 4228128799) (lf 4228128799)) (node (lf 101717107859607) (lf 139653681234026) (lf 101717107859607) (lf 101717107859607)) (lf 16040714443) (lf 1080992018976014504)) (node (node (lf 99517145063587) (lf 3539285) (lf 99517145063587) (lf 99517145063587)) (lf 104466155389082) (lf 990910679573102740) (lf 139104396091565))) (node (node (node (lf 10403094675) (lf 25233924152) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 98966247473176) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11953940565910847266882) (lf 8265136760400524181660)) (node (node (lf 119307280490633) (lf 3211535) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187603) (lf 116561655005256) (lf 3557187603) (lf 3557187603)) (lf 129207314784459) (lf 15369789635)) (node (node (lf 12819095703) (lf 3211577) (lf 12819095703) (lf 12819095703)) (lf 66524279136297) (lf 12396716473473078771784) (lf 13355938164155175485482)) (node (node (lf 2751782947) (lf 3440993) (lf 2751782947) (lf 2751782947)) (lf 69823216705583) (lf 1794139) (lf 69826572574767))) (node (node (node (lf 46732801187861) (lf 1711436585126035516) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 102265856147496) (lf 15906218155) (lf 15906218155)) (lf 1026937276964864197) (lf 140202833862875)) (node (node (lf 102815008792731) (lf 3424537) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 136353669906516) (lf 1482805) (lf 1482805)) (lf 7315497029) (lf 128108474425509)) (node (node (lf 15100813465) (lf 3547567) (lf 15100813465) (lf 15100813465)) (lf 136901614297257) (lf 6107603027) (lf 62129722712165)) (node (node (lf 26940786663461) (lf 3359083) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309487) (lf 121510733439179) (lf 1144046262788374734)))) (node (node (node (node (lf 13423018121) (lf 132507057856689) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160357) (lf 3473779) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 68725718605901)) (node (node (lf 1252017190694215698) (lf 140204243140798) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11745452199) (lf 128654940913716) (lf 11745452199) (lf 11745452199)) (lf 128107668906183) (lf 1585320401323032608)) (node (node (lf 6241361941) (lf 3309863) (lf 6241361941) (lf 6241361941)) (node (lf 101167217803412) (lf 131956428636256) (lf 101167217803412) (lf 101167217803412)) (lf 6375989323) (lf 136905372803301)) (node (node (lf 8338730055520019054755) (lf 3342667) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638576050203) (lf 119311307530389) (lf 139104396091627))) (node (node (node (lf 1695919) (lf 1859795) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 3441021) (lf 96218878664867) (lf 96218878664867)) (lf 8338874188302428700867) (lf 139103053766869)) (node (node (lf 10330428900450345598984) (lf 3547567) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11879702697) (lf 139650191573046) (lf 11879702697) (lf 11879702697)) (lf 58829040083011) (lf 1013430876934635680)) (node (node (lf 6375596059) (lf 3375413) (lf 6375596059) (lf 6375596059)) (node (lf 135802505322647) (lf 138555109113976) (lf 135802505322647) (lf 135802505322647)) (lf 8781650092566125297862) (lf 1925227)) (node (node (lf 125906229436579) (lf 3490139) (lf 125906229436579) (lf 125906229436579)) (lf 33539064504349) (lf 136903762026697) (lf 9298240007368016167084))) (node (node (node (lf 14161207443) (lf 136905775325369) (lf 14161207443) (lf 14161207443)) (node (lf 3020251173) (lf 116558433779736) (lf 3020251173) (lf 3020251173)) (lf 125907571876035) (lf 9298167940976408625308)) (node (node (lf 6789122479188201341064) (lf 3326223) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 125357748158536) (lf 3959840803) (lf 3959840803)) (lf 129207314768067) (lf 1053967672365564066)) (node (node (lf 1318945) (lf 3359035) (lf 1318945) (lf 1318945)) (lf 66524279119897) (lf 123709085573321) (lf 130307900334251)) (node (node (lf 3691307043) (lf 3375461) (lf 3691307043) (lf 3691307043)) (lf 11732412989545260630046) (lf 51133398278171) (lf 69826438324303))) (node (node (node (lf 117108257235091) (lf 2072796) (lf 117108257235091) (lf 117108257235091)) (node (lf 1062946280693907620) (lf 119858042454056) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1468216364308684866) (lf 140202699612367)) (node (node (lf 120409073885339) (lf 3195163) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834773) (lf 1835104) (lf 33538661834773) (lf 33538661834773)) (lf 13758980293) (lf 130307766132901)) (node (node (lf 2885984291) (lf 3227973) (lf 2885984291) (lf 2885984291)) (lf 16711622837) (lf 6107586579) (lf 68726792478821)) (node (node (lf 26940786663433) (lf 3506539) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866527) (lf 122610245066907) (lf 1144045712696787118))))))
set_option maxRecDepth 524288 in
private def p2438119 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7c42a48a7985e1baa452c8a71149353e3bf88709a9b214403a8d4b946230c42cb4d4987e2105a6a3c075061535162278d438dd62d5c4f14d418ef234fe43888b7916e28ea4f2c44f0dd627942ca4d3d898a13045bb4d3b80ea06b41ad830c932f28d44cb4d39885e13fc23a4337831a0cdc18d4d378b02181a69ac87f10fa194c65b4d3390ea28e44608a4716c934c61868d2f869a106265cc569197134b628485050e0934ae1b783429a5334a432687b910f534a662f887c9a4f05d432786b89a4b226c44f83f51799348e28780310c9e1f12690c50b08dd347e56c85c515fd347628584749a3721f43dd8d149a3321f468bc7b71a2b2e2443f4d1386b6344600980c09a1f052c0ab8414971319145c44d0d8a6e14ac4164d0b90ee28e44fbc8c113ee28643a785e1106d34263f785611059341e1f8889e9a0b0e1c0bb80e499c7171c35e494199c62502649c12b0a1e324a681c2cb082134065d6885099ff0a9c1174cfd905e0a744124cfb8aea26be2cc89af116f22dc67cca2910a133de64488509327285c4c94cf58eea1c12679c46b0b6d33c66148a2899df0e144334ced870a2192675c87119d3305451c4ce78fd22efa672ca3f10e1338e51e892299c329244ef4cdf97ca277a66ec03907be25c646d8a0d12e1336e36a88448a37146428d4c4986f631224e4ca351391336615f840e99af0b9418b4cd586f631ca46fc039116a237a669c3c1074533462a7869c999f21043b64ccd820e1832665c8350b31332634a8496998f0b441864cc5820e0eea494c7b1006122fe45f8928924b28b44924cc3982a277a660c7e3111132fe6598874997b30bc5f14cbb88d61c1265cc7b1105d32de3da8c92996b212c1f88c4a99672d544a14cb196aa26c2657c7cf195b1b0c3894cab8d861c62654c6c30f9e1c52638c3e518e1329e17583fb07692ffe4248bfe994b32544914ca391162db65b68a4691eb326447a4ca1854a01024dac8b913ad22f64da8875117a290a64fc6690d3a146e28d8888993b259c1e64c9b86fe219a64cca3d1281325e61c8888992b28f44f04c938f6e00c247cc9dd11f132465fa888a991f1cac431471d8fb21c72646c6471917119c2d74c89917228aa47eca3511f9321e3e7888a990b22e4641ca2b10a5309e3988c2691ff28dc47f4c8185d60ed263fc78917c131f6266843e98f723045238c798f9e222263bc8c1148e223263ac367082531ce165841698e30bac1a24c6f948e2304507880898db1fbc2b1882a98d728bc5d1871498d311b40184c6790920b8c1b68344924f22ec4934c65906e24fc5248a1898c713743064c6188c216ba62fc7bb006131761c4886498b7215c43a8c599452315e51e8a3a98ab305449f4c53928222dc491820698a30fac5b34c4f916e27b2626c6651119312e171836706892fee5fd820698930b2c20c4c418b023102623cbed061131164608a471115310e26f860c988318d43034c3f91ae1f9401c4949917e252261ec389059608ba61dca2910a930e660b8854986f215c5148a3d12820c3261ac2e306d20d1a619c599186322f44da4c2f8b3227964f28a17136530b61868c2b936a27744a3498f931e30a651e89ae931b30544c64c27870621a2612cb931289308e3f1888a98431ebc43e4c1f86f607141144c1d8f9e306e42c8c199116305e5138c159492291a609c71317ca289a608ca2b145a284a607c61510e9303623e871298171b0c3774c099326285c517491d944a2472603c37310c930161d0895f9182257a601c8c11803289c42b4bff86e6219a5fdc92711762fea5fec72108d612e25fdca2f10ad265645e899497f31e9443e4bf78b7e218a5faca2d14992fce1bf886497e323644c3ca25130d2fbe365883697db215c5d5cbab12812fae171884906da0d1a498ca0d12612fa616983c106112f9e168834f03b60c3438c893f17cb29244f54be3889e1bba5f0c6c30dd92f7e42385c910cd2f7604285b097b716ac18e4bd98aee20da5dac50117692f5e141823a97ab107c27484c708aa2f4e4cb8a3512f52f4638487070a1a1ecc0184bcf8e121c1c286846e979b14ec5e04bcb84a21dca5e4c6c50eee1d425e3c6c50efe1d3a5e2ca39178729244fb4bc1855201025dfc84711352ef636287569777140c13b80309773092c1dd4bb78a06182a5dac50310f52ece12083b697631b644224baf8fde226a5d6c9e1175728f45144ba994ca01d454d4ba786561c545d2c9511747285c4f84ba180ce165a5cfc1a10e152e76033830c97370ed40ad86069733041c3034b9787d20ed25cac6eb172722ec4f24b9183b60caa5c7c75b10f92e361da883d11392e2e38587050e4e07225bac007035e2dd25c4c64300612e1e2818030970b0a940cf4b8391ae2e0601488ab9156232a5bfc7cb0e292df6453806f114b22940034b7b8db6137c3b84b7980ee2dde0038b758052229451a88c896e7215c1958b71944e2dbe524894a96d72dac46a4b6d9182289c4284b6b946a269a3d5c7ad0f5600c25b4c4dd0cfe18125b3c2e507692d961ea888a96c7113c56e4b6189022d7e26c843e96bb077c0f08b5b800e00e44548a3711ad2d6646b803896af21c45aac8b9147d2d4e41b8853143229245134b51886610bc3b54b4f86ea03925a6c4650b652d2e0db831a9693022c2d94b47838a1c225a2c1250061) (ReplayFast.packedGroup 6 0x3c4e30a8aec9e231acc4174f0f904e14244164f0d829e105a785c87d10fe3c26208841304f6143c783c12b00613ade75b88069e0b33a47164f038c5221c2780c7cf15e93bfe0ba84149dfb1b0c57848a99152001a77dc6151c593be615988ab805222ac49d4ccf999e0eca77bc02908a623344bfca2512fd3bd61438285065525f651b897c9de71cc4778c5cb10d53bbe39888649ddb1ddc5794eeb831e073a774c01b01bd3b9e0cb819507653b9642086d50db209541d94ee38c2a21c251dca3d147621ca770c27507653b7e0ef86cf0e2925c63e887d3007225c41f04edd8a061f0a76dc55316d72dac01c4ed984a20eca76bc6611bc93b5633088889da70b941d94ed18ef22bca767c1c519ad3b1623c8ec49d9b052409181789d9705bc082815c9d9308cc5e44ec78c1e38b2762c54109613b0e40481a1055a089a760c72d10c93836393886493d738344f54ebf842e105a75ec6cb15e53aee2b5882c9d73202475bc8731d6b315c508492988d21c1246aca3511aa1f4401c47bf8f6624a23dec7bd005e1efa6f5c0631bd53ace01c8e8f1271260e51a898293df28b44f787149d630b641ea83a2869300b401587c086830d2441e83409ceb28fc4eb862b1cea21d2707ce0f16c93abe38d8c91992227ba756c3f917993aae15182548ca3194c32880308c9b193432780309d53153c3e58779100d3a9e1f780a706893a96284856c93cb1b0c4f24ea38e5a3692750ca3d0aee3a7e50d88369d3b122c34b4ba78d962e9a74dc1b90e0d3a660ed8ba69d2f1fc41fe889c9d2b0b043f8882c9d2715dc6da4e918e3e1c325ecc2d305a22aa25cac44f172a2f62746c1ad1d1a338221dc6070c1210ec2714ca5994a081a747ca3511a92e565ca8a1e9d1b30941844e8b885e138a744c71319be1baa743c3eb1145282e51a8a0a93c328f44f04e8585a60c22741cba506553a060d08be09cff211c4314e7d8eea21c2460c8c10e2539ee43084189cf31e242278e7790e232c42ca49b1945a26c24f1ca2d13c523de51688f693e327c45274be7835a2f9a729c7891ca5264651689909ceb046434c4e738d961f646ea495392ee254a738c6d50e09365e005805b1b2d39be3b483ba9cdb07141134e6b80c20422734c6c30f123552733c2eb108939963e4876c9cc70e1c2074e61881e0f3c4454e5f8cca37ea601cc0313d5397660b88889cb70e2439b4bf5906e22245fa8a1c9cb311e47284e578cca31e2728c88d1ca2293272ac7891a7d394e4388a3f1ca328b44f78cae9c9f1f244454e4d879e0d0a725c2e519b539260c8870a9c8f293c4068a15942e2852678c85119e21652722c2e91089390e3908cba9c8319946f24e3f879e307271ec7771b31162e004800d0b1538ee390882e91b3236401c4c139826214271cc861082d27c650b89f10e2538de01c88db141a242c0b24e358f9220aa719c2e3108938c63ec8de49c5f0f5416c888d1b9a0cb2683c84b1a0d2dc61688b7093b727744ed4e2d8ef221c2715c00b020e365a714c45d0e65389e42184df16f60ec43064e258f121baa711c373082d38861e088749c3f224c3b54e1d8ed621041da4e1b90a21dd45ab48c193d6230451c88709c330d346ad4e1790a61e245ab4e158d8635da709cbe51471384641987149c1f201c523ca471c1b29245074e0b9bfe21c2704c08b01cd381e67488749c0b21c4701cce9111138065ab88529bff31ec51c4dfd8cc237ee3e78de49bf3315c4ea49e193c22f826edc7cb0d961c4a5e5cddb1ba5276636e8bca9177285445d89d90d2d37de07485e89beb0bac1d94df38eea21f26f8c3cf113936be23c8dae9bdb019c6f64def810a0c726f6c4410b6537ae6de884499c306b45f0494b99c2252a6f4c4410961379e3b283ba9bcb2db44444de38f92222245cc9ef117229344444de19ba631ec4e94ddf8ffa1daa6eec7750dd52fc623f8bf10071376e4da88509bb301d41864dd78d8637560ed87149ba7153c34b4dd183b6313e41b8715189e286a6e7c32b1b9b29344a7ca2d129d372e5268dc9945a27ba6e3c1ad061230945f14dc5986216526e1c37101c9370603a8d4b9a96215a6dfc0d9019e01926b6cd6d0656286c51e894c9433230450c88369b7b002400586de945710e421984b2936b26d45154dbb835a302a6dcc479096136de1b088569b6b113c2ca4db38f9220a26d8c193108936be3e487129b5b1f344444dab8d8a1ddc6c94da98f92226a6d3cd0117c536961c188649b47058434e4da19a021bb26cfc859175a1bb26cec63910fd364e3e68d931111366e3ec88889b331b143764d9789c618326cacd55089e30ba6c9ca47118236464ef86ec9b1f1f643894d8d85b22e426c5cb551ae136260fb88089b0f21dc5aacb5513c536161b682e3062d360e2a788069b031f6438a4d7f86ce10626bec7c90e2935ee22686ea9af318944384d7783b61c626bac5790af62dda5b8c85716e20cb26b9c6c50f02114437548f3929629244794d718efe21ca6b7c1db065d35b616c88369ad71b145c1c7770dd522a651b88a8926b2e0c01c48b5926a131c45a899e9ad31d5c3a884ed098d359e038830a9acb0fc444e4d638b520c726b0c77517c1232646480289abf198435d4d5d916e21d26adcc5910a9356642a877916af2d5c5154d5780ea165a6aac44f0dd5354e68086ea9aa3)) (q (ReplayFast.packedGroup 6 0x43c53e500185da07b27ffcf9112ee292a087cfd3021d3ff65da843f0a1a142c43d4ffb82ca22cc4854fd5800e262a087c1ad0aee2c2c57f86111ff227545258f91111a2abc1ec83d706e6043c1ad8fd49ff30b4c7f14ff785a630a464c8977061a3a1436386c900ee01bc1de88a511923fd63118fdf88a216526ebcfdf11421f246eb8af715122cac58a8ad1154615dc169889f10962aec3618dd09baf3f7c45087c91fea29dc5658a9106ba215444f8a2f10962e8c6eb8aa89feb3fd45754fef85a63fba7faca9705a62bf42bb8ff09fe722b44cd4fef9fde21527f8cb0110a23fbe7f18a289fdb25dc7f5c6c316013f8e36189769fbf2c1c5628b0b1fa63f7c7f1834d06e221545148a27146230544ed888d07b20f5c54b82d314fa32645758feb00ea0c340d68b009fd729940878a629fc73f8c5834fe9920e0592087c5770c221a5c34c851b119e242c0b2810f022e17a42cb89b113793f564468fe713ae27544a189651faa3a127f3c69902be104a7f1cac51fc63f9653e835d152d3f8e54b8a7d160221545148c9905a6289c60a888d07ae0f6451889db035a0c241df83bd0826057c5758aff1fc31a6464f862312693f7e7eb8fdd949a32247edc8531fb33f641ab835d151d3f66539835314e93f5e7c88aae9fab0e5c2f44fd396162bfc3328afc9fa30b641954fcf84861dba7e6cb210c2a2c527e5c52f0a7212da7e4c1611f8f15342a389349f8b2c0c58287cb0ea13f0e04683189f833f0453a836114b13f061ac835714a93efe41d85ad085e182a7decab70efe2ad27ddc15502153ee6592861516313ede0a781789f6b1efc018846d0e153ece15182a7033d3ec61288f310ed93ebe798876a9f5b00fc29a8fab8ee626ec1294fa98a7214d421f4fa794d63aa452e4fa582b202ba7d1c539090d36063658d809f2f3e5c7d0cb370efe2cba7cfcf91157236b455b4f9d966e2cf47cdc7cb0e9d3e660aa81089f2f2cdc7c98b2e9f2b1b0c3bf86ea9f271b143754f7b9ef62cc43bf8b289f230f544464e15965e2a3470a8abe9f1f00ec3fe4f8d8a7a1ff47c5c03b0d113e2636e868785ce2112341c687007a1a0a7c3c5830db621127c2c15901553e0e23384b09f0311742584f7f85ce21140c983169efb0c6418f82e703953dee3bc8789164d3de614f80409eef2ad450e8a8e9eeb2bf47b9c61515fd320636d86dd001d26964d28c8110e13dc67b7865b0b5d3dbe2d9812d0b5d3a7e17485851089285e31e8a16990321cc1e08a9b0c2a2a62524c2cd04f628f6139876c946f10bc2308a20941b0ba45064a359c4221c43c48a9c945b0f043c48a1d144b32cc4394a23805a0422510c76b13761f1a50fc76d0e1626e60c789b8943b06b45f44a178be619044dd8030941b021418c4a038b02137c26b85f308e216ba4d2c9a510e1277636a858108ca273e26f843e938716fc4dfc72510d126ee3b582770ee526e613a81c8934b2b2430a8ac6934706ac5f0497587ca3202014c9750051001e4ba80068073273c01c48b1939e22c24cec9cf133926264e78988921b273c48648cf941a233a459ca0d116522be50688ae915b28944564959944a256248cca25123123be51288ee91cf289447348c7944a231a4d0ca371405266651b89c292f328dc4cc492d946e24b2472ca3711c925b651a896c925728d449548eb946a23aa487ca2d121d25de51e8e9e91bb28f446e4053947a014a4b2ca3d1375258651e896091a729244694937949226e2138c97704e1236e4bb88da922b25dc4b248fb92ee23ea215c9dd0855244e4ee89be8a53285c29444fb942e13ea0c5ca17031520de51188369223288441b490f943a20da482ca1f106d14a64d2852891c3268c29444fb934213ea215c979085509c649b82708317244c0c548dd9222062a46dc9150315234e487818a828f24140a3405391c2014a01cc8dd0071233e46d80388053234c01448cd919a00a2459c8cf0051001e4598006916322c400348af915e001a456c8ad000d3db628780309ed71b145ca49718f9e25c2744c6c31d1137ae0308dea9b2f16246cb4e2b8b1238aa79fc6d51e7d0cde17683368e3b1b2c38e4ef3871a3bca62ec72718b93a9e1b88ea69dd709d47754ecf86fe335a5ebc37b1d9d097612e8bd69d1713fc7454f698e4e21a27b3c1b7038209527b2c01b01c93d8e26e86049ec313743b84f5f879e328a7aec55909612fbe35d86b502ee174a50dca3d14362fba7adc79f10f93d6664984189eaf13743b54f558a7a14bc4164f53904e14c44174f5184f610627a7c48b100d3d3626e853e93fb285c4fe4a3b947621527a5c01b01cd3d260e182309e8f30546d64f45932e131a7a1c7610c15250e516894293f328f44fc4f238246104a46bc8471139232e79387df0072235c51b88cb1e461e1c3c280289e8309041554f3f8f4e1dac27f8704947728ec5144f3d824e0ed279dc15507693ce603480ba9e6f1fb479ac7eb0081324e43e8c9310fd3cce12480309e631e843d180309e5f1eac43e4f2d84920eca747ce8f00713cae13b82549e53057c34f4459892a125c20e84589e4f18ac792c3c910e93c8e439887107920f1c31480289e430a54149832a9e3f0f7478ec66b111901c603883c906153c6e08f830a91a300a44e788d09e3320c43754c83945a0d4c6414f178eea1c2a78ac77910e5) (ReplayFast.packedGroup 6 0x3054517892712c2222c446866b0cd242c48598e8f16b2230c4838939119223fc83f816501e61a7c1d485490a9a061400b82b50405434e227859510622f8a858c2890526081261fc5d7035a068c0d490b110aa28a45138c99182a42bc86a8c3f110e0f641eb8cc1216721545148c2921a530fe42a8a27182a2234334866b111628a464c90af12c230a40d182d3216606a483f8c3ea167434485985790b2a108e2118976a16722bc456890311b203cc86c50b19a362caa7fbc2d31512346c54188551452325464c8ff71a362a0c85981a72162435286cc28f0751435e7478b59119241fc228859ca1ab21545148c99215e289c60a8c291112222c335866907ae434e74788d916b2232483f844721a222b27fbd07b1fed43462bd806f1a95111e2bc84470b29433e6448962a0070cb47909003013d24c648189310fb208f2866c5950d82110438550cb920e2424747907f2187146c34b505394fa414c86090c31a32432c43e50c79b362c0a861c34d10fa430c0d68d6113be305444583cf218e21fa829d05310fa430468c90cb8f56432658287cd160542fe59487cd164d414e53e90530cd6432485f888b16ca0f3c861887d0eea432c4a28b9319c1432e169830d00ea21fc863838b06e6296285fca4d149e250c50a90af209221fc43e8645217e29344a1887d0eea21fc4f18645209242bc5278a150dda1b143ba8d190f5642f459850c994fa06b486150c7882209ec5c450c583a63602860c64510fd414e53e8889149a292c4f1905310fa1dd486090c39a362c02860c6ed10623fda829c87d10fe06b44448a4d149e28546e486451a361dd468c87ab16522c9c8298808a17f1dd465b8d1b165242f64048807055e3f1a85dc71f10c942e62bc86d1121d42de50a89b2a16b1b74123876ca163346454387cd216142ce0d78d1b150542c68498a84a15f0b4c1df80770615427e05a909f161142b60a78414a1570c2c08883a2a1531d442768756a14f23fc496823d074e011c07950a5925a2d62851c6d50f521c2a850c013092d427e8488aeaa13b1e2c2a68806a1371b143c08750a0cf06b43618ce10fca419a84cc1ad17da3a1284bc1ad0de142563e78b3aa12721fc3228f2ea12318fc43f508f8a6a3a2a846d0830745422e36686cf16b54226337866d20ba421e36988a916b20f5c3f0888aa10b1f345b25083922a294a81ed03d11121c7c840c7cf163d41fe3138623170141f61ae904985a6412283dc30d20f320c42c986eea0ef1f3c5b25075834606a46ba4c2d80ea30b46ab50738af215ec45250718aee2fd2837c7d9111541b682e897720d715fc456506987aa3632833c6ef16b213dc5c050658f3600a4504506390a6305c7c85061835a37b664a8c990dde37b4186505f90a628a40c58a2ea0bb1b4482dc57d12ed062e5d182d30d9625dc2bf857d20b21c543ee88d9115a08e40d1818aa0b307640eb8b5aa0af1eec43e50558c264142829c1f71b0141462a48696a09f057c20a504d8e121c1413e81c8a09734b42b65049877a06a418450478afe15f40768b5aa08b0dcc55550439662153c5705041899207fe4cb88c8816b02d40ff8b0916163f4c5758afd152e15dc1698bf917ea2c0a81fc71f0e4a2c146f08ad8a07b3e446038ab2a05701d4308859683ff02d481581ff161140ee7c883d5069e37360ed8dcc83ff2c2c0ff8a969b9b37347e8503985b22fd20ffc1ff15fd40de38f8706a06b2ffc5575029871621aa0ffcfd314fa2bf48148a4d149e29444ed8a151b9226444a782d30b1a375c5818bf50afe15f416981ff180e2abc1ea900e980f212460341ff8fb21b8438f87251b022c1456c81d70a9e001c34b880d1302184c0ff8458a0670f541964bf58d961f645fa503194962222817cdd715c140ae584902b154e2a6c5518a991bae2a7c816c7d91c8140ae5858fd3160e29f41ae8c39205322246eb90278fb22c0a812c58308ca10fa811c97719f102d605a8b00a0431b2c593501f855e2032087c7d9164d02d63418391021e02d45848fd3160e2c2c53e8a9706ba22ac0d682d31452289c64a8c99182a375c184888d11122c0c1df83bd07b20f5c36287df0dda2d643c08b809b570f641eb893491570d7442940b58b1a3f4c5858b0914fa2bf454b8aff035a0b4c6eb8b030d8a366c5268a5113c624944a1894f121e276c2bf857d11562abc1ea834f06560cb4742830d03aa0efc1de88ad114a2334471861300f602d434c48ab8d8a06b44248373202a219c53085bf06b62b640098dab0dda3a14103820b0f021e0c1df828511560ad280dc8492035407642485c320370de4433501981de2dda80bc34d061540562e1900aa027239c4664ff9855a057c20b4dd790fe194c797410f821e0f3c6eb8ac51ff22c045758b0714fa2bf454b8aff06ba06b42bb88551fee28a27fccff9160140160038980885310a42cb859500de122c27790049ff33fe4575500f869e2e427fcc847079e29f457e8a9715fe15dc16986111ff2253480789ad20231b0c50c500f8b2e165403a844f14c22b642e58867069a0de45c88aae9baf375c562500d85a625da6ebcaeb1fa62c045858afd152e22342bb8dd6a0170e2c4334dd79ff2292a087cdd7021e4026423889e821f2b140878a96a00f1e0c4d1410f95d6043c580500588aa25ec36788a4a00723bc46c410f95fa))) (q (q (ReplayFast.packedGroup 6 0x3ca88dcd5b1c4112fe25f8b0aa2230a441438208a1fb050409b80bea15704f48814c05808e012c1d38977051a3ce225fc4bf15fd250616983c11c4221cc27c8c05138a045408f83a30616250c4b148f585a60f04710887309f225044e2811b023e01c447a80c0938b18c445989c4928306a482482691282082a7fcc11f138f2fb418548f789f218c44e390ff005112fe7fc80b5097e29f457588f7069e0d741ad8931a2222c1a47bc5d705a60f0485588f7147e28e44a1895f182a3a14824830b07460e84445888d0346011c147866b126203ca47bc8f721570b4c1e090aa91ef0b4c1e08e2110e618a460290fd111a29345258a5111ee250c4b089db1d0a0c2c1d183a11702232445981a3008e440c4d4892b11d200cc01a813b026601ec11e87790d3a02fc0098552a1573c9c51f8a391286257c85551159e4e32cc03850fd8cd219ac16983c11c4221cc3148c05170223445ac8a0721fa222c5268a4b1286258488183a2a1fb0b4c1e087e1051e1f5c1d0879912c6250c50e4c0585a63012809d01300f512fe25f8a7ca0a3290c4ed86988d2318a482844bf9ff202d425f869115d60f541ad9110987f2e0487e8b588e931c7c60347178daa1c2a34ac7d916651a4605a8ff9187e12fa294c1a9061d12fe88a85d70d2244840fdc3c105a6250c185806900e23a140d1904907ae0f640fd8a411472290c4fe895f182a276c25f88890a52440c46483a71256446c747452991120f5c1ec82d3078218a48618b590fb2429a25fc3d707b20b4c1e08669110e23645ac88ad1702429c25f87850da21d3a0fdc3c105a6250c185806900e228748248e8507ae0f541ec8e2110e618a488188c911a2442c7478a070cd207ec1d3891514a6222446587d50f3107ee4a180710c5223247478669125622cc47881a31b9223dc79c823d121e232c3a484271112028452785290d2a02fc0fd8716a2430f545759111a06a44162e18a60a1fb19a4861851b0c5243e67fd869c9e731d1c11e46918bae258c51f8a4d223e251449f8947124e23e487c8e210c520f044398f270bae1a4444485d719823ce286ac4d70ad93ce61eb83d9119e2d6448191048d230f5c1ea83d905a619a434888cf16b2240c4788b8104c60e9c07990d51e7143e62eb911f128a249c49f8a3f1c4218a430783c110e63c9c526896307ae0f6487e911121f22224882ce210c520f044398f2707b20b4c5c081a904c609a41d380f300a2441450c511187ae0f6416983c10cc219a45ac911115d5447e51f910ea22b445488cd119147d4476235870ca2371f7c11e5115a22a44666449112a22f2bdc2c085b0a22b175c88789491466444e42a8b06a2232e0413183a701d234da887ca4d12c638843148f2707ae0f6416983c11d0a412488181a3170223441d38b59126619a411e88cb1111443623585aea2173a14824910983462dda883c4650b5d44163878204a2070b4c824830b1166011c880c90301e543e652689d7121243e45ac50ff97da41f287eca4d13ae240c47e88cf120e19a487cc51b02ca1a727fccb0b016a3fe487c8afea1eb0b4c1e090fb18462934525894318ae258485790491c420e8c31690f511fa232287dc2d30782233c747890321f63884439862d0c5e2324602d04904c6301449f50fb85a628fc51c894312be43d41d1474d8e9a08f287cc6251c4228e460a888d0cd219ac44583c105a6257c1d0828f074628fc4a189b10bae43ac4678b59120603cc03b830f0b2e05fc86c50f780ee0c3a87ac2d3215e0c2c879c06f01e543c6187859703464362875c57b00de165a7fcc0b521d63fe457f503f974624127fcca7d21d20d6c1a686251c42290c4ed8a39182a290450a8a3f1286278c1eb83d507b20f3c16983c1218640fc52c8b591ff2299c0d6830f00de43ca7fccc070e4a1c7c52e8a6b0a9e1f3c7fc503f9486276c5208a15147e26c44f183d5207e06b486990f0a1e7437c83c890ea1e340d42e58ad8a07f0f3c81a90f10b962c0481f8ad90e3e221c582854f1ff320347fc869ea1e3301c55750eba1d62a045448625116e3882875c3d707b2175c8758b2106ba214c877c35d05a60f045148a2718ae32644b08e2110e641f474290af061613e40d1806f0b22232446688ad143223f449586d101e643b611e83a6a1d730fc874c6251c42290c4ed8a39182a28fc4a189b107ae0f6416983c11d0a42bc824830b034601bc22390c38cd2430a223ce8f088e2d6205ac0b5152d439e3628a9ea1cb2a7c3e68aa0a1c71f3c550406d9d1e2d6483f90d91a9616542288449119201b445444479192111c45450e192f22d6286fc6c90d8e22a205ac0b515fd43763ec8b1ca1b72c7c3e68b1c816b02d458450d98af215ec45450d5809a0282664c94711f230c44a28993172601d4009844f21a6332468950cb88821c2284fc6d50e0d080e0ca8252816b427c05a82031615319618686c518c936463628a191b21414e1768ff785de003a101c20314f93f865b6888c8407080c8298c3f86ba2c1a2a4c44f0b31080e82982d30bae3fdc61f8b0710aa28a45178a27146232644938c1513b642bc824830d00de01d486a83d907ae3f8433490b31d1e2d6400288c3120e24e4464907f02ca1a7c2a4854d002e0ad482c82029fc3432c0b28fe0a1ab0b4c42a8a2919320c3403a806f209242bc51889db144e) (ReplayFast.packedGroup 6 0x40ec4fb83d51b9a0b4c5ff903b20ee27de55a91c123a62adc3e686c50eee38f44fb89dea3b3474c6ce8b10a3af474c59351c19b3a2ac2838c34f206940ee33091c09a771ae435f852f0add062e5be80b5160a2c24169818b23a640ec52689e3128641c42e485bb1a7638f45804d3b964e29a469d8af2a0e3474c5ff907123ae38f60d68e3ca0e32ffc8ec503b9b5a2c0a138cc2b0b31062e63c8d1b149a37245298a4f14962fe48ed82d3031616ec57591cb20e22c0a0c5ca1512c20b4c5ff91d90f9a09c481d8bf50d9636048cf8aab156227c483681d90ef6062c466904707b20efc1d151db8b8a34a45ff91d7035a474c63c86c3149a278c376877723b340ec55b51d7a0762ad2694cd290c9e21fa5becb7d14f947564d38550a3a721fc3278f2ea2c735ac6618daca16f2e4c48249cd96b241248579163139a42dc3bd51d1942a201a8e7c44f160147360d68206a3932fe458151bd87ae317e3eb888a8f731ee462f5129889e35aa844ca5f20fb05dc1b88412928f26544a34b7da33a2c145838b0906ba214c5148c9905a6325405a91c920fa2c040d691bd061a41e44bb86c70d922df283ec35d10a628a464c80b5239242bc83e82d3144e30545178a15239615dc4bb866d12ca2fe458187cd2112222c07791291b5613042f651cb9a362bf28e4d1c515d5471e3e6888aa38b192443f51c38416081c14282b4a383349c694519d960a467458351bf8aa200a44d54271877a06a415882350efa09c287bc2d3077e43da5bec2d3209242bc1868b7d119146f6228878b212d46761ae919ca3770d7461d51b982de10524e6c8cf16b2273433885771702112c30c8594a36f061411e51b580ea16628d9c5b90c6a160488651b180d2437a723c7d7055e391a8d7d1a9235a2324314878f10e146b631591ab878a21d289fc2ed227d45862a78dd30d221a743159160a3530f0c8d3c79110e5362665487891b122f82149cdf910e10a2614482930411469615a8269078621ca8d1c209040e099415a51a18f0e21ca723ce471115467e36781d70e29467642a8c7b144d466e217919989fe11c28cbc607232b44f42da5193a0a62112828d0511c4146464ed869aa31f1a5c09c869ea31b15dc2ca518b8da222b28c4c045013d3ce60c48f38a30f18b431791751b5546162e589bea157234449983c105a642aa8c1c3c1127e252460a8a451112388443987d50c5a18bc3c88daaa24b2d643e69124a303315c4a6517f8e0e1c2c392846e996732cc710517d86b6351a8bdc62515d545e6659830aa2d738dc34c50ab97d242ac8b551778b023f4a4f8c7e308fa27c466045298002011c294823ca2eb0ac43c88808a2e71e3c40351719ba637e4710516f9c4237e434b516d8f9e2c128b5c3a7034608f2899c54f226545a683b8abca2cf153c4065165926e274a8b1c35b1ace41245c0516182c224d28afc98308fd45767cc860a8a530b4c1de8528a2b716fc8865143a28618128acc79d0e09455e1ae8a7ca237189488d515593721dc28a9c45f0e7545462c482ef1089452630b9148a29f2db45834dbb8b5e44342208dbb16551dee2a5877b100d4536176914b8dba21125d8c2ed1761452607585e8a28f17a427585eea28b1f6459a514382aa182a8a0c69d09e21a62819c013206544fe0f58342a27b049402b808ea27704942da51398a9e201c4068269056544de07e800ea26b1eac4404f1b85a63c6a899c7cf100d44a681e912909e22e02898c3d7225f0f64896c8cf139a19c2895c7a511013c6e1df8f1aa253221c81e880709f22e02893cb59224b24b411e512190a6289c5b78d8ca23f068c1864d6785a60efc6b3511591562c1a887c35d10aa2eac85750ff86ba43fa874c3c310e6098c1d0501f8fae407a81ec3d907ae2d62819c51b0a4a12527f4c2d9206502d605a8a969fcf020c0974b73911a0f5c1ec887510e21a5c86183c309e624d2498c1db16e512fe27e856c897b06ac3ca8be0816b02d45854117897a179a05aca7d022e12fc05a834f06ba0d6c4988fe7161a2acc5908a65203a3f4c577888d0c363fa27f3d123162a3f9c7e98f1322413fa66748e209263045c1ad835d069e12fc16980b507b20f5c4988b0d15662c84532901d1fa62bbc30d85771c4228fc51c890f126e30542f385e9111214840778b5921be40f458d4fe7956240745314931822e0d341a7835d06b602d425f8931079e3c4c7108a4313b63f4c7f34f138c4a3c4a08bca7d022e2bfa6adc6cd115930165148a2712c230541d185db11192fb64b08c04822f12fc05a811722462bf208bc1171292291471081fb8c2a2bf208bd0e917da0f5c1ec82d307823a14824830b034607ec30a86651c4228e45218937182a276c8878e211486276c51c8c1521861a6474781171fd107ee1ea8ab1223e40740fd8a6297db0f5c1ea83d9079e0b4c1e08bed0c2a388451f8a391486250c6448937182a276c74290490616068c4298d5b221f4454034866521861a5c5ac8b811152139c2be85e69ab72aec3328a6d06e23f9a5f6cb151ab62fb4642910ea1d30b4c1e090e922462bb43128e211472257c60a83a111162234611828f0cd643ea891c6150cca44867108ce9111943a61ea912121d22bb455686150cca388451f8a391286305450e888915e2301c38f8f00a24343a45768af70c2a446a09dc13b009a)) (q (ReplayFast.packedGroup 6 0x2862ed80a1167e34d457b474180aa023a050c5db016a0d74050874115f21e5c84c874b15e11e5e57c835d077e0ef41ca874b15e2214c51489f9110e34648e98aed15e619b484d8daa8e970d741ec8bf91a362bcc576866d20bd1d0669a8b0881430d741e785db016a028484c874115f22bc43a1c7af1106193416484150d6220ac3e48c968e8313ec05a463380ce271a2abcabd20fa29ba27dd1c51611132e164882a88af15ac5fe40a186ba321405040bb882a208435f40a186ba214c0508a4d111226f41cb83bd077e0d741698a29193202ec3f1903d1b5623948a3857f0afa01ec88f88a88177293444487d90175059e0bb84128177476458440a186ba214c52689bd072a0e5c1de83bf07b20b4c51380a1017640f46d59147106215fc2be88a90346416446940bb949a3302050c889077a0efc1eb83d90d1a2bac3f1903d1b56237c467897d12f226644d089ab11e2242c31981670e8622241de835d07aa0f6440082d30d1a28a464c830d035a28c447c8a2f1a2602ec2ab80a10006013c22b897709961d043a584fa89971e5c26584fa8e87019c3a14a53856a08124a3c8ed121202840b380ba8e871d0c4fb887f162d1d0e3248635162d176e01a8a7c840301d46a88bab061507e60bf825f0479062e8e88a40822f060c0d94035831602d43a18117160a080401a85c90b7607e42ed4941988a28e22edc2d307822bac4a08a3f1286176a4a0c3c105a6294c49f85dba2fa298201ad0710bb60f0416980351282176c529893f128d294e710861b21d9251e2ed8e210c5e18b41e0861b05a6423409f81430746258c4a7832d206900d601a80370cda43d22edc3c105a61a344a385db128328fc51c894312be30545f4904907420e8c8de888b034604fc89245db8bb625024a3c66d184633a44a04201960a045c1e082d30d1a221c5f685c90b7631ec1ad8a5f128e478c81e8a3f148228e44d88943142a30548c39175040243c43c78a5298f70b4c1e08aeb128e31ec4a48a4523c531ee1eb83d907820b4c8578be9061641240d1806f23c2478c6588446928f148c28c8d1f14c2004c8be8947092908061e089431362221c403851b207a461c898857718f63ae48ba820121ee2e0263dc4ef0b292fb61ea903493532ffc558498d97fe2ab20c4c9c50cda36aa08bc3c105a6045c2e485bb0b8a2c140c4888d149a292c4a18c5712c2388443991a907420e8c3c7877903f20f0408a88d112662fa40d1823d0066440c294c61b15d506260c481f986b629820c4cdff078221cc3c791a91c4228b463d81891c42186c841418994be2b5c4668dab002625fc3ea85451112263422c411787820b4c346906d022e22345268a4b1362250c6e48c5712c2388443991a907420e8c3c78779022a22cc4688b811192240c49989a903f2186c2948189047a41cc01987d7051603cc037871b1c8e154424585988313250c0d18189061e16444874529806a00dc29480f283f304544648dc905a61a344e287cf233e07e208bd06d1bfe0f5c1e082d31c4221cc8d4878f0ef2045c31091df11a223243ea8933111229345258dc912c2467c11e83a703f303bc2ef91c11149045e1e088730ef21e3c8d48e21022e0f5c1ec90a70c5e47848c188b311a2240c49987d51112293c50a8a4b12c229346e482d3233e08f41d380f300de0c3c0fc820117d9429e169868d138a047c08a87cf1112293452589431b922584187919f074e449c10081f90faa22245268a4f1b9228545f6c80d0a2e1c6a08bc3d707b20f041698bed147e28e44a1895f126e30545f4830b209222246d681a30faa2d64496823d074e04440238b81214e22a430f9047022d2fb61e088730ef21e3c71091a907ae0b4c63d8dab119a23443ea893311122934525894312c22fa418590ab03462fb4456857d2381420e1e08e2110e646a43bc8c7b0f1e0f5c8f091830faa42ac841888898f73c6c63d893ea0db0f04169868d21f622345268a4b18ae2584710887321d20e841d1906d069e43ba836c11509f2234450388cd12860f041698a1d17d20c2c3cc81a3008e1d1c456906d2172271287dc3d521df2ffc55c4743831602d43a1919c94a701dc6d545db8cde19b41e082d31c4246a42ed861f0c420e8c5c0891516b2294c8de508d87820b4c87a9103211a46f2876c3c105a6257c60a83a3237a308c09f90fa8e871d0c58383c105a60d744298a29144e315c64c8961182a388443991a9061246f43c787790346321c78d82d307822324855892b0bb643b23a1c3c105a61a3459c835d213222ac87f8a29144e315c64c8961182a38844398f1b09f22344503879911ee0e843a1888a91ef28a462b8e21078221cc27c8c9906ba3c6c1ec83d71b5619b487788f6a3cf322445551e58b62183c71051e39c4246a48f0c62f0c5a36aa8efc61f0c4236aa8eeca39126e179a8edc91514894706366890e8317062c53e4b7d986224424e6c1770d71062e5be80b503162734584503b893610b42384e4796b240f472349f78b0218d42d849cd85a62c144fb85c90b7627345808a6115d606b41ad807523a60c345818945172638f26e6c9df072a2f0c5e4454980ea15224e6c9f70b9229841ad8bf913ee16ec2e482d30d1a347c5308aeb23962c0c2bb866d0cde1f343658a19121e24fc52691bd139927de1698bff207627dc1a782d317fe) (q (ReplayFast.packedGroup 6 0xeda87bd073122e06c271ac6c303b63f444a68951192a249c4c98ba30dd6082424b87150eea0ab42a08e34a1eb1b1c36488a4999306b4664830c84e306b42278be3061a20c413850f1871a219a877c1db040943b63e78eb8944b289418550b987d6227a85bc2931ba542ae228844916ed429e50c8a38a13714d43054f6d84fa3db284cc1af1b3142363d487a7006142260458318a10f00b401587c4a1071cac25c5079886e14b4243502b8aee40aa838c56b096d41b62168486a0bf28fc4f186eaa09327b438a5045824e0ee281ac2d10d8633840ed89df17ca2dbc38a832f20670cac0a089709f57201c60888529e9f052435b4e538516061411d4e4796ce0ee41508f2a9bff07143834dbb992a28426c4c6c5216e38f2501c58113ee18d489e86071406182a693c3fb0765344e274845299d342dc3754c85838a0c5a5bac1a716e931ee1e38bed8f2a21ca5bfc6c905aa25da245c7890d861f3c5f6888b111205145bf848b0e263a2472989ed1b9213d464a8c5714262f844398807024209ac464851b1d1d122e3e78bed11162dfc44486c30f12122c5098a1113c6315c5f086eb10e221cc632c4f5024209ac5d54bfd86da0d0a245c7cf17da2224291848b11162dfc0a286c30f12201c74788df134e262c5fe86eb1726290443884f10d1e15425fec52317eb107423f4bed8f9e1b0c3c48a4d1496293c4f18dc918ae28545f086eb195236244388873101209ac27a828502423be2245c7cf0d861e242458889149a293c4f18a151e9e1baa245c48b0f9e1b0c3c48a131422283c4f18c57182a2f84375887110e6222c135844d02422dfc5d5cb81128d122e3e786c30f12201c404854b09161bac4ef8b93182a2904445887110e62dfc4a3812104ce2e025bfc7cf0f120a441438ca913d727ac40449a996de2864196832b0d9a026c04e8b5c93330f0430d830b1856165a4c6c37d19ad251e2918945828a2d62469c32d05220cba455c06905ae0c2a1cfc6cb16fd06264208faa817719b466040a181420f0416980b501760e7c1ea83cf031226621cfc35b04022c1a0c4c35d07820f5c1ec82d310a628a487f910f18ae32644b08e2110e60c2c30d862d0b2225dc88190ab0e8e0e9a05dc0a1016a02ec1ea83cf0312251c2de8a6083131a34583835b078222ac87f8a29144e315c64c8c151c4221cc6b384f91b56062466040bb816a02841e083d5079e02ec1cf88d3131a42644cc439f816a176c05083c107ae2004059835b003a2eac1cf89a906b60f041698945127e2524493895f148a28cc710887309f2214c5728b2b002606b46b88795040e082c8d28939127624ac5c08115236e0e9a4d4c35b143a2c021cfc39f1352183c51f8e2097572bdc84c8af093530d6c4a18c89143a214c595439f8ad60d6c1e086b50d7e19840ba816f073e251449f8949172630545228a33111221cc3e4877510560b2442980311b763e0c2c18fa2873f19841ad83c105a62874185806713ee16c441f85750d1614f429a8faf17ea2c9a05dc5db016a02841ea83cf073e251c4c6899910a628a462b8c991c42183c05d4999957641f4536498d869a0d74209817714d902ee16983c1079e02ec5f4830b0342019c2d8883f0e0e29840bb841510461afa4a3d089155923de325864700610e7e1cf89491466445247ac16f08af0b0c020439f816a176c059801d06b602841e083cf05a61a345f49049061606840d1806700d20e7c47a845706b623dc513911291ef0d6c1698c1514322c1c42986cd11ee22a4660903c81771efc32580ba91eb0d6c57b8ad7002621545148a2f144e23dc62b8993182a222471088f52066477a22bc57507820b4c4fb85b10c1e192c3238e210f7e00c451f8a39059232244af8c15082a09fc358823310560e9c3e488531112178c58a439f87b20f3c2b5872108ae12dc4a387750f3a1efc05d839f10e62bcc31d81750c1e28fc51c8aed0d7a243c49b8c150cc21b442f388890a42421a4a3c82f104a1c1c161853b0daa1ffa1cfc3cf0eea1e743df80bb10e62bcc31d817514722bb435e8c150afa198445488890fbe40f2050c5db016a02841cf8b08877b16ec5ff439f87aa0b4c4a3839f079e17144c683bd110526368e98d1918421dd465b817508260dcc8228ab515623dac55b439f87aa0b4c5ff8d1923a626a455b85770d961f645fa8a19121e19b449f89bd13f640f48389049215e2e0430c84c121520e7c2f64947928e16ec5754947a38a2632050c5db016a251c050497d8cda22224a3cb09079e21fc1dec6af082a0b2432640a187aa0f3c2ed82d3016a02841de8b3f157641f4536807506b634648e98b15166615dc6108b2b035a31922abc5690d7d0ef61ae83d5079e0b4c1de90990402155c61088d3956a41f45334743943630ea1dec35d07aa0f641e782d30d1a0efc1de87430aae01d44558a29144e28c46148c99182a23e418681a3128e183c4be88d3198125f66d5903d09ea43642cc494780ea43446a590d9128d234e33086b50d7215ac0af8d1315cd02ee05d87be8e87234c3a140bb82ea02ea469c35d05a606b44298a29192a326418690791fc51d0e1cb83bd077e1d0c3308c2123ae34646938cb7161e220c2bb866d0c1e36ac26085ed23ce26f23cbc2c908291d0e1ae8853072e0f3c514896510fe183c31c874b0e862c3a3a5c5770bd1) (ReplayFast.packedGroup 6 0x79c1a1538f870217040458f4aa06b1e2481a538d8fd24e2e1f5889ca713065c0c683169e333c642ca538785a20cba9c2c44f0c4a350a9c1c6c902fa1bb29c0c3f11a554dfe36287771b414df69bc8e8ea6f719a466053798fca222c148925a97db0f0c5f6537788821baa9bac1a11b41278642889e114514a869508850a6e716dc2d8858308e14dc680a8c9b011d4dbe005808ea6db13e4279869ea6d7072c18b536985c62ff29b3c77f0d8a1bb49b2c1a1062d4d8e0c681caa6c31e344644c9199221c529afc85b0b5d27be0ed89eea6bb1f5c4064b9f8eea2e7a9adc2d106154d660838d36a6af188430f8b80946f119451b5355801204229a9c62f10e94d46316844b0b294d3e07380e500aa0252800c34520020d029a6c7050e16087c39d534ba22611529a4c3cf1c9d4d1e2c38844a68b1f5c1ed888a973316245cc5343837e0c729a0c7e511154cfe2208704a67b293452589b118ae16544388cf5888233d2658ccb1245d4cee3c49316a6334c6451453398a32149c403533789be181299ac6c31aa910c62188844a66708cc998c6cb0ea1332e3e78ca284030d7c100807519954cbe0b08698a65b10e4243532b8696086c1a2532990a22eb43775327820e0ee2992c77f0dd94c8e3c98870a643210441c836f06894c7e3128b56a63b01fc2ea4d438f12350a98dc6251cef1de473b531998ae4c5e30d8870a62b10cc23a5313820e182a988cea90c4a284462b8e2ca61f153c22788071b761baa986c6251a894c2e4ed8dd2a61310cc2385307869e3a32982c433254d017e02f805d1089447e16a911ea6070f6c3eb888ea6030e1c07252ff81ce039402a80b0a5fb022c2d852fb896e41b425c491f8072247c0f152f98f4e118c3b5853b087d4bde1f292f5024a2d9a97ac36706314bce1658826a5e3212439692ef86ee2192976c7770e9d46665a89198a5d72aa456a8e7315994a069408346a5d304b469092e780160242972c2510ee12e1636e827d170a0eca971c2f125c30bcc00752df87fa093c3fa88a325bb20e43b64c5f849e0ecc154876c850f0a1c62f52db90e221d43c783c511914b6641e83b4a5af0e0c1c2801ca5ab03fc09752d3803a12ca968c6d90e154b3e2c492cd8b0e003a835c57d20d54b2e1729088a593048c085464f90fe193c65b887ca58f15dc5a952c58b6a1c0c18e52c38ad616e435a4d7b8f2635ea95fd2bf08264b060b48030a57f0b2420852bd8d221a5c34c8543023224d295dc3f5113d4ae636b86d9001d4ade165882ea56b15ac35f52b3805228243cc52b190a62eb46b5509b8b02426c69b5269908620ec9345079897241e425a52af8f962a7a956cd8d15894aae2528d20a553049c1db5035869e40d277bcc5712ee21c479384210c52189477b52a78a1a11c2952c851143628a2951c5c1011d4a865148c9524754a7e2e080e0a53b13fc270529b84ea094a643c3cf190d4a662278cf0a52f04ac43f52958f6e21f2949c12908294a460958178a51f049c0854c4786a60b446234e6d86f639b24a2c51912894a3618c831d0706072a5bac45108922dd2944cbe113464a22858c1d921621c52945c1ab251306945bb5287834e0b54186528586de0d02941c72b24f54a06926834484e301d4138527f8b8a485293ec72d10d532ce6598be8985f0544055481390261aea138c44f185e09c293dc5c510c549e62a08f28a4ef188443a52758cde2232939c2a71139488e91181eca4e305bc20b526f8532105a911c2a7244549b62bb926b8c3633c2934c343068e0fbc0554271835a09c44198be2a4cf111436386eea4cb121c259526383da0d0a930c7750c1e279292fc3fb113949762dd8866a4b71b0c38a52598d9a495e36788aca4ab1814929c53d0ed549463f9867f114504e609b81391119493e1b880aaa49b0a940f6524b854e07b2924c37102ee103a923c2d712ed3c5e3608f16a48b33dc5095243828a3372920c60f10e148fe0b786b6a47b0b742bd8976a4771b0c37552398d3e14642a9523788862dda91ac44f1aaa20c42cc52338cf6226a6becd7d114148c630d8874a45f15dc30d8596a45b0ff41d94d6f85a235ba915c6251c4148a612783baa44f24640d952258a461c4a911c29f0ed9488612783fd0775487e12a83b8a21306a4884444783be111a90ec4491159486e4468c23225948664548946999301d466448f3817a23cc197521783b6412290ac72b10d5484e3ef8e8e8aa3146c2a8521187ba0cb40a1888ca41f1e4c84b920d89ea21c2905c04701e1469e1e391a6a4130f7404e832ca40f384c6c052058b0216d2901c665111a17a41e7920181d20ed24b4c3cd116625a28ffc0e302da02c28fec62d10e147ee1a9911aa3f314848fbc41f098d26662bb8998a3eb102435c4bdf87162f7a8f9c83b113547c63128e54a3df22cc4b483caa3db1a0430251eb8cfa227a4ccc075133131ae0ed835718d6214a8f4c3eb0765479e3e586cb1ba1478e14e82cc9e3b0f6478e51e186be08028eccef51019475e3ea8669111147061c38fb6a36f0afc15551a5907a0fac8cec677113d461e1e08a3aa30707a41f68340a28f22dc43951319f561a3c6d6512787b63c844455125849e1db2889cc57222621c288ac58f12ed444e61489770dc61652887c55302c61a7a881c35d035a1b146cf50ff835a367a87dc15b02aa))))) (q (q (q (ReplayFast.packedGroup 6 0x21fa964c3cf10860eca643cb0b160a30bc5138c150b0a160c4218c871db2003a2cfcc2f144e305496594c70b3e4b229bec03d1f1d4b265828b0b1086321c1d9459fa98e2c2c2c08afd259630bc5138c15145e2e8c51489f918ae1614421883f29922c249be928f07720ecc0a983cf02164b244458c23111a043433091770cde167c58186c50efe353c3f0861f0bb23a3c3aa82611191167e2cf86b8a6fb35c4439887516061dd43ca87930c421db446487c9111622240a2866d26f95326585858115fa16142c1800f1086193c57f8fd3189a22241e78ed9204d531e965884323d14b2e6178a2913f2315c2c28583001e160457e883b0466092c1288b030d8a4b2c58594c316121dfc771875115fe1f2444e889b07fe531633d8040a98716142c1800f048a5306328887ea97f1f2c58252cb8b0a160c0078251160630bc5138c15145227e43ec88850b0a160c007825116061b141198bc90ea22224582877f22ee193c5844c2f90a64b2c5578353185e2a5a965c34d0b0a160c007884310764b2c54b835d14fa079ca5e52cb869a16142c1800f108620ec96594bd87ca0d0a965c34d031a335a617c34d06b24b2c530459f8b0a160c00782510b022bf42cf8843107615d441f94bd1c8230bc2de8afe985f1b0c4288a29145e289c4bb8ba3182a496c44581d3064e0f3c55783bb185e0d2aa5ec6c30f921f3c3b68b050eea1e7c58488511b4228a40d08c5712ee21cc17e831d152d52ee12283b2a973227444f82a3296f14f402054b5869a0c6c7ec54b38fda0102a58c07f272d52be5908611162952b613791eea51f0ee41d98153251d52ae2bc857b16b952a60d78be104de0c22a53c6410c7a00c2992c6c52649529643e94a384fa0c72a50c67f0d020102a4fc6510f8552760ed8ab2a93720e441d8f6ca9331ae435e85070add525e13e831ea92b021c1be8f7ca92718946a754918f561db2a47c58700622e242698604a91b049ca0a548b87fa0ecc15188a29e77056c79d4ca5994a302a2a1c47d0a86125264ec34f03b61b0c0d686ef13be27a45f28b6f117e252492d871906560cbc858820506120c34292814104ce04747478c9ca9131b0c99454878b6216d42dc8470a90b0bbc5f5836d00aa0c62a41c88f2903372c92d547f8c7a182aa3ec7710ed60a8c12954778ed651dc3b7547b907222543b554798fd23ebc3b7889d28ef1b74a3ac2a104a551ce09683189edb11ac88687050e123dbc7b65471908e219a93ec38924f951be00684db04a951b626b80310c7651ae07c8606a8d306e47d9546785e2003aa32c00b015550560a89414a8c71de454f546182461aeaa2fc0ff077151768b18a9ea8b35164550545b8e5e4fcaa2cca9d09162a92a2bc359151d51560ad9428a8a7100c20080409d430b64750545183b6077c0d8544f8d961d3aa26c1770d79512e729892b1191482e2f685e7027e482aa24c72f105d511e1fa944587e60102a21c2c9083151060ab8064852720b441385410eea0a4c34b44bf8a5612faa1fc7670c1950f61ea82d9066150ee0b78040a87315bc35a54378d5605d4a1acf31105550ce0f48d2a9d13113c744543192ee292c448542f9c06353aa16c4bb178d2e1626f84d701fe041c0188b85001d50ae3ec8a9ea85319d4020542786e60d0a841c72b0ad6171490a86b507160e2400e9083096e10b468e54258a02138aa11d0a710e150865678acb14ee40d4554541f959606b453b4f779eee29d2a0ec60d0c0a049c084541b886a121aa0cc02b0cbd505e56787891595505602d8108a8271b0c6a152afa55e2a82789cf1315de186c586541184960ecaa07c5070cbd503629584fd0ae1502e69c860d0c0a049c285865ea81340fc6ed540783d20d0aa02c37728070eec0ca81eca80310049fe53ff8fe6226a9fec7f511394fee15487faa7f3121c9fbc4b5096e141423a53f5803608c29f9c01b045d4fc61538040a7df1dfc3c48b030fd22c1297ccf1310e110a6418842881430bdc050403583ea00d2664c35b1991176e44285daa1330bdc9f747f98db64be23fbc783213119663fb803f0ff1195632a802d0cb102860fa80a09a8b1b0c6a24035910a00d22edc2f70bb54fbe44280b4a5f3133497c499985a6266287fc35d21fd28de2198a36a5db1b149764fad8a7a3eb26c7c6cb1b1d4b9636e92e4a4bb211c92e518386de460a689c41f1a25349e1758d26a7db211c5854f3984c63ce2812c6d72049080e14f8202a60b1be4982529b831e4a6a9f5c4b50a5a12e29f4c05b185d4f9e03f8064a7cb212c42253e391f626da9f0c84927bf0de48c253dd88d616d29cec36727394f6e16c8a1aa7b30f547e853d780ce0c629eac1bf062d4f4e4d08b58a7a34c2c52853cf85e221129e6d1ad1b554f2e33286150d2d4f262a78faaa78f01a4186535d850e4d729e2d245100d4f0e67685cea78326e41d953bf8b6a0c5442253bd90960bac1fd834298a7004c6298dd8a77720c42cb53b98e3e2fca9dbcb8112894ed63128e00944b0f0451253b380ea0d4418553b188ca16d29d7c08b275b0e0418d53ab8c1e34fa9d4c3c110e54e9e0e293a586f60c5a9d1c26b04ce08129d0c84720294c36361930ca73f172c39b539d87e20d0a9cdc34f035a425c6128e84a733063c0e553978b8216c29cac067063d4e4e128876c9e3330a464a8f18a723) (ReplayFast.packedGroup 6 0x79c0074c259c7a309450e43a587520e9416f82e1078a0f0c5bb54d9907a0c5c43e887f04fa143c3e053ef83721c2245cc7d9117236029abc64b1e614ab60db8316a3bf0e247ddcaaf255a29f25a5cdd315b116860df870a8b3f160457e859f158a168458493ef16162144a6c8b4b23be2abc1e78fbb29b64d5c54b54d9a7de2c2c2cf8ac5109e16142c1800f108653640c694df07aa2abc0f38a7d0142537454b54df8b0a160c007858115fa167c56285a116124fbc5858851144e53640c681d316de210ca6d8fd1152e2abca6ec367062d53664288a2716de305451493ef1616167c5628843107615d4a6b8fbb155e0b641ea832b0e1e25da7ddc851144e30547dd8b0527de2c2c2d08b090b022bf42cf8ac5109e1614421883b29b20f3c1f683ef189a22340208aff0cc2158ca6d8a9706ce49a42de944ca9b728a462b83c105a6301471054d99452315c58583431a560d9c53e8a9707820b4c71080a11809535e585884f11162d941e78aaf068634ac1b38a7d29ab028454b54cf949a292c4fc890f07330e643a8535796962abc1a685850b06003c421818d03ce0c6c53e808b06c229828efcb4b155e0d342c28583001e210c41d94ce9f774fbc58585a11612167c562858115fa25f47dd885292fb28a45138c57182a46f49ab91df0faa25f28efc3d92352477c74792daa6af289c60a91bd1452315c8d4888d184619bc7478b5926ae4b6a7ddc80127de2c2c2d08b090b022bf42cf8ac50b0a160c0078843107620fc1a68b4b155e3eec1a183cf07de0fb4020851329aa2a5c1e082d30bb653641d0823329ae067aa6cc961122a292c52291bd111a46a443a866f0c3e188449a54d78372534aa6ac8430b0a49a49f78b0b0b422c242c1800f01160c6c0df94d389162c027ddcb4b155e0d349f78b0b0b3e2b142c28583001e210c0c681e714fa176c1b08fbb152d4fbe2c28583001e210c41d93ef147e3224429834d16962abc1f894cf86860d140f38a7d06ba0d8454b8a6101160cdaa64c7ef00814fbea6793ef160a2d2c55783f129912d2e1a685850b06003c421835306b20d5c54b8a6114fa022c5a553efa99e0d342d08b090b3e2b142c28583001e160457e8843107620fc2d18aff0c2a3b8c7108a9727de422418b83f1036e3f02a67c5a11612160457e859f158a16142c1800f107615d441f94cf160a168c57f86151dc638843ba8a9727de0fcc1f883f5155e010416c88530fde28a48f9896512ee198429a85e70ed61d1458153ef8eea227c44e853d0fe24fbc0208b01029e06fc20a88190e0d168e41d85a30fe21fbca68c04123d70fd48f554cf8b3e2b142ba94cf07e60fc41fa8aaf00820b64a688aff0b461fcc64354d18b422c242c08afd0b3e2b142c28583001e210c41f94d0a99f1684584858115fa167c56285850b06003c4218575107e532455782d916a6533c57f94d18c2a3b8c7108e170eea2a5c58081bf0e16169418e54cf9076168c44f853d0cfa01043fa94cd8d962c0aa64c5a11612160457e859f158a16142c1800f108620eca6493a9152e32d41b3889f21123e12a64cac510861e243bc8b011606532457f86151c422a5c1b393d4a99320ec2d1889f280214f43a954c1803a12c27f7c2d90e85364612680408b4720ec8f9889d02b619eca2245a1908636442d0831d0b4621fa2d0cd911a6a2c142d08b010b3e2b142c28583001e210c41d8575107e2a5c1698fef06ba0d4c53e8aaf03ce34ac0cf83f104662c2ca6094c39bae2c0aa60c6c50f9a24144fe8bc89fdf167c56285a1160215d47f78a96a5931a144514d919b221944952c27d10f936462cf8ac5254a2a5c16981a10b422c042ba887b1bae1dd46c88b02a54b16142c1800f037653027ddc31b011629822d0c59f158a16142c1800f0b4206f43288575110206fc54b82d3037229f41ae87a5190f1d0c58145a18b3e2b142ba87af152e0b4c2d087a5254a2c0a617c1e70e751ebe421831d1f76168c3dc88808ea719f4020459f985e28a45138965182a167c5808753190e2c2c2c28583001e1604421883f0f5e4b241d9818f048a3ed2964c3cf25920ee40a9810a8f5f2c2c2c28583001e210c01587af079e2234330917711ee4b241dc81530246530ca63c3e700814b261288f73a0de2c0a3d7c58115fa16142c1800f10860ecc1da824b04a2063c09380f702462c0c02087af16123dcc57f92c929851ebe3d785a0a987158c35d52c98cc2366a7b9c8430aea18549014c878ea6167c5808c2f145225942c28583001e160457e8843107615d464394c700620fac1d983b5049603a409380f710fe010458487ef1146198433d8f730bd13eee421808d0639321e2c28583001e1604421883f005a00bc7da818f29851d4e2cf8b010b0a160c0078581108620ec3a98c872592531ca64802d0f4e530c12583eb076a042c7dd803d29971fec45154c98f8609448f454c780560914a61c3b307720ffc08552c9908616142c1800f185e28a42cf8b010ea64b2441f870b0e0e11ac4278843107615d41f5873b17ae2a5c1d98ee704a234ac58192cb955e0b4450d52c9831e47a2643c7531086530c8f445a1907e1c2c2d088808ea72c146178a27182a28a44fc8c570b0a160c007858115fa2c2c6438b031b5a1f348bb888b259208cc122875325962c223a9ce2d0ef217643a952cb91ee)) (q (ReplayFast.packedGroup 6 0x2cfc8378cc31f29561e5a08b4310a22eb47cb557f821e222a34ad0212bc6043c99486949923569c0068c910e561c7c2394c91ab4e110464886d92b0e55fc33086751a320bc41e783e5109a21142ba95bd1612223452689b11912214457b8b212b8f18942ca55bd96822d0c57d95bd164955fead38c91001a1c8423784ff0e461c0436c82f1007e18241d7957eab0f1c8433f87ef2b0d3246ad382f1001a110423a8d3908e600b4972872f2ba2577c64885ff2b8e063c1dc55c78cc20bc41c88009079e2204ada83e52b8d55fe0cf83e503e1324600695a71a72577c2208475005a11cc39795d1107e4b9481083cf11021824abf83af0f9232440d095d32bc7222c52689e319121bbcaf0c8511655324681082f100120f3cada819f03a63244ae1d5c31685577e33f87ef2afd574697286050cc219fcae855d396824ca459755d185e20e4400483cf11020f94ae3884d1b6256d2ae3d021193a570c4468a4d13c632244288b331f2a2caa19ec845033e0cf442655c396822a345978fa121fe2a9aadac31d131a0242ad3c2f1007e569cada909b0b020ebcae186d90e021c9cae38844ab870bc4ad395b50b02426c44080ff075e0fac1c88009079e1104ae886610a6a19d497295dd094a12a439884670b6200c4ae181a1032606ec4228849193a574c7bd95c918f229344f186f1164e2a0c55a81db1171577658490211ef62c14aea8c792bb72934aecc9e30dd62c02aebc383062d57565928ae9166e3e5c6dd8ea8aba30bc4ad395b50b02426c44080ff075e0fac1c8800d0012181426784710062129425487310b62570c0c981bb108a2124ae84c9d965a2a2c55e8aa505a23272ae9cb3d16622a1c5948ab90fb2076ca4155d1960a2c24a6995c9951a2cbc5539035157d570e01e827f080e102c1f28ecf25fe023aadad5a7007e003422095c30db21c94380872708de56d427f867525ca57242ba95cf91025702ae6cd811605572e59e88b916613e9e7d38a68ab930bc43058845075e571e42495c583e2067aae1d5a707d6003422084751a7211cc28292e509361cc4adb95c310fa2c22ae1d0210cc2570a810c6c32041570e7bd83cf07ca2c2c4468a4d13c637243758b27150639cc55a55bb833e07c419e8844ab7331e458555a7ab4e1c04adc909b08d611b41d780ff006209fc162873aab73569c38086d907d60bc422095bb0a6a19d497288812b8215d442295b90c1556eead387010db20fac22088812b6a129424d84a32b6e1374add85750d6a570698d8b08ab7f2bd459c8b1f2b7b189467855bb85e2211430395b9909a0ebc19e819eab6f4b9432c853eab6b0fac006846f2b0e13fc9728658ab4f569c84d80ff075e1ccc23380310e6a06d4ad9c2c504fd56c642895af9452289c64a8c1518f23e5aad6cb3d16622ca4362888d19861baaad5c9df1726305451788511666471c5a055a7888234e4ad355a983ce067aad3d2e52b41569642283e51099568e4268844ab435674ac9559f8c4a2c6aacecb93145e5602acdc317063a0e0404855998d8a4ca2acbcb3b16862cd48b18b2cab2b2bc457d8af322c62bd2ac9cb01160a35ac581531b95fe2bac582931b16055646168832aab1f2aac55c8ab71d522acaac6c6251a81562e1688930ab130b448f35587801a11bc27f85052b0b120c29f5583945256064288b06aaff18142c0847508e6141424d853eaafb19e40a686b6aaf71284282846eaaf313c44e2508b8c6a4b0a4d4c9a914320f6c845557789e652b2abac50f0ed555ce01884d71f5d55c6172876d28be3cc2ab7c15702a20eeaab6c15100b602c2ab5c7770d8a33a2ab4cc0324b5559e17983baa66f161c99b556587a20f4c5ac5563838a0dec18f55618ea227e44f6555f85ce0bc4553955d87822b52aadc1d90fba1c52529c1d714a55566282850b0d7d50263659408aaaf1e246d05555857e554e1f68416aaa3191431c897507ca0414208841506e205e2aa7c58121363a2c305554da9e60c72319c6330b69552e2ca95498aee2bf2aa3c45b096613f421f5545a9ca00c2aa1c03b007a1fea671c56b19c555061708a18aa7f210418d553d83722f3a67aca151326201c67a8492aa77070418f5539918a0052a9bc145267200e44b983e2a03303ac80c55359a7212caa99c26f257954c6201867d1145476e1e093a923b60e8aa97c7f1113954b61e08f14aa5705e420b5529834e2292a93c403008154962d98f6f011d548e0f48340aa4316d406385aeaa3f0afc113551d814e0d02a8dc2c92a333edc20a55178ade1afaa8ac29b10552f0629e815b1781544e1628256aa2314c4258550f87de54361f68040aa172464466550989be51f2a83c03108da16baa82c317012200ac0e5550398ae3b8a5fdc36100262feaa80c279059953fe2de88f70b6153f60df831aa9f7008407254f9838e0c5aa7bc3fb114551b633c946ca9eb065c0c8822aa9e70ba4a78c2e7001d53be28794ef082a1044095838b006209dc1db83b31d9a05241798639021553be287827b0062049c95483b5052e0bc4166879f04a93c1e1c4841108260b1478354ed8ede1dac0ce8252a4271f8490954eb86e231c2a74c3f51139539e74b94c91139539604383188bdb186c2f654e38aee18446a554dfa9be181aa70c5811a6e537e30280ff273f135c0184ced99da4e7c67754dba4d2) (q (ReplayFast.packedGroup 6 0x4c34592565189162ce2b26d5872c832db4b1d563f9f2e2d0a511c47308ee002c51156258946141423b4c91893610b423946958db21c04b1f433d99220cf434a964b298d39ee0dd827e99230cf434a964b00820a6c15082a92c821b64380876d2c4a3a2caa78c9101d2048c4408e7b1942010415086d9033e0b9c167964cac9f21445148a2712c230544468ad519a62a9ab26c3cf2c25592e0ad81531a6d59265978b37167a2afc1a992b0ac8f05d401856258b020024b12954eac4f3decb138b2cac8b3dec378964390e62b2c1e08a9cac83590436e9632ac8300ec34a8581001a0024aa781092b7e00b4abed61708e11a5619e800d2afa1a5436c87012c3658fc020810502b6182474584d704a211bc3b687210ff958fe17882a52c7b092c0cf561b87fa0ffc0204695aafa0cf400684411a7211ccb0d8694ac734084ade962d111a29344f186eb1ef6589e59a87771675586e0ad94c68d2b4b9417883cf110218243028105075e20fc0208ca107fa0fdc0cf81a10d2a1cc439595bd204258b4377962713be586c59a562d95062c9c55a962ba0de372c73956278dde277c60a848b20de2cc2adeca8d16862cdc59e8abf1f2e076c4ef8be5073d55f600680092afa20fc37a84751a7200b48ae8604aafb0cf4b1384a3094a1104b1587010e5211a439287212c5a3a2cb1980412afa056cb19804102a605341e786070aea210cb1c87fd0eda091c01883ef110256f4b1d8a4d13623224b1e80b51fb62b42b1ec317025e0d3403388590b322bdab1dd16d111558e6b19963787ea0102b1aca5512622962b19c2a905421db2b16c3cf192258b4330815b00823284150819f059e0b9c17683f32c5e22345268c891fb62a245689631806a2a8ab17ca8d16822a9c1ae8a8d168224c455f562d8c1203e40208ca10542067c4218604ac570cf4b1384a5001a110423a8d39263600b4648802f0012010408482a90ed65114305883b2c561cc464d81d0ac5721ec0d083cf0d2b408466193290d29330e6618b408d2b1a54597562993be2e4c60a8a2f111a214c5a05627801a11cc23786d90e0200b427f8c9199224c6e0ad81530c113246004804119420424150860b1086067a19ecc9126360cf4252803d0b02002484d9625ab7e16c2ae8d09915a629dc56595d11599588eb0e961f816a2b54565848b159d586617694dd011a06ec01855bf824a042219ec03d192200fcadf840505da4c6c2c080092c321b6438094dd2c3e14d433a853d0ed6588484d833d021200ac12b56218e4e5802b0fc5811ec6160401e803f080a1b6417680092136211408488490056095c19e561d816a2b4aa89c2ed0e7630bc1b7819f2a26089ab0dcc1520dd586601e8c91263600340048471005a042484d55fb816a2a4456a941f2bf556fe98d8581192200fc01e80090cfe2da4302909b099e14dc0748109005604940918257110256fcb0bc4a50b6158465969611167558561698cd2ac2335ac59a539b87824e6aadfc581001a11c436c87012b7e2efc1e7873b2c220b3c1739613961256045148961152e334c5625611833e086c10b8418ab7f1b6439195a7107a226aad3c845033e212c0f8531b992200fc01e800d0882569c36c87012b7e133c26e852b0a6a45fc23784a50e521c8498d840505da5374b07c6b52c014c6e35a887b2635582e3658714a6370fc40f896072c160b9c98d8831158a2c14b068af315ee29ec55687cb18d5583657f8b07155e47ec54b560b8012067c12b802b0212181cb04c5752635581e59f8b3b166a2a2c55e96058f9657a63658c6aa93b527454055bfab4e1c0436c8c91007e00f400680092bd2101417695bf22fe0dcc01681090c1219d439383172c01580e62b8f15160557f645c8af2ab7f3244ad3803d007e57a420282ed0e021b641e795fd2b7e19d429e876b2bfe1ca4a6e9601816a2b12affc2ed001a11bc61795feab7f00fc01e800d001211043048605021215d4016802b024611bc25284a30e521adc16688812b7a10641a695bf167e307459d55bfab7e307458355ff833e00bc12b55fd807a324401f95e9080a0bb4ad387010db2003400484410e423464237802d005e0424304860b0cc219d429e85752ae656f412b819f03a657e645c8b02abd3569c38086d9192200fc01e800d001219fcadd86050212210c016802b08de126c25187290a7e1fcc12b819f07e207c2ad3cc91007e00f4006800908ea34e4239802d094a0424add840517fe569aae7c6eb10e2567eacf8af0ab4f324401e8d390012003423a802d021200bc22095a70c12182c33a853d0aea51dcae755bb8cfe1822ad3c475005e00b469c83cf0882577c304860b0cc219d429e883f0aea55cc68c95e92b7936c633095ea992300fc17895a71922426c2c083af1b621b6438087232b7536c664885812b4e00341e784411b621cac23884ff25ca577c30286612bf2068458595fbabea40844f186ef160157e62c086050cc24b94396888107220f3cafbc3e51d9e327458595f32beb293444655f393c657c658095efa04257b63778f95153e06b45424db191020f3c22083eb1b62198429a92e52bd7561caf4cfe11985579e5998b2b1f2a2cfaaf2c4071055578e1be90889b63569c648909b07d603fc1d785810c0a133c6d855d18efe43fa6d8c03105e20f94164884d1b6209fa661cb331656) (ReplayFast.packedGroup 6 0x56b65148a2718ae30544468ad52d2a2d0a7a3d61329ba2f7419e83cf2b5a1984b2296ab1e8d5636ac68b42ad57198439196a9aaba5a96583964f9fba2232b22c33d17ba56b4b0995dd29ba101401f8e8b067a4b3c5ee8701079e59341a69644ac9b0c7cb31860aab1b2cdc57d8b41167a563459255ada59e1bd4ad6560f819a089a975d2eb14ed557656a8abf05b258baa6ed6132bba2f7438083cf07da557441d883d10920cd4b07964d0e525374b54564dad46182c07496632bb6198458388511452289c4b08c15111a2b545a19615154d583e380860529ba583aaaec3ed2c2657745ee8701067a557439296a32c9a3614a2a9620ac9b1c9c0f683730e021bd430496632bb658845ff85c92cf20d1c42195acaabb584c5ee8701079e5a9433096a72c9e3d1e58388512aba289c59a8b431e8e2ceaaaec8512c9a289cb4d8c15255e2234aae56a9a8aa5802b18cad1168258c4544564f97ba1c04b0996a5067a5a9c37a87210e464b3cb51866107da57741e78845059e182c07480410cea02d4583964f15a55a9e17194dcac9b593442856a5867a4b3c5ee86f5067a56b2b07ce8b0a565a8c25287292c1d43968728aa6ad4713fc217846ead432d0c59f8b3b154a29bc1af8c1cad3f1f3c567569b9452289c62b8c1511162b54b4acb37167a54b45535613abba2f74380833d079e0fc4b4a858108d6553c07496632d3620f4423831d2c265a765ec8a96ad375774b3183f117ba1c0437a833d2b5a211433f88990cee0184b3082f5063e558caf2837f0e755a561f983f12bba1c0437a83cf259e5a5441e8847112e181430384ff085e598c2378729160e52d4b4cc851144e2dbc7dd5697963e2c74559967715015a56aee95ad2d2719fc020568f95a22a8c16983a2ad1b09fc018568795a62d0c2ed8aa4ad032b142ed8a96acbf1de4581564d9452289c62b8c1510e62234af3564981020192b22c661160e214c5138c152c73223458555eb9b96363aaf3cb370ef22cf2aeec03d1d164c6aad8c0b515a956b642286070c0a01846984bdd867a56c42c0964b17ba553c08380ff110234c430283e707d650a4ad5c66108821a24007853d0a5e1174230803109965772a2ec7d911213dee1e784412bd534c6217800e97bb21ecad8964b0b020cf41e796391a623dec20282a505365a04b2696890cc2589c22095ad2b56129422e800f17ba5174b2455ab88821984b1395ad0e7a5a3cad5945d2cbe1aa420c545dab2e22345258c57149a278caf396452ca60c0ca2e8a9cacbf4bf42d8801f010a0234113800f0382118401855abab56597ab26d64b1ef61014afdc03f0d1157565a195d516793deeb2583ed1ef650a47bd8661088257ec25295dcabb70b8c18d557da83e2a427bdcf7b077a59f4b258fbf1d1614ac35a4f7bac960f3c220902126e60dccabe84a516123dec58295d52bb658eaabec8490b023efc2d8842f2336003c39882ef00aa4a029b9d64d19853efe2c0968d0c1134c6b1c95b12c960f3c220957d2d0e1014154829b2d0220acb4286610946141435584712d261cb49b980672cc63efc64d886716160d3458495f3149a224408795ef13d22524a158bd91a620c2c1e0941ead2756c4b2596392d0e101415496812afa0a6c41586ab0cc20a6c1e784411a5e579ab48cabf06a62a9ab47c34d2bcd5a36b3185b0ad0f55f4ad8964b07da50a4ad8957d077a0fb4b1c964b079e1104961873905965a1ab45c2d312be334ab43ccc310a228a45138c95182a58fc44587c91056158c020557dac7256c4b25957d080a00fc3449680abf7592c2c09686aafb58e4ad8964b079e1104abe86612d1616ac344853d0a5e5794af5872d10560b247be95faad1719845ff95eaad1316ecb43d6830b615a16353882aad07598caa75681ab6259fe2c0803f1d161812b3ec4a50e6559ee1bd8318acf3016c0555103816a2b345658ad315a229dc548877f220558e6ad8954f02a658e4b39c67f288959be1c08318acc3128c282856cac7356c4abed54f02a6598c2c0860509fe10bcabe55b1910256c2afbc1cd04fd56c6b3795b11a724c6c19e83cf088259ccb3d95f72cf21984b3080410cea58e4b2b5661acf60bac424967d0b0e5982b3ec6df2cba399e4248e66abef0cf4ad8966f2cf659cc1c88d39079e1104395872d08e611dc2c3802f0c0a072c33095f6acf759cc1e784411b6259e669c8b99259a18125d6cbad1f2959de0ed839eacdf0f9cad84b7196822dc455f55e7ac5258fc4468a4d1912214caf355b1867a56c443d966eace734e498d966cacdf34e498d83cf088259bc20296731446598c02092cf0c0a19d46d883730e561cc4584961f2ceb0b8c18c56739a7259c6967860aacdf34e4b36c0412cd719fc9678604acd32cbc57d8b3715d22d0c59e8b250d8a4e12b33c4411b6156c643e95b0accb2d04680965f965e2cdc6b58b3cab6300ec69c833d259e182c51186050cc20f3c220965f07e60fb4ad896398e6258e2ad8c3cf088256c2b24cb412c922a9ab31c0572b7d56c6330959719863f8433095b1167959862198844ab9f2c1c4288a29192a573ab2fc29b05525894415565d8b12003ab2dc8672cb3102435f5657a0423e844468a4d1496278cae7cc5717063decae756559612122c5824b83965a2cd45c18b3aaca73dec4394fa1965e2bec5748b431f42)))) (q (q (ReplayFast.packedGroup 6 0x3c03282e92ba62144b65cb2b0d865b2aae9cb09144e30545148c5710e258eca0b8a351679543631f94a70b02183c1e7840505520a9414d9633216a1b04b748735070e574a926d6f12db61cc4424950d05525b0c7b084dd20a60dcc926860d282a0d1aa86cf4d2a195bc601e803b2de25bde3fe90b4adb75b6c154804109ba1cd430682c506de505407196f39d9a10627b0c24700821b747b056db8c1e0f3c7a690b52db6328414d96331e8e003c36088410bf61cd403283332ba7089c0d095d32c825b2ab73d4a70c6a1604395872f2de62134b7b87ed080a054c30687632dce5802b7bc635294e42d4af2800f141a522605a8acb15a255f4a4456e9add21012b79d6f30fda1fac1f78040adeb0b8c97a56f39e9a42d4a8696f182ae054c00782ef00c95bbe19e8f7b2c96128c285903b07ea0fccb6d96ed8fe60102b74d6331e8e003c05788410bf60192b73ce9f2dcb3e2400756e180ca003ab6dcf4d00815a364988a76a2432b4c55e8b3f22422a2a6c6c94f1912214c5688a891b1a2aeab25c50b2dca11da7bdc33d2c9618d42d396db2dc2056cb4696e10cc25b6c19e964b0c7e3deaa8ac2a92a295b86b6d833d2c96529c31f85ad0c6a183c1e784412dc25b9c22e87312dd20dfc50696eb863e06ec00756e9816a2b345658ad30efe55fab70c33d2c965b6c31f83cf08824dccb2596e708ba5b6c19e85810c7e18d4b7085ad0e5e440cb7496cf08095ba682992f4adcf0cf4285964b2dcb16048cd96e508e15b8619e964b0b0200fc74596e12dcb002cb6856e3aafe2c22b70c33d2c9618d401f96611d1600ec28585810c82169cb6d94a70c7e183c22084712dc21cac39896e310ba18340848a0d2c455b8e64d9622adc30aa481084cb2dad5b7e01f8404adb7584cb258581067a5b6c00596dd885e5b42b6dd64b0b025b3c19e94a70c7e1904285844108e2128c1f996d32db6211c44d85370c1a37ac08456db8c1e5b54b6cd0212daf5b2c67c9199ac4e4662b6ac7ef09955b4eb678040ada32f7430656cf807a054c745860cad972cac59f8d431671592e43e964aad1b1a2401f8bff0809592e19e850b08ee347469c860f079e1104b2596cb1b621cacb468b08ad9b0b6467456cb867a5b2669c8d1d00162f74b5cc5870c195a36b13957eace71af42048866aaff40844388a3f1472278c60a963f0dd655fab25c00b17ba161c306961382b659ca8cccc9518ae21c45c14bdd824e054c084433d867a2f748cc968d0dea58ccb5c84652c965afcb09800ead732f74b4686f52c66466419e96c902b6584cb5c96c588be003ab5cd6c902b646645ee968d0dea58ccb5196c4ad1b5a34b2591992d925b2cb098bdd067a5ae48cd8bc12d815b2e1f39198ab93572459e56c9a3322f7419e96c7a66e5afe5cc800ead1b46645ee833d1a724c6c989968d2d7e5b16a5b96c0ad871cac3fe56c18ed61dbc41f83af0c155afe1548b51001d5a363028609107e0ebc3b8519997ba466437a9633067a5a34b5ec15b2d773eb402056b782b60102b46cbdd23321bd4b19833d266e58a40078f638b123d8c020562982a6003c2c486069f7f5a8c7df846ea33358a419e8bdd2d1a592c2c096592d6e002c020909b0a7a598cb0b9198ad6f0cf45ee968d2c961604b5b96b988ba003ab5bd19b0c160424016802b261251f2a3bcb69008146668cc947708e159662c086050c0e466cb319616ac530cf45ee968d2c961604220803f05520a8414d96331e8e2d448cc86c109ae003c25284a9094652c42d89663010a020c69b80310cc20fcc34496290e6257dab14c5810b622204042829b054a0aa41e783ed1056596439a8227034258a4b28cb2b1682594459f5629ad6e29344469628ad6f278c64486ef10a65ad655a835914cd58a659796912c521bbab46cd3926363d1c02092cf0c0a3eb429e931528ef00bca3b4fbf805e51f27a3c2a91f9e51da5eec881067a2f747a38fbf2cdb1194aa795dd820e003a7dfc33d17ba1c047a3966d2bba0f3c7df871f0e4e1c94b51931307d60f940078587008259fc33a8b4b8cc25914b1d8c77161229344e98dc92d2e2bac3128b4b1609593eb3b8dcb20dd3efe19e8bdd0e023d1cb3695dd079e3efc1f296890cc2584c698800f0b0e0104231860b0cea0ebc07f83ad2b6a00c413f82c9058a2c1cb27958cad132e64966967f973234c4302566d807e0a8414d92cf1d164c4c305800f01fe118cb465613808214d4989c58926253efe1fe94a107fa57745cc8d312cd93d1e43d95dd17ba1c0419e96131e8e11942c0967f2d6a101401f800f1d1637bc7df96890d113efe7df85bb2c415ad6b5383bd2c4154b65688b33167e2ce4a968aa2ad672d04b488852acff584cb3f83cf2d632c1cb54d641161559fe5ee8f4708ca584c380833d079e1c8cb58800f2cfe1984b548def85d237bab3fd5dd2cfe1012b58d61317ba1c8caee8701079e0fb4b5886612d4e5acc8a7888cad672b54020867501695ac619e8bdd1e8e11b42c086052a9e3a2c29b852b1a6203f4b56c4cb006153765838851144e30547b98b0a9e8f584c5ee8701067a53747a3871f0e4e5ab4b57d68116155ab6aee8405007e3a2c967964d86fe5932b55cb35157a39cc545569590ea18945798f1515e9591659b8b4315f62ba459e93111649476e16991da9e8f584ca6e884d1e8d) (ReplayFast.packedGroup 6 0x58d40bb934eac6b167417f80752c695af666b96ff2d3d0cfe68e850b08820cfcb5e88430b1217e42fb85f12e2a5c5e972800eae2b196429f83b92e270a84b78c3e900815af6b5e963325560f94b7884dd2e171dc41d7860cade358cc3fe876d0756213466d56bd87ca346cb5e56dd8fb22adab5ec3cf2c9e3f64307865f2c0e00ac096812b2d7a0f9c04c82cd01c20e3c20c564f96822ccc5448b392c9e2aeab5ecfdb1452289c62b8c1516de21c4b7d8cf1106a0cb46e1cab70ef22ae219fc50b05ca3d1c43e865e866b0fac04b4333875609fa04bc33d0a160ccc37a8701012e58ccb6e8dc3066a1c9c8bf85810c6a16b419f9600a32721248c94dc3801a5af4ad64335adba025c19986f52c661c0419e850b066a16042fb8d210ed61dc439487210ffa4b3cb6f8247006218ecb824335867a370c31a83349b870cf4b6e809706661bd438083cf1a421ca43909583109a584c6e15583ad4e5aba955c5f30ed614f43fe4ff78b4e4aaa19ad6dd012e0ccc37a96330e020cf430783cf2e2611ac2d685a70c7e529c19a840502ae053419f8ff70e465c54ac18c572de2293464488512e162cfab78d6f12c762b52b78ce2116113fde01080b501c22aa45688a7715223f04ac5433fac2620f418e4335ac660f3c19a96010e465bc47b082c51fee211419f800f00ca03a413f82332e2a56045148ac512c20b4c1d45715954e590455143359c660cd4aed57138e021bd469087292e0a5c46b00970f909a584ab82d6a72c015b7604b83330dea0cf4b8296dcae1b211c64d57058be622643b556dd812e0ccc37a833d0a1656b4b6e863b00625c142c485f70ee2091c007570587ea5c12b85cad11c422a8ab82d6332e095c2618b831f05d20242b6ec33d012e0ccc37a96332dba160432083f52e0b5ac4422947b09ba511ab58ce6b2d6156b62c395acadbb025c19986f5067a5b742fb876b2e071fcca2356ddac66142c1fa8d1b0cbe5b4609396b18c1a1374020493186ae24c2b09c8451f125b72ad6c00b09be5b4204bc3330e021bd419e850b012e17c40ad96132b5a5ac433a863b008200c4b6dc2a1053609fab58c15b0d125b7c4248e332c4156b6b0983332b5a119404b833d0e020f3cb58800b02b60f3c39197052e065b6cb83c6750d465454020570582b65b7c202868905520a6c351882aae070b8c7a396a8a7a32d045728b3916424f4444657018c7600c2b7ecad915fe2c0c9888b04ab5b025c0ad833d06661c04b7e86350b5a584cad686892c425b7c1b695daab5b584c19e96fd0c7e0ccc31a809702b6198438083cf0d122c1cb6f96a72db6214439195acac27584c04b56d5adaa28a2b7ec097067a0ccc38086f50a1634848bf87290e425bf443e8661079e5bfcad688512c615bfe2f894f3108a5a9c42656fd8be2183c44b88451a365be65838ac510a228a462b94f32df15b76174800e812f0cf404b800b0b0e5b72b7dcaf320de2beab69c8b72da55be658496f79c425bbe5508e2d153d5b9e18e809106fa0c5ab54c31d01220dac18b4f47825a0c7204bc3330e020cf404b86350b5a3d1cb7396a92a9a5882b54c63f0c6a16b423583cf0e76558cb5456df807a5b7ab54d6a91d695ba61b495daadcf3d1c19e80970b5a0ccc31a85810e020f3c391871f2db637bc18e8bdd05ce3deab6dc0b5159a2b4453b8ad515221f641ae8c1a9e8f0cf404b86410666160437a96cf1e8e5b6c42388451cd61834745853711355b6e19e863f0b5a0ccc23586350c1e1cecab18eb52abb557442856d598ae5b4e58496c9952e2c147108e2d15993ad65998b3f16422b9459c952d1d6a3aa2aaeca2918ae2c2454b8e2115893d1e19e8333012e1604b6794a70c8218d43808f472cc2208c01f852b0c1a0424004825904fd3d1ea53858107e65b54b69409786661c0437a833d0a163484955917f0952126c25187290e423d1c68d850b079e025caae812d0cbe5a7c6e1831700b253c2b4fc4090d7955761e7954d1b875a04aae40978a165a7c096865f2d4e025404b805502ee370ab5dc19f001d5a7e32c83ed07de5a7c2fb95d2ad3f183c1e7919320a60cd419f831d01c65a7cb1856a195862bec2ed8a94ad3f5a844288a292d36315c95788711c425a7caf355d38a7e01027a3cd1b1e8d49365d196769e8f142c8bf924d0c763d1cae98589289a0242ae9d6cf2cc6183474585370d7a226c0bb8409107a0c5c04b4f47a49a0fc41e786bd08120c7c5838fdb144e2dbc7a34d8d9b1a28faa86c36b2bb5493628583cf0cbe2c1c096812707e221445138b6f1e8e0c7442182e705d23dee698860c9e8f3f647dd4ed1833e0b9c5628b052c1a3b42199c33d1ef649340ad85f31e8e0ccca5b8b5086673dec19e924d0be63d1c0ad950d294e3d8431f85ad0c6a17d42f8850b088211c425484a32ba65aec3448405001e14f4829876f00ca4a6c1398333067637bc1139622ad77056cb4955d382b63d84395872f2ba61a242028fad20a61b0497a80b515962b44abe9328aba72264265550d8a16347498a800d2d7549367bd833d0a1640ec220964b094a12a425196c90b0218d432085ad0c7e529c22e96ef2dce4934a8687312ba600f401d815702a65b0c85a800f00ca0ba4b1155d3a94e160420282a92c6642d441c90152dd1543631f94a70b02183c1e7950d007a00ec0ab81532dee)) (q (ReplayFast.packedGroup 6 0x561ab98c85114523254580972d16115c764288a29144e325460a97212e3a2232b97cb0710a228a45138c95182a222408791452e5b3e54581572b95a60f5455e571d9f7a0f54b8e5725866a5c6c39797252d865ca2b92d71b09521294220940b2e56577c30785ad2c7e440c661837d23ff039c50691fe99875c94661563f965e2cdc5a1963f16aa353ab95d40b20a6440c1b395df0b5a0c62b94c4a52e4f128c35a57259f8221445148a2f144e32545d18b6f25d65aac7de972387aa3eeab90cad3166a2af43ec8b64ae3b5c745654fbd9f7a2ad2b8fc2d907aa3ac45b2921121d2308c1e28f2112695c767ca8acc9f7b2adc7de8f92ae37466c238850b0c09330e5688abb07aa330a19ac097066a20ec5a556e3835a2a9219ac335253f21ec666c63f1a390cd619a84a509465b8c6668097253e5284b8cc7f12e0f0b0c415529f8e5e12a4a05889f114220f43f887ef1032577c74585ad0c1a55b4b8380410292105c94f838eae0f578cb7fcecd08295b8e33b86b52d8718d468e55df8c0a5964867c03d1d15333604b884b1697227c34ac681067f19fca978040867b214486783a6866b466c23887390a0a142caef91ed00821fc4160882a812f0f3c19e850b012e0cd434a8587085e10b421994b72d9e0cfc380845f08ca1c7c3938e67199a19645a5802b07ce010443e865f0cea183429f83af0a8209fc1568b0b2d4b43244458a4f142a20345824b4b8b0e0f3c5c4803101fe18ec5a5860caaff5bf4575433f812e1a54a5b85872d9e10cc2178335067a183c1e784412afe18fc19f9627199a5b8aad5c6610c190cfe04b83350d2a0cf4abf85ad001a1cb419f921f039a4dce1bf8318867f0cf4abf94a7012e0cd434a8587296e5b3c217842d067e18d431f8641001a002cad593728667487c199433f87fa0cfcb208bbf0a620102abfc0970d2a52dc2c396cf086610bc19a833d0a16110423b872b0e62161c666860f079e399c43e957eab8719d429f557fab7a589c810957f233227b4b554ccd8b0e590442395c28d2b0cd404b833d0a1636c434a8ccd0dea1c048bf94a707d658d2666c695067a142c19a8db1012e11d42388581294e09241f5963510821b7466693d18bf60ee2666c76f05525b0c29e8c77999a003a34ac33d0a160cd46d88097079e4f4437a87010e4e1c948bf85810c6a16b431f94a72d9e4d3c1f58e670d2a4b8c63b85fb16122a5c1dc8b0b048a58ec0078a4d149e01944a78a150132563c168832d2b1b0d3c53e4c778b020f3c393863f1cce4b8c422885d294e18d439285730c1e120c5848a972b1a19842fa83b9048a09cc007841900ca057c04c8b0b2c7631dc5268a3913a6283c4a78dc92b1e5a5c168869b0662410c0ed8e2d150d563632c95d28d2b025c19a833d0a164f4437a870122fe0fac31a8694a7a30cf428583351b62025c307844108ea18fc1f593d0a8531bac5938f9b16514f468109627079e4664525963b2afe2d0a90fc2e52dfd36c638f872b08e10cd66d88d1b066a36c4232845f0e02025c2c394b72d9e10cc217833d0a16487c9e8863b00620fac1f2884d108a0eb430696db28514f462c3860f079e197c07f860d0cc25904ac68fe127a1487e6d88701012e0cd42c394b72d9e10b4217833d0a16487c31d80312e0e4dce2c3860d075e09fc4119372a43f36c419e850b012e0cd4217842d0b0e52dcb6784652e321c8c380800d079e197c01580ff025a18349a78661243e5a94b17521f87ee0bac90f57198b0e0ff419f80410a5e158c30681270cbd36c604b83351b6252de219842f0b0e1dc4b198b51075e18340ad94b69b6336c4b49c4412b41599e3758b93192a290450888091676353c598564187fa5a4a6d8c335086610bc04b833d1b62529c79a83351b620cf431f8433085e161c04b83cf07d60f94b33884d2b8718341d68844ab4b2ad41a98a9c9e6b09243b84db19a32025c19a842f085a589419f84330b0e36c479a860caa2b337c739537384fe545440c95d29e6b0eb4ad24db1812e0cd4217842d2c4a0cfc219844102b636c4b198f3516a136c61e78db0867f0ff41ff80410cfe1fbc29f4335812e0cf4285860f079e0cfc31f94a7066a570cb1593730dea58d458396411a814dce19e833f0c6a0cd431f850b2b8658aca5385ad1fee025c1e7844108e212a41f483e5058a4dcc124963504fe210410f83b9083255b407192909c4b2cbc59e8e25168558ae391872f08e1350659b8b3d168235045a155c3ab860cfcb159718ad9f056cb674695807e00ec34a86891c56003ab8cd5c30e6958ae235873aab870cf419f8335294e16b404b83cf2b861c049a783e5059209fc124958bac5e562c5998a892c562aeaac5cfd91fb6289c60a888b285641bc542958b156d58be55f8aa705a258baae1c33d067e18fc19a94a70b5a025c1e7844107ce0fa41f282c92b865c56172934f04ea06ecb16d5dd0771570e1c88c9d2b8609247b095f6ab87408466195c31fb658b45148c952bdd5bfe17881ccaddf210436e96e09e9b19fc3f98f4cad7b1fa43b6534f85ca0c7219fc33d1fee025c28584411a3a348437a87010952126c25187290e420cd419f863b00624d3cb1ad63304921db43b884dd0ff94d3e31c863b0c1e0f3cb5e83e52c9e581c7ec8fdb1452289c6148c57182a5bbc43a88712df6579c44686612d3e) (q (ReplayFast.packedGroup 6 0x4c04b4e973b15f22a948da8a6eae7721445148c572e9a5d3c361959ea6030dec18d4f4f8212364429e86089cf739ecb6193010cf25c6c30384a509463d3a980c3352b2a39ec98096c3012e1104b9d86610cea1ccc39a965100821294254976b1072210436e800f2ee2119c2d8958701061d8c3b4803105720aac0f4976eaee319842208d390c1659f4bb7d76f10a15cfe578973f15f15dae02096c308825d1469c80412e8a135cb2885b12ea21f24153829d2ed6214c1a682272ee200c40da800f00aa01641a095a2aee304a42075751ae8a135cb9c876d048657f2ba2c76b05461dc2b9dce7b2d861814b2c8d38addf0d4c1af8a58a6572b2c5b28ab4a6035b0c33b971b0c0a181c25284a31a721adc0a496589cf7565419a8097088239ec39993010cc25d14b28973b08ce5d4401e803b02b2053c0aa87fd2ee2003cb77977510722104428932b2edd5dd63b6977384e61052b77c03b0062094c04196ef0ed95dc636e90b50eda080c0cd8845250a2132ba8c3352b2a1ccc25293012e8a5cec7c68689007e13743b5876f10824a6cba885ad2b0d5d46b288b090b620c743079750aedf28a4513976b192a3054712976d8f9e2ae47c88aceaed728a45138c95182a2224712cb2f0d863892bb4c2432ec2003ab9dcd1d08ea34e4016802f0c16450c7cc80091f1a5ceabb3c76f007e094abb2d74900815d669d48aa2ae8b0cd4aca8e7b0e66025c980849b09463d34ba286812eb2529cbb1c5f300825d7e3fa8fceaeb30cd4aca8e7b0e66129424d84a31e9a4c0434080972e8a119c2d897592ebe00c2bb0c1e5033d5d7e04b80410fea0ae4121975d8556084c13f575b956a2a741a9830aaeb3020c02087f52eaf5ce400757458d02110468e84751a7200b4017860b2b0e03a47cc8e6b008200243fa947d0ede1b0441c82332e8a5b2cb3d969d16125d3e4288a2912c23254ba8959f0dd6505c43783a6ad972cfc5908af70c4a5b2a980c3352b2a39ec98087332816119c2528f8f0c1e16b4a53975729e65d3ababd6512eab5d445845753836a067aa8ac03b0ffa5cd27c7c60509ba16c4b2c8f8f2a294c0619a8e7b2816025c22093010c1e16b4a53889f107a5d3c58496cb2ea321445148c572e995d3e0e0831cae9b5d2c51a8e5515955d2e5678e2115415d263fa82430ed95786081800ea603565430386051cf60cd439984a52816119c25480970b625964a8a8b4500ae05243b38763001e06d4980883d2b9f067c75fc21b1d7d4c060a881492c264c0489e5595866a1104b1395950b02162468e847508e6589469c802d094a4084ae797470cc219dcaf057478c121adc0a48108ae8b59f4020574396aa4ea2ba0cacd27522a7ab21d62710a228a464a8c572c221bacb21567d83d20d0c1a583752cf1591e45194890c09577eb1384412bbd565619a84411cf6591caca967d29ad5b5e0e08316accb2ad42458ab8ac570afc20855afa7522a6aacbc319043e0c72acad62b088211d469c802d0c0a182c8a18f99282a37acaca86750082460c42655958cc25654acb9021160e5b5c42886252b5e2c7aaf0d6652192222452689e319121bacaf0573f89162bd2b87c48b163d58ae220962b2c8f183cb6c562bac5659f419b562bac4e110468e95df9a7218148108677160e5b5c4288a29192a2e0c375959ea9af577caa7971d0b61522629b8e8a9cf70cd439a4337abbe553c2d886812cc50cd619a8441066e20fc41d88430b02347423a84731a7200bc397876b0ee251f410187e90fd6063c6c88e7b0cf25ca273dd489062e1f241a683671cf62b445658a772e4a2aa273dc7c9160e21445138c1529ad0cde19a809708820cdc73d850b1a3a16b4a5396c32c560b24a449647082a343c20881492dde0d9cb8756479a3a529c16496c3012e1054208837d2521440e12180409cf70cdc19a84412c8e450c26b8d39233658ac252910310321d9cb9e94891cf616c2b9ec16f256939ee0468085006239ec0075103866a591c8a1919b094a135cb158d39066e1104b9a8d370b6219e4a44808d010a440ab23c337066a591cb15872f059600b401784ff08e65c6c30595871f3216c40048f372d0a5cee3b795fb04a55c1e1e083a6ac8f0cd479b83350e72128c25283372e0e119cb2c85b12b0e137434492b50996591ab9cc6dd1b221db2b83c4751a7200bc3b5876f0dba5c1c12957378dba091c3b8573581f2040c881d10300615cc60a8810306960654007572583b655a2afec0312ba3020c00755878c0a5c743054337866a1fa419b850b1a3a529c23884a309950cde19a87e9012e2da419b84a3114220ac3408456aa2b181c5a28057220742d40074cc3acc60c7219bc3350fd2466c238876b005a00bc41c9478866b025c22083352e4a15d441d88430b02162468e847508e6589469c84a509521cbc68c802d19861984a8a9587066e19e433a88a7001e01041b881eb01560d2a453c343001e07ac02043378cc2408400791032ba20d141a181d3066e57f4033973116562ccc59f877f114d330e3048109282a052435b95872206312c661837d01c95cce1ea8aacae4b3464b92571d82aa598aa8acb0b2e3a2cac5998a89167e2aeca8a8f94ae3b5c74585572fa3060102b92d725066a5cbaae8d5d115a20d9c05a55d1a04257441a68853144e3054444836728555cbe33084412e5e) (ReplayFast.packedGroup 6 0x36b456744a9832e0cd438086f5012e12a47df858108da4954b8894b30eda5ce48818d372f1a160492a8688ae235dac19a86f51f7e1604236819709521c8cbc39710aed70cd437a8fbf0b024954236819709521c0404b978b2f2652cc3b6973922065daabc9c58124aa52cc3b69739220634dcbc6d78d09960b24bc8c6ab08295e3612995fd05865a142d85103a26e440c7da578b866a3efc236819709521c8c38097052f0f19e469b97350292205c35d4fbf866a12a439086f508825a8c2378fbf0ed61dc428287eb1b2254548a185752eef2c24bbb8b06aabf3e4454755158cf218240a486ba8953065cbc983350e021bd404b84a90e765e1c2c0846d24aa5454aaf8221109a2114b72976b8d1234dab72c1231cd5088620982210829557e2c092552a2a5dac69b884d108a5b942c0884d108a198492a94f305ea5ce402087c9053a5aec01881752f22103c033834d160e0b3c64b978d2abe2d0abb5c68d0b0249542c685d72cc6558c426884500c239ac17a810d2e721f2458388511452289c62b8c152ed6222cb95978b158a5e061e08b65151d5dae5a1955f2f1554562c09255007654543fe884d1a6e1db4422814f0336094cb94c2c508295b9602c80410b621aa4bc84f4f811253fa254c197066a1c0437a80970e5211a4bca8f4f0952495626e92548953025c19a86f50e02065cbc987292e5211a4bca8f4f0d1212a2b5dc2431ec30aec13f44a9866a1ca425484a5032e1bd404b86072ada598c426884500c239ac791976b2dca0e3a7a7c8430b125974b5d803f09ba494c7b0876b0ee23d3c30482cd2f015e5601e803b2a2a1ff4524841502d2053c0188607216a5972b94c3350e52065cbc986f52e52213442294f32d5d5ca625184a5247e0cd423587010dea210c2c4965d2d76137433a97290c115aee6c896baaf27065c19a86f5012e560c39d978706de11b42098411057e0b140188f2302d2426c020525389ba494abc8d7450c0204bc01882432f1f0ae413f436985c60da418b5583832e0cd439487012b055e3664b89c7154d5e2e439887509f227143c8826d1572311c55057899e362712bc3d6a308de3efc3b587712e8a00b40048f4f007a1ff2bc2cf8d0c095dfe26e86750c095aee3b693f12d75493e421883b114e493c134523f8cf248fabbcd3f10681065e19a8d1b032d5d46303860b0cfe3a2aa65c3a728c30e8409e80f284d30104bbc800e844720341348806832f025c0cb86812e62088a8f6c3a707460a3411e4ebf81f200c219fcac522f63882111c097032e1a0419a8223067e00ec38086f523da181c27f814902065cd4007876728c220f40cf8ebf2b4d51860cb8681012e227a7bcca9707822b1219fc681007600f474586051076532a111c681007a025c44f883b23da181c27f8e8b0fd25cd20cbc3350dea025c0cb858108da11ac11186771a6e18147bc833f16d215bcb0794610211583e02080fd2e9200c219fc677067d3de633b973b1b7f1fa44504223866a065c235846d0b021c0437a977f16d25e14bc3883d0e76088c02087f52e925d4415f876d006216c47bc80fd1b7d088e04b8335032e11acbbf97852f0e212c2c0873b16d202c41118d3711265d5a111d663021216c409182230ba936fe2ea8dbf2c1e0192bc3d77f012e227cb7c889caf0b065c2c0977f16d2598419a86f50fd25ce43b6882b05920b0c129577f866a065c235846d0b02025caa796630b625dfc39d85d5070e3c8c0189783858a1042111c38701be088c207578182461052bbfc335032e1604aa786f5012e5dfc33f96612f02224c41582c329415e064228e6b0246105440c889caeff160419fd73b0c09065e04b81970cee5cc419f5729821200b4091846f094a128c35b433f832e19dc30297292d45065e04b819710760cfc92880410fea5ce4967433f907615d42209731067e5702bbed60916115dee556967714f55de6421883b03d60d2abbbcaeb22f633c2b98c83b113d5a564218fb3259d065e19a86f5012e065c5b494b508d25cc441e884b1c3e5a5444986012e721db400780412e920a5c018929300ca3e940b88414aeeb020418e5771ae7244dcbb28030ae635cc40cb576f80ea26babb5c17101c15d36562974d2e9f0f0454b574da2f621d2b98c097113a5a54b7cc7f5294145ee8bd8afead2b2da404b88a12c8f1fd40204e1f9c3e1812a5ad6a31da35d140204197866a1c0437a80972e622c1c4288a2f174652d441e96470cfe3a2c3058e6b00c200b4237872929e65be4007819703360bb4b0396971fb23b44312976aa96b025c19a9731160e214451889db145e2e8c5148c570e021bd4422884b2e9a129425487292c0e5a5cb4a94b51d1619fc3039663063a2b14b0683c1152952d642586050c16561c330956d063a52d4ba7815f0d321894437976b9586461c54a574f882603841c7574dad461cec302860b0cfe010415f9747882210541c38eccae773a2ca44867f11415cc619a87212d4611bc30285050cfe5b2eb8c8040ab2b542c0d851b5935e047c6784e7b80aa003a19ad29f066a025c22095951cf620fc2c085891a3a11d423996251a7200b401784a509521dac3b8974528fa3d3c8da86792e8d46d601e929b046616242c08843107615d439a87fd2d961a0430480e902920544b9891b5012a02441bd80e4a36b21445148c2901c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d3c0838b45048a34c2065d795253e032a7c7d23f0155032e9cd80cb2f5a1604bca8b4b1f1e1cac6d8919b005a00bc28596eb10b6181430591431f321a240048deb007e1facbdb4f8b807e3e2a7c7d39b01965eb4bca8b4b1f1e466c238802d005e142cbb357bbabaa5ee658494d3a9a62c12bb3c5812dd6216c302860b22863e347cc868900125d9c6f557b784a61dbab75c5812b0e16c27c7d39b2f2a2d2c06587312c465eb4065837f141a3e3c2d696eb294d5ed641e885d06313e3e25297ad0b0216c4bcf97ad08ce12942c085b1011a00c4042939b2f2a2d2c7c7800f1f1a42d29cdc0cb2f5a16ec4fb97952d8616049cd872b2f614e6e06597ad0b7627dcbca96c30b024e6cbd8d19b2b0d5ebe1c48866a737032cbd685bb2f2a5b0c5a5844109461cc4bd883bd0d7e05dcbd78b2f15aa2d0c59e8a8d154e4e6c55f57b39cf64a02bd8d7ad08ce032c2dd89f7012e0234018837f1936104441e8279062d5eb6bca8b4b019611cc39587312f5a588cbd680cb2f2a11cc398872b094a589468e8b4b0d7e05dc5ff8b0b2f5f5a74bd397a528415eb6065979508e634e468e84a506fe326c41d883d2b0e0c62bd5ca4d1b922c0c6c08aaf2f53076c53e57a7ad3a2b4c59d8a8b154a2af4b9581db0f9e2d941a78dceaf4b176c5508a7314ae2a3c0ed87cf06aa0f546e78b64af2b032c393871f16965e54b5757a394e6375454757a1ae222d0abcfc5812b0e553c745803d2cc55e762dd9600af2b032c38096f986fe53cc18b4ddfae8a49546ef54b58b92326a659c7272d5d2d2e43e80970196211c22094b52df22d2cbce84a50e6251c41a6837f06e6227c44e86810cfe5e543078b0919665086a108a90a7371e249cd4cb3af3e2ca45438aa1035a32cabcfca35147e278c4a18dc91eee591caf78b272cee2a0abcac89f0cfe1a04bca889caf3b1604423919b08e25c6c016947f0d0219fc7cc804127fa37aa5a5c84716955e6e3f88040af270b8c1b68318adf3032ca5a8581012e211c37a88452df22c24bc98ac4adf33fdc43096f9066a3c8c3055793908e1c04bc98097113a227c33f86810cc21bd439287270e3e065c5ff97950c1e17cc7688b05152e388451f8a411486372450a89db2d2e563c6e9979995c259dc53c57958b0216c4ac396472e755e4e64d837f0b560c7ab7cc847113e2274b7c973aa96b025c0658197108e52d423a8473005a00bc3958731113e227434091e3082210541c58178a96b032c42380970dea1c0438f872522fe3484b51802d066a211444f889d0d0219fcb4a94b50ff555768bd8b08a9bb2cec3128b1ea33b0c7418b838501210cd6421860b228639aa0cbc8472339032e19a8d1b032e032c19a870129ba1c843918d210b5a5572bb5cdef2e0b53c418e555d8c6a5534b0054dd960e065c065860f066a5374690873b0b5a5572a6ec60f0e02110423587292d5e2b14b53954d00ce21445148a27185230542ce8afb15ea41dc5564197960e025c0658335032e5374a5385ad0c821c04b8287232f2a0b2420a84112ed65e4ca64979782da0e3abcac4cb114214bcb3054c98fe25322bc9c3711f6e341abb5c31d06fa20f47db889eae0b032c19a819729ba11ac2d6873b0c1e5576ab1955ca9bb142c380865f160e183c5628851161228a462b8e21152e53cc7a3419781963fdc19a87010dea025c31a8d210936128c3908b070a1618ec01886770c1e2c2435e889f107620f40b78ac510a228a462b81972e765bdc254ccc30c19065eba48f4d0081032e4408197066a12a4065872329ba5c12b88d6ab1b965c82b82cb07161621445178ba316064bac4288a27182a41bcb41c3d5155d53760cb833501961c8c25487012e0a2c1c2eb94dd161558164118416a9bb1a344288a2f144e2e8c60a8b0329ba57363ec8d8f1b0222241488523028a44b2ac1c343018a0d2aa8ac6092a2a0422ac0d5812aab289c60a90c6aa2b162430240cb8952065c065971098133024850551396da3e7a903cf1515713efe3bc88089f3f3e7c7df8acc84af2d9455740cd967a2d0459b8a8d2c0a2afa065c19704ae12a419a87010dea025cac195152ed616041b792072d0616c4ae685d50196029406695552a26003aae6c5bd2cf2553a903c335012e1c040cb84a92a2a5a9c585928503a6481c4288a2f17465732903cb33240e54b2bb5cb0b21925a8c237802d2ed6505430486612f17453c444576b86de4a1410b8410adbb2b3c2ed8aa0aa2b560c39d546380b6003a881d4631541095e2548197066a1c0437a8097007a3a2c88187210e465dac01e8e8b007611bc017850504ae54540f8978b001e040c304866116162c1c4288a2f144e2e8c60a92eb1f225b74444578b833e210c8a15515af1a48fca8a978aaf1b20ec8a1578b98965802bbecad3159218945615103895200f47458197066a025c881976b8b02450ab88cb0b160e58268648aaf10a2289c60a95cf96ca2b1291fc159247d440e01e8e8b00761c0437a844122061ca4237802f04ae573cbbe9142ab9f19e40b786090206003c8a188432b9d48fe0a88608a2071cec881803d1d16110425284a3247e52cc8a155ffaeda2222a59d6092c0d440e01e8e8b00761c0437a91030e5257fc00785892285440e39d8701094a128c91f96a72d425a1cb1880b515222b3453b8ac9159e0d743bc93b49f7f) (ReplayFast.packedGroup 6 0x1f349874e5d952a06b453d4e299cba21425d6c881033a10bc2198d8b0b0e182c07f91431da219fc33b80412cc25afc5d68e292bbd2eb60ce8587085e182c07f84331b163b4433b91430cfe0104b3096bf08825d74af6845b16122c045d68b3315ca2bdca598b20975b21445d68b02abdb1fc4af68030aebb5afc3f8845d08c21ce401882b910555afe380845f08c600c412096bf2eb95e3e14c827eaebb5e3c39d56bf8fe257b615e882aa43f487c1d94f6184823d82a08c04105725042adbc1e9055552ce3bf930ca8230904bae4f978a5e14f44154ed1833a10bc21997c31b17161c8a192551da1348637a88449707211c74b41d1a042362c8648889149a292c4f18c572ca62e0a0ced6bf2b6e07440658d21012e22040ce967f297613fa0ced08f2626450c0ce867f001e0bc4a08419da11e182c07f91430cc21104bea94b305e20ecc122824b033a00c402086752fb2589cbdd90210e62119c5848f9710e2567ca6e95ed13be3054adc57d980621c9c392846d1cce5914bd5d0c92f562222bead08f0cc20e44220871f0e5a324417883b3033a399c64e8b0b218f57cc52690c6ad7f032c04b8ed92d7e025c0658ed92fb23242adbc097019656dcbea97df192256dc04b80cb2faa5f64befd2e50c024a7a737c8410c0239ba76cc2f11db15f76bd686012fb74b8c1da57d98c025f5e97083b4a53f0bc494f57d5819656dc0e894df04922e6404b946707655f460f282aaab6f2204adb572d8fb22a12adbd5b708822c24583885114523254b968b00af972c043bf8b029b172cbc59b8d8b168539768648e5caf8f079c1a1821f033d3e5e51f8a3913c630547cb95c1a1922222adbc0cb03a256dc04b95c1297613fcbe1c6612b03560458544ff8c0a181c27f977781fe00c2a5dc2f12975570606581d10dea56dc1788701012e5d4408295c10c0a19fcbbb55c1aea203fc17884ff2e4d56de06581d12cfe52ce8478c91a626003a637cdad0f9a31ba5dcc245033d074606585810b12570469c971703a111ce71e8a7483a316045dc94b32b8211d40178d2108e61cc40e8872b192234e4b1285891086032c04b800f076a0414adb56e3a192380ab1ec2d1152d52ce5dc85812b8211cc398872b08ea00bc690809703a21624421883b107e52cc00755c18b022ee42c480cb0e4a5a8cb8b887d107e2ee42c0870122fe141439284832d461c7c065809708825974b7186590b0215d4be195c0ab6f210c41f83b51dce17fcadb963caf87210c41f97c32b865dde773963cadc71c7c3808843107620fca59c89f11ae19fc7d987fa977322042c08bb91a7216240659717177252cc2c08d2108e61cbc2ba844120422c04be5957b2bde277c50c8b03152e0bf46c5557badc62a2aa59cbb90196160469c85892e2e11048108b072c4e354c5804bb98b12003c0658701177212942c0957b2d461734be18843107e5f1c2c096a30196120c41d80970e7652cc33a889f2b6d5376a6e8af497731c042c48bb92eee003c06585812d465f0c2378505108620fcbe897c7af8e2fbabe8c5812d46032cbe1846f0a0a1ceca5986750d695f364fc8750aeef1604440857508825ddabdec00f2967210c41f97bc9773160444087010dea032c04b849b09461ca4234872117721624007884308825f4458597d525ca52cc58397cd2aab21443309554af9b1824adb81052f995f56421860307695f4642197d10bfe0ed2be8c84310763a1cbe8860901fe5c9ea5d80309773162400788430196025cb9386750cf217fc5dc8040afa7091401857d190865224301929f84a20eea690c0cb012e0b94690929f0b5a529c770934ea53f34842c080cb05ca4a7cbe897d3094a16ac430885b23360c6c42293130326003abe9cd210b0216c4042800f253e032c69085812fa25f4c97e80970b625f64b8d808d1f6e5f540c98eceafab0b94422885d08255f4e690929f0b7627dc042808d012e160406597d12faa5f72be8c2e50dea1c04422885d19ad5d9e17295e2a53f3484065929f094a16acbb382e523364c4c39c800f036e4c02bb3c701269d4a7e0658d210b02025c97e85b1011a0214be9929f2ece13fca3f8ecd08ce1ce466a97d0aecf0b94bb3529fafa20b9437a8701253e3ed2be8c2e52fa25f5abe9cd210196025c2c085b12fa60214bed97dda3365c6c8a18675001e0b94a0857db8b0216c4becc085011a5f5617297d4afaf1cccbeac4672ecd5f4e042808d2fa30b94236976780624a7e9cd83b29a43032c04b929f1a3a34845b381072ecd5f3e18e80d9062d5f1e33a97ceaf7b01040f2963ca53f032c04b929f26265ef423a802d2f8e003c17283b3031e4672be4c62515e55f1ebde80cb08e6025c94f97c90e5e5f1aa08d4110081362e6c58f94af8f4c4c23a802f005a5f1cada57cf808258f47d9829910555f3602081eb2c795f2e580959d0ddd5f26bde8475005a032c04b929f26261cd4be4800ea36f07948db57c9836e4c4cada57c785ca072c0c783b2af8b4de449a57c3820a19e430457bd81961c0476797bc9c27384c78a563dac7a0102bdec7010196025c94f93132f7a1c84237802d2b695f065d18e72ab6b0b94ada57bf8fd255cabdec0cb012e4a7c98997672f6f2f5c39d57ad8ed65d143fe57678e020b94234934f07662d9c5a2939b848a003a94fc2e509fe34e438083b316ce)) (q (ReplayFast.packedGroup 6 0x1c7c395919b0c6a529c2c080972baa1832770d34f05ca3b82aeac2c9082a10441c58eccab7b052420a551b8fd22d42a6bc7ef11414e6e79a85fb076d431e365871883a3067431f860f012e11040e890c70e66117406593092db14da60f29752a613529c51188410dba57741da50c7833a529c2c085f1012e119406594bb2bba36c2511cf350bf6288a6d8c60d0e7a0ed41798d3083a306740e88635294e16042f880971b6210bc22e860d218e1ce2931d7cb10e1431e16497469b630674a53809701964b8c1da83b3020e4e6a0e6c2491db207320e8c19d294e025c38084650196560423294a70b0209140e895dd25b12ece38f872b08ed2d2e5438ab903b6572a34aca4b2b8117c643e8db1012e498c0cb8695033a142c2f8865f005604ac5a595bd08ed2d2e0ce850b012e498c6d881970be2197c095802b0d2a1c9c86345f18d2a36c4984819d294e169c93186810cfe025c42385f50be22ecc5a5800b001a10cc22e88450e6e4da41c19470a6d30bd41bb947097672ecc0205309833a529c04b9263108e17d42f88d2108ca535c0654db190fa1a54931819d0cc2142c04b8db12a363e2c9848475262a11dc32f800d0e6200ac955825525524da2984d51b033a529c984845d1b621a54330860f08823e34aef8b092baa2c0c864942f16014c260ce85f5012e4c22aefc19d0be62d443b782490195546e6d88695033a17cc330860f08825b0c21996cb2e8a59a26d8c69524c606742f985f10cc2142c04b86f50e4e1c946d88f8d1f161daca8d846f2bbe4da2a8dc19d0bea025c23294a72613288c0654db1833a142c04b863b0cea19e4352803100820aec20a4695a4c6025c34a819d24c61c7c285872b08ee18d4a5385ad0c82169c6d8800d0e5a17d404b8f8b2612546c12c81cd2f6a326a0e6c1cd2b030b2413f551ba5b24054a8d5309833a498c38f850b0e5611dc31a93091b62025c5a89253103242b434451c1882a47042085263ab02593422095a12b020674bc5863924c61984307845f2fbd5e3e14f978eafbf2c1c5828aff17962b62b54c2e32d515e2eb26819d0c1e5604baecb0716122c144288a292ea3315cb30ce2d1605595e09b92bcab035984b2686612cae5602b34d63f16062c148b18b00acc3593433b97c2acaf19fca5096612e3159369318433033a17cc5a892532e8a1f2402086810cc25e2c5855263833a025c93180caa9af1cf497052638a1617d496c85f124c6074423a52638bea529c511d7d70e7b0bc412283ba83a34b8c690419d833a161c217887b03a2181219bc5bb0d710746511819d085e10cc6c5873d0b0e002c04b926303a25d447cc802b0246535c19b95bd8e62431e423841523c6227219bd7511f3200b423b833710c2431aa6bc6810b0e5d44005842f108e00343808d2129ae0dcc86354d7ac9a0bd20e8d2631446067421784331b161cf404b81d1007e00ec34494d7085e161c00596572c4a56f2aecd0212bb1595e0e8842f0b0e002c22f8463007e15bcaded5bd0c15587e1bf8316ab7b3e64863812310c21afaa6bc46508ba5d7423285870b76535a0e8c66108825b2cbef97e926d21cc4b3490c92b822c140e88ac51606595c525839513f22f245805369afd22c2400695bd109207b49b4961eafd3003439381ed2b7a5884bf3c84926d15f7eb6597deafcb07049d257e3958a5f869d48a96aebb1104bdd56cb8cea19e402055fb85ca2112aefc4330e4e399cade5263abbe067421785870c1603fc8a18a230866362c39e809724c619fc02097d52be657ecb65873115d65bf458455fb88ba4e8439b8ecd2eb9498eaef819d085e161c8a18a230866362c39e80972fc257ec93157c99566189455657abaf922c72931c6610882498c39887272f75498e00695bd05d621241b99262ab7b1104bd596450e4a56f2bf0d5df033a10bc51184331b165f7e220846508ba5eeabeac2e506fe5f62aefc19d0b0e10bc8a186750082025c39e860b01fe288caef962b871258aaaefd5df2fa95f661d9829708215f56af9800d00165b2c17295b5076609d40e556cbabe600340e695f30e6e116c7b055f38e02118c7b0cf610061577e00585bb2d95457616184148d2b211c34a4a23833a10bc511873d0b0e002c04b872b0e3e577c23b802d22b9577eb7588610c16431e7918f98944721ec5114fa19d9a104a511ca230e7a1cac38f819d085e10cc6c595f30b0e450caef872d001a11dc01781cb012e11047678fa107221984344803f03da431c64e82eb1092509aaf9c19d0e7a161c21791432bbe182c07f8a2308c200c434482c91f2d577e33f8b830081288e43d819d0e7a577c21785870cf21cac38f95f31446182aaf9c5bb2dd54dc69499370abbf067433c867500821cf421785870c1603fc04b819708665d1438f872d0e56198400684412bbe1aac35497d508ee00bc0e582c31d9e20ac3e48b0b11122934af98b08afab002cb65c4610b6200c412093712d7f20f41d955df8cf25afa39ec19d085e161c39e8604a76f0a1c13393b6a2a73264184473d91021cf2768c35715592eb65859027192d1cf65d6819d086610bc04b8d8b1da25b2c2c3842f228619fc020800b0c163e64091975d22a6577c22e873caebb0afc20a56cb9da219dc33f9661033a161c21791432d955afe33a8457082957b615f840f04360aaaa59c7770d8a) (ReplayFast.packedGroup 6 0x44f495c870b038e06fc9e98b4483a31c843918801012e0744ac5963f109a2c2c17285f11f7b16247de563f85ca0f941b392f716ce0ecc66b83190826041c0e381bf0122030c12a9625853e0d02ae6c70b037e4b3aac5cb0b160e2c0c4288a27182a28bc5d18a2918521f646c78d8115fe2224291955d14fa2bac56c8a970cd643ac23d90588be30b9417b83910bae17c457b8a89167e2ccc5908abb0c4a1b2c3ec81db1ce622e44f68ba30cd219ac6148c5713f2293c6bc887520de1e141e783db295a0ecc5ac811d046625e42ce91f70ead17c62f88b990c0a181c07f95b5038e06fca0cc03127a7134c00745f190a228bc5d185f12d5628c44ed8a2716de30545148c5718521b84307887510e2430c13793d3079e222cb7d888d20de1f943358ae1150a2adc5ac835703b60cac4d0883526a21e629e9d03b144e30545178ba305ca1b845b383b3020e03fc2fd95b52572197c0df84e504aa0a04007843f08f2363c55b87991e3e4f4aa08c4d9001d466626c8040a07700bca0c45f195022c747398ab288eb2d9c1dc82a104a907462f88b990e421c8c04b8bef0ad2158c0e8843b01fe00c423a81c72b69074641d81d12eee181a7ded2b9108a1c2c2c386ad837e003a2f8c6370c7600c43908723012e074423a82e5038e335c4c695b50ba6041c71583b50ac65a7a23ac475079e0f94ac544758592573420a82eb249205bc1da83b32cf2091413a86ad0695074641c883d109a1c2c1f281c7278106766c78b328197161c02081050c19025e43e819d0a16032c0e884750b0e17c404b8fbd2076065ca05503ba076032c0ce850b03a211dc23a858700161294b128d390be2502c306863b282140ee065819d0a1607447de8bb308ea161cb1293151a7240ec2f8860f012e1104a05860d0c7604140188f350cb214fc02082410cb2589c810963f233243244f68a110e2a074c15582ad2cce20245944fbd819607440ce850b08ea161c0058477094a589469c85f12816183431d9411012e067428580cb03a211d42c385f128163ef431d80311a72183498a8441020a3cd4ad095f1a9ae0104acec7f111413ef60ce850b0196074423a85870be2502c31d8d390c1a002c23b84a52c4a3ef4a08c10902921af27dec19d0a16032c0e884750b0e17c4a05863b006234e43069625262a40ec04b81051e6a50440ce850b0196074498a8d3908ea161c2f8940b0c7600c479a84772c4a025c220872f059220ac20887c9069a57c41b38b092b3a3ef45838a7d2e4a2c02af8cb092b3a57c2a08c7350cb214fca0841d190fa0742356d78f03d907460ce850b0be2032c0e897950b0e10bc22f86ad1766002c04b860d024e042432f803d029252644308412adb3216ca4c56c3824e1832a1fc63b0d5e1e5e3cb80308d5b0744bca842f0b0e002c2f8819d0a16025c3068127021200c401e803b029250fc35696c32ee62deab61c7fb114159a642b95f3945e2e8cad9ca7d16062abc0ed960aa87f0744bca842f0b0e17c4306800b033a049c084803b007a142c018845f001a1c0437a86ad0e765eb412c95b28d5b0744bca842f0b0e17c4306800b033a049c0848149001a1c0404b86ad16a2206420a46ad8c1a049c084803b0a1600c412c958089371ab426541d18be2025c24d90091a3607422fcc8430bf20ed2511caef0a9e2b5a0e8c49b03a21bd406585f1033a142c04b95f308be59a4511865f01fe4aa496c83b51146210ca1f4a238c76288c01856698c1e5d72af9c1d10dea032c2f8819d0a16183c04b96a308de1cec2c3860d024e00c479a82c508220d345848b071ef7214c51497511609126e0e887010dea032c2f8819d0a16025c24d872522fe5a8c2c3842d0c1a049c08280311e6a21f409386590c1e197c7b080410a7e15043588415160a0ab45848f7b101a203c86495e69ef75d445084db185ca467224dc1d10e021bd406585f1033a142c04b8f7b1712191431c8f612cd2126c251845f144619646d8845f1c5657cab34d6a308de15cc79a8587085a1964306853f2bbf04140204f7b8be2067428580972bbe00c407f83b510860bc41798f7aac9b137c00755df83a21bd42f8819d012e577c24d84a308be288c32c964d1b6314fc2fb85fb1b61593604b819d0dea577c22f8a2300561c042f8850b1c563d84af9c041020a1cf400755df81960674285802b0cbe074437a85f1012e5a8c237873b1e6a161c32c8db1020a10b401595f3058a010429f8f418d6210520e8c0cb0be2067428580970e3e1c8c39081d108de227c006884b25b2535c0f78127020a010401887f1057a3d020e8cd1b03a1575653d81db155957361648415082205dc1c741d181961bd439096a3033a142c2f8846f0b0e183409380311e6a041404b85d703a14c262b195c283a3142c32f868d00621c84237842d2d460b24af9841508220104358834d0a7e2c2c3e48b0710b228bc5138ba3182a2c0cae6888a819717c404b81d1201217c40ce95df2baa18fc32085810c1e110498480cb001610bc219860d021200f4bd6902116122c146a18b00a61317c40ce95df0c6a575431f94a70b02025c22093092f7636c422e81072976003a984d4a7261209245bd55df83a2067431a95d5294e19042c085f10a16025c37a87010e4a11942b980cb144636c42fd81051ec2574e32c84832ba557560e885f1033a))) (q (q (ReplayFast.packedGroup 6 0x2c1c330828316862a9455e90c906a6325a141c3911c520a0a28ccc010e7619640ce86ff0a321f0c281850f0a124c4c3048605020a161c241853f2f791466583819d04ee3c1413d802b18021cec37e87750a321604a5d860f0c6a350486493ab15ce2a9455e8b3b16460d4c9e454bb8b6a16bc047838701aa106228ccc01033a1dd457594bb16862cd45528abd167643241a982d11f56214464b8c1d0e861464517814529562e8c1cf54bb833a09dc600877507220a0c39d8aeb1e0a096c0fa90c9155e214460c83cf297643245148a2f1832315c50a8ba307ba0f6c43988712ff204843168ef91011574e17586090c0a041441d8587075e59f4ae9514f84ee453aac5cb4305070a0c553514f85d60ecc58583cf2192453a600c19d0dfe1e7439187210f661efc40e97c301fe562c66b8b67069a0f3c5858b071ebe3002ac5c0ff2c7e5e2cb80958aaf172fbcac556b7882210540b8838eac7f529c69b55e7a64e2b9aa6bc3eb1072227c33f86812bcd4c9e56b862515b93e7604b870b1f3a06fc0e393270e4206741728475020e03fcb1f8031259e003c2698485087d3e7604b870b264e1c8c0ce8f9d039226e41f5818d05e20eec082964f008219fca6b564f8fe20b0c1554f9d8e4626e40ce8279037a3c14b1f961b1f3958fea08966a9f3b26e4bc783b31f3a055441e8f972bcf3a5c02054198cfe2eba993c0970e16067499381c7037e0b9423a85f507d60ecc45087f104a94c9e391819d13724c9ca0c81c928970bc48f454198e4626e40ce8279037a40ec782941907fa0ffc00780410fde1364415852d204950664dc978f0bea3e72993c723137219dcb8082791f3a0ff41ff8ff398da01027cec3b3107a227a0cecd1b03393dce1f494c69ebf30547b94f0585e64c9a0e8c587116906760ce86d503a23c149298f5f2c665ada7afd2532f5a137cbee4f05833a1b540e88f050b0e1624b8b84dd0c064b3c128929f0eda58cc3fe4f05812e07440ce87170daa22d47af97171e0a135c26e8251037a1db4a6f80310ffa58cc9544f5f85e6041cbfa8b990c1a58d4b1984d709ba00c4bc580409e0b025c00788b589be10fc3b5853b2f59139e9728251033e13743b682a70ff906760e8819d16822d0c27386d70db2003c67c8b370d96579c59e8c5713f238b47ce860f09764c4a273c39116820a0c55380970e1607145468851166e2cf43e586cb2bce28a45178c5713f228545d18e2d1e2a3e743a891750e2a0484275944a85072cdc59e87cb0d96579c67c8c5713f238b478a91a71f3a1d4409084eb11a224cc49e8e53073e2e8c6e48a2f1426214c404835d05060aca0cec1d10bae4324b2788b50d823c1433095c1149a292c5278dc913f228547148b39167e2ccc95c819d11721de4021874f0ea2201c28a84e7084a131c0c28ff29e0b0b948648f5f1e093ef6675888a9ebf1bdc1728f5f069a335a7afd0c910a6289c60a888b079e5fda45ad64f03a243241c880970bae1c2c0e28f5f0cc257045268a4b149e372464489f9142a21445448b39167e2ccc0ce919f0ef21b2c637874f0ea2201c12e851509ce109445a4f5fac9e025c38581bf038e0b940e88f5f16722cfc5998779283220ec7de5419967e58fc00798012c7e003c172860f08ea17ec438843f147e11e46e4819c9ebf43247af9418b01b529c2da563f85ca041c23a5419837e4b3c0df82e52fea071cb1f86070c0a03fca0c563fa94e0b94422963f1099593e0e8964f30122104864980d1e0b2ce459f8b3325725fd45cc83cf0c1e3c14445580d9082432495c8f5f2fe9593e0e890c92c9e0f3c8a7d14f1115602ebfe874eb01319848a795c09c531984714564fac9e1ca40e88097269a1c2c10e8410b00f2e64c02c00f3007161cc00c6070c0a03fc2698030afff2cd46ed8b3aaffb183cbfdc4bb0c095fe65718b31001e2ae43658d811b1e106c91e847d16b9593e0e88fdd2c9e2104bfbd2b92feb041c1da57ef8a02197abf4c6d7001d593e0e88fdd012e5fa4082978f0e153f768648fdd2c9d5fa6bf4809703a21cecbf797f383924f0617893c0afe35c04bca57ef9372432432c8279037a5fc4b2797eeafe33f74bf7c3b310860bcc17597ed83de0aacbf5c04116c32d8400757e9812e1c2abefcc571e295eee7738bb8ac9f0f3c1f2964eaf2b1aec25586b89fbb0f3c44583e51fb95e3e4dc83b687f30df4aa241d183a21b5489297510e46025c020978f05ca1c2c0df83f8af17055cbc5578f8daa5d4489280410e1604144dc8b7b2f1e07241f4929eaf1f06f497083b887f34b3c0828cdb109a0fe496c578b825a0192bbbc3cf0f923062892c7ed22495c0631b9700aee704141db575189ba1fac3b541d183a22c2ab2bc60f294e21d434c825b2cad55561f3915c83a30744aaa8b06adf718d42d751a1878e4682b3cc3c710e907460e88b0a8be3041c95c41d18be207442c08721012e59e4b3396fb2e4b16bc2da808b0ba95beea5381c725721c2ab3ccb0716121604b7d860509762c0c4288a2913f21b2c3ec874f0f0e59e2b7dc8511452315c30794a710e2096cb3c8b02ad571f94747567990a2289c60a8a2f174628a462b87d91b1e3604837878515fe22241488a971e4e2eaab33c2e50012041c0428475038e4d3a15ace8f12720ad22f8c1d10b02025c31a8c41173218142d785b50b7a) (ReplayFast.packedGroup 6 0x2c1a28cc5c1169103362a28519019a15460e28368819b30642a28519019a1bf439d855110a12dae052800e93a30b8c385831b10721b5c36c97b28aa312245b58b090daa0b8c0ce85510f9227440e8870b0ed6071c0df84d70062003c04092f48aa31b545138c1505c60674445888907ae0f6458285510eea074438581c7037e51f426b94d500612dae5138c1505062c245138c152b820f641eb90c909122c14b2f85519452315c5178a15144e30544388807267213c43478b6b0aa1274637f96a68a33151406686fd033a274424487290a322fc44284c2f8dfe0c5a600c087063d2fc66008a27182a2fc48b48b3a97e3289c60a8bf12eda221c61787cf157130be16c87cf12622a1a5f8ca27182a28bc5d18a151452315c5b2888b111229d455c83d722ea467c5f8887310e2201c99c83c509e236aa5f8cab90daa1dd43c781d10e16071c0df947d001e135c0218031021a23345d588ad0d9a1c4a28ccacf14ee2aa428c87cf18d6214c4198a2f144e2e8c60a8b6f17e130068649711185e300442850959b860d5c543877915092d262c08b489a574ce42918a131b92363a600d0c9145228bc5138c5713f2285460a95c105062d9455b8ab91b861b2c78a9339180130be53b8acd2bd22aa24e8c545019a1bf40ce873b2c12274459d972b199527460e290a30daa1c2c42887a70eea28a45138c57182a21c430789d110864e9a4e8cc2f13a25db2617c88913a319844e895628a8b033437e85450e525a025f8ca7715521f3c63581db268a484444486cd0e36148c5f8454590a2033437e85450e76562456286d5212a0f3c58494111076210c2c38589001e30bc6955095944e3054445909505a6438aa08c19d019a1bf42a2873b2b122b145138c151452315c36a83cf28222224871836f27522e7c3ba835f03a21c2c0dc8213001e0d040528a60a82328a462b86d50cc2562c54b93a91c421dd43079410973f326462b93a9173e2fa2ac5d337116a183c73e55898dfa151436a80cd2d3a306442896832129504638586050c0e06e40e184d7001e03f40185095944e305444590e3212a42a65148c5719120f049d48775215130660668ac48a8b033437e86592d5e1ca42a28ac510a243240ce8a29144e306462b8961182a0f3c54b8b092b820b4c1e08e21275219843078775282220fc2c3870b03725972a08c19d0c0a181c07483a70466504438592b900b64c82a08c1b90426087494282ab02a2016c903d41100814656b1f94a7232915162eb854510a243245148a2718ae3054b90978116ca481c55b51d195260d4c5554a1f952a0d4c5564545a1922b4c5608acf159a2a44554877906a6214c7d58c972d36153c2a283dd07b644b237ecb0b033a287c37e879d0daa1c2c0e380cd037e47440e381bf05c61b543ce947d09ae00c426f94d5801e03f4040858900ca38cc19c8318a3a351f426f91d09c8b162472254678b02519aa5dd2cf1c8a003aa33c08d30194f2607e8606a3a3003c2c482e92b45287e50f8b06a153258c52683a1111608cc7324a1f819a1bf43ce8723033a2b1453e88510daa287c854514f87820b4c1d050a9a9aa30627eed723155d3e3e1ae836114ad287e3e48a1e8dfb2c2c58480cd0dfa2c1a600c3c3078a0e548548daa8dfb214439186fd14f927465a286068dfb2b145138c15145e2e8c5148b0318ae175c3ec86cb1b1e41bcaad88890a461bf443a887309f21e1c1ec88df1b56274431586708dfb148c36587d913f20e4c1ca8a1b0eae42a421384c712f240f228cca7706ae2aa20cec6fd012d050e1e08d32819b067437f80cd211a03fc28c89750285146607f82e51e8e111e1dc8761088d050e0ce80cd211a03fc08687a918021dd437081430e52146459c8b41167e2a243e78e290c1e5c044388e05164229043358a1522ea42f228cc0ff0eea1464714c4470ec2137c5b8c3b910f33c14a3345198c1e190428c962f079e5adc9548297059914667ed8a2f174628a462b8c291fb221c45458aa5157a2cec57c87cf03b631ac7d584290e35050e07f877502862ce45a08b3f15ca1f3c28c860f2e0221c45908a410a9e47420a1c0ff0eea050c28cc221088e1d8426e83b721f6531a223d3130c16210c2c383b904a2003a110d4df0c12210c3b083b882871cec086860f02561904b808aeb10a208845148a27079e0fa41f38c2918ae2dbc28c8b4315d22a9c55f9691167a2c94020887921d62dc4168832b1796144c1e3814303c2111a28cc8710a322a941a98abc8a33214c5148c5710e22b9c59d8b230f9e4f22066c19d0dfe033428c836719ad14660668c01033a1bfc37e86f31c521ca41728f8f0f8600b4281850f26261464ada4f8f85ca00ac13b8b4b1e0a5b9c1f483e70b0207c45dc97ea9c53033460097b68a331604ad14283a192222a066cb07033a1bf414186f318021ca406682eb07ca2d2c3e1850f0a060e4428c931307ca0bac302883b259e3b9c6a0c34b06860dc47c74b4b84ee0eca066c659019a3f746a087c30a06143c71486050cc22d2cae08a4d1b9232247ed8b33151259dc55d4e298aea38a459c8b3315122a8cac48aba9c534324af98fda9a8309ec13b8f0507660edc42182f1020a5fb2141cc01033a1bcc39d828307ca453c58587c30a06143c284980905d6574c302883b0b0e5f1cb2e45199c52562a141cc010a32)) (q (ReplayFast.packedGroup 6 0x28345148c95097a48345138c15198228c44ed8c891cea5e2a506c3cf2ff22b247c88dab156604341b396a70062283413a81bb2f8d5f7604b80cd2df61ce2199c0cd0e722ef4036833327a31e8426b856708ce18f42884333977a01b433083330f46529cb1f8b451a021b0c6ee9204866729f45b68851012e1b0c0668739177a01b4330908b1002175c5148a2f192a315c5d1980906664f4444387131baa2c2425e920d0a46051401c897307be4f3489653d19452325462b888b27a202d4b0e8a91159212f4793866b20cd4f4644587c9145e2e8cc048a291462276c33095bf0c1e529c12d8b091846315c244920d10ea2bfc3358b591d1e60345c043338cc20ccc3e4888b079e3ccc9acce2725c50cce3309359039a53841648249216a57da0e6d4a727a207341648332ab7f34dc99b95d3240a5cd4adf53598cc20b949e893592fba53829e8d4a704924f443b7406d9a3201b2c0ac5170e255fb634c869702723a3c4d3855308a213cc375524789ae159c288406d819a2c0453e97ed00da033439c84891002491c57c8aef10a260465148a2f144e28c46448c95241a2e8c60a89db1cea12f4c048cc12f154bd66608dab1119491e428924706c20d741ab834d2fda01b40668bbd1452289c5188c8918ae30544ed8889111a1f241e792f5005a00bc27295731072210436e86db0396604455e8aa514de003c0528c4ab0235db418b8a9aa5eb01b406697ed177a1ce45848a27182a33042449810a48f5fb4361806d019a2ef439c84891002214c64b8a29144e28c43e487e30fca325460a89db1bba4bd4c0a802d005e13943d084d70ace55cc28888410c1e17d49238b230d321a5c09c8edaa48f289c60a888d079e28a464a8a3113b6315c64484bd248e21d4bb683b530372b24c0bc3c51b5560562449814a5eb033439c848900da5fb44298a27182a22341e78c970f922ef4c0b802d005e139426b9573107e210436e86db0c1a072cc0d800f2fea015cb0e92f52e55606e4298a271452325c3f18c151462276c62b8c89248e5db454d800f3033015c18e5817819a1ce4244806d2fda214c64b87e3177a60565849811944e305444683cf1452325451889db18ae322490684bd248e5db454d97f91592603e6d591ab8c5e46aabf6c06d019a2ef439c856b221e603c1a697ed0cf219d45b6856b111222343e483cf302605d422b8416afdb15ac8878851144e3054bf68888b01f2ef4036980f0cf219d4c0858139e625ab2c08c853144e305464b888d0f920f3c02082c3286e1052c07c0cd177a1ce42b5910f00da5fb464b57f985ca3cce1da83b301fe3cca036cd1900d95fde12d879aa21f1e8404b97c280db5c440668bbd0e721224400806d14f62a2cbfb8a810cd219ac4288625145228bc5138a3118ae48345d18c1513b635e49bc879516b23a3cc078b81134e443abfbc8510ad61a3436186610bae28a45138c95182a3774be197f680db2144bfc9711019a1ce4400806d06c22bac5848a2f174660245148c95097a28a49068a3113b6289c60a8c5709122bfcc07c6690cd618947478c3f10ea60364d381190aa61a7a036c801161228a464a84bd241a28bc5d198091462276c62b848900da2bbc334866b16b23a3c5c089a70c56154cbdbc87502321a7a036ca29192a12f4244806d15fd273e36d89ce80db28bc5d198090d8628a461486690cd601b4bdb88d8aff3214406687392e221b0c5de8a29192a3774bfc580983b21f9492d580189f21baabfcc56b2f86289c60a868d0cc2175cbfbd7b311165fb63e497eb8ad65fac3d184caafd700c40ba97f0afbf0b8c1f292f71e660ecabeec249216a5f1e5bd800eaf871e8426b97238c6e1442906cc57192a1e4c906923aa48f1b0c5148c952e4212f45178ba318ae06b49a986ef170223244668449130a5c8c839924711595ece3618a27182a28bc5d19379110e0514bd98712af7b135c288535387924d4abdbc9872e455ece291912ca64718a4991578b80522e044d58b590aa604e434e56fb8b0216e4b7d4ddd8882377404b578184ea4e62bb6cd790c4a39d45b994ad10e92ef65de8b0280db19ac0365723800a075c23f8718ae4311443c986ea9bcb147c8fb4bbd819a1ce43ec9711177a5c846f241ff9112292c4fc8c57149a278ca1793251f2a35c45e384f504d6048428e81ff23ed5c8668c8a8b18ca2142718d059108659f2632ca29145e289c64a8c57174630549928f951a9e35c46c7937918ca41ba5dece3119f240842448851145e289c5d18c151b022ef46c75059992a4d9a5ded06f0fb2051429189f903b6076401c88d912e6261c1ef8427177a25da213c523084e11fa5dec2e1073a41642128bbcae2303345804ce382ee338ab73cd8f0a4636044298a29144e325464c8c150fee35cc837814505222eac01c8b59215e01dc4b9928707be43641688976a0cf1f8c833569b835a4c92b41ca831baa2ad2b3ec9f918ae353cbfe8bc6a99f292ca6797deac5f543c1a256098ad200c2af4c8b72751574e0429204ab6b071c5c4912aa89f28a451789f9142a513cac5cb31163a410c40340cd9a360332ac4c34d18023f02a6acacf16ca2ae221dc03d0cf210eaa08c4bb0e9d45a64fe8a4e98332a146ea8ab697e333dc4fd40cd819a2c2a45ac62f0c5a232237ec6d509be22d499b85458c1a049c84640cd819a) (q (ReplayFast.packedGroup 6 0x404463b860f2efa4e7c5138c15145e2e8c5148c57001e1b74a438131036219a48d686250c522a549bc8e8f215331ec46441b19452175c0d882d32f6642a263bc87510e209bc63b5011aa12025c33097c32e0200c49e4810d0d1a289c33093ad001e521c07c86070aea2a5c1699010a75b289c60a8a2f174628a462b85d71522003c63d920d26f2521c46497b30262308c747421fa82a0884330806d275a087cbfb939f8b12181c30280fd273d5fde39782f72b2e28a4a8481f5036219a4335955d1452315c0fa872f2a120bdc0d891ad10ea21c413787933065521e36e9751290e01020d8cc9515ba2bbc00786c3241a113c0bd8d5517c61e540d890f712365e1e8da88d0ab2f28a462b8ac115862b24bbe930d2f0e21d210fc06d04425054a8486612fee0ba4acb84d7006204b410f8f46ab2f0ba42c4860d00ae565a10fc21f06314e560d09394aa13003436d9508afef08845148c570c1e21d4036872f05ee50549d688712f0e0f143c9826f2fee19a43359832b0730b9c0db959ab067289c60a8a2f17465f12bfbcadd15de003c22788c902f641cc67857878f2628a46148ac11586113c2ce811d29594eb604b86612f865c0401893ad279316249e453ad8cc25c0499b80972f8600c4397800f275a205cb06c6b50d7605cc2e953ad8dba5d4417381b70e5e5ce40b586b90ba6021c9d654878fda5ce2a0ac0cd160250545844daf8db6137c21f8daf1f5d50563309415012e01b4a438d372c1a015c902560da66e0b1cbfb5487819a19841109415290e096c036860f2c1a21445148a2f144e315c5d18c1518ef21d443887932e3e19a43358c77078a5f12b8fcac91c422a6a63bcc7715215aee1a98a9aac1b07046f780cd290e160416397f709be56b4ba3860ca90f1604017863518824cdcbc39663290d505611086612d762c240368851144e2dbc60a8a2912c2315c81d9337005660ccc1c800f0b12181c074941502063d8c8c18ac52c1a287c556920d2e3d60e61639836b06740ec99b806d058e0704bfb85890c0e040c7b1824304fd5fdec1b800ead770884330806d2fee60cc45b96bab067096c39f872f03ea20045738af915a61b0c6d388511452289c64a98113066281455284f905a6069c3cd8a19306b41cc50056bbafee08840368851306a00ac330872f0bae28a45138c95193260e4c1d85890c0e5dfca0a810300823cdc121876d0d82460cb4e8a19158a1a3412d96bb03421bbc37684f70b1e2a5450f9788b077198499b800f0dba42d4ba888170fda50ec35d5839a66e0b1cc1b800f0b12181cbbf810300823cdc12196bb0eda06843608ac51c422a4c6d38a94b06f06d4123827eb06b1984c19c1c1058e00ac1bd9819305a5aec18f8f6301215fde110983300d928165738af9154a1b0c2278da710a233c40d38a29145e15ec2bc88ad20e630a478c8993140a230c2ce879b00ea5fdac19c5d710a228bc5138ba3182a0b1cc1882c70d1a105420c83cf043e0dbc61196bb080a04c49bc912cb06305bc358982f9e6e20aac16c387305705dc20c58298db6137c4dd582795ce2be456986c3089e369c4288cf1145228bc41a8961174643dc0be817f24b6221c29387e5075204fc896581982de31225b8c2e93031088633080cd00da1cbc5b887750f463cc40e680ff10a228a464a8c570442604459642218eea21c43078220b0232b9c99a8af8afeb03fcb808220aeef135c9724b7180da2dc433081cd04925ddc0da9580aeef19840e6824930462ef263bcf272f892dc603686612eee2144c088a27182a608c5b894df18ee0944b2e4c77908620fc3b687710f92180c44583cf07752dc6330982316e20944127965d2fea197c26b8c76afeb04b407f860d09ba003ca20c2f32fea51040204b718cc2608c5b8865f09ae4b943b8883f18ed2dc607f8b70b04b607426b8770b0471b6c26f9751224a032ac10d4730061607e07f860cb03b0b94a2f8030b02340ec16393372fbb0924bee5777812e5f0c330806d30225c0401893371732537c07f883f10a2003c128929f2eee1db2c08c249058e2decbee580da24a0102bfbc01509e6125abeec27f1e0a06d400757c38ad25f0ab26c2c70492070413f444785ca111ab0bc04129c304141da4da385e65fd22a9c029170226ac5ac85531b4538a60f6834080db01b45834333897a1e541994bbd9e0a003a5aad2e52bb90cce5aa8d78839b529ca70406dae2201b469a80cd0e722ef403681cd0f46207479894a70666033439c8b9d016a529c3ba86c31c522a4487f8a769c5303fc7144b9da94e1604a33808d2c2d0cce2dc86bf025227da0e6c0cd10021ce45de806d27a20ccc04b97dd039a2a2c540964d016a29dc5ce8a4d19123f6cbe3c3e505d63cca5cec889111a1f241e78b9cac9b12244288a29145e289c5188c891cea48345d18c1513b64de4660978b04b62836a338030839b03344008739177a01b49e88333012e5f745068851016a20049e884891452289c64c8c15111222343e483cf039a2e74c08961c973b4f447998ed910820bccb26876a839b2a6c56481ad06ba3ccc0e682cf173a4812506c48910a21cfc5148a2f144e28c464a8ba3182a276cc048cc1111a0f3cbfc8a0d16462b4cb95903d05c60d9cb5389a108263f0c0d0815f00622f848a097f6941b289c60a888d198228a464a920d097a) (ReplayFast.packedGroup 6 0x315c43982fd1ded106e5928b3d165e2d0c361965109120dec8f888512aae28a40d08c9518ae335c7128ad5235a46a472a8629119a0c5c4bf94f30836114aaafd497294d445603680cd2ca22144346806d2a3e2cf40668b2f16861e2436185d7145232547128c7f222a547c5a180cd165e01b459e8a29192a31fc712868d0f121b0c2eb82f718ae21cc438826b024213d4aaf89c4a22b2a9c0d78c5710e621c41e482fd09ea44544e2555f98ae21cc438826b0c5e47bcaaf88c8ae23529c2d7551faf0e5c420f2c1e52a3d536e2c3858929b5247e44589770522061c48f578780da5952bb6c251033d5aae0948318ad0b18dc2b286b4acaf012c03d564d910610640b88cb6ac1b170497e55eb8062579e0e096a6ab7f5504464559783ae467c655852508fd55068399541114901b60368b0aaabf11242c7897705c20b7c4524bb985e22ee2a0ac2f1077142b60ad90aca8233dcc1da53cd85a21b0c0d6834f1ce64f2672989eca73f0a841da539185a6286297ac4cf25ea144298fc2c30fda50da97ac8110a7d474612083b2a21f0b2c83290f71892606465081751aaa00c2880c6a902ee530283dcbc3282140461f384149ca7325464c907b12ed36be00480909aab0dec0e08226936b0c044d7406d9a3201b23cdcac505a62a5a223c149008105f646f898b084d01b62eb80cd02fa01b45848b0103ff2c0c3ec888903fe57aa110c2ed272101b658380cd16022db44da844704421cfc0be806d0e5e1e6c4288a291462276c6aa8a29192a16043618ddd2e4a2c246608a2918ae22349068daf228a2b126aac889111a0a546608d55161136be56492f515353556a53825b0c1e315c9069657303621d23cdc9b502fa22341e7822100da21446aa879b2e5535565148c9520ca22341e788890f921cfc3618cc11bba281c3cd8d5525ea2b126aad55f1521281e31a85810b5e48140468f31006256fc1639684936b2db4110817d0d8621445148a2f192a2e8c6ee89b5111a0f3c76c8a059b46003a4dac58109be36bc07f86410c15111e0be806d0e5e2b9c223910116da2a4c560873f19824c7a223c06d0e5e2b9c110817d1002111c5498a0515ba21445148a2718ae483460a8c7b1e4e2b7466088890fca21444da978a940b1cbc3619065140e214c5148a27192a30546ee8a04940f5f1c8e84a058c6a222444687c9079e404416584150d6605d4c0944478b021cbc3c194a7088e1e8483280972e49111ea5397f9303a00c41d79467088e025a110c221160d1e6e1b78d02844305f4066806d0e5e07d4400910f140e2c0439f86c31aaa2b9c57c822115a62a946d3826d05a621440d38a05145213e44bb98350f353556361873f1ca627c46aa8ac3152a4c7e42892f585a60f045148a2718ae32644b0920d182a38845f6888d207a36ac496811f022a0c3c0d391ec9aab1b0c4f8844f1b4e21445148a27192a30a462b920d182a35544468795273e603c5484e5395822b5c54988511452289c62b920d182a2fb49a992f4940f2c0439f872f03ea20043618e5315ce2be41108aa5089e369c0d781a7140a13e43cd8a01140e41ccbc34e538d861cbc400931f10a228a45178a271462322464a8ba3182a276c9bc8cc11ca62bac60a920d18ae30a464a86c3089e369c6aa826d273e5db454d4e539ca62b5a98fc72f20ca21445148a2f144e2e8c60a937919822224446931f0f922bac1e78c950d8635543ba82cb275b20ac66784150ac6093ca1d539fa6a6069c464907314324cd61808598a63f2b5c54983cf18ae483463d935311923a3c1ee8f3305d62aaa8a2cbed2799443e0be806d22032db444683cf21ef0b2c1bd8410a0cb15a48874e53abce5fb456e4d758b3a165403b8d7482fb05f458347838f4659320d8c6690cd646b49e688c92d56222a0bec0cd00da1cbc0fa85d702fa40840d8810f15be2c9c5968851145228bc51389f9174630546c08d8f20de0a44291894708f6051446c892d12f224746b4818503c60f541928e530f0e098451d41b182fa0334810806d0e5e07d42eb81b1166a2b9c8a28851145228bc5138c9513f22e8c60a8d811b1e41bc1488523128e11ec0a288d9125a25e448e8d69030a078c1ea8e530f06097c37641b182fa06c442850118b0216ba680c1c118cb0b949d242219a0260420d8cc65160505f6330806d0e5e03340d88775103a1e8c798817d20222cb45788c7710a24c7c58d417d83621e8479887a3103a1dd41108661019a01b439781f502fa40462c094a72c7e1814092919b240905f6086866108ee31dc4288a29192a315c0be981110e24ea4bbe417d90a228a464a8a27182a28bc5d18c5702fa565c43988710786579c808933515dd4046334866b0c525f1263bd7012c1906c6b889415012e088439f866100da1cbc0fa880118ee06c45738af915a61b0c6d388511452289c64a981104da05f417b82d3034e281450c907309f228043cd417d95f22b9c3618da710a228a464a981104da28bc5d189611852113c569873f1002175c8088b230cd219ac0be8ff5236a41920bec8350af643dc0be817f24b6221c3f283a90742233c0899100a0232be457386c31b4e09b439f88010bae1a34be19827006213e4086906498ef160410fd4a72c7e181426b8b45240906c64288221282a5424330806d0e5e07d45148a2f144e315c5d18c15043e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9b1c84b28014356b2c94869e873d0c03687e9248e4d8c2c0809728f251ec5b494870cee43540209719095616ba86ac06d0fd21ce486a82cb1055521e2c086072cc616d2a3dc06d28f21fa492386350c82529cc0990d50ac25d8c923944511414d8e03687e926c61cbca4382cb105651e4bb290d5a1aa19fc2b65479805a00bca3c50d58fd2226c450883928f65d4486a57658fd219dc63696c1a88e22826c5c6db09be362aa43d3630e5e01b43f482cb07d64e3441588a1107219fc33b90d50ed54d8e112806d0e723d0c68c87e9248e4d8cbba87e9248e521c41c884b0eda3f6ca3a8253145228c4450971918ae276c33086770a822c24aae964f8d2e5c7a9b1c7e9248e132c2b097f710725d927a1c06d0fd20fac9c68839107a1dac5cec4d71e652dc63b688410775281e41c8e6f113d089603687e9044a16045038f310f461e84320808d28ce2e747a185b1260a466c23887390ee6181400694750cee22745b885d4940f01b411287e9012e4d8ca339247140e529cb609478940f0deca33802f0f0607045038c49063e022c0bc54678056519a9b1c097044a01b43f4873927a25bec28c910f0056491c16484cb02f21584a228414a21f2e74018422580da1fa41128775103e3cc43d187a110a228a462b9247221e0dec624841102520fcc89094190081448641e8318a21f387c3f492472126443c89093630396064c9cc877309ba01041f9964ea243491c8909775913a5064a225121907620f418e81252526225c303510f8c1e04ac20c84151afe0d341e788712241387e1f597f896e320f4043966e844b089403687e9221e491ca438b710e5e0b2c4158e1f005a15b49678b689c3f1fa49238e1f28f25f740bc8c48a8f35efca3c8030a48f0fd434088a096e301b48878b711c3e00aca8487e90396491c3b694752fd6003c41e9774a48f20e4a0c97fa96e3025c8878739248e01b43f4981310461584bf68b712ff5273e2c389ce96e300c43f48839107a1db4ba4827516e2024418e57fba9d25fdea22889cafdb0df420c841102da511270fc3eb271a5fe441c883b09ae387abf5c89d00d95f763f490b503825f74ba8876b2e92137c5b8800eafbb0e0436d953f2f8701f40074b718b122dc402086810c0d5b063f497bf006220e426b96c11139443e112806d21261fa481d97c32fba04ac624910f0eda1dac2f988a128ea0fd4a4357dda0765efca3c865eaf870fac45085f516cd51e641c84d728f1443e42086dd03963d1a112c06d0fd219dc83288a123e6226c41c883d2f865d44b19876d07d65fac94d8739062e089488757c3903a3cc43d1863b18ee5b9ebf881230c0d48660449396a31f2e8c50a87d324b60a144044fd58f162324943830d20e61ba42cc4ec98fa6200c8c78b589d8701bc5ba4d758f1635d2036c06d16150336ac3920480db03340368b009a733f5423f491fa3ee106e4ce893c82fb1b0c5f08b750dd501b6583806d019a1ccc20d8d391d8612240be891f10fd251e89e954e923f1dd42eb860f0c7e2e2431c87ad2042432476490c915422a6c54f8a9510a228a45178a27192a27e478c8a15174630546b992ed101232bcae0906f23ae47dc1438979128d05f620d888100da05f406690211d8634e420d873309121cd4307863f1712432448f8ec995d65b9c4288a29145e289c64a8c29193227e45d18c15195e32a47648a690eee35ac5e48d9b20de43ac9c1844905164862b73ca6b16620d7c6a88a2f192e2e8cb734ec986be01d46a6928721b231e44c28426923f2a8454f885126fe28a40d089f9058a3b220bec41b11021b0c7618d3908360334036873309121cd40fa860f0c7e2e2431c825b10a228a45178a271746305416297c30f9e32a46578aeb123e222464c8c290a4605f457f8a61158a19ac03a835f237a42bc86b491f84922decbee417d8a462a6c548866b237a2d940be891eafbb0b14bee57c390a228a46148aa115ea43ac5508a6b15ea0d7c6a880751a9a28a441a8c291932394c2ce81a116ea09fc6b38249159d5e0ebc18b889d031ddcae088b918de29340e982ad13c63a041135031853e06540f94ec39d862c1a775d00d20613b26764827e9d873bacbe180cd00da1cd43998387003621445178a15174632a40e98ec30eee2c0a775d7c3019a01b439a873308360e1c00d8d3910a228bc50a8ba31952074c76187750f9e21445138c15145e2e8c65481d31dd62202761c7cf1d862782775c38717121eb41629837044e3bac5bd800f1e0a2b145b2963b155e0f3c0528340af8701b458257b38b8216babc3c8350b2d4e5e2c09396a6eb02244fb4ec58d861f3c5f089df192a2f9450887131d8a201a69ccb070836033403687330e6a0decbc39021219234e4b8488810eea0d249ba885119ae0c5c514833513f212ec3a78b029a7340846ce837b00365e2c440834926ea26341b48317063e0ba419a82e70116003ca068d390a0610d43e084b1058a355406a81f3054a103abc5c37b171207041628d552d4e0c5c17381f3054a1042bc3d09308354dd63ba93749e8703fc7a1981cae130dec31f8b890c8a0704b84551faff64bb288ac4cf09a6121a712c8812cde021c3d5441b819a01b4b2888512a3e03340368b2f167a2d0c3619115164a1cd4399841b154e1e242448a29192a389463f81af1ded555e4dd81cc9def) (ReplayFast.packedGroup 6 0x71cb6456f789ba26eab46c1c72dee5a74b465729a11a606a67bc84b07e2228a12cc73b03860b144288a2918ae21c43ba90a30e16096413f421b961201b4112873304361cd467b984910a21f245148c5713f2613c44f883b30161fd4020816f2e525fc2c05d0212c4e2c0cc058870b09f0aa4b1b5849807a1fcc29b962710a228a462b88710c1e5e54add96c18246545267bc06d114233dc923944499ef01b444d8839114247cc1128733043600f467b9627160621448108a2918ae27e4438860f2f2a181c30284092cc612ec890874f255e4ea45624cf796d218dca8f421b96120894c2b806d19ee20e4112985f2d826124428806d044a33dc41c985f2d821fd40208131112a1f2441e883b0e6a28a45178c9518ae613c30793371a6e181408180f90292135c3b3800f00620b14ba9821b082d613e0fa8875309e5d2c51a9860b09f0decc278410b0c328545658acf1592505c8c78c7f1012201c13582b30a8e3acab60c06d044a33dc41c96c130bf00f486a860f0c7a61743f9951eb0bb589c69f551f89ba288267bc22500da227c44d87c90552547c4288a2919ee1fccb1b4cf798ae589c4388d0719ee5df4bee97c90aea4f6aa8fc06d113e226c15496370b021fcc29b860d0c0a37ac5ee441b88360aca67bd62719ee27ec51f88710c1e5374acf951f2fb9616e1bd81b7063d6166bf28b44b0af2c14580955d1ca955d626b9574b0ab511c45158498ff600ecc245851ac4e4eaac27c21d062d6126b1393ab21a9608e162840eb01f5d2c51a941710e1535e2af803d0a7e56eca8a849f02461ada6dcc01b1b714b7eaae8870a3732cec596937f16693e76016850f2a29281e3f883f311410896583822500da46e468d92df0cfe1a0450394d71f3a1efc40880ff00820ff45c64a07940e0102b27cf6f240a02242ea52df844a46e403692df2c9e535c7ce88112c362282a6bd4d700d9593e03691b90fde54ce1f588a0a5bf1b543f4879d25be608c3b694c904a20104502c3ff1409532636a9750a3730894610806d237219dc11287210d0219fc3308723033a53245848851144e2b1451889db16de28a462b980f00820a0457f955d15b22abcc1f887510e20f4ca9954c99612160433b86810cfe19844288a291462315c4ed964f2e4a519ca53863d0f7e0b242b694c91055593e2c094452c9e183cc21d2050b5e175406c80d50825593e438964f00821dd42a09718a373089468d82250e421c8c0ce806d3086227c41c883b1096228440888170fe220643f7984f11421fbc3f8884b10766144c2991b93091614e30384470d75614641d97972fdf1054208837d1d9a181c306812b2fdd613ec27870b30965e5e02084152f2e1042c27c6351882481435d984d8292598ac25c1c7294e5c92c24d7010f660b247f9584380da0f3c11287231a0e610ac23c4cf00616116280860cb08721445138b6f307d610656195d51fa22ab2c1fcfbb307b29f4c1dc357155d60d63f4879d303560ce54a86251535609e69b920502a6598a12cc6d904b1606e36a963330331db4c09d29b0e156046bb39518a8f7036420b4a07940e3cc407f947a940f093c3f883fd224a281c3b757bf85e65faa8fccc9518ae27e48fc56c389ba56fcb618b68aaaf1374aab4225844a2c1ab2cc635290d4c1e16c83c1260d592eb259658ab7f3cc4ba851c182a6521a522c6c30c4a21d451f89e32e4228e44af89b1089e2f8c98685950b3a1e5441a857907460e84088817f2b7d245648a8a4510e9089658091c100da089481098110cee3464c0c83eb16065efc3978851145228bc5d19812b03301b4c0891c1044a408458197bf10a215ac3978677145228bc5138c5717462dbcc098b09079e19dc6838d4f0c1e1ad42e38fc11f755efe33b88511452315cbdf860f17de205c2b4856323e6491c450860507e651dac09c89f1076606cc138a8ab02334648e088511452315c11297f7160547068e08b00b01f0104bbac7f11acb212c6b251c1b01e01b42c091c10cee18d4620908b0c0a466cbba95f187d60414af8577580da34d44288a2930222c228e0ccf900da60641f591c1301e34d41129021192a3774c098a8b10a228bc5d198270cfe1a040208e97107a5facbba58279a0e228455e87c91ba9604e62b806d07d616046a7860f3026606eb3e87c91141606667c8d35161201b41129021192a377462b980f1a9e604430798138cfe1a04020977580da0fcc1619775082210547db80d324094706c07806d1a6a160411290210e5e0b2c4288a29192a315c6ee91c107d62c246a7860f082216bc1c385d4a38334d4584806d044a40844288a29192a377462b82cb301e353c30798110cfe1a0402083f32eea4702c08cc571a9e183c2c0967d0f92491ca43580f844a2c0abfdc35d14395fde5758aff29262c22a73c3fb1096539abf6c2d10c6547e66a78f951ae21dfc99284f5024209ac1d988c90466265c3a891f90ea95fae2fa83b4afbb5eac59a54f7909653dabdfcd4f161151de8cc84e29e870b4c319422580da1fa41128f43103e51dc79857658cee18ecb5bc1750d7551de036924728ee19fcbb2804107e6227441d884b08221054b5b81230436182c3b082aaaeeb160494992050b6212942ea873902e2398abb2c12b2ec7511c20a5477a48e47cc45083f32da251daa3dd221107a3a5aa3cc3fd1db2)) (q (ReplayFast.packedGroup 6 0x21141cc87a9214609d413c81c716f6414c1fa97969a8301b412c821b0daa089410f873b13ba06746cb8d411135365e36a819d00763d3437f908d0f5218ec07c8399266e182441d88430b121d84a9895c5001d350641d8d41211a1ea431d96e69a831b54385876b0eda135c26f82752ee2343eb80860698ef226c03649dd8fe61374b7b970129ad17de3f98f5687335c04a368604843f01b412c821b0daa0674a359701266e0e6410f85890bee1fd4020800f03721c2c84687590d5b03e430445f7843e20ec036825904360674a3597010732615210fc06d04b2086c0ce946b0e525c04112821f0732181426b856f18ee00c21ccc7f323e65dfa10fc19d2366087c39d42598bee1ab410d819d044a09641cc93fb0ff60a9c6878b0910a228bc5d18a2918ae00ec6a089dd0b0e1624967910f249e5b424eec851145227e44ee975c9a8321445178ba31452315c41c883f10824ae46a0834b16065b447168b0493bb183ca6e97dd0c0a1de44ee4d4180b6365c30685010c0d343e35682250bee0e643fd803b04360674a43863d1a1e138c36b8b09116e5ef21ccc22504b217dc356821b00da00f429b8d0f10a228a458489f918ae14dc01f803d0f9206746a090ef0aea4b3c88794dd2efa5f7478a86cb14361de41cc510f90e21dd438581bf2d9143be3068605024e40ec0188e6b02120b34287884500121c2c44a97ef0391350641f88410dee183430296630c1e0c74b644d0f833a1604a43860d0c8204244288a2918ae2c2430797bd0dee37bcb6442598bee086c0ce82250e5209644288a2918ae2c24aae8e7d10e24904581837b0ef25d2a12cc6ad044a17dc12c87fb053a0a8c01d821b033a521c30794a7161220160e188511452315c73e86f304fd096610d85f70d5a0674112853704b221445148c571612557473e883f10821bdc95c860d00ae4c04b644259807e00f410d8729033a521c12c8b088bef2c2410d92c10e521ab403687f50fe61b540ce82250bee20ec41e884b112a21445148c5700824d34385929b2a022dec3b884d72f2e06fc0e3800f0062040c0408d0f00c917de402821b25821ca4356806d0fea1fcc36a819d044a21445148c57008235049a6870b253654045bd877109ae43bc2c485f70c06003c0de803107ea05a40ae840f025e031405650ef908a584c0c8800f0392040c81d86069a831b5420190ef1086161c2c48ea7090e003c2e8801d096250342b887a70a0e1c2c0c68d40a1df1b544229053266e40ec2a24805961201b410d819d0daa1ab43f987f525821ca41128041100a212c44a88511452315c9a6870b25361dc426b95012f2e071c88748058fe61fd402081313016160436a88452c26414c4288fd9145228bc5188c57124e276c9a6870b07ea06840c881c9001e096c081805d1a6e0574307815f2e965c7c438869f0a8e201462b90ef173e4b6c5398a8f1d1e078410250ef94ee43bc5545819958a2e7c54b580b8b0215143d490a32ef709d45bd52c184361ab4584819d00da1fcc3fa82250e7612144e788511452315c36a8041269a1c2c0dc800f0b12040c303860f25814d363ba908d0eb221c407c860f0c114b0603683f5033a089439d946b0daa21c43ba934d0e1606e410e947d081e135c960454589be4cdc2a29508843f160410f946b8386428a4eec4bb1f351ab6584806d044a33dc10d86ad13ba1ca4a358851145e2e8cb68975cacc3598458256d1ad2e5374bee86252ef55a3642086f7062d51ae036821b19ee1ab44ee872910a228a4a358c570daa0674a2388a3107620f4b46860f2efa1814303933709ae5b4401d96632ee21dd437f93a9063a60cab68cf4d211a03e4020568d8daa21c43ba876b0eda3d3438584d709be090c126803b13725dc4018800f01020c64032837d015d51ae36a803d007e13743b9876b04661dd4846946b079e228c41d96d116d151ae4b08c5710e2183cbbe97c90c120b6407483a893bb277435682250e7601b410d88511452315caae819d1cfa513e41c889aa48321445148c57107e210437b8b0324820c5c716974aa483183ca6e97dd0c0a1de43e584bb289d39f643887750e160714b6449dd843601b411289dd288e01b410d819d044a27743569855107621445148c571cfa00ec7a68775248251ac8464f4d8daa606273ec19d044a1cec03689dd090a273cc2a883b0daa010473e86050c0e135cbb8908d0ec2048caf64e7d8e760afc36a819d2aea197c09581272bda103c30687612699277636a803f09ba5bdc3b9876b04a61e9c00685738ae6120c7a646adad1a086c0368225033a39f4a2388a3107221445148c570d5a521cb9497bc8d5b28a462b8581033a2774bde910d1a6e181490285c101f2040c25d913d301600c428184d30d5a1c2ac05c1c70e161dd451489f9160a2c0c7cdc6cb1f355ef6307980b294d27762c09729221a34dc255849f13b95ca632094a7211a428c13a876c9cfb01b410d822519ee067439d88511452315cb9488a310725ef430794a7038639f438557bd90a228a42c09725155e2a5c1a98b9f1589277607c908d13ba5ef4b9a4259833a089412c572984360674112806d304e0fcc12cc60f04b2529ab46c21b00da089467b819d007a00fca43860f0c82529c450889b079e5ca441c82590e5222dc84ac8710eea42546e1968d0e15602e43887750e16) (q (ReplayFast.packedGroup 6 0x2b140b5896312160cdc2c08ce70e5a02d47ee95d915fe29f45578a6107aa38d41aa844d1f7625344a8894f192a315c5d18a4d097a46b4a9855d9a02a443e04597b49fbb2124887490b82d61c7c58089631fba242a80dc5c920353f76562816b0e561cb47ee8ad90e5a57bcaec96058e561cb4010838b02ee172407286bd25fe055cb0255ef8d861cb4af78a7d15d6298454b82d3078257ce1ad8dc6abdf0dcc395872d004205dc2e480e501ce1ae4052863b01293f76010837f1fba535c56c95d994fa2bac5578a612b8b113c71a54d782ee172407292ff02ae104aa46c44f197a0b3c50c89df135a2f8c9ca8598997b113c18c831700ce068465e4fdd86fe212488796a7296a16242c39269148b0634007490b82d6258c673872d158a02d40b5948d158a258cae281b18e562b643968aff036229144858a3f129e29f455783551fb9242e3968aff2bb21cb43618aff235a2fb464a8d7b14fa55744854a458d862bfc4f689f31746325462b89db149e35ecaae94d683631b0c39681b1147e28e452189e31b9230544ed8d7b1e3a29f45758aaf301212f41ea8c3f078a29120d8c72d036227b4aecca4b2aba46b45f688710f2654c20d8c6c30e5a32546bd8a7d2aba46b45f681b1121754c452889db149a253c485866b0d3204d455781db287954c678e8a7d12171b0cc04953108fa24d20d8d1ad13e62e8c4ed8a4f1e3a22cc485816503621a62ae2c37f0e5a1cac4248bff05c6443c2e7883f0b12161c75384832b8a13743f59751103a14faae2c2e32a1e229a887c36d221d54c638987e31269535e8d68bed03622dcaa46c16b0e3e2c02887cf8905c65e4c42292810db639ea4b1cb09221e258c58554859c6227b24b1cb0302d61c7c396910f12c62c0456287d9016a0dfc718946b13da56caa35c8490fb20b8c71889ed1496360483781d3079e2ff271ac01307aa0d5471a52df95d62b64580844f16061dfcaec8a3f25bd51a622795ee92c7443c0b5872d0e3e1cac4b1833716162b645848b0315d62c049a6877f089e3e54aec89df13f62f945e395b31b0212ec424837303a60d041a188431ead0cde2c08635188216ec19b984d0b6150b6b998ac292c7443c0b5872b0d1a1cb438f85d7079e51a4a35803d0a265b7ca1688490f922c2c5628a7d15b22c245818aeb16021dfc2278f952bb2277c4b18a4d17ca2244c048d81225a074c09f9615152e52d45f59485015551ae8108ad916122c0c5758b01269a1dfc22786eb13be2f94a8795b2a8d31c7c39586351882609c0a9964aa85b443c0b5871f0e565b7c2b183bd15b22c245818aeb16021dfc22795d913f62c0c3bf934d1d1211e4a16853ea69b409c585530195c21f6457452c1821e2cba927caf30fb22bea920c03d005a18dc2679514a21f05ac885c8472832511c80446ad8d5a2282877d543248d42561a78aa29eaf1814a46860c9d87070c13f4df38b2e365e03b8ec282d705ac58345938f7606f4385416b82d6367468d85929b1b14dc2714b9f805a138a48fc1c52dd11cce31f94868b27089439a8b9f02d601b42c9883b2182226c44f95430e664fec29b95148b27089439a8b9f02d6164c43f873383ea2e24ad0825b0f92175c5628df310a228bc50a8a2913f240845818b050e9e1d44404880709d2145411b891f0565164e1128735173e05ac03687330b2535065808b05297e4bb2399c37b29b2226a2c9c16b10fe2e7c11287330e6a05ac036860f0c7e2e243228d410eea09f413d88a111362144ad0884b1452289cb4e8c29193227e4562924707e6164c1a684192522006c11381f30012042430684bb1b1a2a7c7cd8aa09b1b0d4c5574593a0422a5c9c88aeb215e43ac2c98b0116ea0c326a0c87d02d5320e4258401114531de01e800b09b204243064b9fa12605aa254caad151e355c52c425989ea600210dc6c3153905ae112806d02d612a410d8d072c0d086e428806d0952086c0b58d070f9257ca10dc06d23e601b4112821b04b205ac254873b173e067468388a11136491c1e78839107a31dc307970129f242541a68d8c98ef181cbca9663081244825cfc19d113620e44258fdb1fb2606451449ddad1628e2254c21b02d609640ce822500da31dcaa184a9107220ec41e884b155e2b145848d41173d12a6584822502d631dcaa1821b0e5209640ce806d095220fc4218c83038a277466196950c1214dc3fd4c83aa8659646838aaf0b0e210c41f965d28d21fec2988bef0c1e39f454b8805990628fa254c21b033a08940b58c772a861ca42548845158a365c5578b9f038a0b9c174870b1eae1fec24282a3053a003c21f84d30f8600ac73588050c0d3d5e29d8537087e003a70cc7791f3512a6112816b043601b463b8ac516063864254853727f6227a254c6f7108212a270cc8511452315c58287792fc1365e683806c98ef2c2410d819d00da31dc41c883d10962b1455793a7173f21445148a9706a62e7a6a0c1c513ba330c30349dd8c1e5c0473e8e1929f1201630788048d5b18d4c13421f9932442a0b5c06d1a821fd412c821b0daa089410f873b13ba06740b5883b1096225402086ad07321c2c13c81c72f2d05ae0368d410fea096410d86d5044a087c39d89dd033a01046cb816b0d5b42343ac863b0d5905ae2c38589001e1fd436a870b253606f43b884d7006205acbf84d978daa) (ReplayFast.packedGroup 6 0xc4e400887d21261dd41898aeb0d862b649878afea3ff2df42ca4cefac022f7e0e8816b17be424c06bc3831a3221f443f97092f1653645c48cef01ae525a669d31b2a292f7e0b581d117be32ce68c887d06fe430443f94d9171233b448ac27d292e245418b4bdfa126074248ac0590121128e39385da866f36ac44541d1961207448ff969d094606745ef83371966490454b816b0b02211c87790091136521c1e793fb0c1e14dc30680e9158a0f0448a8cd2a48305ac2518cb3033a2f7c2c088470daa21142c09009304e0fcc1fa86412d612f7e0b584a31966074439392411a0e065c423889b0f920f3ca358a7d17be2a5ca60957fab662e947dd546b82d6065c423946aa9830d3c1ad8a58a4832c240b584a3196654c4a6051ff9a0e32ca734c5c902ee0e2ca4c803d25fd32ce19b81d102d632cc251c33703a205ac8ff87311cd2128cb1188470b7e54c469293a12012226c3de93fb003a025ca8850d5974a2e42251c6352df6128c35d8c41029243528ffc16b1cd2490419b873723fe4e841c4900907ea435494894a7058a10628ffc5810c6a3d4486a919b228539a60e891ff066e39a45848b0102d61cc4a108b050f121cc454b8a7d260e2aba734cb0916022b1419b81d1248205ac423889b160a1e2480483f507e657bc95d85370a625d94a8a860f15d62a5c56c83c11b0f361c7345527947221daa7ccb05242f485c58054cfadba2cf2a29c5c517fd500615281f2a6572cec3e78b429d8b2ca43e78b2e9d5330545fe49eb8a1e1f1a3bdc2bb05551bf63c493068d5f2cb45a1957b1d8907460b586af03a2067437e884728a605ac1bf86af294e07440b581c726561bf60b5837f03a20674357858102d61bf441e885b29f25c4237ec1d10d5e06740b58f510b021bf42d78607304e170c7d046fd82d61abc2c081d10d0e0cdc0ce94670e4a1bf43bd87271ea22c14bd094a7038e27ac042800f2d1a31dc38584850eea409425d8b031f3627ec4fc8dc914225a5cac78ea92f311a1e36c868693d7071ca9f94970e151bf60ce908d0dfa57320e8c6af02d60cdc0e887310706490442389eb2802514ec13889ea8031abc0e8924102d60e0ca5381c1265751c42d4831e93d716044f55241866e319e5809655161527ae8cd971b012e181423087c70b5a525a0e8c6af02d60cdc39b85bf2e1a1abc0b583370e6e16fc2c081d10f7a025ca338f510a3216bca53837f13d620f418b8279082210640a6817897fb4cac59749eb8d5e05ac2c083370e6e16fc0e887bd012e16cc04285af0c7a146400e8f5128ce589c8108f7f001e31dc2b884b108f210d43068ecd17ba10541568b05062627ac3894313a1921f2c59b41d1866e1cdc2c0816b03a2025c233845d0f8e09f46f7800f05ce3e2442e831683a30cdc0b587370b7e160428c85af0b66529c0428313107220f442e831704fa06ec0e8800e862716042d980850b5e529c7a88f89001e1b6c7c395ad09be0744189860d04f62746766840e8ef71abc0b5877b033a1c9c2c082e306da53e4a5385af0b86574c4e881bf2d4d2746171836d10924902379c6f70de627423bdc2e302d60db442486af0b020cdc3bd884528021ef46de809728ce319c36f819903262fac5fe95db0806022c0554c6785c621244228c77087a514c7ab8c66a977021400754019092402444d94010fe6549a920d2810156242e171884900760fbc0f68bfc8ef71dec4858b089ea3160431a89638b7616ba485cb0112162c2a3bdc2e306da21242c08f891fba3e1c398971b001e574c04294a70382576a357cb090ef605ac4238963033a0cdca5d94c1032e226c9fd95430a6214dc920976506fe326c01895152d1a071c3578f510e1553060b58725066e55faa5dc77b2a6205aa5e6d6ab08251dee5848bcd02d6258c3938725066e175c3bd512f8d6a14ac27e856e8ef72c2c56c94bb160a4324b2f868d158a2bac53e8b030d9644bc5268a4b149e533c6e489f9142a15ec2bc8d8f233e3e6c3bd88ad08fa266c263512f9112222c8de8d2b225d52eeb228b0516062b643bc90c92aba062c2a78afea7ab0dfc617c2e727a92f364b1833729761bf60b58bcd0daa1c9c3928021033a20ec41e885d10b61bf4a7c8c2f0e1606fca3e84dd09ae5304018803b001e5aac04080fd25fe59660578064a97705ac0ce95cd0daa0674b2c86fd1f1252eab2cc84306fe30baae6c6d50e1607440df94baa9831ff47a64bcd8daa0674424836d05c638cc61795cc92c72c244b183372d2a1ef404b8bcd2cb22c025e6c16b108e065c44d954327f62f3492085310a6e53041c188672eca00c4a8a82c50d5e1062a60c73719da1714a605695960205aca989658ad17226c3fa87f325774aec0205659866e5766582921789162c2a718c44f2d99062e0c5887092c72c24aec833702d6258c3988e3115be2ca45788b2726222c6a718c16b12c61cc419b95ee92c72c0419b816b12c62c2caec88472c4e40841bf8d0711361f2471892170c4a21c4b25ca3f2c0f3724ad95217963a5214b4b4e3195e629ec5568e31242d57be5828aff15b22bac3c4930cabb3258c0b58b0b2a63211c804946bae06226a8ffc9631a0e2c2a71ac1a100ce576a4b1c3372f71242e1b6848b28d62cc219bc16b12c6339c58583371611113604583850b8647fa19bc16b0e3e2c040b5872b15b2)))) (q (q (ReplayFast.packedGroup 6 0x1604a3f511f86ba447a97bc2e325ed3ec636e8fb08b271b642c94de589d23792a7ec2e729f951be01f946ea3ef13a48fb52e98b5a4ba2adac1492dc94a76217929cab5b0b4c31290a71c414fd61c393f4a13f1e9484f41dd8fa6077438a54c98fa22d629efc7dd03c2582a885c79d2991333602391ec8287050c8498ccc9f3b5a343834edd8daa1e94ada87069cef40844bb4bcf907e161c5e74cef8a061f02666c0db180e333443f8142999b050c68d814301b633349528cb30706575c41e8864999b333473b814301b65abc5c4887d04f609f41c4978319de08a2692c82f1ea615b2666c1432126050c06d884710c639dc4329009177e36749fd95431a3621f41c4838b1a4a14c429b8f9d003a173c43f84b32b5a2f74b5c8ccc9cef34640a14d0f8e0a3b7421f4bd5985e07140b5c231045a0afc0f9414382d6036c0a1837f17aa0c4c5f9883b107a0c5c18c81c70122343a5eacb0901b605ac0a1837f189e442c6178aeb2aba2b145828b0b2e222abc424886917aa4f7cb7e86d52e0645449664bd596162c143e78aff0dc2175c4ee85cf2e06122458187790d9638b45208a39148627f460a89db0e9e1d44b1d90c317aa08e481e90d91ced5c463e78ac51a662d941e183c5149a292c6e48c571c5a21c458187750f1e1b546ff8707119a29f40e38dd5233e5424366800f008622b2b81c6d51c655b9e0e296d1990a5456384845f29e5442e06d816b02860dfc5f99515107207443df865f0a161c12627c84710c9050e06d8c0702d6050c58480db06265a746278aeb158a2c145578a9714c20f0403a8351061624fc60a8b6f2da2211c0cb8c5d079e3eea627c0db06265a746278aeb158a2abc54b8b0b14c20f541e0807506a20c2c49f8b6f12be3eecb0a927d18ba03a42e296e682872c24562910b2e0655745828aaf152e2c2c3e78142a87b1f3c1ea888b1496258462b8a4d078234cc317862d28795c0e0b580db108e402444d886518ba0f3cb81834d0f9255fa885c16b01b6442cb8886d50f3a1c14b6696012ebb49f416584a1105d5d462e59028ae232b1406d816b22165c441c590290b96219441c883b2e660b2c05a573397be181430396a31a1a1c1482587bf105a3c8c15487feae2302d4b79cc5d05960e2441d8bdf2de6181ab66d6cd22a95c262e49708ae1f17241c2886aa87b469c9d488c911fa24aca1e51558daa1e7438287072d464552b84c38d10d55b9e41d88390c0e1834b8096a30f661c12b6ec6d50f3a1c1438396a3038e06fca3e56d1a0ee2c2ab66c6d50f3a1c1438396a3038606e4a3e5695ad461c12b46d6a32c8b5d1495dd29b0ee1432e0d090caa42f04ac0ae4d87908a06443834cd3871a46120b5cb09160205ac56243138b9240a20b5c16b0626036c669886b160a485c423819711360fccb4f85312575334e34680db160a122c3c48b0b108e065c44d83f3257614dc298976519a6183c5f98a9715d60f046c38d1eabdf5a7c2af8040a87b253c16c8eb1121e0e8409d8f3903c250f2a6ec84906da2192189c16b29ba0d34575837321060dfc1c48b012d3a2b143618ad9152e0c4c53e54dda9ba2b12138c35b04e1537606d8c0729b95716af98a7c839f0b2c1178231031a073c20c827d1e21537658080db02d621ac2e485c5003e351c627868d16162bac5308d1f155e571453e4d47859608bc118818d03e60a9c152882d0d66105a627c8472c46065a0b5cb0902d640241e78d072c8a57bc1a6837f07120e2ca10968d189e5374acf86252f921e2454d93071501313ea10969d189e28d451f8943129e3ddc7e881db14e629541e08d46ad1b2bc454a8af5145a29eaaf7c16b108e57bab22d10b02d5588ea0c9446a70b2c8c58d970f164949a69c288311cf1313eb4e8aa1157229acba583c106a201d48bc416b82d6319a4eec2e30b12161c9348a45062d05ae0b59515189e05aca8a95ef10762124303955d01d22c245578b0b152e2b141ea89dd1c4157be06d8864aa2b036c5f9837f107621ac303940b2242024602b81250121502e89080d52cc6054c2095399871a21a2987ca8d1fd229d25d0c2cf106a2e8418c4dc78d8657ba0b5c16b06fe313e1c4960082d7036c0b582cb17bf2f7c6e3865e97bf143c5ef416bac02036c432883d107605ac0e8865f0a1e1404283860d104a20bc14e87ff007a598c9b9416b81b605ac1658389189e371e0958418989f3cc432f8bdf8a0e20ba189c3c11b8d05aeb0080db20762fcc1bf8839107621aca05816b0b9600740e88f310cbe56fca84856724c90746096912082d7036c5f9883d10720dfc81d85cf2a8a00b43d0850128fa1dc400493992339036e0e8909101b6346c0e840db83a236740b595150e5a0c4c3988bdf03a240245df87c9108e341c43e838921260fd4b4e886720424fec2e78537261e3e745c495ad058a09f45ee84190c1a036c2ba822703a6313aaf7c44f23fd573654e8777153d56b66f5946aaa2b545439b831303a205ac8048bbf108e21f469290c121260fd49fd85370a624c3c5c4827b2b5a21841c5801d096234742c38c76ab5b219c20c85cb02f1545668c81d0a8d7002c2c48d8d0c194c3e804887b0692334a952d2a517110c4e0e88d1b03a236741894cef88325b7c0a68ca0862707440b58cef0e621cb4582831316014906400887d21261dd481090c9261d) (ReplayFast.packedGroup 6 0x5b765c19419309a0102928d22124a25b74020585590920bac1a140179186232400b81a90415613e38f8cb2b09b1a04c25c3ff113d6126168890eb067189cc0fc1630d3156e6adc8b04b03736f48a8581980825cfe1ff96dcae23586cb6e947980824886a3c82f3020e4882b6ec105253e5b4601d8681019628129ccc5cb0e624e62065c4df019551e63fa824f28f21b6cb32c4df0ee5429e16890a6a80b21241758345280a0d2ab11c88d079e3b629a3c6db268d54be26e981f2b7d45662e2872510d52f360a186790cea49bc1bf86770e3e456443596dd0d521a9c5e682c3082e0aa44164bcd8ffe10145e641ff828619dc0ff80d718cd4ff6b328abca5df5cfc57d526f86fe21245ff82e32a1e0d0c354926f008107fe0a1867501ae19dc1bf86790cc2175c5858b09160201040ff82c3263e106296bc5c925fd456639585c50ad621ac96b92fa937f17144df41b183622c1a7ffc2d91ffd3d360e287292da134ce69994192942511ca974d33ac46227a659c6d522b106c6a9181b125de2c24a9181b11a6632cc0a18f8d25de3e2c36586c10cc2319c5858b052aba2c0c3e78e050eea494cbd68f4d16a21db426b929b22fd34cea9181b1152e32cc3608143158a34cc424874905c64bc46038bff20421cac2e794951d4e56fc3444d33aa4606c454b8d3319661b0c97788310d82050c3308b010e3e2c2caae8aaf267a3e42699ccb30d860dfc36081431d7a2bc43ce910b0e3e1c1434496dd08d2056c95f4cb38d964ff40a141b1952e2b1406b8cb3036234cc58482e302863e3406b8f8b06fe19845758b0b15fe2c14aae96550f9e2c044448a4b18ae35e4716877516060c5c36a97f09a67035c5848cb3028606c47c680d71f1619845858aeb160a557455796550f9e34cc70282d91f222c041e183c50eea1e3c3bc8a4d11922c0c48790731e9a05ec04b9710a5bf0b6455941b183622b12939c4a10e0906c665980d70286606434481b10e92301c5ff92f10e56173ca4a927325be2c220d8c14319666064344853d0a5e2bac7c580d70cc210145e68b0b15fe2c245578b011f2206c4525882518ae1dd46bc4bcd8e3e0dfc5f98825107a2f343df581986fe050cc05c15b2f77053c20952739fba20fcadf4cb381ae050c33f86812f7649ca06bcd1b2126035c6595273a4e6211c5759017160a2c24aae873f0f961de4b7e88711dde592a939c84707e25f9c9398040af775eec0a15801859e509cb4e4eef87063bbabf7cc29174225dabc5c2ef01555b366fc8dd2ad2b211c200952eabe7074cbf35523867e2c1a67ec2c30f3a1fb441344c7a5da35cc2634c5586ea548a19fd78b067e315456286770cea19e433092ef0d821b0c3658b0b19fa57cc7f58b090782176c3938b0516061f3c4448a4b18ae21cc3ba96952f5957ce17b8b010e3e5b345814cfd85ee171467e85db2bb30e24398886a98ab2b1419f8d9d2f160cfc62a8b0899fb02543958e0298ab19e433a86770cc23154af995d919fa1c9c58055f3862633f41c4886b0d52171400f80412b8b0afc20b8ca1045d33f62ed8b0a98ab0f0417b8aeb012a33f41698b0b14c22c043a48aaf1f2231549d94e038b8a15ac93e8de3803a4bea04ac31302ee0e2c2e497d90e5a008497f80e701ca0294020809505860fb49494cfd87820b4c67e872d0e56298453e95f315b133f637083c105a60bdc0208a6119fa2b6400f81cf2b8933f62e28cfd24fa48543ba8de314f9073e1c481cf24f9378e1a68e8c99fb1cac2b58cfc867f5e2c6f192ef158a1b0cbf798010cc22c2c5828b090f9e380c19f580185ee2c0438f80b52feb0e241658f550d12056c78657f1a5361db2bf7c6cb27fb211c33f8681202d4bbe68d90932041405e5818eeba0a20102752c82d1d4a209a6f1d78b0cc20bdc6f19017158a2c2c5758aff160a1f3c4448eeb149a292c527857b0af2278c6e48c57142a5d345848d1b10fa2c043ba9241195232bc40393830a2e34e2860c84925dd405e562867f0d022bac4239017071601041f9889d053a1042828c3f327f9405e340867f0cc2405c8608fb70082211c1f9889d053a105280bc2d3108e2bfc584955d008229841e083f300ea3884828889d147e057c14e8943202e105a6f1cde315895f661c585cb2429378e17b8d190cc25eec5858aff1612557419f916f016a28e42a082cb0e5a30546f1882cafab1cac60357bda5e202d2bddc67f0d025ed6020884707e654babd0c7cb15e54bbe39892eeaf3f43ac0be57978a1215c2bcac2c503864fd2bc5c143160d01de03b86270b2d3fd67fa88cb170241fc96dc0770b2d232e3c681af17c11f863f088ca8deb46a496d45f7820617da379c6f50de553bea77887c8bdb15dc2f64fd58f1a3f52687c6d71a1d5ac642196b0af071604c255441820e5102a05c37d2815583e01597f48bef17dcb074c5386b6314a050c885014144063559100ac0b5814189572987ce5f6223ac2e508e95c1e17897baa87f18dca1f4b858ec22e12a4ac02b2929391e1728e46806b0bdc01a41dd8d9e0772b72c6d52e515b0e33f96c2ad730f9cbea4b61a59e2d82ac4d5891fb15a362d6979eac53056cb14555b8d96556a512c2d314494dd62de9374a433190490c4d55858a3552b20c2d32e0d575e0ad9640a9631614a58538190964e02a4fc50f293d4f9e2c293e6a8ff)) (q (ReplayFast.packedGroup 6 0xdfc61798648c072c2458590c9128259822fcc0d704d25c0431d860f18ba36744538da30bf2180cbee8b09273620c45858a7d21922abcb3089ef147d09a662e88a704d20fa41f283e70cb215d496793d5273519665cc93cf240e1812134cb9918ba229c32c826927664ae43bd53b381ae0084734857510864b3c1da809127360dfca7e539b955e2a5c53e8b0505a22e2e8f38b028ef72e649e788450c0e1814b3f81ef05ca041407f83b1171600c4007877b23312e2e0178503171509a65cc82eb06e65f74134985518e2161c00781952add229e06b8d9d114e319a966c2d1276536c6535848b14cd229e06b86d516aa229c99b846f1b6213742b786bb0d6a4b340ba885b2ee600c2966c8a71b6213745aa977710863dcc7994db1a66e2e64b8b98750c11229e36a863b2e02423412496352735180e0e38db08ab75c04a6f42698b0e120c4218b9901ae5fd407f8603259a09a4ae1855b2e4d09a642188a704d20de49f457f590862e6406b860907764b3c125819500825014c2a852b0156032435d57dda79e5fa47335777a66e2e649e7800eaee71c2413e8704a7fb4ff455f40cb819604146d1929f001d032e01d803d01955d760e3831cae970e347b4570b81220c72b79ca352e955166a2c8aa6adc701d418756dd85860fb420855cd805a00ac3e355abadc621c2ab8c2f3020e4e7c02053c9951a2afc5978e15069e06b416893c8aaa3143c3e154ef8f9e373aa5bcaa5157a0b445528abd14de524e1a88dd89d830e24760542fa9de21faa12c2c1280f07a411753f788be41329e7c6d9279d4e7e9cf83b8a62320d4138530d95f22cb4573844f19394aae43a88732fba1dfcacf514b85e2452a66fccdf1b01494e014898108a9494625b84b50a0a15c2920c72707062f52706c3771c1945e630694250c0d3d9e25a843327ed3c1617583f7280d389eae68aa097bf2ad455b87771571139e286847686671b546ef98750c15035e42781b101ae211c1f596dd113e61f4c26889d160a19fcaae8b0924a24fc43fd901730ee0a747168aaf147e3724b3b8a7d0712104206bcaff15d6213c0d884e71602035c68c8b0906662a5c1728ecf06fe5ae418c8bdf16063d9c3bf83b9261a0244bec8ad897bf3b3cab88bdf1e0a003cbc081cb0f462dea199caff1616035c68c8b092aba139c58086c315d60ccc581934d0efe524ca17930d147e290451c866b0cd22b644d8894313fa3054bec97d50ea2222c5308aaf051a01d41a88d571c232d6494390d886672bfc58580d71a322c2440084e716021b0c575884f03625ddc55782d117be29f40d68333069e076c729892313da292c102925b30123c7c3f182b497bf3464165872d07125fd45ef8b99266e003c36e980d117320ec43240d789ce2c045858aff15d6213c0d88b052caa424c43e80d710fe49045818a970c862e2456c827b2aa22abc9e68a7d07123c1c779841907d24a42273c84f0362139c767837f037e071c45c871f27725ae441c8e1108ea619c08387b1001e118c3824e11838e06fc885984f0f3a0104a5b9821001d22e642781b109ce2f5c1bf82e506323b3c0e381bf1616346c5848aeb2aba2c143e788b916065bf423a8e2d012228fc9f0960691732f5c53e8b0b30e62d5455797f925560f3c53083551c21139e57f8d1b16122bacaae884f03622a5c27388010e92389cb7988b89b9f373c4455125a2f221d25becb7d1aad22e65578a7d03b60d3c58186cb269a0b4458595b3117227b44fa866b0cd2315c4bb88bf12a635e4793832b0f0a1e1c83a83db056a0812713c71f0daa442cc27879d2eba4494383804113720fa4bb944e795fe2c2c68d8b0907222c142738b030d961de49888e2d147e290451c8dc913fa30547e28dad2c760a34335866911b200e44c3897307be0b4450c94ab084e1c72273cb0b1a362c24c398b55155e389c79984e7079e29f41a78e109c4f1b545858b050f9e210c17882f3001e137c7138775211a381407f95aa89cf2d5436a8aff16163ccc27383cf07d20f9cb1d8041149613749678c571af21dd4929970a9ecf3d9cbc04cbd8d8632f2c06cd1905961cb41c497f517be54bca6f86070f460414c065777909e06c417583e51e661e84bbb884906e60d146038bff268e1cac00780a50b9d61f61f5887f0c8661ee78394eeb0f31374b38573390c60e2c2e756f38e3e346c165838918ba5fd441c883b2de65d44b99575d8e3e0b2cbae904b105d61de1b993bc96ab61dc5aa587581fe4232273c6d504a206e4c3a84e696ab4b3c5aa518587164612c3bc7a72eed61d6a2f908c9c4f137c7138f8d0ed561ce36a884907ca0bac1b9934722a20d0c773800eadbb211cb6e521d9362243c2ca82dd05b64872a5bc463296e5fe2708c1db160a58ec3e78a4d129e3724708832ab0db211c751557185ca1b74128986d2ae21fac0209871820a0ee2c10c2e51e766082c37c07d01460192c36c7ed049e55c2782d7811e092ede3e389eb176d6086083858905ca537c30684d7304124a63d88928b0d700b401587c2aedb1b5417281bf2ed961a601581c717a1619e01880ff08e961961728cd70632071c0488474b0c75fbc52552ab870a617a5aac6d50f4e135cba297ad1bbe4aac3fc8b550c1961861c18c84b0bf0b9466b8319038e021c0184ef18e4a3bc2c0ec7a73039615e38580970e0d) (q (ReplayFast.packedGroup 6 0x2a5c4f68c9519c142fe2c08737204a06742f985b50b5e4a4c430952aa0cb4e8422e85bf2e1a5492813cf11108e5064bda4f2b908e0fc41b990009e231a041fa90089d97541418c4e918b0e137ca0e4e898eea1c14b134e2b959e3f4455c4c778c1a18140938c769c0f381c4444e0384e609526f1c2490f461db26a3d0bf165d337e0838b99308a38aa662d39f288127be2278ad88d5f2a741688ab48287436c5924095812a035c33b8143108e42e219fc731071a4fca199c72d2e1107fe017863729bd025606b884f012a0ccc19f8a9706fe45640ff433381ae02542e286af242a5f64395856b06fe380c33a90832d3e0cca357c0d7012a1714aec86af05ca3b3c1bf96b92a02456420c83192f0205dc04883b88d5f035c6ce80950b8a2ffcaec839113de0fa41f38cc5008219d42af86b50d7a5a7cb80817710ce20e435787752c6a589a662c3e70b8a4564a2a8c9d87ce0fa4af74c6f8b8a57641898de2979b0a5c1d949ef81ae02542e295d9285e27bc6334bb39b6229ba357c01d0d5e5ee4ae446af9676327422086ae93df035c04a85c52bb21c941898863003a20f419986750cf24bec3558879882a0ecc14b8040866717143928863107a20e4aec968525b20ccc1d980ff08be26e40188b4b22fd20460a686bc8f870b943d8cb4b0f851dee16886b183b6373a23bc879273d10ee1798cc486671c249e0904c84d3076ca77409581ae213c1348095067e2a5c5e681fe812b035c134809505ca3b3c1bf831906660f9421d8477003e02441dc97810e5a2eca23bc3130ef61cb4010443b86fe0ccc1f283e91d9e4ee44f781bf038e20ec048970108ea182cb51984e86672d9c20981770121025613480d70c9e0e4404a83e907ca0f9c19981cf261a0104b658aeb08761fac8978e91019510ee58590270d610cce06b871f0082158c33a80cb0a6e10ec7a987b30f7e5c040ba88128197158c33a882d0592102cb8086ba812b09a406b864f019600fc01d80950666073c58487b115d611dc3e487ed16161ac67448b0128d2277c5f295b288ef09a4065833301ae073c01f803b012a193c3d88aeb1612121416186b108ee2c2c58187d910223b2c0e98233055520467448b031602337ca3447b190920dcc6388da301551ac6161882d20221acc35586b110c610ccb5f43338586035c38f8333054640441d98175107a1efc7888862819709a406b864f0722032c3e48d47039e1ec498696cb18de01042b185370fd63cac4088819012e5c8c20a817500622c0c8aa823315d62c2c765d0211d9627ec8328750a2ab487cac050658efe2c02795c26901ae193c0658d47039e1ec4b658c6f00821fac81085370ac60e4498687c908763d4c3ba8b031e5627ec3a882330766210c41e8605287e218a795caeb16163b2e96b8e89a0ca2a4a6a3c0d70e921c7c189801f176645543ff85630cea14dc21d8f5311733bfc3df443b85925c0435d8605081a22e2065c26901ae193c19981cf004210ec3d880cb2042351cb658da3015a3b2c0208e910eea421c79583b305e2003c8cc9309152e11e457593c920ca2c0458187d91d1141965558ae115be4f3453c4e918ac6132c04b970130061aec241817525ea00c26a3d6050cf2229a065d0651e66210442196cb2a5e032c02047b190920bac1b9901b18e20d0c9f494028877035c199864f0626301cb658da3087602b476580410ac620b441282c92e021f14c0184cf240d10eeb6580cb0082158c8978824839f1cb40e79709003d0cce06b87490e3e0c4c00f8bb322aa10ec2b487b1104e0ccc16497f28f631ecc3df88212e0205d407f9293025d0cce38f8e9106661c1a21dc82d104a0b243d887bf2e0205d407f812f0d7610ec04986752ae12ece1c48d4724f92dc641e824f076511de127906508ee2ecc5b88107248111de3d08f3108ee03fcab39240a5af278ca348b00a4833b644e7800e9e573cac5dd800d0082481e2419308a25f583c7984c6f807a032c3ff44339732092c1209804866710cc237426981ae213c134833f028619d433c8a9724de0ccc0ff4b5595962b54567848b15a50cce06b884f067e2a5c1bf81430cf219d43308d1b13de007c9208333161643245848b55055a29242084b5596162c14581877918dd29261e786a596aa2242199c6d506661a9414d9633083205d484646a58daa104c2088175053a0a5c846876c866710143fe8a49082109a606b82690cea19e419986a52e02010432cc2bb20210cce43f8c6701ae09a433a86790cb2198419996cb07ce2c2c864962b1cd32c1463c8b55ac0e29324f7c313071605dc2e492ff0e4e0082453c38b02ee4b5a199cb5506660b94767837f17ae5ae40e39501063200c42fec12908310cce134833316aa035c33c8675107a531c799433381ae1b5413486750cf2196462e80210ef60ccc2fe84df0bff4b8c42243338daa19d498983332f5a024c2ff908d02ea04ba3bdc38b29ad19665ff83e506e61aa420b985505320102301c6d5049242343b8426981ae09a46ce8c6684d3229c06b8d9d04d221243bd86372e0244bc0108e690cb2183c30189eea25f0e2439382c503860c4c5c3c01f046127be41e88391e0e2d2c1d982731372104442e87068ef720ec41c86070c0a03fcb5185f910b644ba2fcd773170e1c12134c8a701ae3674134860f0bf2180e1e786028cb3) (ReplayFast.packedGroup 6 0x3dee5578b09152e0d4c7bd5241ac4e487e4288d0d9452315c37cc871161103660cb86f9044a03642c080610c0e181490f8d072ada4904b468e8b2e7634342d884070596102c2ea802101bd49062c080610c0e065cb9291c1a382160430388a10fde111c90285af263a44f290fc6f90b020184af8860695cb1b640de87068df303642c080610c0e18140cb9091243e2b94b46919b291233dc2d8956d0baa1be4ab195e306fa0084ada80de95cb01842c086050c0e0364848921f01b612ec0cb972515ca521caa180f90bf220e4c1388a295cb2b14b13885115ca28a49578c5727522c2290fc3eb173203fc0829199001e0bc402084cf2e4d036603085810c0a00fc745803b290e01842c08605007e3a2c0cb97250c0e337c1f9803b240a16bc89e80d901aa481cc018c55001d42de045831e9d6b212c5d8406180c219dc340867f032e39f611280410fe20b0c7524d8781fe4e7ca504c5585e201041258805ac360eca030c1970cee19fc24286611d6a018430794a70c7e17cc8128b0718aa4b5c6c38839107a212c5578e7d2d1a5d7454b88052d9139f6bb9873b10a2316473e4d87960e16046c38687038e39266f7800e9b0f22dcb644c5580c217d4a53867f18aa586c39e4c558cfe121475a80610be64094340921f008101860cb86770b0242dc9868b0718aa5a34aa785b10baa0184a0586f9958a2c147249240867b1f2c58142bb87023212030c1971d6a160485b8c552d1a553c074846d08ca06749868b070d0219fc6c3806101fa016c020884500621bec37c83f3063a0aec19e827ea4832144584960314510cf65628233053e0d2cb4e833d1c935d3c5844d879f32003cc3586d91b0d31560cb86770b0248142d785d501aa036462a88970825315685b85811d6a4814ac3867f18aa003436c84e3108a140c7244c559d6a48140cb86770b0216bc2ea807f0112548485b9587001e528436b88450bf2490439d840118a94c3668d8eb4a16f3ad433f90b7211e1194236954f262603fc018800f037a586c36c9706a16f065c33b8581216e225cc2150b79d6a52842c093cf032e19dc33f848507fa48142c085af0baa01fc00792b926193ad633b8661032e42dc0cb9693269e065c33b85812e4a4244b138eb510a22b145148c572fc22c229a7c1970cee19849a790b78c1e18fc85b534f832e575c33b96930b02610a98ec0d908254c362c0843f0c02134c1db82412c9e00c2984cb2d154a43fc5455305820645e2107c2c5081e083c13f4eb796762cd49768b2c95cb589c982885115ca2c8459c8b3f15a22a8c2a783c11d6d4c165148a2f13f22854ac5874f0d8a2ca456f8d8316354bf6541835715691bf65958b3f15122b4455d86fd15454bd6ad78ac8a16f589c97a8ae516422ce485b8b3ea5eb21445148c5710e24b5e59d8b2317962b9a92ec7772789490600584652e4a0bd28cac0852329487e1fe97bf001d481e15d840ea3eb4c742d74e6382da398a3bfcb3316561dfc59f519585ca4d3c13a83b8a2ff0d445124a058b02002c1798107140a02bc5cc91558b520192897d06d24a143c62c085af0b66285c03f86db001d42fe9f4834aa0cb16048ca50278b865d2a775c5811dd53c464f18c7e9dd719fc3f984dd2aae183436d95dc98c73bac910858118c6010436d867f0fe6555a775c03d2da1318e9108a05001e01040838c629c731f2c75b4e138daa3db26dec24305720aaa6ddc07f0b652d262e1858125fa022c1c2955f0b860e145a4809710d12e7e2c085f5142e16a442086db2dc113668cd876f23364c143b9443d8b8643c219ac5810b6a561c047843d173d065e42381970cfe42e468390091136036c1e787c90fe6313c1a683892afd065e26c8335108242440cb90271e224e84423804107e64144897889d297236f43e493f1053a10ec5fb94271b752fde3928bf69b772c245628dbb17e62c1454b83c11c722aac5708e132f3138e6b2f88731d6e28fc2a78dc92d2d36ee71c9293190305e420a44d99e22211c2c084d90cfe42e477544d989b20cd48488197204e3c449d0884722aa01041f9912f113a00743e4829d265a36ec00786d9190216fc92893711c71320639b8c809b770cd442393a11e22409c26c915500820fcc44f932d113a0a743e48197225e42442c086d720ca42fc640cbf31b7513666408334832f18d42dd8677032e47d492e43359e22211c2c0884509b200241788335008219fc775c89b0a6e507219ac8471e2213647758581108a0bc4848819105ce0bb4004902727420fcc0cb889d225e1f2414e90db1c72218c2df8dbb0e0e1c24c35973b0b4e0cd286dd293011d3bae82880410cfe4ffa26cc8470b02211478884d900c23bac86d867f2136226c31e946aa1b716044238f1109b221140308eeb212201648a88e9f0016409c9d0804122f20fcc33b889d225e1f2414e8e3910c616fc6dd904d0b4e553a71cc5811c7206743de80969c7316d42d992911c713bae828804118c719fc63144d99e22211c2c08eeb0cfe003c26c90b928393bae4238f112742455477590daa2ab3c444238d0707e20dcc44e8f852ef1436e78890db008244be1f9962aa1b7211c2c08845204e3c449d0804107e6003c0cb889f113a1f2414e9065090a42fc5f982f530fa36ec232904c9b772c248108b012c4e29f454b90db19c236ecac750db9baa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xe943f48e7d113620e42b989090f3a5dc22b9cde303990f8e36a9771211a1c0c07e94f119850e961d280610022036431a9337188216041f180db0ae60e6408187a915ca003a2b9c0610b02036431a8b692c8e03642c080110c6a181462083a500c22da426b856f266e1b54bb8976521190f8e00880d900c218d42c08b6918824884aef43a58b02018406c863516d2004430284d70ade0e9401d9852874b004406c85810c6a0e9446a806081b30044030819701b21fa411283e318ee15cc36a879d221632ccc348f3f2a365dc4b1f4c778b0200f473e8641294e18f479890b50ada20a4139827916f639224b6d0b50b0200fc26e8c77001e1dbc0c4808525360c721f1c06101b21fa40cb822507c625b400885810ae600f470f88a3107239f432094a70c7a3cc42b68e1b0ed939f699b86050c0e135c07c8f312e69387e03080d90fd2065c11283e312da0fd42b9496d8daa1e74885904b0e0e1db4414929b058226e22b9c06101b216042b980d907c6065c112806100221fa448486410c7a3cc42b688249213160446ad3372e36521a2b9d6c3107250621f1c19700c200440e6802f255d0f460e390a281b30f8c0cb80610022242406d80d90ae625b40208e1f02622b6446a86d507a21104bc1870887a32abc5828851145e264c5138b6f142a28a462b8ac515fe153c8d7849308fa3a3c3e983d1100e60fc3ba8dfe9c3f00440308581109633dc171914d1f0e584c007876319eb040c30648d5960a21445178a151452315c5628aff0a9e46bc5808789100e463c46a4c638daa5dca4b6c19700c200441f1890901b62c242c0863f1dba4cdcb8d972492130f8c0308011039a00bc70f48c58fe613744ec8eea8ce716048cb43e3874a424400880db01b201842c088850ae62314020813110a228a462b8961161219cc5718add15262b048d783c1275238844b687750f12183c56f86070daa1c1c07481a12c2a5904623828d07c519ce09887c901b6175c5628aff160a21445148c57235a28c44ed8a2f142a32642a791a9100e46bc3c4878f13922e044848b010daa28542a788070eea33d4383847d03422a5c3398be90d3a0d7c0b248c5874a15cc848801101b2018402083f5114620e458488511452315c2c08ac5152e1cce9d48e210eea183c3b593370c0e135cb9a4573802201842c08b6909ba31dc31e8572874b01840bdc3eb1db2318a06cc01100c248843fa83a507e6228c41c80d90c1e529cba4877510a228a462b803b02f61be206cc01100c21fd41f988a31072488401d803f0b024cdc3028607290e135c06c97708d233a3c8d743a5a12221445148c5716122c1400880610fea0fcc451883924420e9430794a72e921ea451a8ac4874b01843fa9221007600fc0088581266e181430384d72ee21dd4bf1417b8b0218fc399933722565c6a008c197160e065c33b86810cfe39f4340867f0082004456c40d9a54e4234381808d2ed500463308677032e0a04030922121222c243fa80d910a228a462b8581158a0044b92860f294e17cc43882430eea1dba008cb0910a228bc4c98a3113b6289c5b78a2912c2315c39f8441146e2bfc5828691235a153c8d491af0d3a124c24b8b811256057c23d847d002223145ac9161026e04cc5308015074a022c1be81f5047a037cc1f817b16d50366340867f008201843fa86771e924244340867f0bae21445148c5712c22c2406c8ae315ba2a4c56091af235a0f041698e21275223f430787750f12362cb9c8adf001e1b54021876d0466532a06cc6610cee01847a4909105022c244288a2918ae1fd456291f501b2183cb7296f2a3eb2144517899316122b1451889db1452258462b844115fe2c1454b8691235a153c8d4869d09262e0423e8b59026e04ccb0a40d98cee065c0308f4910a242445848ac51452315c3fa867f090a1a044e78a9727521dd4b9c80d89e931a0433f94789a67466c238876f0a0a34ca70dc2731051036606c800e9a670a5c41440d98b0247d490240cb86d60d12030c197160e03642c080610c6a181462081971a66089450395f101961fbca44844730a6521c40d86ad87ea1052065c5810c6a181435688a101963a2a4e6c5bd139934ce06c80611a0e160431a860521223104346858d0bae43bc69996631c36521cb9d94891d16226c295912108121aea70dcb09158a2abc70d8b31153e21441a983c1188e461c514826d0f1e315c64c97892d91386e5848ac510a228a462b8c992d922a5c1a983c1188e461c78d826d0f0a2712699c5810c6a18141f591a5114214dc3fd8433076503660cb80d9160d3436699883d140e0fac45087ef2c2d1f0e1628f4881b3386c06c863d0c7e1f0c03080db294e183c2c092d7140e0b24692877504fa37bc98687ef00820fd4208834d1a1a2152986c82d1d4a491c295941ca5af2c2469f87752c4e071c6f792b90e0d409616381c1046136ce2a08db29c37036431f87c300c2036c31e94a70c1e40941648b091c363492812c0d90c7e1f0c7bdc60f2da51f0e0cb80d90c7e18f4a5380610bae0fac9578f7b0f860b9477083b30b5a09d49d2873b10a21c34514902116022c248fc8b029ef7065c03080d9294e18f4957863f07d6368c3078b091ef6212c67b82eb1a4e25d4a4587fb048a17ec29d800f204a6172957c3eb044a0b24450889f0fde20f42b68b4b105d) (ReplayFast.packedGroup 6 0x18cca538a05107a1074b0d83b304820102502c58100b6337c179801108d618cc43c94a70c1e4f3c00786d72ee61ca45ab8fda900b016c179801108d618cca538641032e170450282f119b22f143ba8839107a32ec385872913722012502c0110b82002450242f1807e0044235858125722d84bb981bd048a0bc439495a699b3004402d82f308d618cc9d58878978b3a1caa187fb27f64ae40bc97730e520e3c90348798c7e529c008846b0b022cd459d86cb0f9621e45458c6b157a2ef642582eb07f63ad44228b999b465fa243cc1c30e525dcc38686d90dae09dc5de42f380b6004424481970b0216342eb82f316662ce45908b2b0d8a1ddc8488b3f0f9659f450888070a8e1be430786050c0e2e6425d80ff178e27ec4f193771db91be63628e2d1a8629044fe843b178d18ce2c08607173203fc76e441d87fe5382179c2f30c7e183c20e844119b1107617994a700b61604319841d109633dc17583fb3036550c42280ab2916349c1a59321048a07b220ec63305e618fcb13860f002212242c68d3f2c4e2cd459d8b23165a2a9453787cb2dde35447d592b1145e151c2a68ba32ffe1074229915f12f518ce00885810b8216cc37c801100b60bcc31f85c10c660bcc31f98508c674084b139309003618cc67b87fb0a765442319cb3b166a1f2c55296270c662af42a083531f551be602d83fd0df2212c67b82eb054e560a37cc01105e6183c320863d0c7e170401f85712042589c3de863319ca278c64488532b4a1be43764633954a2af4319835318051be60d08f608c674084b1393091b725ffa19ac74f178a594a179c58100b6181c07f8b9900223b74b3f84ff048a512a02dc197160e004402d846b05e6183ca53863f066a071c3198def257118ce0e3870b0eea487a19ac33505e618fc7bd433585e617d4a53801100b611ac1f583b72fd609d413b88410e150bce008805b08d616049028d1b05e6561c25d8b0310a228a44fc8b091c322c12179c05b0b020bcc3408011221a1704235946702f219fc17283eb10f10bce02d801108d648140338581221a170433f913d0c1612ec37c94a105e60cd402c80551b0e2a7c59a8acd14d20b4c1e0835f0c65361e1f98d871096460c1a590db03a621545178ba3073e2a845678e6b1e85361e6c38e1b1cd72cec55083c1159d386e4288a2913f23e6c5e9c77916110cd62c0846b240a44342e0913d0c163b7470d8335005661ac2718cbb0e16003439481c885e7016c2c0801108d6481488685c1227a182ca5086f9232e065c1fe8bd305e64e7a6c3cd87153e39ac55b4d879b0e2a8455c8e6badde5fb26c3ccf918ae32647758f152dde4d6c55e4bd388d646e414b824b048248142c0910d0b8244f476e800f025225d42078d0f0e520e3a37ccd1b00b513d644083490f8239ac6c3405b832e2c1c340867f00b6010221dcd1317a647da02dc01100b6424444986810cfe160421d84f50882117484786f90c1637ae3078cd999b233e237ccdeb001e0b9c422819318aa330a27ad0912c4e21445148c5709ea183c37c44f58876065c008805b0d02519c28c8179053a22642c092053022561ca0691971c3e0dec20b443b80b60a8c00888990f9210ec84884890b1a175c27a85f5076d10ee02d82a30022424444c87c9091216342eb8eb7087613d275bc05b002242443e486810cfe12242c685d71d6e11740078c5509e93ade02d801121221f24244858d0bae47d427ad02124822144b218a29145e13d45d18713083a114c4bd89971d6e14748fb4eb793f2315cb13874f2e823ada8fac05b0546004444c91b98b0216bc90285c1227a0eda66cd627192a315c438961080b7016c17ac63f0c1e490202dc6810cfe010400882f519b20ba4ae9808520421104233954f01fa016c0188d87196a589c4288a29145e32545d186eb164e2ca4b3d87cb2d05361ea51888099b3361c848962700220bd466c845d2d1a003c173831d204206846d08b0099b3065c2c0801105ea58346c38681240a519cac38179281a0fcc8cb8e1f06f633628cbc4351f4513be27a84ef0d2d436e1a68fd907e60d1217acd8705ea436c22090911ded436e00880430016002433f84890b024814ac3805909c6139484890210dbe4f942c6969d2c4e2144b218a2918ae25dc210845312f625fc86d96c92ca64bd431588cd07860f1c54850dba3722cb4a948aa485eb361c17a84412a9e3e641a488811def4084b2142f58cfe004470d85711b0e065c2c085af240a1704ac383351f0a138c21a800d1c3e0bd44228897057e436a17ad18305e9387e39a92d29c3700b42338edc9b0f1a0433f80410d0219fc1fe8d8705ca386c62a83b30482619a70dc01105ca387cb138e1b07fa175c233902110a228a45b38601076614441198541160627e477b91f90ea21f2c5944ef796762cb43e5925c9b0f0ff46c381071719361e008867f0d023154007845d2042387cb1383fd091216049028edd00ce04a407f8d8710a2182c1db82cf145212ec1198297192a27e4207834d0eaa2c745938b3524762a7c64c8633061a09ac77b4eeb953e2a8478a8aa49dbb16042d792a32409387e43e8e1b90fe1ef263bc7cb073e2024132945092131c1c41488d5852e4a6a1d2c3f30fea228206cd08d2e9101863c491da8023065c583801100c2160406c863518822da499b860509ae)) (q (ReplayFast.packedGroup 6 0x2d8463185711a5e1f2446084af0b520862460c4791a7e2ce45958b3f0f121b0c4604d3f90a228bc5d18d3e8433318c4e784b31c3e003c0e086dd05ce091c18d8219033d34fe7f587129a5f529cc14800f090e0b9c0dd8d63095d1d7602d92210eb918ce425915080c3016c31981970b02010405796b12dee019441c80e911460f3cbaa8b3915462b445958061167d2f162e08dba8a2f016c02c82b9294e145c06d8c631789337e425914c99b32ca45658a3516592f160cb82b90c1e18fc28b9755160d2ef641e83f511452e7ec078b088a2f016c02c82b90a2e18ca5b0c03d09ba507237ec6fd167128165658b2d07825d6a3aec05b0c672314c0c451780b618f4a5380110b0200fc01d92210fea15c406d8cf72dca145c319800b0df220e441e89bb015e121c2fd9155095d1be61f988a28c67016c01f803b2442145c12187f50022065c748800f2e72121c13d8e1f07e65f4228bc0db002216042e085b3095e01fc74884868573016402d8581266e181430384d70572519cae980310212003c27ac6dd05ce06ec12393a52b4d042601d922102110ae6319805980b613d402c85f30572529c32086d52dca423485187f525750ae602c82b9032e19fc02c863d0ae2529c340805b00224a44a5087f50486285c420932d1c3e06447d28517095e0fccaf645178fea2e7c36e8a168573016c00885c129421fd450b86dd21e1016627a805b0022160402c960d28ce574c902958709be135ca06919700620f44340867f00b600440cb8e1f0082003c12186dd05ce4da20c8c1e927010366016802b14421f1c26f975680b3528427a8581240a561c02d84d709be00440cb80591072212c44b81910572020c06c8030857348142c085af0b823b740078129041e0e3c209420f8e524fba0c8c059112e016c3fa84f50b024814ac39197281a137c00885af0b820854340867f032e387c28b8083057e546202cc05b0fea13d42c092052b0e137c03380110b5e17040cb82150d0219fc10786d5108a016476e800f2e723ad40c887750e121ca437c9589152e2c248c38ac4841f016c3fa84f50b024814ac39197281a135c26f80110b5e17040cb82150d0219fc70f8517010601647db8031108a090c3ae82b907e6083c1554879adde515c52b45178b0216bc2e09205227a3b7428b800e8df32a8c5688b3f157645fc536451780562edcb9c44f59e92016a10acdd700b700442c0805b0c6a19dc2dc8605042a3a2c17ac55f0d69085602d96fb0021016e00881970b02016c10a82f510f22ccc59c8517088211ac2338b2b204213d43bb8b3f0f96350c7ca860f13be41ec3024517832e085443c8b3316422ce417a805b002212242c685d70f96145c4258b61140a2cac307863f0eee2cfc37c85470315145e0cb887916722ccc3e5821500b6004417a8519091216042c685d71576424459f8bbd2c4e2cacb3e89ed1422376cb3b88071012145c54482ad0df20dec3078607304e274243cc01110f211ac02d821505ea119c27a84411bd64084b1385810c0a12ec4288a29192a27e4a1444f5ad1a160431f86070c0a433c27a487985ea085402d8879177b519c2c080db16c220e42fc9773294e18125b0c0db0b021a1c50294a7038e5dcc36b8e48940b16043038439290d21e6848962710f2183c90f4879832e085400882f50a32016c2c086050c0e574ca439205281a00f421c883d10f2506c70f487986f6616418b81b727a50bd610a8011032e0bd4220846b10f22ccc59c8b2b0d8a1ddc848905f2a5921e610a909100220bd423584411ded0bd60cb8b0700b6004417a82410c7a529c10a80db2ee61b642c086d7108220e443c8cf71b1a3d5c1f8834b2642492a43cc05b00220bd412094a7042a036cbb986d90b021b5c00788410c7e21e4306880522f25034257803d0b8216a4b2c48798c1e015c2d985c11d9a28140e1870d04f634bc43c4a059fb221e6b6a88548f7b070c11442f5842a004424481970b1a175c3de860f0c7e589c17a8b3316722cac5518b3f15a254b41e08a4113fa1f2c7cd8e390a2a1be217ac2f50f792016299843522f11ef602d86338482004221cd54302a6228a178c3871ec909062c097b30ce5085612082152cce10e417294a7083a17c417880408873016c10a8241002211acb3382e50b0218143039205020a10e401785f105e251da21ccb450a06601c122c1bf25a10856120805b0022085422e8245294e16b4b8a424585ca1604b3f824509fd08561208215294e18cc21c8107232918ce1728245848a47a221cc24105ca0854a5385f1083a065c02d80110a3201045b0800f107210e474385312fca387a2f8c3fd23a1085684887bd032e016c12080110a320b942c086050c0e574ca0681050be200bc2199199001e3634271824503763a1c2998cd704fe20e470f82152ea510ce219922c8be3160430381050c0a48145a284cf18aa601a179c839113d090602d8011032e1604179846b0c66183ca53863f100a09045998b39167e2aec3bc8e2d0d961f2c51f8a411b9227f4b3b874f151212ec394860d0be25dca402c5811779090602d82f3002211ac31994a70b0220142d9824105e2041c03f860d281a14cc25784b10e520072120c01105e611ac2c088050b66019c02d863310f2337c12087751b86440c1a982d125721c2c0d08c368483016c179801108d6) (ReplayFast.packedGroup 6 0x1fbc41e841d0081032602c8a07010b037402c867f0d02021402087f10b02036432094a70bea16b415e83f3113a20f420a841100ca03247db40d980b219fc34080850082004406e84672a9e03f401882bd01b2423c3f896eb0942129441640dd80b219fc3408085008200442c080dd0c82529c15e83f3082a2f147db40dd80b219fc340808500821fc400581970b02036416182251e1e138c06640d980160164008931309c6159c2819718810b1a0433f80410022036422e80850d0219fc00782e718aa5a3406e94a703760c7206ec67f0d02004422e800f18aa423c23580591a6a553c7cc96eb210e1284b8c40d98d0219fc020808528ce1a04008851902f2016416183f30829028e14f83b2810b1a0433f80410022021422e846b032e016469a87f1001e028c30794a70bea0af411f80d901ba0fcc8db82252042209c3ba810315462b445958b3f15764c1c54441039fb62d5c98440dd87fa1cf206cc40103d60aaa051c0590fe20214847801108ce11ac69a819705860fcc112882d113a209c250883d0f8a2d2cb754085a94201642c080850c82529c15e83f3082210547db80dd01a616ca047c37500365092042c05900223b7490282c307e64a4a030c2c12b6d016e1f591a51e65016602c8677002231042dc805b00ae27da02dc05b00b219dc6208011236642442c0863516d24cdc030804100b219dc31a80110b7231040a486b880c300ec3fa8109001e1b7406c405980b600442c0805908d6119c0308085011e0ba46eb817b01b6028c0da8215007a040c303986f0b4e44bc460801c842b01047b187f312da529a0dac01100b211ac2338061011e016c0428dd701461fd410c88390df1028e10a87c6811f004402c808500c2119c22e805b0b02023c051800f09ea2812051c05900c20214047805b036a0102047c05b002211742339091036a11ac2c0803b24421fd4007973905ce1f1c13e8cc3063a16b4303408580c2004402c846700b6160433f8681011e0ba404280410fea5bd405194b11f4a019430080fd00623f3c10ac27d1bdd028ea5385f329463f3a047d4a100b6004402c845d08ce018484986810cfe11ac2c087f5001e5ce436e8f890eba1f1c13d80d9112e58346404061842a023c02d85810486018467b86330fe61d8c67a804080c3090c0cb8059042a1104008846b2122016c047817b0572160403087f305de0102030c2432122004402c846b042a023c02d80a3094e3d8c3078641294e16b403044a7832e0164220801108d6085402d808f02f60ae42c082ef8206181c3079754814700442339219296200c4a27801108ce11ac02d96f7144201042fd80a3177a4f9a121c19700b21104008846b2122085402d808f02f60ae423387f50df220e410c877525422c0210cc5f72e9258fa10ac05b0cfe023c34080412442004402c846b0882065c10a82b904320bbc31981910d822c0495093290a2e55ec0d687891541086602c8441002211ac02d867f011e1a040209221042a065c12182b90cc21fd400483f316024a8410c8775294e17ccbaf4219888221445148c950b02175c95086c31bba0864b778aa10f122a9210cc44108d64a84361932904da06844288a2f174628a410c8a3113b6326414084890b1a2a5c0d68517057e129c0e9975516121c5438c84f91e3627143c485250aa629aa253c46708ba36f411595fd094d145e5458789150d08665678ad304322b2a121c19700220164235821500b619fc047868100821fd4910846708824864a5880310bea17cc50b82432ebe1b04420877504f64f9c15c8099014a5a741f982ab03a6145c6a995a48a2f214c5148a27192a2dbc375832f1569023e02d8517011e06d62c088c516c1023e0cb801100b211ac28b846708ba110402d8581212234bcb9f800f19be281401582b90dfa023c0da46fd8b02016c008805908ba34bc0078cdf21225cfc28b81970df90ae659c8b2b167e1e2415c41b588ce281406d846b088216044288a29145e325462b8c9917461ccc3e48d3f03a62c245cf8cd90c1e06d4253c4a70b6133667e094212f523dda0dac1b519b134fe92d8b0099b30b141154a059d7e58fa37ec0db08d6119c22085810b824864897803100361bf47ed8a29145e325462b8ba30e661f245028067272e183c66c86c32f461bbc0d6957d2af628d45434a059fb628a464c969d1a7e281454e4d3f9fb628bc5d18a29192a3f64b4e86c32f461bbc4e3957d078255ea399c6dd216a1dd491d8a9d15961ccc5964d2f9a5e42440cb801100b211ac28b846708ba016c2c0800f0dba010466f8d910fea1be406c876d107a00c40bc827b04fa067cbb48ca1071e103a697c01100b2119c90c80310b82065c23590910a2e1174220805b0b025c4406d912f001e006c36e804119be1bf4ba48fdb1fb21dd45148c9524762a74565918716591d76340867f0dba01043fa8a168a2f065c02d805908820044235845d042a3d24340867f0b0252843fa800f2e72337c3ba82b910a228a464a923b153a2b2c59695a5230d0ae65518ad116562cfcba1923a84331e24950405980b600440cb80590572529c31e85170a32086400582e9010a1d7406d8c632946230469787f312d934be2b884871c3d230604282e92cf51d762c09221118a510210cc0110a2e146402d8059057218fc31e94a70c1e065c2c0875d01b6))) (q (q (ReplayFast.packedGroup 6 0x52fc28a8c6b14fa0dec219803d019619dc33f889b23e60864890443390da183cb80985d058a10cc3de467f8a6214dc01e80cb0cee56ecb6086ba87c72c0c28b80cb0486010455786cb07ea43bc0b792470f920f8c33f8a7d1806375233fc041019605bc1fa85f38596105228cca291aa10f8e557841d06ae335453e4243819619dc68342259606145c27185f3019619dc28c822507d6469444f88a110761f2429b82430c0a5c045a583b304ea0f8a28cc5170a320102112c0cb0cee0894319c56328321fbc412882d107609ecb8086bb0c0a181c09198468bef1e143c388cc8be7032c33b87790be60fac8d2889f114220ec3e485370c0a183c7168a41076627f499945f590960fec44f45f390021feca9945f18f1e47f22a9c7cb1f5514661ff810525b2613228bcb07019619dc28b8a071609145e58180cb0cee138c1f9889f107633e43bc80cb0cee315c4fc8e2d2ffa3e6a28accf918ae3de478a44e39612367406543e39072615a065c011012a032a0bdcf47233904ce082917881bb2be457a8e5515e1036617283188197004406e81b101960364099817b01ba1fcc084c89b09ba20e441d96f70ee62d8400482528197004408480dd01b205ec1f184e310960fc4584804110a228a462b974d2e060d9c06589dc89eb03cc0bf83a689c703641f186d50022042406e817b0266036c5758aff2aba2c245628041155e0fd416c91fb1b7e2a5c58288511452289c6148c5716de21d443891af0eea1c146ff8707088229f4c1f81a10b2a076c1ca883111ba41ca223d1a9116a1bd21f1c17b2c6e004406c8109026636fcaae8b0905832c0472a8b04857b1f4c15e4109a126036206ec0d90266004406e97110fe613744ec92cf2cd6183481d80ff020e00c400786db2ae9037609983e281b32c1c0998d0700220b040bd813301b2036c5758aff16122abc5818ac501ba0b648fd8a970212111c53e8357126221541e78a2f11422e8c3e495b282132c040848850898f4fd4253c18d03e5111e165837b183e10ce61781f281b30b040bd813300220fac06c80dc883b2abc1a98a96880303cc1d342c18582346458242c1802204cc1f181b11a364084683817b100243bc4288a29145e325464c8a15174601042898aeb155e2c0c5809593158a0b049bf8353215e48f45ba43e387d6227c43e883d16963452177c27504a90b066ed88011602564c3bb937f2252112463b847f1312246a15ec1e124b5032e17180a701950ae63be82b110110a0622789ae836b2bbc5b18b1a82f7004404a8b070266281c09982810fea320c00881b502f600ec01f86f901b620e441d883d15d62bfcaae8b09158a2abc582885123f628a454b8e5518ae2c044388f3f0eea5ce4ba48705057215141fc803107c602bcb244281826600440da8a0701b906d609981b521260a0215cc03b1d22003a140c17b02662b146838b0300222bac4288a2f174628a44fc8c950d9652fc2eb8aaf05b23b7c91e89770af222b44cd8d1b160a52fc5808d4124ba1454263417b8266281c0bd922100220372121c243165103765818b0510a2316406e4243acfa33e211fcac9163a4f6c5594219acc6181a10acbd1038600c20bdc13307fa227c41e817a836b1fc4112959d0536345c4134197a81a54d20bdc4330be22e22099c6810cfe01040088095032e1fd46b28197244200440d8909307e61fd4140866115fe2b14aae8b09155e04cc0bd8b0482670b644288e55145228c46448b0118ae25844ed8e750daa21c48d486970d321dd47e3876d07a604cc11983a8832f004404a8b0707e6198457f81970fe205ee1618225105a10442a0834d02f621520cbc01115d62c0c57f82810bae2c14a5f8851145228bc64a8c5713f228545d180dd073e346c58095930eee4dfc92e844910124cc40fb825f0a8e106c263417b9462276c827869c82133164bfb40ddaaba38b45844085963a2c6c54d8e3d150101665118af48023004402c80850cee422a042c059010a1fa40cb822501ba1904a538f31020503762c0808516d2042406e80590fd239f4020410981ba281c02c40dd832e0164112808501ba5282081c2c9104d037602c801127a21fa42c082c307e6037441686412526481425085b081bb3cc401882bd104d034e07e8fe6819310540698410810b016469a8011032e16041128085140e0324235845d08ce03740bd86050c1a529c1648d090206111c5ee84148193021402c8d07140e03240cb8011044a34d42c08519036a183ca5382c91a12085408480410f920fd444f8415082220e40af8149069a0decbb9860d003a201425985412cd22ccc5908b2b167e1a7cb3e89d4842b0b941f5841d252210520dac08500b20044064851928ce065c11285810c0a181c76681b5304e1e5c2b38503222a20bc25982cb003906d6008851900b2281c1f5810519aa228420a9199003a1fbc40d9264819302140cb801100b2089469a8581019211ac2338a0701ba05ec302860f294e0b2468480412d9e06d20bdd4891d161584684882505921f1206ecd0d00b10326042819700b2089469a80c901ba04243f7817b0c1e529c164804107ea08940dacb07161221445148a3118ae276c438971f0eea20bc93c841482f701642c091c10c0d042602c8011248e521ca5382c91a120102081d30500810376064808500b20fac06cc8a1113e) (ReplayFast.packedGroup 6 0x225221ac22f27e20cfc2b388290a1a12ca19fc89503cb004463341978192172c0cb81e511820104178c01b070e22d20f2c0c90b82171c2e58a0500360e1c0f280c90b82171c2e580c705e22254b978bd485e30e1c00d902505e200c20cbc01b070e079406485c10b8e172c06a8219100a065c44a872f05e1065e2e3827f0b82172c00d88c105e2065c00792cf08b6181428384b285e3006c2b384b308b6003a064c0c7070e006c0718d051446022c064868505e210d406b88c1067d10d6258833fa5f612d49288505204a00c2178c0c700360e1c071807d067e0bc40b6868503ca03240458a231a0a003c21b843516ae1d74258c73109611d7606382f100360e1c071807d1a0a288c04580c9067e1a140b681e5001e10dc21a8b570082460c97d816b17aa070401885670eba0b025abc0d711821814a0792fa8d0b0cfc064801b070e031c071807d0116019c5118d0516ae004406b88c10d0a2d8416280310ab2133c25c84410a1611a4302965119f64bba5b0c0c7003634141c380e30116035c460807d144608bc9fa818d001e07140e092cf09023d9caa3803096af3bcc06480c700360e1c071807d01163414258868505821bf65ea82e305751a161c3801b0596158411793f5096e0634240800e89631ca439782c0867f032406382f102be006c1c380e30116019c6828661067e3f2c29c852f0e521cbc39888c10962110437e868510a22ce457b8b3f165652bca094685945228c461489db0e661a647898af8867f031c178816d0036341413f41e5836e079402040c9818e0bc40b6801b070e038c03e808b14463414c1c800f01920cfc5b0803103825aa45ab827e867f120413fc68500221a22064c01b070e031c071807d0116288cc1c800f05e205b4682827f0902010415f918300da0324a2d82a51a0501b600880d7291e01b40e0816a8193031c00d838701c601f40458a233072003c178816d090201048c182bf08f2341406483cf07e632841f38fd31cda0cfc1138f2f03422c0406587bd1682394459c40c9818e0bc400d838701c601f40458a233072003c0b6848100820afc064427f80360e1c06380e300fa022c5119839001e34145b0803103823554acd8841058a5a9c9fa81f3053e1cbc13f801b03e60a9c14f803f29225e5c6f493f50e521cc4ad04b6188b612d4258872f0ab25e5c283888096af00fc29781f30962355422d8030947b143c32b4a23870e021c4eec1711e95271e59c839f16651df66aa80308677305caff40c780360e1c063833b0efa029417189c713ba021c06198392d5239ec0e0821d0062103c22d950f09023d72502c72f0e5222524eed6f50ef9271e045967a8efb031c1c3801b0efa4bfc05880c311892306008806c8efb0e1c3be48958dfa2c1c4288a2918521d8e5758733aa9223042cb46fd96422c7c5918b1b1e26395219dc0c7070e006c399803d014e05b45ea938f067600349fc433b818e0e1c399816d1e96021c9c780a700362f5401e92fb02a2055c73d833b02d612d418a81c1265a10d40188cd50aca141c284923f076a591444086fd0ebb313c6334733818e0e1c00d875d112a1ccc0208481118a1d8a399c0c7112a0e1c00d82bf27ea08bc0db81e90e651d760638387003601f404380c30eba39ec19d84b50902010405882bf280d0cee73d845b00620b1419d499bb04600c24c4c55909650b065848f1305822c1a4b6ca2918ae2c2478988748f2f0e1c00d93f5045a0afcb7481f305ce0c6a10cc91f0431031e0638796918b0ba418c48c19e26184458b433b916a08bc207833b03e522d601f803b2b8922561c3801b1e9612dc25a81710a0a2016a9d80308e6707cc01f803b0e651ef69bf8b048f2f0e1cb3782e905c602c43bec15702da104a3b1c00f0ebb02c40db81e704591cf61c391208e67121c00580b08dfb2c1c5848f1330b91be67898b088deb0d7c16b93c68d3b325499281a70fee315c3628d4f1ae2096417e83c912ee233483589c48d030684b2286c10ddd19fe298853d0d7919de0df855b8b061614007451786fe3f0a28ac7250b7e526a250c4e30e0a00fc14e84a11049138e3828f53105e1286250904a8867163404a43e3907a00443b9819b031251d401f803b25910e96280803087335deca844243838a0dec18b88411e9908663948bd4826b04dc09a832c8213004458540cb966e544c599405ba6fe1b146c98b408023004404a80cb0cee0864084805b019619dc10c80110732090ca918aa3107620f441c9447074a19fc0204399819619dcb45821884875c4410c405b8432032c33b805b021300fc3f983e30211016e10c805b019619dc1d28b050fd214520ffc7a3147a209a02dc219019619dc121805b03fe10cc41c883b107a0e942718517112a156c020839904b619fc428969d02621f2439f85d7145228bc62b896117462abc20e8a97088e3b7c1e089c726a623f449590f323d919fe0658677073205bc1d28011082a104c162827904e609ec18e837d2b4e2dec73d809102b918ce0e387068ab700445754517819619dc1d28515a48e0102271c05b158910ce065905129a107fe8498b0880b7032c33b805b07d65cc40ff43e389ba1fcc065867713b24b3c2ad860d30525772112c7f5190508665838b03044a032c33b83e301b618cc06586771a0e2abc1f186cb044a036c2718517160a)) (q (ReplayFast.packedGroup 6 0x2ca924dff8aee508a5d2ce73174a33d26f7c1a700024a1c184811d202537ae49b8a388e8b18544188c5712ca21c43a285e6819b529c0664de9907a219a6eec889052a2232639c38718e536f63938c4e9b771ca465d4db98a9e18540c54da3908e364e8f590511b1b010433d93fe9b0f211c6768bf29aff443cb874d6faf422bd26b1c44f14b935562d785b10a1a2d1223ac4310e0905ee43f847502f618fc04a447590fa21fc287847505ca00246a98f2f0062391c02b94a49aa700ac096928c82f721f443f850f08ea0b9494782770ca200c40bd812d031e4a3269fcfcb24a1346e60a893724051eeebc0831688eb0b9443e887f17f21ee43dd81271e8e06fc23a4ced86fe21f4b86887f19da346c69485c50e6d33b643e837f108e33b4697c7b90dfe300268dcd1b082640240958fb69a370fd41f99291083209ec1664d178f123b8a68acadf0eee2b82686ceed15e134263c288709a0b0c34184811d04de25a2681c4ef0b2933ee0ed959099eb0d5c8344cdf83b6336666087e30a461c6a661c835106237544438930990b30a486689768fc31f84445888907b619a47474c83a18645aa640c6110aee30b263ec2cb0e5e3aea61ec72d187931de2df8c8e82e717140b94c558a2a270a0b9c72b20e10386044817301c130d62b28f82983f0c4c89e8c0386fe21aa253c4a704612f7657d862516852f5643f887d069228f25e2c0730b2d2ef61e795f2976b007425c4b9f907a20ec04692c496eb212418981772c0a229c01e96d8896f14ec25b4b6986ae0d8455f8a7116c70b8c1fc4b6189861f6c3a74b578b8a57620cbcc57185215dc91888710b2a09bc08e84f7119222cc01488e9130228245b08b6300f20bfc5ab819712ed2d8e001804926952d8661485770b2a13dc4b2844f08861e645ab80790092011c4bb87450bd92d5e614859509ee43ac06588a4948b000c02385ed0e96147c2644a2b9cae2afa511c19d1ea1266e0ac80e4931316ec4fb49499f722d0a462caff03f62c2244ac89515fd015618c80551d9522d6be48abc912b183c5848615300e2bf2402cb01155e2b648108e308f7b2c2c0088797aa922baa3aecfd115891bf6917859915ce113c59646d18c363ef2060d3e301811a162928222898f076c23e87d10e350bd633a82f489632acc3328ab0894b153c3bb8806893b5b5c018445b8f164d8221bcabf03b60d3c1688871031628fc4a790331ade2afa21ac1c700610bc623d847d16b502de16889df13d22dbc45f8949270e081c05b830c8543185cc0f41f797c220249c1826503ee565210ccaf1161e184458d421386a60b449634197a1ea1b443cc40cb96fe0b543cc80c98da625da063ce350b3101f66a38bfc80db056413f405b944603242e085c70b96031c1c3801b032e086402d8729094a127c0368805006201f406a81c11aaa60e44cd8369280101b61c3806d0632616c174800f176a0b02036c8c1070e01f406a9839001e01b415f9183081e0a9415482a107ce0fcc1138fd30342032c36d949080db01f4c1c800f01aa0e1c036821305e20c5c42088431ff90bc646084351fa600f43fe802f0342087420783e901961eac26a94ec8197032c17888510f7a289c7628ea885e32ce45958e811681084e03e9839001e035402084cd0582084cbe742c19082210c21f4213870e083610e841880db5aa410e8213081e30d41f78839107631f4020405b832e288c06485c10b96031c1c3801b00b60b1415f803100da01f406a9839001e0b0422d8a2b093a12cc21b82f12f9e083421a95a309330fbc1a0443587ea104a178c2e3062a05aa036c0c7070e006c18c8ee930b60ba40b684b080b7065c10c8a23019217042e385cb018e0e1c00d822f27ea074c0d081c5038206dc01884992dea0c647749121086a210417482e502da0bc400782a7053e3e2ca48806d1fa6131c58087752b96016c06544c79fa6220428087732b96032c580877700b5126651193f5038200c40db8387003608bc064807d01aa291445a868509390b0628385091101086651180c90b82171c1c382cb0e5e346465b964d256e141c32b4197870e065c03388c5070e065c033801b043203242e085cb0b8e126439788c1058112660638387032e019c774816d1446201400d8797036e126411782bf0963003c24ec45b093a010224cc0c7070e065c0338ee902da288c402801b001e116c24c8ca1093b12044c44499870e065c0338797067f083420842f18192171c0638cb5086a00fc15382a504fe228a0cbc0c90b82171c2e583870036065c23c82f104320cfc165945b03a61bf458342f18192065c24e8499093e11e42e085c70b960e1c00d807d01aa0bc4258875d036e003c24080410d0a131c1174685841a1a140f9475d8b9617042e38387003608b49fa81d30596225400896510dfb21445178ba319562c02258c1c5185e1c24515800e832f0e1c00d81970e521bf20cbc0c916ae0354511875d032e00fc2e085c70b9612c42638d7f08692d5e511875d032e00fc06485c10b8e172c1c3801b043212c426396750869288e0638387010e05c4774475d870e006c3ae872917aa28161718c848ebb00ec06485c10b8e172c25884c7086a1a161f78e62898f0b2c19f4435870e006c263822e832f03242e085c70b960e1c00d819700fa010410c8805057e10d4258c72f1182) (q (ReplayFast.packedGroup 6 0x41a61b984311eb33d6443e50018b1a113c6b18adb20562a4a7acc81f1eb13bce02080a707de400275acce91a6a1e5a2fec37f0bfa21f26f9d42d15f5354e6708a7c9a3b30845804ce99a6a0252138ca8f14ea2ab452c827115552ebe83588cc971338d454b4431886221fa3dbc03d00761ffa3dac94f2be91e7e3a9889e886321f421888150f3e211c44e840710c91e7e21882cb184221f43cf87b71a462e243288cb7025a049c3ba8c070f6a0dfc7be47b5a0423f4c3cb860f0f6a24144888a9716022e4c6188ce90dda37cc57547b5859e5a741da83b9079e08cc5858eb51605139e8738a9c8863139c76084e7184221f43cf87b71a4610c43da8baf177f010413f87f1177d2ebe65b812b0d591ed67aa8bae886321f43cf8c2109ce2fcc43287b70ca2348c60397330f3e308481088630f6e194465b812b1712348c30787b50b961e5c7e98b0b003a3bcc20a90111cae0f3c0208561105a1f2429d943109660b3c98a84311a3902a6054800e89cf139c416887d0f6e2e24610879f1a4632dc09581270eea211c83487ff05521052273c87d0f6e19445c48c210f3e348c65b812b024e1ed43ba84e71aa615b4834c8471fa6211c9f68849107a2c0c20a83cf2dbe0ee41198eb58fb222448b493309aa721f43db865117121e5c610879f1a46211c7e99021109220f465b812d024e183c2b08eb5233a354c8348319001a007442f8487096946763cb88471fa6212441e94111de74084b4e890f1222293461897d909522b145818b0b07aa517275ac60f1e0e3bcc5858eb52d3a243c4888a4d186212a456283d528ba2c0a75ac3830631139e3cb9021109220f409581270c1e11042738d1d0ac200346a984151d6a0ee4b4e91ff15d53796423938a933b2a4c8948a948a3f147c11d8933133a00e43378de4a3335264016812b287124a639089288f8b143c13e8f310f7e1f1263ac2e3068a31d40a58f5ca32f5dd4897519585860fcc20b51879842525465b4f658a1e3d928bfd08b113945e61758bcd059945aea21864ca2bf00240f6515582ee4ad4a7d51518586554a897c84b1a0e47aca62511590960fc468391eb113a19ec14e8040a21f05dc2e386be8e331b3c4bb81870e31358e6b18a5ea0e30b9c8384c0187023002879c3550d613f2634c8fc90d2d3bbe29b929c947b21fc51e887c8f5b21fc43e8f2f0f5a3bba23ac6651bc1029605292b908ea003a878c15b04fd36963938da48bfb32dc3db881f0bfa3df2877c6d90391436e043836b0631433e3328dac8103020400747538cf61d4a866c091063142be804889d2147550c845c53d04fd421e41e9860a0f710d418b507185ca0ba4698947ca0d30e14a72505f8daa1e7481b505b8252413e209841905360b32777c12d06fe07447778f7c88ef291c444419b88ee4e7c0cd92e09c270dd4a8e4ae98b7e384a4a4d29d0a6e1db221bcb2512922ba42a7843691ab20944138563253a23543b7504b902e1afc0a786b49ca351b48a143119aa228a464c8c2900ea0d7c3c68311135e080441a8e50862301d41af92870dd21bd4188812121553a663e89815100d252e1a7894a92831e7c4a08b0892970b44670894b1721306e17283b892831fa43ce87ed0fd601041f7814d102a1f243ba83cf12822cbc55f86c308320d3460d8ad505b2412c6248e991519412e56a8abf165e0f3c5539307151a0e2482593a898371fb43f596f092831e7c798879d0eb21fb43f5804107de053440a87c90eea0f3c1f48419209e5a7482d89410eea306c9d48a9c98370d343e487751836417c1c49758a0bf1f243ba905f0eea4ea4539505f8d86417cbd183c11d19417e4f689f51932254c5c88f76a0b70d345658aa91522306c56883890716507c53b8a5b19c2076c05b504f8f921dd41e7904f1f7935b616c8d6ca09f05340ad81530c1e04bc98d8813011a1be2825ca3f1472322460a888b2d6540ee3b685370ee140ce3b687730a061382809c36f18e13ff61fb92289fcf02547e94fd5890e49420fbc8cb0f1a07da7e7c2d91b8d3ee64eb89b127ae1bf27dbcae315ce122c56f4f9995c63a4c5944e0d909238327cacc9518525e7a5c7cb8f21f53e0e1a4887c9e0f02547838afc9ef727945804f0795d6025432a887d0a1e3c1c1e783eb07ca3f4c7bd8a4d2c713dee0bd8aaf1ef62a5c2bb98489ef71b0c36591c916013de63328e049ecf190404a4f65876a2d2c09380309ec716ec79f85b1220e57427b0c2d129251a4633586908ec726c43b18afe996332c498b4f5dad5605e27abc577245e16549a8807300d648da621c58718853d3612894149e971f941eb888a9e9318548ee8ee29e871b3482d45858b0a160c007883f041f11ac1074f3f91ee541a634c7070e0a071c6344f0f811a3bde32585b09ddb29c43e68a689dd713440204ee984fa072a76ec843062d3b2ea6a8b3c9d8b21c45a14ebf907a0c5a75bc3e907653ad6b8994749d5300b401580872ac61f1a748ca7106b22afa743cab906b229aa740c37b1f86127273ecb0916162b14582897d15f939ee2ea85b689fb13f43b54e6d81f2182a735c7a10ad2209272bc3e9082939460908fd4894f1cb42e192f1003e129c1174e4995ee186c58a4e478d761ae42b585d29c73004457e4e3594c229f456c8aeb04e22c02718c2730599387e56282d9155d386e2dc910c9c33) (ReplayFast.packedGroup 6 0x20c03281070361020e00887a50f3a019408387a9211a1dd4a53858901062cfc5a08ad12c622a8c3e793a9147230544448b651116198455d83cf1a6e0dbc791408380222c2c58480831589034e1ea91da81071f3c2c0915b0106292c5278c57142a4ea497a8d831525020e2c0888916ca198469b80fd155e066c00740658f525c0419b908d020e1624032800f01fa020c62089f70d52034a032c7a92e020cdc2c0977f06720104032879d211a041c04991b326ea23040088807211a1ea4b8083370b025dfc174833900821b54422868903d5201e00f96af057e53d219cd7011ca10ba63b08e6d1b2101963d48107066e1624049908d0daa519c04687032e0a02342c0801101fa0ba474f831700ca0ce442646878d0e003a19bc0930f4a1e7408387a9211a1e9c3ba8337100e2cec59c8acf116e2816af48aa0916f0d3445b8a87140a2ae41ac8ea914d522de1ab836115722d8c535480781262c1c19b809311821e94083908d0f521e9c36a97010eea201c1a6801115aa2d0c4288a2918ae4ea45538b69151a0714ab196e70e122f3cb519586900f22dc58487cf021a1dd44398c43158621442f88a2f144e37ec50a8c15100e20249db888a98871dd443887cf2352310c27893c498871f3c0868775170221445178a27142a305440391bd133722244a2888a866f024c00887a50f3a1a3408385d7211a04343ba8b0513362c245858b07158a214c3e78a29145e289c64b8c57142a305499c85f123520cda4cdcaf715862be457d88530f9e28a47d58c5710e246a4abc424d985e020418c41eb849a024c008879d020e1b5442681eb033e06fcb57468983725d822c4c58109be119406640938f525c0404980090b123d8c04a4093a11a024c04a808d1311024e04985810129024e846809526ea262484681290f525c04bbf87a70f3a024c8ad85bb2a2d066e4248bb0820f1ea484680ff020e02542c094a718863d347b14107820e1a2433c8675211a03fc3d497010082266c26f819a9337487cb3846898f3a041c33087751336310c3448b3916422bdc6bc8a39182a004463c8b408d13310c4cd87a51e76041c8468aeb2442004433087750d123314b48888d1496315c4388d792d7622d2344c0ff1e9a00443ba922d02b648a4c3c8688a45b1dd41db83b50ec2210c30592298c1e3802910d08d133603fc3ba83cf076e0ed43b088430c16183c700834d1e11487e94f8bc113b1310e083908d01fe1ea4621499b9e761e943ce8107211a03fc3d48b3b16462cfc4cd8af918871604a53860b2136137c3b092e321e20eea4cdc01116862a94330810d1886331455e835310aa28a45138a31193230545b789db2606487c3078623072204344cd826b12d1266e5528abd06a60b44a5b830d00ce266a90fc2d10d321a5c09a85471f8e09ac7b08e36998b03fc4ba4c438cc203fc62189751579310e0088b43021a0b441a991e110aa29bc5148a271462326460a8b6f13b60c2c98180671336183c34c8697026a151c71b4107a11a03fc7a6908d01fe310c97187a92d8e041c007812d0b12331279dd08d01fe1ea490f8f4d0ec23cec3068c432cb93cee84680ff0f4e3d34172939f00223cec02092cf30f2336cbef81d106fe213290fc6d5303a6092083d6c7259e13743068127020e00c43fc800ea4331994ae0520787ca3c2a901c87f10fa04b495287b904fa1eac2878d23293e195a14cc84b06860a64897458f906221c42c786eaa3fb21fc287887c911f0f6c790888ea3f720e4420834703324a028fcc29b2a012dd6045887f06fa21f4a4b8650933705c496a48a7871605dc453899b16e947d6010844ca3e7022ca8651e9a33647a27bcc6151ef147a651b92a70ed5418616886c3069e4182102c1db124625344f68a4b040a4844c048cd9056947360ed834f239947763d694d8a3a303b449a51c987d6104a399caf516262cec58f86151852065c3994cbf997e0c2212ec97b130224ac74788a500520974333857f229143762c094a70b5e16c4aa7846716890e360f2872d012a16ec4358095071a0e0c8e44ea5a1ba2c925a4c72d071249f416585bf094e00fc752473d9692022c39e51c9928e26220f2d09103c9251e7a88635128d34c62c091c90c1a34c4a9251c98b12002c01e9304a3831064208814d252146e656c8b0115fe2c0ca598b04a123424404a51b790fe21f41f5850f30f546961dc939f04a91fee1fd85f5113a14f43fd82a31a4d467653991e7153d0a9615281f088eb1a3405a95b1299e2b0423a8ac6a2d71c7c73f4eb58e4e3ad2616c2d1185945a676080b4a2470f548914deb9bd617a28afcd570b2a358c5334bb3976629c28aac6c31729439e5318a5d172a299a6fccdf9246133a66748b1ca0d31fccb23500196362c743bb8b1e933b2a844ce8a9c99d333a45794f598a6a1daa75ac6d92a7933a65348b1120562a7a2fec2d3122110c62188d3515d510c675a84310e561cb461085fd19d22e2268ed2c12d0515262a48a54971316345c44ce999d241a4218872b0e5a00840bb838b114e1724b02916b02b24552674c43119d20e2c7ac4ce99a3a17f4834858d1d6a10c4395872d04e233a4168887f10fa49845494ce99a3a1b0c674860f10fd33a661084310e563ad42fe858d19d224448ff8c31036a400468e45fd88621cb461085fc9f0b0d141a1915f1f09))))) (q (q (q (ReplayFast.packedGroup 6 0x131a0fdd2e319b506260318189211a1e9c3ce847715fe1e940328063071236f4584877515fa3b8c51c8c151616018c0c480650f3a1dd4b1d8a05160906c61c48f6883131c9c2c28ae88107048c7a640638f3a42341f18063010615143d483bd03125802041c0630f4a0f8c2a287a9211a1e74041968703130dcc1f28975024645e420740838106018c03285450f3a1dd40c48aa11532438c54a861b262e3ef452083cf142a2024156837308210626041806307c601943ce877503124f840d881fb14d609a458941fb80ca1e943ce86d50bb607ec2ba85771cce2b1a0fdc7cf06e607ea134c075196107ee3928849137e3f4c37c933d111106c6031818927c221241f185450f3a5a841b9897527d231c20c4c08300c601943d4908d0f3a1dd40c48af515da2b5c3e78db915de0dcc0ba904e83131e7404180630f4a01941f18775031206c40fd861b262e290451c8a15182a2c1453e87cf0642202415780bb0bb63ef4921888883f7406c53141b18eea019403a8cb115f9062637c818910e1062e033922e83132c1451c8c151fa631e2041c3e31615018e3d2806507c615143ce877500c606240c584b1086e1dd43ce80650a8a1e941f180630312062c04187250b8a4564431834d0a2a2c140fd81b1156209a455641b185a206c457582698c3616220d8c26914fd062603183e30f4a01942a2908d0f4e1e743ba818908ee062c0d88437954e2c645468abf15f6186c168834f10e246045c841b1831611dc0d881fb9532438c3688a948363062c8b6847711163ef45268a4b0c1e253c62b81fb0d521724a608cfb155d062603183e30f4a15143ce818903172d0c5528abd15164cac358418987c61e943ce806300ca15143ba80b5031206c44468a4d1496293c4a78c57142a10dc54d8ab303162a0221bcee3162644cc56d41b180ca3f4a0c5c2d1201d018e1f187a500ca1e743ba818b00c6152a0c4c4371685018e0c4847500c6062c1e783e30a8a42343d2879d0eea05d42b786872d0206c22b7c7a90f3a1b5476c8415209a0b348f182972d461dca0c4c47500c6062c1e783e30a8a01943d4908d0f4e1e943ce8775031215bc0ba8415059a0a5c82792a910c207ea2b7c7750a971be4263cb051fa62c2c7058b0883130f3c0c48175209e105443082cd007e15bc8cc86bf0cc2183c3438691036111d61e7908d02e20e2c20941898df202d423a8ac880c7062c1e783e30a8a01943d2879d0eea1b5439280630d12131c18995b103125a1a263c545079e1c94031868903160f8c03287a50f3a1dd436a84c70b8a152a344c6d51db225143448844898f1c941e785450f3a131c4a2968127d9152e2a595b0928b20f484686d51db20ed482680fb2d891a269fb92e280c7062c1e783e30a8a01943d2879d0eea1b5441d918510861c942c5904d08be003c03184c70b8a2c2c1da854b83121a1a263c72510c5062e0c584b18e4a14542df846b15d2461400e907883170f8c3d280650a8a423408687a70f3a1dd423b818b2b625e9c4d28a411472285460a95ff09620514443868907aa3b2c8ba90bd1591062e3ce87a7211a11dc1f1854500ca04343d28775031511de32585bb03f705d469d418b83162cec5a18b1726562b9c0fd8b2283170e4421b818b15422a648718a93153607ee33284771b05062e0c58a81150e07ec53c418b960a28145868ab315ba1f3c1ed83dd0316187c2a58b8116b202ec6e584c68a970ac41e390ec83170f6c438818b1c0a29042a58945142a45d45c04a0583f62b6c3e78f7883f707ec2a788710316290c443930a886f2cf4553843715191ac6168834f0d610f8e5028da3108e01943d4879d0daa41441668ad12a624144856804121163eb429a858b07c62112568c84721723794856908a80bf017c0564a059b46211c03287a50f3a1dd45fb8a05113a1f245848b0515fe2bf4512cdb915b128164238da30a8a01943d2879d07d641441fa80410fe6226c3308b051612211c5fb8aff158a2a5c462917115b1100e9b184031b1922de3258f62916b019c3b18ce4900f211c804889d0fea1d4a37fce9f1f0e003a354ca8b14f64c5c53f469199d657fa2a2c37f0a8a1ea4846879d17e61c9c37f905b063d1a26540866514fd1a1e5a18ad3151629bcb958abd05b24cac87945898f9e3ef22a2c83d211a1e741bf8317107a5aac84380d683131be47e98797010657fc99e8df281af10648fc8412810758ec37c8cea80cb1ea4846810700ca020c0c480d71ece1604a33808d0b121c0c2d8883d10be0c6a0c4c7a516121e74846808303122c1c3ba82e310a228a462b8871144e30541b385452d5658ec19bc3cf08250ba65ee8b2483130ba404180110f4a1e7403281070f521dd44268b070b120624617834d10aa28a45138c57182a2c2c438963b2efa0f5445a41898daa020c7228065020e00443d4879d001e137c19b93471f1a3e2c0c445898daa16042c48e9f0d0d15160328011164a020c08387a9211a1e943078bdd0b021624a33808d29e61c0c5ed85b0866f161c2a242e980221e943ce810716862cfcb9581eb96864cac65141b195aa2bec5388a8d154e0d6c03a8a2481fb26c44a1859d21963d82041c7a50f3a01940838775010603f45848ac5002257a45538a9b033721446fd8a29144e19a462b8c15237a1a4207ecb3b140a2b3a041c79d160a) (ReplayFast.packedGroup 6 0x33922c9c6530ca21ee40e38593063a309642094f311af119438545938ca2071c32987b90b5a1c2c2c98ce491331854b3c48178ea6612c02048118e121c3436c86d70f7e1ecc00791a48d4309dc1db44098c4223321fecb03297e55fa14ec9f90bba3e6a10fc847002247ac2048753043e0ff46f282a3053a05d41d987f5076d0a762048753043e379414e83fd082913ee30d8afc8813368c42386a109f6219c676889b20124fec204867e843f1a8427d8bff108e326c8f58da31a52219c73f872719da1d4c33d8b09160a0fcc44e87c9158a0d344238011202e2a5c1e0881115fa29f4ad986210c3e473c4f6857d0afe087a408c7792c9621da3e9c7d3299113ee46b86a11cfe226480482a909f61fbc40b8811008113ee42386a110ce39fc27d8e5a9133211c35088671cfe13ec46b87530fe2396a3fac00b25c5157e1e083b3158913ee35095d9108e326c46b855f0ea61fd481082a711321f245ff8c2510da46dc27d9801207d309646b855f0ea61a845ff884710ce0d34aec8c9b0fea1fc45808a97155e2c0c5828b0914fa309481a455f91ae1a84423953110ce4a0c44f969f0abe4fea27dc01109f61e5a619ca7d16125f2c98348d7908e235c5c1d23329d25112350cb83158a22142dd87bd0b8a17240088ad915fa2bac5308f57155e1a8454b8351133201d458491e70d86113c2fecc330bf91a865c18f571c3e172453085bb15d6004457e85c515b21a841e788850f7a211c7bd8b091a5221f4580877522a93dee70f8aaf158a186c6e38b011b4a29f4009835503b63eec6b6894d12a21b3c6148927100e081c13282089eaf0fc43504b8387d61a8243dd4c114ae0d5454748078c363d5a3cfca6300ea2bb2350c807110a16ec3de85c50b92211c0088ad915fa2bac53086a10c363dec3cf8b050e3e21941a6887b158a26649dc8a9690f72e0c8f1479f910a16ec3de88070b8a2b6457586a100222bf430d8f7b1606172453088470f9621ec54b91db0f3d21ee58187790f9620040088afd0c361b2c4238075245e26b44d88be5178628fc7e2887704660f045628c5d1a4e56ca350c80716061b2c2e48a610b762bac2e28ad9110a1ef45848431201252fc3a986a123b621ec54b877500ea36548f3cd291601478e3a99008a3b7201c58185bb15d6004457e85c515b222143de91db160a10c45c1986d1612186c3658f7b0e3e537470f903fa07e56ca7bdd7cb1ef5476e4038b030b762bac2e28ad9110a1ef436591db161205ec69488d716020a9c89497e713be477670f8a18a3b75ae442385c515b216ec57588850f7a201c581877900222bf430d89e51602369453e803b007e473cbf3926f054e22828e7ce1f23ce2aba5decaaf10923b045808a7d155e0ef44248ec1218a2ef458150c586e65b747958d071aca14f40364bbd955e0ef44248ec116160dcc5de8a97016a5a6c56289df07ca2f948629854977b0b8c82c89ed149636045de906ea36716ec435519992f6344a8c0d01d155d45e629d87fea2e30dac844515b812e3d428acd01d19d61cb48fa513385a206b410289770aea4182071c07f01c5441e1938976a1db0b2c87650f38f0e366c8378bab1b1d43be47b92c2a1db15aca244f258c423c92870d7190fe215ac39c8826a1b73a5c3a9889a903705bc40d8e56a19704145b350bda1c21322843c577089e49aa14dc29b008140a604a838d1691403e4138f530ffd3ff630d819681930b6c0644f698b8e4ad27b1d1cf23fd3cee171962e9d975f2c5844eb5882610440ba8ea9859200c274fc75311413a6674c815100113a66a3181510015258e41d89629cdb05bc35647e399821f8c9124c5990a231649a94e5386a60b449084e518d86325462b897718fe0bf44394e4582ee31ca705c37310d5377e2c28f6c9b9716ec4314d918e0e31a40e381bf0d21363606b831e9a77055c0554d339f1252ea67dc5c326dd33ce5c888331ba933b638f88628ae311acbcb857119761c3401790ee97ef14545fb4ceb8b8640a2672c6d72975331605b8ce0994716ec93e97d9202a310e01088a69883172c8054bdb8b8621a2388c8330e220cba5e7c1a715d22dfa5b4c2cb0f5f0fc41b784108cef19dc3d74b63a0422d4a5b0c62f00e6352a5afd20d2f892d3e3358b3d82721a6258cc66b265d065e6148197245d2c5e16b806f06192ba641888351ca52b6e8468c68827f04fc0a2968e95a305bc35d40f5815203d4b704ac79f3617644384a998ab62112060c0c10b2d2816591854f167507de01381f6866b1cfc19a49bf8862477205bc355016d26963618e98928b10c485748b78fda34ca368c0111bbd03362c080cc8d6310c467646a9909e028221cc15508711a462ad88b68d1307944604687801a3ad22c4c6cb16c1161e08097d68adf0b8c86d454b8b0e2d7a085c2eb1ff903ee2c19106801f03ec00740f581ea003a080c101001d01fe03f800e80bb0174007405780ae003a021c043001d002e005810a815b002c05640098012042a055c009015502c600480b08a8b297c531923114dd131e2bb8619089633c2258d2451b0511de3d28b08844b00fc01d827f044911d69b1912e886f02243258cf284d3006c5a7418980ca1e943ce87750a8a018c0c4826916121c9c1898aeb15fa29846588075152d0f8e3ba879d0f4a019403181891b4609a637c83891b7a)) (q (ReplayFast.packedGroup 6 0x2c2a45bc097021222da48bc46d1a4922de62b8e21012e2c2c10f8f748bc71ef44bb428b913a3cac3f9806c84bf08cc0ca8e4d0741025e64c8c5707820b4c70680970b760a2c185806704be20ec8f2425f9c1a025c1de85e305a6097c17b901518ba5e922f1c0971c1a097c2dd85e310ce0e242ed45e3812e38342dd8c9907820b4c145830b00ce27dc1de825f110a258462b886d107220ec2d885b327fa183c1ea8877229e1dd4be5823312910a2e04b8e0d077a097c2dd888512c2315c1e0886d05ee0d34435886710720a2c9fe83d5229e2c141198a352752594c30787750ee21db44b1915b1ddd0a2e2dd834d10ce21ac1de8bf70e4e0084453847084bf025c70685bb12c232641e082d305ee0ef493e8ca308e22fa418581a100ce27dc12f8a1d051e2c3c7a18f771d620f54145914e851f16ec38f8ced107220ec77b8bd0851732641de85bb24fa328c238830b008e04440d181a118ae4424456861f125e21dc3ba878503f20a2c147832b129e293444885e312ee1b0481b8b0084bf32641e082d308e20c2c5f4896118ae29d452a8a7f1d620f540348f43229e097c0bf9019114a187c48b88770f2606ca238c2f710f629d41a88a54812f2bfc6e18e0d012e06845c39098812f370c04b8c57078221d430793a90eea303c7068c9905a63a14187806715fa0d3462a920508da1c7c69282cb2131025e62b83c110ea183c9d484f90eea3c9c6078dc3100238344b08c9905a65f2c39f8471161e4acc13690e9061e0f540338ab5240a025c603447198ae4ea4be5873f078221d427c8f27181e370c7068c7b08e22344459893311d222dc0d081ad170e29fa45bc58d12c232641e082d31d0a0c3c666835106b62ac49788a7e88e3315c9d497cb078221d430787751b86383464c82d3072216046c5914d061e019c2da85b1012e16fc238919b116e5c6c016802f24a251fc8a1853d26aa094c26c514d98ae4ea43ba83c110ea183c6c58e0d0b0231ec39f84f91e4e303c4b082d3034206b40d386e511a222cc499890323da03a43038661254a4abc424914d008603cc01983d9047a453a952c3d51ffe453c02892a4a55f2e1c53a4e2f86a238ba952c1f9232700cc0794dc395fe315c1e0888510ea183c9d487751c1a32641698391181e534c84c872715fa160421185b508da11946e186d524ba1c1c7c68f8b2fe1370e7068c57078221d43078391181e464c84c872715fa16041698c9927521dd421185b512c2370c75880e92a9d464e58283c118ae303c43a860f27521dd47068c991e2a0f04169839121321c9c57e8581084616d42328b03206b1b548c94e0d812a326462b83c105a64a949578aed161e4ae495d8a63206a45f45588e0d14fd4aee576901b06262ac438f8797287a2c4a95cc86d0df23882957d2af15d54ade0d0905ea55f315c1e09230a54b0b4c361879712ed2e1e93e872d07120b2c2e185bf170d108e033830f0342615c38686d52d19045e37281168843108421152a38c42316a94bc2c330551976017802b0cb940964288a29185243ac678807721551cf6396873d003e4092948cf8729754a3e8088040a50f2afc1ab8a8ca4f34b3cb44908f0c150bfe17f9786a4df04145cb45478a8e198c34b526583ae0cba5cec3e7173a5d12930cc5726a5497636a89bf30ad49468a1827f0c0930464288c11101d492e23f851d0a46179a923c6c91e330b7c50c4d75985235d478c5245859e286a91ec635020a19e469b51f980fe16ca879c00d0dba13825eac78521e526fe0dc81c3006244dcb1f47ad8d4a0dfc3d685c5193626fc63347ad8d4a02545c587ad17a92e2e63386a596161c94352922d1716025491e8fd30df247e4584523d8b8a300a5c5c095245a1c946038a97160a2abc3cb82d1171629f2916c095247a1b54392837f185e018c3838705038e11a422f9071245a00c291ec72503121b5491e524188d212e291fd29b007e4a7291ec7070e0a26e4234845f09c125264a487708d4b48f469480950e4a2c2ca178bf9180e0f3c8648fd30d4948f691e8ac51a5202d291ec725247a20e45f9523d8e4a48f4384845f2df148f6392837f17e6480c890509f8daa427c3d296450e0a4a74234845f007e4a6c2704f119a2e3c4451f523788ca07ea6d1c08b1b4548ce4cb84c90bd9263e4c790a0a45b02049b94cc9a6223322914d06113d948960b78e5682a7054c00444e18eda1dc429b84e09f673ecc3fe522189162a0a7e5c5c51f96487e2e292faa3f32c148f1d65f2b55476e28a91850ae1097612e8d128ae331541bf8389003a15c28e7c37f082210640a6929702f139e656c8b0915d639e458051a5a9760c625edc38b17b5455603a8d949b4b0e2c62746b186fe313a063cc951852031c377443d908e087c84886b1070636945ea887f10fa10f473f4f998c223e6273fc65104f6470263ac2e318ea39fc1f78f5c9cdf16ec64d433d867a2c12085c10b0c7a5f1a085c84905d64d1c2c088491cce4534b6395dd0216182c84d80412c5239ba81ac3c1259940265598b2502862d927e2c0672f252e6e5cd939f0c0e182c29a8040973704145cd4f7b8f9a4bb27abc3f120f939fe06b83169b4716cc18c846529e5333603d8001199915c623587250b7e12e425a852d0ae119de3ea866d192d164e2c9867711021ee404685b50e061194aa64ce58db2) (q (ReplayFast.packedGroup 6 0x19c742834d01660d6c00f8a891b861c8c12f81b90e0a509423289770d9e1b348298b5b2dc2144c200c0a900810afe0348c9905a60f041878c5710ea047c30793a909f21dd421180671d0a045c06588b712c2164402582bf0f0e098c87483a7027a177c079890111fa239c4e0807b0c6202cc1af868d16662bdc58a86d51182445c65d85d4857f012c2c885750dc2047c30784f90eea019c1a688b3256623a439f807b01660d7c1a8835b15ee2aec54482cb0e4616d4235801f284a403a034cc9905a60f041878c5710ea047c74288b700d216440258401057e01ea3f8c8b312062bdc2ba860f01d2177c4e280f3162a1a3409886070d4f426c13f440198ae0f0443a93a909f2032c4b082d311c623a447e88b318f6098c8748b2f074e0f642ef80f280d3326416983c1061e315c43a811f275213e474288b712ee10041af8069165643d4854440185a625dc62b93a92f961cfc64c83c1061e21d408f84f9022e032c4b086a7165e4acc13190e9074e011c36786cd115e22c448188e912661004918807a8d4f315c1e08875023e4ea427c896105a631ec5bf88b311a2240c4748933199a47b430d87f08847045c582425f907e20ec421855b0372097cad44117916e258464c8c5707820b4c9d488751e2a469c27c86a70b1a108c31081171d0a0c3c45988d111d224cc66682bf86be2c1a08bc42312c2315c1e080cb10023c548d38875275213e431088d112660afc2ef891b05a625dc08b80351615108e353858d18ae0f040658875275213e48d38c9905ee108c40981f506ba02d478d892f8d1a2712409c4231026315c9d48789078221d48d38f1512c224ba495c6d530ad108e1c882f710da315c45b80cb10024ea43ba8789078221d430786a70b1a13e48d38f1512c232641698b152a5a2cacb1886d51b76230438384230342445c187811f116623444e288e912661a3462a8ccc8d4f315c45b8a090196200457b8447125623f49a98b410d4e0f0443a93a912c232641698035139a0c3c2c8806f0fe225dc20083a294131a9c62b80cb10024ea43c491a707823c5443a89611026282457d8035125f273408a9641057e05fc913892e939b315c9d48789078221d427c91a71e2a258416988b311a22524481891b126625dc0d982bf00a22732504c81318ae4ea43c483c110ea13e48d38f1512c232641699353088e234447e892b12360afc3f8830b06ba06cc00089cd82fe51823f8cc5726a60f0443a93a912c20b4c2c8806f12ee03cc09e87f09027315c1e08875275213e48d38f1512c232641698e85061e0d7c08f88b311a223344748933199a1644037925912ed10061eb83d91e7210023f8d14f2c2a464c79c46a798ae0f0445b80cb100221d49d484f9234e3c544b08c9905a6175c91886211c922bec45988d1119a23a4499803503063a14187835f1999060e62b83c110ea18849d484f912c20b4c5c3818283f307e48a742bf87820b4c1d19641051a07e20c1c94912ed032e45b8b0714fe032c62b83c10d4e0afc582801115fa0f0464c8c57234e21d478d896105a64ea427c88b311d20c2c46889332462333445588cd17d22e1c4bb81831ab50afe1a6835d06be29f443a87f10ea60fcc15f841702ee29a49b196ee8fe3183c1a9801105ee341cb778ab1139a48c450f46a794fe032c62b83c11e2a1a9c1a6835306be2ae453583f102cd1a9e00880cb0782315c78a8b1319322fa42dbcc5707824ea443a86211439032e53f80111932315c1e082d310024ea443a877509f216dc39f87872f96204c3f88be906163c6c2fb8029141228d406582d30d4e2bb42c8806f231625da065c78709f2032c353859115d928d653f8c5727521dd42db873f2f96204c51a87f1869a0d7453e82cb0e4631b441387f100820fd49384a3598ae4ea42c68787078221d427c868d19322fa478d89c5143b17dc353c4f912c20f0416986a7170e25da409c8b7160d1e7e8ca87528da7286c95946a78da61e1c50e46a3940e1fbca1d88128cf72284a238c6d0ac60b2420588f70d75178e5c1889c8b6f29fc00888b712c2326462b83c105a616dc33d97cb16222c9c2f1887717d2187c31081af119a2e1c73b467b94fe004444288b712ca258464c83c105a61fa451a84bb1eea22746df8e9f1dee20ec330867b2e320b0c1a6929d0d461a9c870830b0b5e0e1c3de879f12ee179c361861b15e13dd61e783f3229e1d4c11992dd11353bde3f48dbf1d3e4c7c8ca45b794fe22dc64c83c105ee16dc0d08e851dee178e59985e306be05dc5344f2b8daa5af22f1cb3306ba0d4c1af8a7d156e29a41f88c728b6f29fc2db83f507e601043a98c6d0ac61fbc164840b104a1aec35e88f70e42178ca27870a8bc73fdcb51842d0a7d16de53f85b7140e22843f780410bc60bcc38345e3903239b22dbca7f110a32641e082d30cf61d4c3f8971905861a8c35386ab082e0d3418580671e561c2c2db86c10bc53cae008896107820b4c94e8a3516053bde36a87e90eda26e4777c72325e539364b0914f2c2a08dc07591d09c1b14d494e870a9be31c8c165870d1ea620bc236846b0ad9370e39182cb06de08c262ac0b30ba928764b0905d0e8e28725c3c5df20d605fcb204a7f8782315c43a80111ee911662a78458946b1dbc3b58233107237c41d04a1da0320e9a4a4c26d2a16045a04bc011012e) (ReplayFast.packedGroup 6 0x22479f4633870e059a318c001187516462db85908bef324c62445df8e4632e22dbd3af036e156a2c8c08b275e0704a7f454585d652f227ac84b05c64e72211d1db0d4910262bb8fb8874f11742d743659e463a62187c45d0b650afe3368afc85670a1c15942638b6a1104340425fabc219e4303420182d204ba0fcc6d50c65060e00091ba827f48e434c411f86fa60aa079c065176e09241dc40cb8b7220ec64640a1806223dc64540698e0a1c1c23681b903861a4401840518f7e1ecc7a7404b981236da000c0cb00022c2a01ac5b92569000608b8001006a01a44b08c5707824ea443a826d09f2012c050914f02fe01440fa81ad25661d1c0348c5727520f0443a84f904da232406582d305ee16dc4bb80b520e624ba028cc5727520f0443a84f900d209b446682d31292060c0288976814301a462b93a9078221d427c826d006a000402588b312b623a445b80b319320b4c1ea80a112920d9418589770b22595a025c8b712c232641e082d30c56045478d8b2107460d340bb8336800300d44b08c9918ae0f0416988750846000431581151e36097c1d18a7d079e0b2c318924915fd000662b93a9078221d427c806904da258416988b31206012c84c81f5129225dc1878051000205fc1d083a707b203ca028c06918ae4ea413683c110ea13e44688933119a2464459890312c20b4c0d98d7123da01440798033027a07e2025c06918ae4ea41e0887509f209b44648423006a2584169868d02ee097c4a4897714fa31cc1e7914f2c2a05fc2ef9073138900d60348117116e258464c8c5707820b4c0258b3914d600d49d48875061e0d7c8f08071115609b427c88b3119a27141318903123235446b881b3144e05fc60a83a71e3a03ca025c11f027e42640fa804b061e315c1e0886d10ea1be42c6909903ea4ea427c806904da258464c82d314c62c341af80711156354445988cd04c6289c48189191ae21022025c11f116e04fc84c8c57078221d49d4877500d2068461485d71182012c370870d088208046f8909903ea315c9d483c110ea13e4034826d12c232641698aef14be0afc793835f115635442fb88b3144e24644818409982a06cc78e84f48097175c09f8c570782047c43a93a900d230a4be5873f0096567c37482bf040318941008a64857f32641e08a5f06be22ac131404b98ae047c9d497cb0e7e175c09f909903ea0f0443a84f900d209b44b08c9905a6163415f96ef06163c6c45988d1129223a44998977199a012c13142bf8b1a315c45b811f27521dd41e088750c1e5f2c6c5873f027e426446085d7059601a40d0836f0452079c0218a6104c7315c9d483c110ea13e4034826d022e258464c82d306be01c445988d1138a4acc48189331aa2069c8f68a2701e6305478e413f98ae22dc436811f27520f0443a84f90c1e01a413687750342032c4b082d314da3f3459085d7118248ac7938af711a224cc1318a8912920b2c4bb813f15760dbc1188229003e079c88e8b2b0efe069c6b88d8b23da010c3f8413f80d2315c9d483c110ea13e413688b3120622dc4b082f707223ac402880f3027604fc717426385ee07d405a411f916e2c1c15f868d1932315c1e0887504be047c78d8262823f0d34b77811f14f9098e169806918ae0f0443a93a909f225244bb826d0d1a32641858591061e271212fc06918ae4ea413683c110ea13e408b896119320b4cbfd86a906ba58541858f1b2566098c2c8825e861f01a462b93a904da0f0443a84f90306102215fc563057e1a3418788b70a2600f4034811718ae0f049d488750eea13e413688c1162a18846d58e4d16664acc79b81ad10560b2c544430f8a2601a408b88b718ae0f049d4887509f209b446085450b1a0c3c53185b70c424acc46681ad03050c3e0348c57275209b41e0887509f23264169835f00e2214c18789c48a8b01a462b93a904da0f0443a84f9193221b4169854506be4784038885315da0c3e6d58c04857f158c03481a1116e315c1e093a910ea1dd43078f53104a0b243f5853d2f965adc15f870d006211a45f742bf8ac60afc7a9870d059211b447b96b700610afe3d987bf11ee5ada12fc5df1389047e165950f082101a616982bf022e315c1e08875275213e464c830f00d21b8408f825f0da5098e62b93a9116e2584169897701421d1c8a7425f99320b4c1e0830f18ae21d408f93a91d0a032c45b896104c643a41d3813d008e097c30d96e301e624044ac88af16820f5440948af99320b4c1e08c5710ea25849d490e904be5b8c312858d079e1e1c12d806908463a141a6886d06ba29f43918631115e299453485452216536c67e8339008122be1e788af0b1a45ea318c35d14fa0d4c458425f99320b4c1e0830f12c2315c9d48263074e011c07490e9027a0f3c3c382bf00d221d408f87750846019c742834d10da18c41ae835306be25dc53e807b0d82238c47e80f30bae303c12f88b195663914b77425f84be297c37c88af8596492212fc7230722097c38387050372119482996e116d602a45328a691e6e2352318cc9905a60f04187896118ae4ea413183a7008e43a443a811f1d0a032c45b8b4115ee0f54318807b11ca255c409c0a106c918c62118c5727521dd403488b70f0e2ccc36a8e4305a6258487480cb16820f5455d83d719320f041878263074e011c074813d057e)))) (q (q (ReplayFast.packedGroup 6 0x6ec0cf81f107061cf2163c847107a216c42f882f058e09e418b80b48cff287c25385731e6e1f248488095108e2c2c424883d294e5e3426b919b0ece00c4a33945f11562a5a2b9c4a7143e025441d88390ae626eca538a3524a218143b580cd0cfe3eb251ac839094e287c4dd9573012a211c2b98ac52336519c50bc933016926ee41c87a313761db425f8273105515ce04a883d107620e42b98de3142e55cc07f8b9a894f287c8488095108e212441d8b0316022c249a68a350cc259f44f684a72b6528d64238a1f012a282458595f903b629f4253c72d24fa40a41c482cb19d6129c00f8cfe943f42444238c668a970254423883b1072287c01784d728fe537c36892511f1a14e428689d9240a152c02b4a1f908e20f441d88391e660f9c1f480412a3e1374bc24a0990922aba499cb4924fa0e2416587ed0b7e129a33fc00d254d180641e883b24ba070c0dc806d0c0200c4ae896e0867320e4382846d08ca097c38385bb108e20f441d87b7067223dc79f85b128be04a433f4339908e20f413c83b307ce403a12fc83b107213843b687331e6e097c57283388e9b21243a6479f8e3e1efc63443378e560dfc4238b0b107a20e44949869267a00c4446937302520cda33fc67f0d161ae23a6c5c918851cce31a8094868f0d1c69d83428807212c3f4936308063a7a2e3cbeb2fce406c69d452782aa422a027c7730a6a40ca026d4f30f3d00e64b082d916ca3e441ea8fe9224e484429390030072013c026893312ee3ac41d482610e99030e0618318895f30e4aff419383265f0c36b81ca86d3016c1be84af00220c3c1b48a0914690da61b48aaf095e0c3c02d837d016612242e388550e6623bc50f83cf2d31287e0598011100228c44ed8a290df2104c208815f02da0b0c02087ef11421984584869915de065c58648ef80220df41728c5107d64724791816d001600243cfd7c306311cce42a8a2900221ccc3cf88ee92db0a5c71848ef90aa28a462b80110df21e5c17b8b0915d62bf457f8d4b24624be408e85f12959213e43a85f123dd1e7e4b682d91452315c37c8797161221c48d483c50f1e2bac0148981143d171e187805b06fa05dc2e3879f0022413c06b89c108261974b6d87530d7112be18784af155e0da402d837d01661224585884f2aba2bac42a8a2918522e8457f8855144e30545b79127242228c44ed8a2921863a3c46c8b5912f623bc53e8b09276a287c2bd90d9013e499250fcc290b2a444c21084f708a9213e4279093143d2bb656283d52c752ac689a912b2929287e5818369109e34642578853144e2dbc60a8a2913f22abc5858ab1143e183c4408775160a2bfc3e691309563175c418883515fe2c14908912723ae1f348e3908515d6237c1e78ac50af2267c76982331ad1287e1b4885314520df450f8067248a0c6250fcd4b15d5213e2578aaf06d2213c1878b0b10023f4c0598a1f06fa21545138c15111a0f3c7854a1f9fa61be442a8a29144e28c46448c1513b622341ee8b0912b62bbc7fe8b0c92b7377473a8c82909f12bc5578369143e0df44ad884f04f2335a50fc4af155e0da402d895b109e0b9416683e71799213e7e9837d10a6289c60a884e92b73f4c58590631589213e585888d10330f3c208430f8b820c3a257ca0912b600bc0bb805b06fa413c50f8a0912b61594427910f0a02143c2e381772ab21af40178819104a12bc33f868b0f6e4cb47d18a6d801a51f240cc84f06fa4a5c504895b0aca443c0bb85c70d7a1984280850f005e0da45d694ed1e6e20640ad8416909f0df494b8a0912b615940bb85c70d7a443c2878647005e287c02d884f08260fa4020853d104a2134390837d131a072c2c58f7e92b7171c1878a1f02ee0da41be8a6d0ad64ad44ad865d05ca0fe2536c37d10a628a462b8e7d30be2bac57e8b0516124cec5804a1f8d1a2abc1b48853144e30545b78a1f15622c2c70f9210943f05dc53685c7143e338c6ce837d30be319a558c853144e2b145b78c150bae0b64585912707aa486a53fc3d52422486a1d0c3a10752044c09d4a6d86fa19d433c804102ee198455783691616214c5138c151f222b141f38ed3052e103a531d24d145d0c3e18795e29413016c1be8177141128d651e887d02e2461c4e04a1f8aca18dc35b479f82ee1e7c671429b82ee20f41be85e30cfe0a6a1b4d83b06d128767fe8cf89413193c4e6c87d1383106413d904e92b7171c0bb944d252e104c3a996df02b61a2a187d4f31086022c187429b907a47ac20c829b08251ba60bb8f6886d3016c53e424da9e60932068c1c506f60b2c3918c2f046208a4ab183690dd2500400f80d119a9256688e81c30ca1255e36a8189309e20942b1929d0ed5252630a8ee310ea179c2f4826f09da044c95942f5812a18d42dd856b05ea31ba497c83f0db21b5c8fc43978bd20e5c4464901a33a2a82472caeb0c222bfa471d2cf226e5b8246ac2510492040407b84d5006122c637c879709522c2457582d122262c02457cd17160122ae5628257149622dc58448938f122c6a40bc62d1fbd155e323855690271ddc7d547f18e5e15ac74a8c7d05961fbc73680408eff436c74b87ef102d1d1e2c2910c8da70b2c36946e98e52071418b88412a291b4e1c3945a8d47224c7b286a28d5320f443f86919eca21f2340c00f006119b641d85bd29fe) (ReplayFast.packedGroup 6 0xce212fc19f00da16ec41d88391e1e1e7a0cfc06d033e16ec601872b15b201b40cf825f107a0dfc18b97810342282413a81db0b7635fc41d8f0f086220e45808b0914c21b0c0098355040e32944918921088232545f28963264a1c543e28e65160509d6036819f14fa097e39683832365067e03688491946067c47b825b00da16ec0de41f18e5615ac0b98ebb0a76487a0decb01152e298450483510d86211c4008b0b24fa44cc53e419f80da16ec5048849107616bc2208b01152e328c93e8a6114fa076c0d680b7181501b68e2806d069a21741bf83890716067c4238b0b22da211c585851514fa28240ed883d16122b6453096af152e004c1688dcf079e06f40d089b9040e157c8a98922837b20f441c87090e0e11b40c487b080db01b40cfc847238a319a036c06d03ea16ec42485150042229c28a80691412211c58581db033e2bf45828ad914c219bc3e78355002607c412f87151dbe20cc6e783cf07b60bc404d871112a2249c0de425f908e2c2c4fa8ba3117e293c104888b055a20620f8ca0903b6211c585871b1d5e27d41e788bf037b08240dcc2ad0821067e28a8a09108e03ce58580d3a2da024e0ed8889149a253c6e487151dbe1c6c4198ad914c20d546e792090e220f6c04d82f080db29f442385bb238a21ac3938c6680d30254424883d107620e4036873313123d442dd80692a9e5a340498d5504fa09dc1d980d31446307a069cf51071a0a945dc968907ce5b2a049c09500da3d4439980692a9e16ec4c4915b183d01a604a806d1ea21ccc41d883901a601a404980f30da22d5c8cd40f380da034c399883b2efe02542dd8f51108e20f428680f30ffa1d641548f332dd503ce03680d3212201a404a8f51012620e45ab91e8812701b4069873310765dfc04a85bb1ea22624423883d1072024c78780f31b161b44a5d84d7006206ec7d990b481e71434018827d06fe3afa049c06900da034c399883b2efe02547a89091108e2c2c41e883928b2176c562923d0082024c28680f31e662e141548a2081271ccc41d977f012a48f4020883d10722e72034c06d01a61ccc41d977f012a16ec4238b0b109220f441c85150126288c034892b1b2200844dc876d0ffa317c562969d114e5e92069c0950b763d44399883901a6024c51180fb08da417c0348d911372097a069c0950b76034c199872d23660bd41c18a0281a7034cbec874c81a702547a8873310765dfc83685bb107200740b98a0323363c3cbc68f371f5d01b604a806d0b7e034c28a8847107a20ec848819f037a02d456281b90b62152c5cd913d0e5633aa0dcc0d3012a01b42df81b9033e424428a8847037a02d4562883d24de3ccc1f3804109ba0f3c5048b0b1072183c7b394a72b7e5bdc79a94590f921dd47de8b2d12962a2a0ded091012a01b40698515108e24cc63341b9907618f4645419f908e424404a806d0a2a16fc1bf921518cd03e6541848b150d034e04a806d0b7e034c07c806d01a65f6403680d30e5602542df90dd0056211c41e82c924fa007405a8ac524de05e432c80410ac212dc41640f986fe4852069c84721220254036851518cd01b604a883d033e01b484880f903721dd43d9827704fa09ec584961f067a28244238b0b107a2a5c06983b9158a2d9445b8a4a81a7211c54b8a09161603a40de80d3158906f6423833d161620f441d83b3079e3ef430781bd227a3b342d8885f083106f64238b0b1ebe0a0c5268dc9067a3ef43078a0f107620e42e18b050b6203ec02b8bb903a60e7cac541b981f201b4848819f012a28244238b0b107a20ec41c98570342070c0e382750372183c0de87050e3e216c19e9621152e2c242d983b305a2019c1e78b051ebe3ef449f8779061a0d3c54241bd837203e40cf883930ae06f40e3806d012a212441e883b033a11942d385ad03e25b846758fa51a6202ba0f8c095033e119407c883930ae070c0de81c7108e5774b0041b981f2067c41c9857037a09e40e381c300da02544238b0b109220ec0f8819d2a9e119402b95dd0b622b14b4e85c309c65e9207cc06d033e02544238b0b109220ec41c94a7058e1134c2b81f1033a553c236846500622d1489b80ff01f216c40dc8ac52d3a217c2e197a509421014791444d833e01b404a94a710761134aa7846d1aaa00c442f80ff094e3a2c92844a7908e2124b6f8f22889b067c03682c7012a529c423883b240a16bc42f85c30ce644f47c5909b30160102163c095294e20ec163844d0c16553c2818a0c889b0254a53883b1072355442d885f185e1134a3392050bf2015c9288fa90c09113641e8703062d0b1e04a883930ae06fc0f8819d2a9e119489b8c6883e320ec41c935f0e0901b60cf8095107a20ec41c8065125607c4a538d8b24aa494426b8031058e02340df88e3226e01b4b1f42c7812a067c41d8065107207c4a53925524a2135c6c5892b0c0200c442381c92c02073407f90f1253d07c60cf80651256211c41e81c3038e09d40de8b7b2c5a58020cfc095108e212441e883b1072287c25385730fd6121433f802f0f4615b40cf92511e6a1dc4b9b8ac52c8a09cc0f88021016a113418e92e9139e52ea0f8c72d105d067e50f84a70ae63cdc41e876730e2129c2b987672336137c50f87eb0cfe00bc2b687a30fda0254423883b158a0b1c2d98a17012a212441e88392976)) (q (ReplayFast.packedGroup 6 0x81454b4197832e2baa102c1bd012602cc504883b220a33ac93e871f14fa418458041bd81260e2c4238b0b00c601a47e98a0914963e444468d9b11122b141e78b030f921f3c582883d10720ecc1248b71076a104c791816d1f5e3bac0184093908e2c2c03180691fa628240de8a9706fe08140498a4b1f22223456283cf1f422d9a102c0f3108e2c2c0318aff00d223147e9883d160a319c6f0986115b215c4352409398ae06f454b837f01e62c24423806300d223147e98205012616fc3cb8aeb066e3facbf74093840a06f454b837f01e62c244238b0b00c601a44628fd3141220f441c85cf0a2e1e7c43887752f9624cc18b8a7d2f0239940494205837a2a5c1bf80f31612211c585806300d223147e98a09107a20e493e921510d629f438f81db012657e43e488710eea1eec3b641bd94c203cc584884700c62bfc0348afd14120bdc1a882b1040a30a462b902b11322bac28a85bf037a319a102c847161601a457e806315fe03cc5848a0922462b147e98849149622346cd8889079e2c0c3e487cf2c462dc458281f30e56081493e8c3d059612b44164205908e2c2c03480f31612018c57f8fd3149622243e78b0515fa28248918ac5111a0f3c41e8d9b16060ecc16882f7118a29f44dc905f160206b465f83c704090ac64238b0b00d22bf40318aff01e62c245049123158a29841a882d105ee23147e9883b10722b646f08b050562366c4448b030f92588c6f182bf24fa072453e905f00263fac5808cc9035a47345758ded12450afe4238b0b00d22bf40318aff01e62c245049123158a3f4c4628a6115b20ac444487c9111a0f3c41e88391b362c0c1d982331bc22c146f196231e3e377466088d906a20b4417b885b0b9e24cc14981c914fa0ab482f81db002608247f58b01124625dc0d688dd20d50ac61a882d1149a292c528894f18ae276c904889910ea4af41ed8f2103c2373a13ac9d712b5097e41e9088833f259462b86f91c5a21c443a85e90bce1e443c78113084a147482040f3941203cc16882d9158a05ae0bd8a9681e710c4423806900c63f4c5048b0b02d603ccaa487971bae05cc19e8891149a292c5278dc913f228545828aff15fa2c045818f430afe3b7c8b187771a8222946c1919881e705ac2188847161645b4079416b9412211c58583cf07aa1aa456240f3908e01a40318fd3161650c44488a4d1362067c0b58aff15fa3fac81580f3152d067e0cf90211bae3bf20cfcaeb02e721fc82b865082d710c45828a5113b6211c03480631fa63fac43f860f15fe29846e9838b1de22b62079c37f10fa21fc0e887b880c701a442480630f2e03cc21891d31a520cf4810816b16ae40fc079843100c605ac5ab88470f5a58f4504416b81e634a48e99021086201a40318797141220f40b5860f0c9a21f43ba827d04f6587c54b82d1122230c457581731602439c4f780750b3505ce1c58177305a27020b5c87f01e701a4504819f04ea2c2454b82d109f621244238a0900d2067c0b5817303ea008412f8b0b00c609d4584887b03e203cc5308a0903b607d40348797108e2c2c03a8ad91c6a314c2cb81a1135a417c5f2828e83e3076c3cb82bf15fa2b6454b8a610c3619bc1688075002623cc2cb809b135226b20b9c84702e60e2cbec8ef118cd05ce0b581f500c6211c00e8b8b0b8a1cac2b5927f02e607c46378539081a1af20b5c06315d601a457e816b04632d5c53e416b833e2a5c0cf80631412211c4248b0914fa0e2411886870e4e0c4c00f8a6102d601d40d0922f18563d82118c1cf18cd067e17a82b1108e018c0cf82310042097c13a80690f2e282457e8ad914c22c2453e861b06aa004c0ed82c7269a0ce40d0820712463254614859521a6110419942c78c3601a403187971412211c58582c7137a29342f4889101d20f3c1ea8b6715890bd6158884700c6067c11882751612211c5858069057e008412f8afd14fa19bc17a439f97ca2dbc679433980d2018c3cb884920be3b3c5808e1f1b8d0bd650481db15b22984009835500d22bf4400837f00c6211c58582f50f921f949a68339147e24941c6c20704120e0e13282b4867301a457e861b15b21e5c41e883910e21dd43b58cbd2d460ccec278b0085eb018c5048847161620f41638a4d11162d941e78ac526e602445b342c783b6004c1aa89b1124a372410382091dbe099440342b1908e018c0cf82310042097c13a82f700d21e5c5048b0b14fa0b1c58481db15fa2b645828a610c361f3c1aa801305ea26c4492894f1b9248bc9a8820919e61c6c03982b1055e2eaa17ac355142628fc526917510ea2d9442780c1823201cc06042c7908e2c2c1188063033e008412f8a7d01a6282212fc84904bd08c641e9861108e08c493e8c66846320f4c30884700c6067c424885b0b92007c633837f059630f4118818d280243da13ac06315d5097e2e488a6833f0dfc5ab927f0f5901b659484311659018e12f8a97108e28240cf806d0b7649f42188b0904ea29f438f91b3069a2c2c1688b91129a254445b8ba3158a018c1474275908e2c2c504806d0b7649f41ea8ac500c609d44fa828f94fa39cc5814275917e067c28a8ad90b7601b493e8a09079e2124651819f0e3e46cc1a6883914c229f400981db040e08240d082ad051e4a4c5e8406384be01b40cf871f00d2255c031905f1372) (q (ReplayFast.packedGroup 6 0x21b45de8ec11865179654b80630cc2028c7e990b9158a22dc4f6894d05a64e843d88b03094e29f42f28749155e11c436581db17220f3c6be45e581463f4c54b8afd09ff018c33090b9158a0f043d88b03160a3c5451c895f148227f43bc87b9094e29f445b8a1113da221475c96771f360abca9b85e52c29028e05183890f62018c76081e50e4e270c813801f0f86529c19e80111616160454b886d0cc24194b1f846508da13fc01888ab176244da051ca7d152e004405a8ac501462abc1a782d10f6216045858b0300c619843ec81db1b9e0f3c3dd8b01279e2e6454c92e308ca4134339838b10c23862339c011161619843d88b030b0229f405a8ac50fb2028c55781db0f762c0454b82d1069e373c1e78063279e2e6454c92e308ca413438f8b050d96219c2e1871513da315c76386728f771b2cb3e904881471604031837307ca399c17585450332028c0f647b180c61984a988fd31616211c2c087b100ca147436a87bb073259144228ac509ae53cc4df80b4908f1984a988fe68f632c043d88ac5110a3f4c031866101b6122c5828bf322d11ec64428fd300c6198404a848b0f622c123fec77913f628fc56347f580de2de23f6c0950b023f723e2ce8f05611eee03180950b024d6466d47b980c636a23d8c0690b0207348a58f370f460924c1493592c591e7e44f889b0fde511a3c0c3f51cc51d661be90b686eb02241ba435d88d624bc721425d86ba09722acc83f0b610dd61c389dc83e707cc81887ed0ed909e65848b01160a319c68b8e3884bb06b461b422d8f963e6c998909d04ba20220f4c01b06ea038c02081e9045a00c423384b90a0e16ba134c0a704d1038e00d83750ab200c49f5845d045a079c5b580e2845b08b413c822e8ab3119c2ac84b88da32dc474f450d843e21f428686d08a4f087c0318c512172149c6f2474d8cc254c239ec6c329191cce4158563244a0102381c02f0592092487995f686cb018c1b98c7107ca0d944ba46f98faa2d62368c43106fe273443f812b14791a862dd97ae8d3752044454687a03e291c8de454b8db2152a33fc6d70db21efc00783b48cb30fecb4a94e702b20554a02427fa9d21dac29a827e8517018c828821f07e20a2a30bc21f08620fc42b8460185824b8a2edc03f007609fa21cc01101260edc1d984390fe9162e2c58f888b6f582c58145ad86aa2e422d0d14922ca0a82253c3891b790db63bc84a6843b10c41b696a7239e087463a434787aa15b2176c2ed068d166e29d84848a5b52ec4859464896b11ac25a84b90a5a4cb483c8f6c8ae70b944ec928c8ae3018c85743858b860e14256456da1aa59da286c063202a14322afc7290ca61ee44ac454b8dae2dac8fd451d80ca24aa28ac6d515b514368e7887f04f6194227dc1b72dd113ae171917089c70e04a9d44b7a97616c2256c08b1b4653f42ad44a78a9e22ec6c144a1908616da226ccb71106194416491c0886b022c1c081c5063d109603185bb19d90ce60318c5c866f10d4b5343338e761c32192c83f0b42156a189c1c50e52447217ace8f23a90b1e390911c850b0224097425f8dba1dc20fec1fd0d961f3c6958889149a292c6e489f90e2614747cd41fd96da36b45f8825f1996051446c891d16b21f3c7cd9331050a28fc5208dc9191228546c0885310120c940c281fd03c50a164398871024209842758b8084bf1b2c3e78285149e471c143828d04be3efa142c7cf142a2e8c40482851b0106a63e78a2f144e285460a82871011067636b86d92f85053e2c293dc826706a41e38c46820f06dc63240cf82422712062c3cf1ebd01a6083800d00d248f4082801107d2432c099814f1a6e58fc307863f0c7a0edc13b8273018a05b46988411069a033c2df88611a4a319a067cb092232498a062c3e9020a053c1db963f04e604cc01e85810c1a3a2c1da82eb107a21040ae840f00be033c06285b2829f04cc1f490cb020e00340828581029e0b1c93c85b50b5e06741db802b04e651ec9b742c7829e0fa408294a7076e09cc72b42bf8f023412099c3e9020e04142c084df2286529c12483b6820f04149718b9680d301a4099810725c65382083c2bf020e2dec6c58249294d0afe23286d700d2041415f819d2c7d0afe4609772833b003401d82c680d3041401d858100d24f3c0ce94a72c7e450c0ad82bf09be0b1e12a90fa857f4f3c2c3419d80d204142c0819d08ca4b8c0fd96cf0769067608283e9076a210417297730e4e5e3c350870a826704140ad963f0b020afc099810502b658fc0ab8581033a5b3c232810725c62b94b7042bf820a056c69b963f0b0216b4099c8c1007a5dcc63186d70265070682981bb03820dacbe18b6b22424a02158c7870f0a232212fd7cd142108162f785eb20d6185c46641bd9fb22a2484a8aba832f16045cd40f3837e2632049c3eb0d51018e423806901e6018c7e98b0b10722bfc57e88c51612024c0de8c5712ca065c5828c67040a1e5c97c8e2d0bce37843ba8b0309762b64916876b2f5a172c392801b0a6212da102c84700d203cc5858b0900c62bfc7e980930166065c58287cf111229444ed8a4f142a29344a78c67037a315c1c588c515fa282428a825f15b22a5c2a7916705a23c9c8d38db90d361e3c7fd8033026a0d3c77c4197837a024c05980f31612018c03488c515fa2004bec819722b2) (ReplayFast.packedGroup 6 0x217a206d3011d26043a136caab1d262ad207ecadf1ba64aca02ec5a90b1a02543418aff01fa09b4395880116162bf4332862500c62fccbec80b5158a1954444888d0f920f3c14982c9058612a44388775104a01742b38561081a4afc02044a98cca37742c68577147e290c4d889db09522c0486186c31e3e217e90e88d880bb21c493187751db220942b385610062010407b815d076a02b402e46558cca15dc3128a4d14961eec4d88c570b2e2c044389231264621aa2d4caff01fa09b439588011616163404a8afd0cca15dc43686550c4a018c0d88bf30b52213c562885f149a292c3dd89b118ae552c2cb8871246213dc435d4ad10d301d47fe485f8cca15dc3128889111a1f241e7829305920b0c2068ee5125200c442f87751dc632c451c8067126e37dc097485fa4e6209242ec355035a30b2136cb0b0b1a025457e866510da189435287ad27fa5164168826d01662c14910834f0f9e076c7028e071112373c3c8878f079229441ed83dd1ff63f1c8c8426d90da4ff416886650aee18945d9847100ea355c5be8c81196244944d68c290dca09b41e48c1513aa217459440fd961603f443697b915fe2c2c2c6809515fa199442f82f701fa1cc4436862505965f6414987c91112293452589b11161217e2c6809500c64e6407e8aff1616163457e86651d82217c44683cf10d2218454b4869961619947eb8ac490c32d9c172809126e5217e5258c57115e2c1207ec0631d82018c669873115fe2c2c2c686250712028c04a879701fa217c99e8a9717ae57fa42fc6250d821b54ad595c130c6440a07ecb0b0c4a2c1407e86d523c503f655780fd00ea298207eca6105a218941a880fd224a275c5268e75078e21766ee8fc890b71b0c3c489ad136626c450c8b93147e31fc17e8876909f018c85d4659812a2bf22fac6590be921262bb8c2918ae25949a8859510ea38b4221811d119a232445689971489211e5268a4f1362372450a877ba33e45d440345fda5ce00ac82d456d8c22371a2a4d36f254d0e762a48a7882f72c242b6839d02f642441b2417ba1222bf443e877523a634a48e2817b0bc210c43bd85fd106a0b443578a93153e2a544ce844f10fe279c3078dc48ef72adc5478ab514b22aac55686c50ef517f684891c50f2e424457e887d0eea474c8e28d2902f62bac2fe8a93153e3dac54e45fd9a52018c8e291d315d6424457e887d0eea1a3421891e70bfa2b8c5708d8914f20e2468f88668bfb40845ca4347952e2c0c5828aaf14fa11c41a3439d961215b48f3909123a6018c1ce8e6f06fe1e5c3708ad920425234575439da38a2b14575909115fa474c2f084310aee0e7452b8a6914d6358c169956a873b087c8488afd0dc210c48e9833d161617f45718a9315c2345416986c50aee286c4828a4b13fa0e722fed09115fa15dc370843123a60cf42279021108e01d42fe48478aee1b8454f84e71c4e26747b58d9513be0b840398846873b1d3c3a884c3098a130411b8239046a0e7450c89ad10922e0430e8bc4909340f45ac866f28610e76170839d115222443378b58908f2f0c50c874f0ea20b7c26284c1046a2dda251c4a316151dee2bb91548bc3018c2ecc5c9201515b658485c517fe08c603185c510ce0d3443187310e4a087c58584311936474c19e8231079e50bc562969d07aa2ae455b8bdf151e2ad453a8ce11b9a3a32118c4310b8a087c03188630e62219c1a68c9b23a62c2c1188b31150e2ae45508e7303b60b4474142318862171410f806310c61cc4433834d1936474c19e8b0b04622a1455b877b153d08c611885c500c6218c3928867069a326c2ec86af0ada2ad22ecc4310b8a424410f806310c61c94433834d1936474c19e902115fa12245858777108e2a3c71e81ad13be27a460a8be5178624dc45f8891195a42c47bd85890cde237c2f085d9098a262c92548478862171410f806310c61cc4433834d1936474c19e8b0b0ada076cb4e9483285e198464e47bb9496259452689b10c3a165c08885e88f73146c76d46f78d8648a46ea442380c6288c6e541b18e4a19cc0318c8f0362108a339c06324f517e648f92808bcb27b45088cad1dbe269469c44ff89fe0a2e145953089ff0fc410f8570866b06340f642e787fe0ed2066c2e72685028e0518fe70bca03340088afd066a13fc54b433580221794066806317e61c9419a45e58f622c0c0668b050ef2028ca698b0b00222bf47898aeb160238b43628a3f13c626c42f2837f245e4e5437645e580c6198406694d3161642e456287b116062c140088b010d8a028c7898e2d14721ef49c88a96819b028c06688851fcd16a603180db98ba02d2066cb0b00c619843cf40a38f622c0c031866101460dfc0668ea3277229f45de80db0f3e2c2a06dc661110a2c043ec8e73290a3f4a066c0a30f6221b433085e51fa62c2c8bb94d323b6036c37b86730b5253cc23294672ee617e406645a98ce61bdc1bf806301b621a4617851726e652ec2d485ab2ee617e468786092cc600f42424673908219ca37bc06305ca57ec339cce526e5036e03180db1d9e1bdcafd45e581460044b8685bf066b2bf43d88b03160a0cf43bc8a2515fd028e54b80630cc2028c7e990b9158a0b4c1e08afd0f622c0c2f297cb16021b1433987b9066a1764685467381462c0454b80630cc23f4c85c8ac50f62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29cc5f180c18356201a05ec0990186001c0e78433017a0e4457e861b0aee200410f8b0b262e48c4137819f03e22a745498a5714e61e4c00980c123dd07c6931873f0b1a4d4c0f8827105a2243c50c8905106e29344ef89ad1746254c908839d20ce37520f8c6af256613dc8ff419f800e10cc57e9317246209bc04c861b24c61cfc06181cf1002086c9a986c30d9e2b7c5338a832566201c27b84f3131d02f657e861b0aee030c4008ac52d3a02f47108875262e2a745498a5714e60f141e18793089e004c46891ff222624f43728923238502f6b4e8ac5000e087c5858a3f017a250c4a7890f1eee1c3c9ec40bd947e28e44a18c1516ca3dda04cc0bd0e3e018c0038865069a33b42e4858d018602642198339043e2c2c54b8aaf15b229f453082d103b607c462992b72bf102f604c84330672030c003821f1616018c53e85d9152e2abc1a7858d03e2034a04cca97000e087c60387270e3e10cc2518ac50132406c530409995fa186c2bb80c300c601d453e835b06e631c404c8597136e23ec05e801315b1030e00385c5043e06c406141138e5615acbec8b57210600747e540c3800e171410f858d10da0254061811316ae067c152945304e50a9610f945884e72bf430d8b0504e628fc438827f8f122c02139c9431602298453e8aaf03df06b47b0419f800e17140adc0632015044e0318c270f59030e031928280bb07bc1528ed8800f044c02e970d000e172c4368aff00222bf40ad8b050aee18942c6819f1cf1001e089805d2e1a1ac457f801115fa030c0ad8b050b1a173c3928aaf16023fac003415b822601740ad872b0d61056e02e81130b1a018c0ad916b0e3e4f0a0adc0c300ba004457e815b04fe09cc562427faf9615dc402427380ba149c089415b80ba044cc36801115fe18942c6806310da339c3f4889d02b62efc29a82730eea1e8c798827f0b163eb445a857284ff210436e86db1dd2020418e427399ce14d403187e9113a1dac3b78f970dba09cc2939474830352547d740078aee189468b92690f123c4451f8a4118ae508c6a181811b9228548c782dd0892114400388a9134a17944cf8b590f96199c2648f488227030c02e801115fa15dc57f886d04fe044c4008aaf152e09e47f590a6822709fc08980c300ba004457e857715fe18945828aaf16022a5c7f582d114325f644d68e9315b109fe089805d06f2044c0cfcaff1002030c55780a300ba004457e85770c4a1634031886d230a129c56c96fd14fa374c1f186d52a62076c4eb89d504fe37240cf87c90e350de6582871f1b49044e54b8a61018601740088afd0aee2bfc3128063022611c44cc8ac51bca42e48458aaf05a22df436590ad21f62c0c3f4896c822701742538b0100ba004457e8a6115fe40ac0618625071215dc03186c310b62df45828bd905961e7c6f283eb1e1a422a061c05d0b1a2ffc06180fd0b9d036699f859481872ffc2e58ad9014601740088afd15fe044c061837901b22c021bcc6251bf2374a061c113014601740088afd0aee2bfc312858d10da030c5828dd313ae27546e4876318ae4be40cf826f0e322122061c379100217d456283c101b22a741f88cb508260b8c0614113814601740088afd0aee2bfc3128e93135a26c449b8a3f0bd2345c58285f5158a21d41cd8dc681fb0dcc62790c10e5613fa06cc06306f242ec582405d81b201740318ec101fa02d408940fd95fe2c2c2c680d900ba301c04a8afd0cca15dc39580631d821d241b9886d0c4a0b8c204869902be45441c583352fce0f3c4468a4d14961eec4d88c5712ca5fbc2ca887110ea179c3a284e90dc609bc07e438b9b0a0172136c665182a24dc4468ddd26f617a409e8cdc822716345628111812a0d9206cc05d15fe163431280a3012a2bf43cb811129f2044c52580d912ca0bac90085e88227028cadc411190da319c58583cf2c7601741f280d99496315c2c680950f2e036457f8625158a5b2405a86d50e4e4cf206cc0a31616036463c8b0481b3163404a805d10da29347e2876280bb163432c8aff0c4a2c2c06c8a4b18ae21c4332857712ca179c276887504de17a40898a5113b629346e4805d0dc2044420f8029130211546e98e9d1b1e2522088c0d9149a26c457f85772b8d036657f8b0b0cca15dc2eb805d0b1a1894031826d245e1654033844101b2613c9dc884f0716366c67440d9961622243e495c12bfe1b540c487050e161db439389b906fe0362078c047022203c2136cb0b0cca15dc31289ad136224dc51f887110ea09bc2f481130bce13b444688891bba04f4290893480bb017457f8b0b0c4a10cc57e85770cca10345558ab504da1b0c6a289ad136239d44f887930f2a305449b8b81111a37742f4813d16b1103657f8b0b0cca15dc312840d149a292c5288c5712ca276c438926310ea179c2f484ed0e7e044c13780fd11a21b0c4b5890f1ffe0b441e5440d95fe2c2c33285770c4a22344448f91079e1f24562840d135a26c449b8a3f0bce17a443885a924c510365858aff0cca3e4456288890f9222341e785770c4a10342b084a9137a28fc2f385e910e216a625d80e90eea38722b0c7cf1f3112a657f862516161994444840d0e7e3c7c6ee8577100212a456f935126f616545ac844312f2268426485e71e92244c3cc8a4304de21d2254cf1f0cca37742bb86c326f6) (ReplayFast.packedGroup 6 0x574401881970a5e066447b86828333018c28885ab2cb61a0a0cbcc6700c631dc2ae958482f316ec35b411180c616048a585811ee661e426e94a70c1a09245e083b910825bda085c11106ca042c1b9878502f20d94175811100c61604422806923f6065c1e7985503321b7c80e9464832f0d948488b0900222c04be582eb0222018c2c088450d822c2c7af89df14721bb43759263034211043078d850b6a548489e819682f30f940bc419f8e4e1cb4344417980c60ddc1b282eb06420d141da819f27d1052e0a581788f0b018c1b98c710a8a0f9408882eb1dce2a6436b946307691df679e8a3c8ef71b6c3af800f07711d8e5848749800e2baa3a3c5af19f616d23a2c1ad21fe0974184811d08b5154e2a785528dcf1b749c9418583c606140028d6880934db478140458092011224ec2e30ade12722fcc36b05c615bc83d419d8db220e40ce8b6b06d617e2277c8310dce26ba03cc8cd2156239c03c40c7818e491c2249540874308f41d0445389de114a399c6d711ad1c6616b88ac8e1f3f1c87c409387d6024c44f889d211642b440a887c8ca70fac04990b9113a2e3c84544978e2a1c6c366847e887334d46eb83eb10fe21f4328865304ee10e2227c44f0d8621442a78da7254228a451781ad035e069c4c98d75092e0c4483f95388dcb0a4466e46e38ed612fc41446bf9bba13b2359c76b199e14245c646558fa23b222a6c54d22e50f2e1ed9340804b09bc4b389a714020f2c012811d023219543cc468185ca196618e831906f6072a32ac59d089e04fa30cc6290f0a38022fec787078628ea1a1c36705c60d0a173cbed16bd05560aa82e6896f114491d43a78ab60e9c25b441b90a628a464a88cb145e2e8c50a89f91c7a1ddc958874f101226948c7841b23ed177e16585de8beb0b4489345e98ad61c8441245e5aab61b2c3f18e7320de490c6cd4509849e092446a804109a251bc34044fd8a1213f22ecc853182e421208bc1171875172e2b18041140e0fcc16197908b931ccc0ba8f308b8f02444ba45a9a3a621f443f827d1a45160e1b382e32a1e103c7ae814b00760cd41a04375abb60dd42d8818d10760bb2271c08b0b22210c27194fe86eb156c63084b6861f05dc2de8e0918920c3c0104273a35a2fb4134cf1d03d31b0c3f18b5e81c717041ba826904e6006c0f480e30b063f52139c5c10e5e09ca134c16d04d10c0e376830310e50cae165982a85b74e0c16d832a8b1704748f745738e521b546ef45699d3e39b4b764561961e004459740798b3246d403c4521800e2c22120c6611fa6529c12044ff8ee21db49be853727e1083e36c820e896f156c25b44ed9462276c0f890c319b913a60348d8b25c657741dd909b049e010213acc8903e209d2254c615179508b67cd8589098a08b2251c9d7147e293473a869710e221d45b9957686bb17041ae449f909645fc68340038006494a238c4f7256505362b1856921ee31240a6817519421df2219c3f51b7d10367988f37104a132c24f803109a214fa204c17706d60f9420943e3833a54fa1ced06b0bdd0e5e41e85e287170b2472b437985a2234a1adc56b0b725c643a990ef0d7a0b240b78ff285bb1c8423585b90ad60a9425c81c300390a96390846b0b7215ac47b8747176909ce071808f008109c626086190bcd07c651889db144e30545a741d586ce15a42b1950f1d69073e165982c8073289c5b78c1514524f640ea803883571c8c16588b925e5067e8c08094818718a468440c19746372452787fd2b8102665a681fa800f030404c80c3000e087c585858d00c652d40cf8c5d012a29f457e81ab147e29044d88dc9142a2c1456c8a610f9e1dea0d5c58d01320dfc003819f012a2bf410f8b0b00c63174a5a80c1018629f4918931704de06ac0e380d702ea00c42728b0515b229843e788470176222c1e7981710c22b120cfcb01000e0264061837f0182163410f8b0b08662bf43cb861b039e28fc4d8819e839f4c5c3c4873d15c506ae18f83170bfa53ca0cfc86d1b6a3eda022c0450659030604c80632772163404c8007012a2bf430d857700c652d475180c310da087c58581cf17e60dfc64d81f101821dd4be5819f137a28fc526923103563df403382710dfa072c4d68317059e3fac50c41ab805e0b2475a81ab079e393c41542718122087c5858f4d1b5e2b140ba812d072e106433088230d7507c603194b51d463614171833517d6171c02a41cf8132018c751858d012a2bf430d803b039e1f2479b82a70552498cbf3964a839f163404c8007012a2bf403194b51d46030c1bf8c9b058606ac4158775018106ae3598418833f2bf430d8577018616344d885970b2a2c046b186e3089e1e540358073121e2aac16d90aa8183186c2bb858d262e32c451f89e3136216545808d6308921144227806b00e64a2453c40bd825a1afa04cc43315fa15dc0cf80bd25e2030404c80c31711067e06180c1017a0264003821f16161634436809515fa36c4a2c85770c3601d437e89b1147e38841b28ac4818302f480d8006817b001c03185d9000e026410f8b0b10da5ee404c80c3000e073c05e887b08e229ca05ec43315fa186c2bb80c30132001c0e780bd147e278c4d8819f01821b0c6ab8a668183186c54e8a9314ae29cc36480c121a5067e2bb89b113c6163448786af04e20b4416d8a9314ae)) (q (ReplayFast.packedGroup 6 0x56e03197ae8183018c0bd800701821a8457540c18bc202bc17b804f011216ec060894713ed030657e806302f602bc0448dcb0b76087c585804f02162abc0ad8575160629f49a686f71ce62c0438f80c11609056e057821f1616042c55782d1009e056c810890517460a3a0adc063015e02246e5810b155e0b44027871f01ab0cf453e94cd1ba102be0578a9702f6001c0318e6f15d502be0578a9700c63b042188b09009e0b942938ecf06fe326c9dc8b0b03424dcc81097cb2f022c0437689df1ebe0f3c20983b702920352057c16b02022a5c767815b038a02bc0f28afc82b7042c58480a302a7013c080833d1cd22c2a094c18f05dd044610680d681ab03547ae4101809e0fac2b840f7a14a08ea057c04f067a2c24be58111161502b689e86a68133013c58480a3067a22245258c5716062c144628e2c81131d240bd404f8112013c0bd408981122c24027c007009e2baa044c87d009e21fc3d284310f56183c093809501121df41dc875b0ec2379404a8f7316163f4c34183cf160a2bfc4468a5113b62c0434b85411cb214fa044c04f01121eac43f81270eb60edc04c83cf059e1e9404a8fd30f2e2c2c3e48feb286102663f9961a81131eac43f804f1e0e022404c92e3285e0eac7b984db0ee50266420877a811321f43d58f4d024e21fa027c04f01123b642ad408980c6452c04c8089015e04048348f3703f6375c63340998112013c0318f870db60ec407b8771085e0264954913a813302240318f8707621b6c07b8771085e13548a5809905ca02b43a38dd70cb502b604480631f0e0ec436d80f70ee210bc17285bb015a16ca07bc08900c63e1c1d880af0f92013c3ba80f72552143c3d5803104f604a40a989892b7a002a094c04f0112018c7c383b101ee4aa409441539612183c3d8865b1c0a042207bc0631f0e0b9404480f70b6a16bc0928cfa81ef018c7c382e508c2119407b803104f6054c2d8901526dd054e044804f0b76170cb7f40f7815e022401580f71e6e375c3e34089815e013c044875b076d0226031804f015e065c7c3914b0112054c0ae85b30b6a375c2dd815a82bb11840c4803082b716fc03180991f0e02bc2d3865b09aa166c300415380c6013c057819701123e1c094c2e5015b06649b7409982a62dea044c063009e02bc0cb8f870db6452c0858099025a022409483b709d2220402f824f0ece02b422e84650b56056c10f815d00825eb4031904b1b95057629e85310d6d02b6031804f015e065c7c386011ede14ec0bc409980c6013c0578197013210bc3b392a90b690266031804f015e065c7c380990b7e02b483487f3090a0b042d38200815b018c085804f015e065c36d80990b86017c2dd914b0ee2054c7c397450d0602b4440812f0b6a11940b481cc815b169c095860102ba14ec020409980c6452c02780af032e1b6c3b8815300563e1c7b785b10132117432888f7025602b40adc15b0d0605740e6cf3718cd056e03187e91bd2396c43140ad8216056c0564197a5c6379c2ff418990824b8c2178f3482f316fc24240af815e05e41d892e305ca2104031804f1db2054c12782490ab6042c5578dd71bca065c34181cd0b86017c14980670b564dbc016812902ba010426d876b0c0211e40c48a211d822a5c5808a7d1fd62f9a149c063021605e4420804f1db2156c057824902a64b8c1728197039a170c02f8de50d060ec412782930b6a0d943b584d509b600c490b804086cb013c76c855b052616d4031810b02f22104057824902a64b8c1728197039a170c6eb8aaf0eea06244f58ec1152e2c045308a7d03b606b46624293809e3b642ad80af0492018c0a9817910824b8c1728197039a37943418dd716121ec41d8824f08c2169c51b842f085a2d44018812f02d2010429f8821103a22541498afe839b375c031836508c228dc5a881cd006216c40958863103e10521b2c5af1ee2143c280876a839b375c0318461146e2d440189293103e218a0cbcdd700c616ec47b8dcb202a16bc2d8936f146e2d4440f929282f3013c1da80af00c6013c76c8a990ed2156c7c38153049e09240078057020200c4020819711ee142c28385b30b7e05e20cbc063009e3b6454c855b1f0e015c0578249001e00c4127810100821da40a985590b6a16ec2df850502f3120c29f8de50d05054e127824900d20734a5380410a6a426c64883b1268d02be0278ed900c602bc0a988412cca4b8a0a9cf872bba0eea057c0af009e018c1d983b705ca405489e40af815e054c28785010edd054e02780af25523b642ad8dd70cb60ecc66785bb25c63cc451b85b2815f013c76c855b00c616c42da85bf246e1362027c063015e0eb40278f872bba156c66d800f00ae0ebc6eb8f7307d64dcc0a98c6718ee3b0479884d90e061dbc1d285b482a7375c3f58c66809f018c05783ad1f0e0ebc8a586dd0b02054c01684e11bae013c4a081892b99013e031914b07d6160458580af02a60eb47b9812701062bf42ba86dd1f0e0ebc07489d9009e12ec29581791fa617bc4b28a4b2c4502be7a680ae82233de49c240af815e0fac5858dd716123dcc0888afd00c63e1c36d84db07561dcc3b887c917821fac298877503123de49c285bb2ce502be08583eb0222375c1f48f730ab6018c97181fb0bfe0ee4124875f0ed21d940cb96e1015e06660319014832f) (q (ReplayFast.packedGroup 6 0x13c5628063000e004404a80651d82025c21280b4812f001c0088065012a018c760804f158a034c04b86350169034e003809500c601947608011009e5e7204bc007012a160405b8489009e16c4bd885ae80cb034c0328007012a02dc2448063084640542dd8a0280cb001c06990911612028c54b801121222c245858095009e2b1404b8a4b2bfe319c2c0804f0a3a01941cc903481a7001c069809500c6108c3448dca81a7001c00880d321222c24585804f158a2a6c05180970d29034e003909116120044585804f158a034cae08a97012e292a069c00721222c2434680a2800f001c57580b70912034c58580d51bae185c0b540d595fa035458486150d1a028c05b80d31616013c56280fd01b64bc486240fd81a62c2c05b848902d5034e06a8afd009e2b1407e8aaf01a62c248918a9681a7013c56280fd155e2bf406a8665016e122403184311bae4054582833d0a9e034c53e8b031c1e3174089c777160103f603180fd016e03542188dd7067a2bf433295c1149e28540898c5d16022c142528b0282270354442868d02d103f644280d50d1a013c5628b092f7a035457e86150cca02dc0278ac501b72c142a7916f152d035657f8a97000e013c562817b0002253410f8b0b00c62bac80a83bd0b762984557886707aa0d448ef4007800e05ec57f80d5152e013c56282d31fd602dc57e86110aee3d8a06ac00716120354218817b15fa15dc0278063094e2fe430b8aaf2d3a24044a283cf2b1a001c5848431009e0ff206acafd0c22001c0bd804f158a018c585866501aa036c03640d59616199405b8611000e2c242188e93185227546e98b0480db001c05b8de100d902de56c8113016e03f455740b781aa044c05b81530e621cac0ad8d870ec5056e05b811301aa054c3988063188229f454b821f110a1ef4575801115fa298458088e510b9054eba88063110a1ef43a48b0910ca0e240a9887f15d6183c5808a6110ba29f20a9c6b1152d03560898011110a02dc02784a70e4a301c35887bd155e5a743a48b0902a610c406a4113816e013c562806302261c9433983390d4a4ee405a4113816e044c8608189009e2b140ad81610169056e0c4804f158a1cac0bc886d02b5052e1b98063068a052c7114189a1825f543d641618b8a382a089c0b7155e044c0bc82311fd602547e987971616013c0b08ac4822702543cb8b0b009e2b14218811316123f4c0038efd1ffd05e6584800725dd02de05b8ad882b705ec05a40b7816e2c2c2df806318ee05e464d815a82f306c4633415b809e1e6c56280631bae40545ff815b068d02de2df806318ee013c5628bff27425c34a388aaf2bb22fdc1a68a97160a298453e8b0103b606b451680b7161238f4a61416b81322aba0b4c04f2c0105867ff8aae82bb34545714153809e1c9484f4147862a4a42085c2050c2617aa080c2e300c60c642969280818319a44f84099843e01a404c8a7d126601a404c8a7d043e2bfc56c8011160a375ca9884a7118a09e433096cc815f1b6ca3e409980d2018c56c8a7d1d822c1419e8a7d043e2bfc581801115fa018c1c493a1094e21945308b010eee02bc4a2843d079e2a5c1a88098815f36e4584409994fa129c04c8b03160a2c043bb821f15fe153c19e804f158a004457e82d9174e07840ef80c1065a026c04e80af05e2162426189f911c103065818b0514fa129c5808777067a087c57f804f158a004457e894d12a2315c64c89f9142a09e46a08bc9101610f42608235152e359c77c40af83be0784365809b013a0bc45ae8ddb0afa1314222842b13e50266582833d043e2bfc581804f158a004457e82d900c6028c33186671612251421e83cf152e0d445d381e103be23648358a1b28122534178809b065901a610f8321009e018c0fa806901324e840518a6116120d542188945079e0ff204cc74d00d301a439f81db03ea013c562801115fa087c19080631bae4e845848a6115b2231457f83550026030404c88010fd253a444e9017079e144c7dd894d12a200044938ba3152e082410393b904ca3fac15a82890e2902660098aff160a374c2a789d713aa24944c88c572a06081c85082790eea0684220871680d307d410f8321009e018c0348b0908620cf44a283cf2afe4e846c3887a80d3087c57f801115fa18540ed81f5009e2b14190806316062b643658069152e47d45308355002602b458293b92f9602bc0608099046e1f74ab0955a81830b640b0809d07a603b4197894f028d026674788d912720262057c5890a8626544ff40ad8f960db204cc1db009e2b1416c8063160a468c9dc89231602325450d9325034a41aa034c6cb03b6013c56282d900020d3c491894d13da4e1c5c88d7727be59dc0a093a108fa3a3c53089390026468a027c06302162abc02780af05a2030403480991612001c05180ad100204045758b0314fa31dc80a81db069e2b6453080132bf22c2c85c8de50f92422cb05813113e627d44ca88bf12a6150c10482071dea0e0a080c0c115fd02b606080991612028c034810b02a5026603480c10216013c2189091236e50bc19e8b0b1fa62922034c0c100d23c1c575887f0a4101a606080af05ee013c031815b0b8616fc00f815d07123b040808b0b0132160403481e5033e1f0c9e794a72cda529c90280ad20c905760ad85c301820e2443f8e7f10f9) (ReplayFast.packedGroup 6 0xa2630d8a4484f721b49554199a9e60662138c3c3302d09961f8849e84a7210433f424b86e23bca06ec0dd022108eec1f8094814316e405042158e46085211bc57704e108d61b08d1081eb414c07a423190a2054210fc3ed286508761b5849c833b53cc0ce40938c9e024a10cc37d061d085e1728eb6841b0d9c79d42078b8210da102c84120e10806394979483ff16e461a40e18b7a0382047c72f011d07ee128850883f31ea40fc41e5883a02520e6c60515f906f63048afc8363183457e419f967637ec0a841998062020432c4007800e06f20cbc0070665063e0038e7a8313001c723417b800e5c920bcc00717dd05ae003965082d3001c2e64161800e17420adc007071d054e0038b3882a3001c59f414b800e1752092c0070ba504460038af68213001c5514101800e213206ac0070e75034e0038b2a8163001c39a40ad800e1ce2019c0071eb62c1c008c03301621fa46b283eb271a02b441c8ed900222c24462841d1c021dd435940b785a22aba056c7e9271a20e46f183eb1db202b4628868100e60494798403381622bfc56287e91aca02b40088afd110a1cfc40080b7106a15fc2be8aaf16122c044288a29145e289c62b8ba316de3b8c8d68c0f0f2609bc4648b8111d6282c45281df1dbe32ac29295650fce0cc47e8803306b2027a05bc7e91aca02b455782d91fe102c63f485e3016e0fd444b9447016203f4069935706b5034e05b83f50fd2178c44b9447016203f43078ce301a6158c1f580ad23a60e5c2018011110a1ef404a865d01a903f62b186b52d6e103206ac3cf1f82215c5148a27192a30a45b798410b2e019c06a80db063a3df40d08d612bc9036e5658a67156a2a0c16c85ac81ab28a4b4e8fec8163001c06980b7288e158c3f485e3112e0fac05688390806221439c8825105a07fc79884072d6e074447b969d037a1ef4058809481a7001c05b94470ac61fa42f188970fe20b2c6368f310f4605d4b5b86bd11ee073c2e940b78fd236fc74f931f22b902c642b8fed145102b63f4879d016202b46df8e9f0cfa172cb8c40ad8fd202c42f180ad0daa1e743b585e9306a225c33d96a2816302c4056c0ad0fd21e7437386d50ed6142400883eb1dde31446df978f1c1902c605880b7012a1b543f4879d0ed602b400880d30e4636fc6b283cf1f825a62069c79d0daa034a058c6d50fd21e743b580ad002202c439080d38e0e48fc65940b18daa1fa43ce876b015a12fc48486d50fd21e743b584bf016e02b439180211b7e3594b8c843309965794415929b04a6102c38580b101ca5a8c2d580de816f1b543f4879d0ed602b400885350bb64a74c0940ad8f3a3caa051c0071b92322442989c6813340844298a2913f21d445428b2721fe2a7a044c565096501b61fd82eb109601b41a58ee71a4e0a7c0f6806d0111025e5d185b68113212c809406d87f60bac1d9808900220bac1fd8097054601b204bc3b504aa00ac74c408987f60bac1d9824b225e2c2404494f700220fec77393bd069a025442a8a2918ae2c0c4628e2d160a329c3f78151008102560038b0681130fec77393bd02b20dc405540738eda14243b5406d9096497a030c24f07ee0182034c5950b2e01cc85540638b8212d2027c1a12d4d001e0448063000e01b473780b7091202540fa80990e6e034c58480a3011202dc244809503ea026439b80d300c6001c0368e6f00d22c2404b8013009d01a604480b7091202540fa80990e6e034c5848063000e01b47378b0b021201a455780a3160a2bfc462828b015a2c0a069c06d0b26001a04cc06317e6001a027c04f158a2c1457f87cf0a9e22243438a4d149e29444c88a1513b6150c8ba9160812f298404a81f5011201b400380b70912018c5ed83850e6d0256031800700da02548828c9a812b02cc031800700da39bc05b8489012a1ac404c8aaf14fa13d417183f1042e145c0a5409581662c2c04a808914fa0ce463340958112018c003806d1cde02dc0278ac51bae473c04a82ad155e2c1457f83d50a9e5a9204ac063000e01b4737821d17e5022603180071d4602540448a7c812b01b405b8489000e45645304089812a076c04b80890022001c03193b9009e2c2c56283d506aa3fac6b6409780c6001c7518a7d00da02dc244800722b2298441a8089002201b4585804f158a02541ea800700c639bc2188b0901461ed42d64095811210c4584800700c63a8c9dc806d155e1fb45de408980c6001c64d806d1cde10c458480a31d464ee417b80b7009e2b1457e8089161602544188b0115fe2314882809714f90256036800706fe02245858afd00c6326c73784311612028c05b848922b23a8c9dc82f7009e2b145808aff118a441453e8feb1ffe128c2d08aaf13c637244878101097a35ec16f82e105da23240e988a508f632aa044c06d016e122400380631cde3a8c862816a80db01b4218876280db001c1bf80b70ec642443cb8aeb0e7a1d8c0449091012a3f4c5758b0b01a608640368b1a812b001c3b1806317e6424404a808906fe143451e817102223002069c0950ec6001c1bf806317e634bc43e409793e2128c4f18dc91af612f4c0480971472290c60a89db111a0a846d54097809e2b148d69145170222345ac8a5113b62c6204ac089016e122403180070b9e326a032c665091218446e989d713623a4c8af8a9c800f)))) (q (q (ReplayFast.packedGroup 6 0x2324945898320e62f8c00240f192ca165c078874a8c8b1a5c0f887b88c87366c58e4641a956441a31acd730c69103643f929508190b761a782dc864f113c4288a2f174632a45138c150d8619ac334888b045a0c9c14882d319b918fe43f835b1e5d18f64fc8c951ad647dc7bd463b953e433c54d463996b242cc86c80768c07289c60a8a2f142a28a44fc8602896f289c60a8a2f142a28a44fc86031639110e2258443096d18de16b90ab266a1bba31ac7f7119118762bb861d25b5185e1a885108c271b0c109460d95e61b14578460b820a0d1c1bb46098aee3fba303c2d10e8518160a286e48beb2b3c55c8e2b05b24844a558976896f13644644451856617d20f1cb591d1e2e0422d84b6830f061c0f142f59f564ac428d845105e9180e5e780f68227044c5824601945228bc5138c9513f22dfc50a8c150fee03da2ffc0ff006117ee1a380408beb46fc40645ef81fe3d322f5c1c501a90946128858682bb1bb46d3815c81ef36b48e387cd2672051407b4553960a154c58145e39872173216ac2d50e31114e5828b01192a4084581959312ee4dfc82e84530afe069c80245e196022c0c08981ae8baf466c1de45d599de22022e9c6db09aa1daa2e8c2f106fe15162a281051e6d173e54e8a9f1c4e3e4a2a4c3490a9103de07b8bc88b9b22242e2c66515fd170e1bf908f06ed0b6e16d906a8b7f313457f45bb9f0e34cc18e44a19076156c25085b783ce0bb22d5c3512975155e0bb85bd0aad01ee3328c96808b011403d45a78cce2d622d0c37f17760eda041c32d039900362b1800d25c63ec44ec8251010614d482286ba8b37003401f87f904a9049636a86dd26d502f601883f90632049405e440b82ea102ca1a441989ae0b243d19831083108a611382290e5e007a2c9d4f3255a52ea2c0c8410dba1b6c8d2457dac8a0ef418f457390864ab42ad457185e21dc22b3c1c5184a4e9a2afc0cd0632156c9d894f28abb186c6ff455980e62d9a2a2c0ff0a863ec41b94543861e1b6c3b541e187b61f940f0869a822f15cc08b454185e25eb229fc3b920760d521dcc8410db60dcc1dc435584923cd47b98355076d14ee1968f7281db189c311896881d703b407580ef170223343e98edf115a1b3423d87128a6f4d144cd4531858a09247614223865a0e2497282228a5f00dc338452d942a30540fb4527a68a3c7c37c88888a4738dc9b64521911236cc34b451d8dd61bc4364826b2b29145e1ed83dd187d0c0e64a8c570605144e3df81710825143683b8ac48a130b14c16450785964bcc7a9979a8447135c177815f865a04de1a281cc82370f3c4288a3113b6289c60a8a2f142a153c0fb8bcb19a2057c08d8137081e0ab4608880d0f1a1e2c3eb870e83ef19ac3348887101a088c1438eb303ed14165138c150cca185413a42dd85e20732116c7cf10a2304c8118dfb145e15e42bd85230cd62e8c16e41af90a24dfc9508a29145e069c0d7896513f228548c7822c89f703fc1bf44ad8b8212b214ec3310582386a08bc1170abe21fa08bc29d022e02545858b0909d32c1426ec1fd16050a76394858508d60c4c5a3884119ca16d4a519550822f38e458484e9012a045c5818b05075e214c514829d1c01045e04a84e9152e2c2427d8aaf00da045c26e8742822f2cc408b8acc89f70b4464344e9952e137c270c09506be298226fc7290036018a26ec2d31589136678c954089af0ccc19e803089a7158c29b96b72d59133e16182a710550a8e16182a31055015e005805689970ccc19e8ea91ea620bc7b98f4083130d1c0b781888987158c1a286ba898315ac71d44bf8596489225ac66106ed129e16482c311ee00c43a981750d7108ae0e7872305963bbc00f900f054e08aa252c92930d2551224fce430e460b2c48b8704893b1c8c417900f104e0aa415183b7076603fc4208d2d0429120e837847d879e0ed221ec6d91d3510de1198ed281ef0a3407b44338dae1194382440d86b61032218c091080510be33284a2885b159c920442b858244f42da85b108d6052a212c4bb0399108e1f283b30a8a5ca42088ee71c0510760938009037610361a78030880f002c00497c28807306c9cf812887fb00ec0948eb687f7484c44542398d8a08e40d381df11b50fde3138bc4877b0734b8e837e8777170464543b19b5e13ea1d7cb0517a62c0a089c11316050d766868af485bb11fc4c2898b1152077446f42c78c224a62152c6cb0fb63032103c2a5040e1efc1ae42a585ba0a943d982c6875b4c6442842b7859e1a44b4e42b3901213cc40641f785660ada011c02303ed01962c6806485330d9c14c43ab85aa37ba1d2c84b0ff50e662bb86fc872f192473f438f80562452039c6e700e507f63bc81fc833b1b5c0ce43898056180a1c2c5d70d150e0e2eb86568013175c004400b8bae002a1bfc60b15f90dde3038afc86e7577457e436da26e2bf21b5c63d15f90d963208afc86b7191457e43558bf62bf207fc0ff15f904160828afc86a718fc57e435189a62bf21a7c64315f90d1e33c8afc868b19d457e433d8c762bf219cc63915f90cce31b8afc866318d457e432d89ba2bf218ac4cf15f90c3e26f8afc85e3135c57e42efa59e2bf2160c58115f901962bb8064853f2004ac54005800a565a0f5c1eb02a10a661718298852721b4c2e428f86a617d2145ccb31021) (ReplayFast.packedGroup 6 0xd6433488551452289c3618c1516de17d2011c0ef00ca01ac03e80b710a2289c60a8a2f174628545148c29192a12240fa81130cd619a42a48023237a236448e9077156a1f3c361925b030e08b2011cacb1552296c3e782bd24b6008ca5583f703c5044e5599077159101f6035833b10a101ae035837b01de02dc1728163063202445b383cf08a63f843328b1f156629941ac8c1c80d703bc05b81e510aa28a45138c1516de0a8411b8f9f0bb201f4035866b0cd2044c1478f9f0cca0794864902108360c9a089c11315e908de15080b701de079442a8a3113b6289c5b78c1514523264614839115d612dc286866b0cd208dc147cc9903ca2ca455c8b31154229ac36282d100ea25dc1478e10846f03bc0f280b710aa0a841c88aeb096e28a46148c99144e30545b78a3113b614343348065091208dc2df90e5153a2a7c54788130c7a25e429b45bf81de02dc0f28855145230a464c8a27182a2dbc51889db05420e4457584b70a1a019424490c920420c9c29f86af045914fe5148c950eee1fdc3014327864e2c9a286c1e509f62ca455c8b31154229ac168888f00ea47849048dd93066222413587df21ad13ee0f2886d1b5a2adc5348a9f05a2223c8f08dd9306609ac0768fc8896f28a464a8b1b163e2c748008a9b0fee12da11bc1e510aa28c44ed8a27182a28a44b284af086219943088dad1bba08dc32242a181de02dc0f2850d2d3a14fc27d82a10cd616fc2ea81e510aa289c5b78c1516522ae4550828f0cad175607781e52d3a13ec3348855144e30545178ba31452086c3e7832717f916fe42a8a27182a2bd42a4caad20ee2b0a150c50d054114fe0f28855144e305421886652bfd10c60f288551452326457785770861143639f80b701de2bac257845289df020c1bb8105008112be0f28855145232642bb841f0863079458d8ab314ca2a6c5d482d11bb213bc5a9416385ca335c218831880cb03bc05b806523722baa032c851144e305433d806506f60b9466b92030631019607780b710a228c44ed8a27182a28a46148c9503ca0194229969d160a12bc43f860f158a095c8de84fb23ae07c44018e8f0d3e2c04530816308b512be60a850d095e2ab227dcb1f156619fc56444af956a2a3c52c8aab00ea48d2229c4530807100c89a85ef05dd114e1ad834f0f5600c412482c5306e14fa201c881226a13ec187832d0ec24b8c7b983b280cb2bac4288a291852114c2018a6b14ca019452e445395362a840328a92880715dc81581b52edd02de05b83fd96da19ea150c1e5095d0a7e7d296e0852f289c60a87cf0b9902de05b837b1bae3404632810705ca15cc18c86510baa100c1fe94bb1f86002c8648ed7039902de14b81e51bae02dc1a982c111020d2414f92e3160a21545138c150cfa2c0a14fc45d26de16d205bc0ef03ca215451889db144e305451484890b1a17342df8a970286221c05b8452852f375c14b859f03ca0a7c0778855144e305451889db15b215240a582a08a9303bc30783530bc616fc0a188871ba50a8644085af0a9216c214bc37b0ae60a5a14fc0ef03ca215451889db144e2dbc60a8a29192a2ca455c8b31154229ac5718b1f1ca61fdc147963b079e0f54567829f0c1e0d4c861866516b20a8482a8b80853f22043ba83491f2611040c7913d26de5f6a14bc29710a207d40778a29145e289c4fc8a15182a0a7c7cf807d0bb258ec33281f720860d4c21245d9a0122b2214fca27182a28bc50a837b1a02319408382e50ca2100c1fe868129763f0c440800b0eea432433e829e852f0dec0778ab910a2289c60a963b079e0f545678c651da62d9c094829713a10ce67c78a7c8617299c52b830b14b10bd61be81771399044e61c82f481df34a4089406b86722a82029c2d90aee03bc04d806b00a50ce60f28a9f151e1764548421b83ca2a3c10d90e30e2a30746fd8323828a1902185c2d11fc501be436806f162e0c2c13583cc85eb2bcc6f991c68227474c58591c505ea044c5828851152e40845808a27182a28a44fc83230aea1a0c581833908490c8e5178ba3145240343008acd19520f944ba82eb240e074c3548371217d044e17a96a7034221445148c951602044c5f042f5a19240848e2868d0d121a0c17a88512046289c60a8aaf0646222a17ad0c910ae28a45138c95182a2c145808aeb183a2abc9a28b0302260f7489482f48d130ce443f4687960610966d68f7b0cc21092300c7770c011a0e2bb8aea8cff21545138c15237a2dbc53f467d9b5a471c33083cf039a2d2c677467b95da2aba1bcc8a9013d04d633381350d31027e4768b59013e0de2180cc290c3a0c0233ccaf515e22bcc1ae81ae8ceb3d0c92b89768ce71fd4277830c8cbb3bf44bb465b8c3a05f64bb86af05a20b5c5ef817c80af193c7c180568b4f198c2d3462394f63af46b78c6a87ff52fcad9427790fe0b9443e8cb71e8e049c201405790fa38e4172887f0c9a09dca518ed318360ffc0048056883f184433285771452289c51881f11852259460a89db0c4616542f38ddd0176107c85e465985ba0ddc1ad80308caf1b0c42a8a27182a28a49bd8bcf204643645ac46358cc219ac1bb91890c1e352a311c6231a0503c62bb8c2901e11666be08a2e8603325431a87f718521b145e7907312ee0b5c8558599060256622bdc57b0af228bc5d18a29192a)) (q (ReplayFast.packedGroup 6 0x9c05a81f5219240844288e41145228bc51389f9174630548de8f1d23ae236446f891d133e2c0c0c28ca8804f2b1401190c9002e0f9417583b30466214451489f917922c0a011cb0101de01f46eb8023016a07d442880271fd62a5c169844f0459009e54a8a27182a475c8de8f1d11b2261c7478939145e2e8c50a8a291e023bf44448caf2272109c806402380fa005c5628e5f07ca25d41758ed91e5a0ecc12781fb020a03fc1b982ef00821eac01886db0ed614f416e401787fa2c1401180ef004e005c6a38b1b00ca0da41be885115be28bc5138a310a9e12c450a8c1513b620343ba888b055a22041e7840f0c1e3ca2032c027002e2c9c55a802303ca1abc0328a8314c63f6a032cb2701de2c6c6a381f500ca01ac5758855145e289c50a8c15111636b4037807b8a9e07da037d021045901ae1c38b2706a60b04440877509622b7c00d85c1077616bc3e0845d058a09f497182270cfa074c0518a4c80cb01ec58d4017804e008c05980ef00ca005c1b4837d05ca2634bb383190342019c9bf8ae115e601bc6d34017872207947ed8a29192a021400b8aeb00d603dc05b406b944e305451481e50c7601ac1808ab6802f07947ed8a29192a289c60a89f90722163407680f106a60b042128ab7153e475c00b40f183ca18ec33b8e3d002e2ada032c02700460e1c032836905ca2634bb38851063206845758a2900ce4dfc64a8ae102ba01be418828080cb009c1c8802301de07944298a29145e289c64a89f9142a3054032806f01e22bac0898ab70a7e2a3a089c0ef0722214c5148c9513f228bc50a8a27182a019403780f115d603de4298a29144e30548eb93451e3e3a3c46f8b5912ce267c0f1863d153d03c61c381f501660d4c160963b110210941e7811b0692168457085c10b5e355422e92e3169501be4298a29192a27e45178a15144e305490c8065963a050c8008a9b0fee2f246cc817f01ed009e01180ef004e2c6c0b1806516da0692032c027156a058c541835701de2c6c1c8802301663f6c3578a9d145228bc5138c2919322e8c60a8b6f01e2019457881130f9e0e7c76f81db10621b341ed83dd19b201dc1bc8e8f12ce01ba0b1c02708a603c60778e5f1635009e01180ef01e2058c0f288511452289c0138c150349058e078802301de214c5138c1502c606940c38aae834b5254558898d0f565e04769821718360f3c7b9841d189a0ee481d418781de008c0788163072202cc0d2806510a628a45138c15145e2e8c8eb93451e3e061c7478b590436259c0f1cc9918520b445e790d900ee408c03790de834b1f3c03d418794f6005c54a416390a6289c60a8a2919320e44059886d15662a040138a9b05a206b400b87d50a363eac3c58d04804f30a464a83691562375c4c68add0c1e2bbc0d090d2802f214c5138c15268a2dbc5178927142a28a464a886d05a2394c0d6825d1d1e311c08e8967079a099c22d80270416203c84b8491002d03c601180ef08a603c40f283691bae0b944288aeb1c4a289c2bb81a50c1e4a6456e40f181de114c4298a27182a03c45158ab281e3214c229839100fa01ac0788aea80d7289c60a8a290cca01aa078ce5f00c901f60778afe8047008c557406b8c223c7c29388ff01e1008e0118fc110a6289c60a8aed004601ac03e8ab916622a1c2cc885080fb01f403580231f82058c55a8ab710a628a45b689f9030d058e03580231f82058c5938a8314c621620b1c07d00d6008c7e08853145228bc51389f9174630540c38162834b15dc3088d1a830f471c3e683cf086e2f220b1d0c920423062076c853144e305451489f915022a146d687cd1ef64ac43bb91d70cca12c421d407d960a008c7ed8a29192a01ac03e8ab5016f2adc2398a8e80fb008c0778fdb1452325403580851462276c5138b6f182a28bc50a8c9918520e447e0807d15d613ec3358669016e351c5938a67153a2a0c445807505720f6c88f8638816f289c60a8a2913f2325405b90e51c4e2a7c2e78a7309ce4d143a78d9f0ea2401c0d2851e816f28a464c853f150a07bc534407d804603bc7ed8a29192a01ac0428a27182a27e464c8fc12c762c0403e835305821a1a03ec3dd07b6199431d867700f636b429382d11d1e3bb4542825d23621d12035c0231f8203bc0358187016e18fc3328b1f1c7e3b6403e40b78046061c4288a291932058c011818710a228a461480b7156a2ab45478a5914ea01d412e978710660c4487f40b780d603bc011818710a228a464c80b71f8228bc5d18c29072221b40f182370d5e299c54e8a8322fa37641358cc301d908de0f1802310a228a47e0823714ae29540d68ae9061508de0f1806b01de008c0c388511452326405b8669144e30545178ba3268a08dc0f7821a846f01ac0778023030e21445148c99016e19ac7e08a7305a2195a0f1c023030e29ec7808efd18d5061e03580ef0b8a0192035c06b0c7d058e5948ab9150e2bd455081ef14d5044e3e7968281db03b46ab40b796362acc5778a65153607bc540406b804603bc6eb8851144e305439f9623111a0f3c03e84af00d62bd203ec2e516ce3cb4048868080d73f0433b8851144e30546ee888d14523264257843115e22ab454a8a7b14be397429383dd05a21bd474790df0e8901961a98402804701ac07780b700fa008c5948ab915ea29ac58f8acf07aa) (q (ReplayFast.packedGroup 6 0x20d407840f7802e215451889db144e30545178ba31452326464a8b4316461b0c5e7937901ee195c4bb94a90cd604e40f890732282189c464410590621b2436388170ce503de00b8855145220d441980f11611028e051809481e332546148c57179e25dc63d93530c6d03be01488c9135622942aa844508f6124a051c0a315d503261e48ff918b5011e0238a5a816f03fc798854481472c0454b80b70192028c037407d90ae28a45e7807c81930d341959156816f2a5c03784e1014721445148bcf0d8601f64288a2918ae31ec64a8c592e422324839902305ae42ac4da932880df005c584404787824e44a934017802e01f2013d8310829005e3278095004e34d400b4027812a028c013806f002e3d6c0778047184222143de887d196e52547e08aaf158a0b645b1404780de005c0778f5b081a009c051804715022a345428a7514f629dc33285772071011e00b806f004e03bc7ad840d008e2afc57d8b3715aa0d5c3044047804e01bc00b80ef1eb610340788357019219948318047016d032600b80ef1eb60322078c0171eb61034559902d156d03be7ad827680df01bc04a40eda1d642aa049d565172101be0378c210125011e0238ac28193028c058ca8115662c9458e8ba51591024e0378d3500de024c20640aba0423472049c06f004e079434180ab012600cc07740ab96162bfc037802701da0e447ad81e510aa02ac20f8af28157079442a8a291932028c4368047152a2bc453d8aad0c1a0b4472e82bf21fd011e3328855144e305444487df1bba313451489650c2215dca7184ed0e96179c0f880c9008e13145ad402780fa009c17183670156103443f887d28e6143c1c140ababc63f0c226402780fa308403e80ab01620f944ba82eb004e1aa4211837127d23b341a59555082a06541648254816302c4055809500fa028c69a8a970d06455c810885714521e6c4bb40edac02028e03e8c2100fa193c051807d01da17dc04a8b0b155e2a5c71c8d3500662bac810821281df5a745b140ed814601f4165836f1616341c1f88f0d04c9028e03e864f014502de55b90631599028e05880ab012a221405140b1881a01f2055cf5b00f9028e57f934d1c8101f600b809480ef15dc2b6406982de0fbc20b40579ee6105200bc017110a01bc43f860f00fa01dc69485a923a6015c324864d20425a9c562825b0f7a0bd47e08857145230a44bb82d905c20b7c55a8aad00d2296203bc07d002e01bc8fe887f1c7201dc1c1802b025a04ac82796f5069a0214037807d002e21fc8fe8e3900ee0e0c09588850f7a00ac827834d10fa1dd43d28857145232547f682cf10663d1c0d0809f8dda2c0203bc07d00de375c03b834d06ce021642b8a2f1746021203ec01700de47f443e887f1c720dec03b807d070600c4284838e80fb005c037887f10fa0dec78483f307ea01041f581d128e604b4420956330b60d247d69069113501de43e887f16ea0e5a037c01700de01dc69483f11096099444e8bf92a8501de54b807722ae21545178ba300fa02161ff8b0280fb2fe40374077802e01bc43f8d2900fa01dc0b988850f7a07945fc8c8680ef5a741f582b680df005c54b8885010a455c037809f20420e9456282d300ee471404f801700de212c1f8889d2a86422c683409f810a005c0378d0710960fc444e853d0f922a5c8ab8e39110a11d46eb93630f7a092c42b8a2f1746028c58d8af1013e299a051c161003a02c465684791a7e38d204fc6111a99021600b806f07e2212c03e912f222a47ac0c8918324925e2a03ecd0710960fc444e90a306de0fc4683884b113a5eec834406f802e2a5c71c81e500de2ca455c82d10d8602148e280171c7201bc0f28a9715720b4459486c300fa02169638af480fb01bc58f81e5002e2a5c55c82d116521b0c03e8b311c7221f421c8775159e215c36182d1145228bc5198c95193225844b289f912ee41745d18239295216242bf93df1152411cab285a702160e8c1df8d3c80fb005c4428dd700ef1ef45a9406f80de005c03b91d32042079454b8e39110a215c5148c9518521ef432d8aea80ef005c03e81e510a628a45138b6f1462276c64a8085204230a454b8e39013e15dc03b817c813f0d7433c8d6f096102160f28a971c7222143de86532d3a19745808c29192a2abc308854721a240ac09a8ff5013d01f600b8a971c722c6c559861315dd01be8e280171bae163454b8e3915fe01bc24485e080df005c71c8dd703ca21f43ba8a970aa6163456f81af205d01ae1be8171010e039a032c46506d9005e00b8b0a807328a46148ab315de2a042bb83570b2e019c18c82e500722b2200bc0652396005a032cb0501de0a5c42840558c462ab2011c6d506aa0cb41c44017960a2c0400b80232d4e01540d0937f160501560118055002e5a9cb7a82e301de15bc27587ab226a0194bc0806b0376097c28083f880d75e04be181cb0db600bc3b88383061d019600b856f226a1eacb5396f501de08740db8851069e5f0c51385d3182a1f242e64055802e008c1b396a72dea019403e8851144e3054b1d83cf1cbe01ac0488055271236bc176834106b620ec055815906ed0156bc082e31dd201548fd84ff068101ae04683532269019600b80232dea5a9caf381b700fa397c1778dd7012237f432c402787ca0eca011cb0100fa008c00b832101de) (ReplayFast.packedGroup 6 0x370c0c681290ab60ab437d846d08ca085400783b6855b1c8c2d98f6f0f7e1d04990870485430bac1f2836f0e46144c21e84330ab62dac03f93212dc21c14007846d04290a5e39186d50f3a32cc21e843308da08540078974851f289c60a82eb064222346ee864309da03bc307842b076903d619082cb0e46214c5148a2f144e00045d18c1515922b549bd8285159a1b543ce8cb3087a10cc2368cbb0ab60854ae880f51e6e1b8a142d06f1b3618146c040e191ee05dc2ab803101c255b4142427d87ca41f201ac5b90ad600d4b9e86e9258605d400e83850a723cc47c0827c85030f946fa402791ee0b24013427d8b724b0c2b580352e7a1ba47d181751e6e00740ff96ac83f707ec7d44279800a025213bcf1f0fc1005e00b83ae833f005c0cf4267802e2d52008c017002101b600b806c84cb005c13c425f802e3b2a12ec01705d107ae00b81ea84b7005c5024239802e3b1211bc017073108c600b8bdc81bb005c06e4227802e5ee210ec0171d11086e00b932a8427005cb0e420b802e5df20fdc017146d07be00b8b3483c7005c55e41d7802e2a920ddc01714dd06be00b8af8835b005c59d41a7802e2c8a0d2c0171685065600b8ae68323005c32f4187802e2cb20c2c017151505fe00b8ad281330cc40a884ef061e093c04c412b919a0a1c1488987025505c600b8b2d1dc62c6a0a8c2c10662073208dc2c1016e046c29d837e800b0014580411b82e602dc1db83b504924b8c018830f06ca0dfa077c66502a1001600b817f01de0014591811b10a503be002817f02e22a5c023858d030a03bc58f41859c72214c5148c571a2e2c120bfc017008e163400281711c722a5c019885314522c2462b97cb1dc61a7458e4171800a05c400b88531452315c13c938482e301bc54b8171161505f63c986291c0105c64298a2900021b0c64a8c5702ba289c60a8a2f174600149bc8aff1e4e07a43358f1f02e105ce1b587a10ba105c65138c151b362234276861516062abc562816b816e25d20b1c661036101c63328e74800b01bc0028047152e1a342c680ef160900160028a9700de30ec0b187f100665f2c40086c31c721a345818ad900e2059e0e78a6082c700ccbe58c3b192a354a002c005025903be36188531452315c63d8c950f12385c7288c7f10e609640d38121175e033a04cd2e30765018600b9654800b2c2c04c8005059601bc0238853145201841608331152e00040778ac480c31b0c4298a29192a315c0ae8a27182a28bc5d187e316de056454b8f2516be04c43378e531e6e22341e782cb158a2abc1b780610b92105a0aec79510e609ac376415990a6289c60a8a2f174628a409e83c5254504f662b8bed0d861f8c9068b5f1b5649d2077c60b016e3cdc1bb9437068a4a3a038cc9517c2069c4fc85890fee315c6bd8d5100e228bc16b82fd132603bc310887680e3326450d8071175d0266037868d008e16344298a29152e1a7458140059616005c0378099152e319c002804682233cdc41288270ac6115a002ca7d10a628a45178927144e305464a920d0d862e8c3f188010002315c39f858d035a33843ba859f158a00140568ad924ce0444198815c822306b463d8f2511922e044cb893b099204448e14005992a06b46058441241a315c63d89650b1a12240ac8f2503d22324466866f130625fc44680051a2604f41ce415d8c16151479b8377104e0d1422b415986620b042dc85ae8207040c018409980de1a34023858d01325f2c810885321fe28a434e8a8481335f2c5538a9f14e650ac4299569192e02645148a2703b2075c64a8c5713f2305491d89a310e62f1c44583950a3d054e3c7861f1c01054651889db144e30545148c571dc618543ba85208287161c020411190a628a464a8c57241e31ec79288b3120623344b28c99030606b4933801305aa0eac12e830920d60426437920a81a70f3c77f40a382ea015a03ec1210dda096413589c4808f005c051804701a605ac0a9801702a2044471c861b0d861e240848d4310e228fc4f189b118fe365c00b81511c7248bc0884047802e028c023807d15de2be49778e390c2a037203ec07d160104e62bb86748257459c24b407d8146011c03e812b025a38e42bb861b19f2315c5bf8c7b10e240943c48b1e825b005c633412b802e028c0238b230462046e5148c5704f103de4348a2880fb005c5528a9b23e22a82023caeb1602005c07b8e390aee2a5c051807d069a07941af847500da0fc4810962700de186c0b3804680fb01bc361807d152d044e4458145006e0a1c148880d0e2a1c6c214861b0ce1041601b828708a103de00b8c670147025457580a3160103b63c08506814703b40f28a9722ae0b2c3d780a301da2a5c03780f7164a03c436187bd204503de0518a9715fe18944288c59145228bc51381f11f2a2e8c60a879526f62d7a078c62505f60be445e978681db2bac00b80a310022a5c0768b2d2b3e2c6c88d8855159628a45138a311852315c9308c1513b621d49318871078e1cfc0088775256613cc59784f726da4f2c0f890c30b3a151403a89751c6e0f2c55a40ed81462a5c07b8e390066408407697cb0aba38e401980f101db005c2bb8b23166a215c3088a29192a30a45bf87f70c3a03b42ca40f790aa28a46148c57193203dc63d80f1020a01f2085cffb0d3d03c642a8a291066))))) (q (q (q (ReplayFast.packedGroup 6 0x2e6077800f152e00cc71c81030d0602e40f1860703dd02e60818801001e38e405c8a96820701bc13c800f1c7200cc54b8b0301de2214117810302861dd442a81559452315c7718afe82871c8c1f5849f0a0e21040aa82f2820708bc1c88aff10ae28c44ed8a2716de28bc5d18a2918ae185430c88991e4a2e045578a7d12de0b449ef813507c22e42077c09500de003c54b803300da08ba070c0010a31034e341809500de2a5c5308aeb0c363702013c7bf0205008eae78aae801f02545858a970426008c007880101a601bc07788531452009c1118aea804f09e425f8853144e30545178ba300420e44070817307d212fc0b786d50f3a0904013815b1abd03860b7827d07160382077c02300de03bc0698213001e09e40a18279072221545178a27174630540b986d50f3a3cdc12081c91bc61dac33088f709a2134a0a1c18f0596070c32581752022050a0e1c5df0f7e00c40e1822a82870b2c39185df0082050c2b18f552d6d088e6148869245d056e1f4816f103601cc209897502b5072679b80411ee60b0c05187bf275903be40080b981722baa069c06f001e09e4109802301a6003c1f48279097e05bc39080ef10a628a462b93170eea10542f482c90f6e3b642c381c908be1c32077c20715d5034e39080ef040e0e44575861b057243b41658c7d0eea1efc3e480d31f7908561e183c52565050e3df8723042a1b5480740ff90a6380462d8a2f144e0f145d18c151e962f52011c0230129015e234845f12ea0a0407f97d306e5008e5858279001e084c011805707220ae2011c6d50f3a02dc1118f7302864a7c79b82ef0c16008c26b40578e46015c19e87bf0995084e147809484131e7436a8f9d196503de1178a9680af0b2c24e87bf02ea130c02b40ef8f3a044205cc61b0aee215407b8d4a801f003c04a4075a6f60c840b585770cca09b44468ddd13a62cf466e400f81de003c13c86e1100201d457d81a5164a08c45538a8d2b62215462c8a29145e28c47008c5b1852249c5d189db04de0bfc1428b370c32286caad82b1170241cc83a893b14a501d657f800f01de02d405c827910aa28bc5138ba3182a01d410981d7030a4dec1568855144e30549bd8b6f145e2e8c49388010e7e1b543ce8297083e078c05b82d103b624c47299127270e0f3c7478b5911be233c0a1929f1272262c47887c905de468c8cf8c970e36125c86c848d2ede18d203ac00f01de02d405c885504f21b8440093b500ea2a5c5148c570c4a21d41378c291462276c3708f27050a094a03ac8551452315c3128875276a09bc5138c151462276c86181f1185228bc5d18927016a29dc54885e51e4e4acc27b936d0b2a16744188075060e42c471b40b990022a540d78aef158629ec4298a29145e289c5188c57124e2e8c60a8b6f13b63c9c2f2937b15e608e455695d50796394c09993871d1e232415a89070c520824700936d0172059211cc321047a05aa077c095001e09e437080ef15f606945928231154e446c42a8ad5145228c46148c5724c2276c11c887504de0bfc1428b370f7a286a142c8010e7e4acc27984f70d2e165433085750aee06c2077caff001e21541478aeb07220b2c13c87230dc2200414282bd00de03bc1468a96857b215451889db144e305439f879d083e01bc05b86250a4219847a682ef03610a16007828f15d6215451889db144e30545178ba307220c8414b806f0c4a430c1428b02852f1cfc20f816a828702dc94f876d0ed6150c127832d02850a365148c571af2189443a826f144e305451889db218607c461489f924c20bfc14b86cb0fb241bc50d811b04ee33742bc8997051a35a214bc62525662adc27b936d0796167403a8e36836302dc0d8830f065a4b8ca08428f958a2a5c318806e801f003c04a42418f3a1b5444482411119063e14b8101031d09de79380c3051d046e5148a2718ae30547938276801f2c2c00780b515fe09e442a8ac5144e305408d82b990aa094e5138a2f174630540b9ca7d0bca2c0a08dc79d04a60b0408d817300460d9401842ad83de39cc142428b956e179453a4277a342030c13b88c8847b289c60a823c84a719943ce86d5189a2224120d623079e1f246f1807303921cccbed418f8e461e740c7843325c508f662686650c2a1afa007c00f152d053e0ef823c80ff17f430c8b80801f01bc16582790e46003c117814f020201fc236846525c6063c585828b055a1efc1608240831f1c8c3ce8cdb087a156a03fc855144e003c0a78279045e0b2c3918cb316160ab47af807f05820f3c0a5818f04a616bc1b5828a80ff0e1c3918cb310aa289c080822f05960ab47af82c1079e4f3c2898433051601fc1b585b4856f3b8c30a81350f89090607f824085170b2c3918d2484830d942e1420f86ca0dac018418f90aa289c60a8a291932315c13c87050e121dd40d088710c1e063c033913d198e0c3455b82cf0905053e5858279001e08bc42a8a27182a28a464c81010e4611ac659820f05960ab40a788410dae0a2c1b981c3048211f444642ad90aa03bc75285e2829f1614235872319761c2442287bf03420b3c1b2830d00ce053a147d1a1119108be42a818d945203d60008ac4801f0b2c13c87230c6203d41f282eb052e0a84007846b10aa0a2c0e18241051e2c2a007c2a1052e0f941b782cb0e46007c0a5822f284a) (ReplayFast.packedGroup 6 0x336a071c01b152e001c077884b20264fa4653401b952e2c2c00d80b500ea2bfc0038321011f0ce442987cf183a28a45178a27192e315c50a8ba3182a19ac33491a71e4e15340958cdc8037001c27081f5161601d457f800f10aa289c60a963b1452315c8d3863106423c9c00ac855144e30548eb8a2f174628543e78dfb0a9a19ac03d8b8119ba26141488496800f01bc00a80b3001e006c0038047110a38e454b808f163e2acc540949d10a6054c09982d11262060c5148a2f144e03247a18a15124e2e8c5b788d100520cbc4b9898b028225c41f0871b006e3bd4888847f0183123c406408f802a006c0598047152e01d471c8615110a001c02bc8531c02316c0a98a2f144e28c43c883c9078228545d18b6f13b623440148b8112e6262c32a8547155e29f416881db126204d424b83e11dea459a023c007001e2c2c0238a9b21022c7c5598a81293a325c4298c1d05a204cc0a28a2f144e0f6c0648ba3182a1c6c66c8bab02a644b2023c007001e011c8718a8f154229cc64b8fdb183a076c3358669145228bc51883db11b22d6462b8a151746276c4c391750a9a125c5c0854f0c565eda023c047000e214c3e78c1d145228bc5138a31192e315c50a8ba3182a276c33586691e4e469c2a6812b187d011e003800f15722a1c42982d103b624c45148a2f144e28c409980c907ba0f6c62b8ba3182a276c66c8e3716b201245c0401b802a006c02383f106e201b49de82251db207b2023c015152e455c117401b802a3f9457f8b0b152e21545148c571e4e02cc00a8075234e21545138c1523ae28c44ed8a2f174628543e78dfb0a9a19ac53e8c3f0052407c0ec898b0a9e125a00ac06f15fe015c1c8801b152e38e402381e5000a1b840fa80b30c2a01d442a8a29145e28c462b899313b63c94771889910ea3bec2a3878f005222cc4668981133e240c4638015011e2bac26f845915b1023e42a8a2912ca30a42bb94e305fe16549058421099101d60078b0480c7185495e86630b4e38dc9b68b8080af040c54b401b808e079400281f5001e2c2c02b821b03ae069c0d6808f03c63074429819505a20f741ed8c97145e289c394801b0cd228545d18c1500c62d640fb8edf15d61a3c868822d0d9a22a202bca97008e003c58581e5070e07d402b9081163e2acc60e885305a20f6c1e78a29145e289c0648c57142a30548d3807303720aca039cb811df214dc40640578166011c58581e510aa28a45138a3118ae30544ed8f2700e62bac6bc862500ae2abc3c781f1234e4d1461f4073808e003c58580b303ca00140fa84df160a21545148c571e4e469c42a8a3113b6289c60a8a2f142a1f3c60e8dfb0a9a01ec28b8aaa80af07943128c5b078e21545138c151462276c86181f11452315c6bc8f27000a1b840078ab902360f2c29192b2808f0e1c0078057110a38e454b884b07e20884081806d05d63c14a758ea716d641a402086db1146136c330876b0eea01cc0238aeb0f7a25d407484770c3637ac43840738db6156c0fd4057952e2bfc03780ef072201cc02b800f16160c840fa80b301c621445138505018230543e490c92c7601d414a8aeb0c4a13b2071c48909be2bac42880f10c4a003c5148c2918ae2c1443a822d060a4eea047c00f035a069c585885104b607ac0cf8a2f0a5a289a039c00f0259015e0078b0b00ae13a4037405784f2003c585832103ea1b54037822f07222154039808f01821f24840807500ae2baa060ca27182a58ec5178a1511122c1456c807b15fd023e2f1823d210101d636a83e505d60ecc12480750f4e0dac23682f109fa144203ac5ff12e901ce007822f10aa289c60a963b1462276c5178ba31452315c1c886d50642122439480e315d64d4c57f862500ae2c1427687c9234e17c41488b81130a430c24b4057a76a1dd40398974801f025402b800f03ca2a5c5b4915680af025454b8057001e0d7c0b3915680af025454b800f06be2984076800f22ae0794400814300ae01d4047810305d60f945758aff00de33e43128c2918ae27e411183b310ea08cc18285970b3a2c0c56c934d106215e422582770eae03047a24075801e0d340f2915701da015c0a1816902061e7436a872305960f943718f37014e05b470980e504221c1a02bc00f03ca455c076814300ae01d4047c1a5164a2bec12e87bd166e03c4365890f143228fc4d68875060a165a03ac06f001e455c0f2808f0da6079c076820100ae09540e9848902860a0407a89ed14962bfc9bd8ac51e963c7446c898716062bac365871d1b36109cad64057961601bc8ab814322ae1c8c40080ef07222bac02b861b0446292c03a8afe80af015c65941438542040e03780ef831a2142076c00f03ca2c2c4288a2900de03b458097cb20420c0a076c851145200044288321158a05ac11e8afe81c304f41e292768173315c8d6826880a31854577400f812a01bc077800f152e014471c86830172215c9658a28817300cc5814051817203bc0078a97006638e413c820701c22c0c0288857146223e45138b6f145e2e8c5148ad9155e298453e82a505a24f7c0ed87430b5a004c82e8bfb0afe43f40d18b5a80a302e413c800f0b7a168c0288557094e31b40bb976281c302e413c800f152e03b4070872307d61dfc25f883d0a0e1a8c0d540e1958a038453040ed85961c8c2d1805101d9)) (q (ReplayFast.packedGroup 6 0x2bfa023c047018f05645624047808e1a3403a8853144e02d65628071816a2aba02bc0010b720e9a023c001058201d4038837b008e21545138c1504ae28a462b8bed145e2e8c16081010fb2015c05c8b1c80eb2c0403a8b0a809f013c63f40c180020b04198815f2a1e0d9c1718fc31e623ad400082c106d60bc41de8263063501d656280c1025a00044298a2918ae3254361815d145e2e8c5138c1501722bfc906815900ea0d9c04e82cb15d646ac53e8001144e1b0c514920d192a315c0ae88c90af6031a060c853145232540ac920d144e30543618c5702ba28bc5d180b900ea5f2c1608aff0662020c09680012f960b04198815f06ce027475a82c305e201041a3815081070f3ca87888d0cc2020a05ac3d505b230545b78f91224e308c05a40bf80025f2c1bd82cb029a10645688098817700dc918858b245d02d6908912c813b00040ea836700d202663ba982f2f9501d64298a29192a1b0c62b815d144e3804439923b078a033c22488c90b1e1362012c03710a628c44ed8a27182a28bc5d18a2918ae30a41338ac31592082c565880126f235e49bd8c5b1a9e00940f88e8e80e3214c5148c95144e2dbc5178ba318ae01c403a8abf164a15845468e150d860b640be91ad097a37545c88b81011f1494ab2407590a628a45138b6f182a28bc5d18073150633d455a407398ae2fb405c8a8119ea2aca038c00110a628a464a8a3113b623e45138c15145e2e8c1338aa915aa29dc5648acb25d620040f081db097a05f478f937b2ad22d7c74787c9021a18ac4d38f3118b6150c08c811d29e6578c52d8235027d015e39f88531452289c5b78c1512c2315c02b8b1b156a3d2c9bd8f1d05b24f647f483d516b2077c87488ff125a0e8202bc0010b1a015c1e28581108a0b3c4298a2918ae2fb45138b6f182a28bc5d180b903d24844559405790a628a462b8bed144e30545178ba312c2316c43984f901722acc4e281151d61011e1338aa915aa2b2456586c310a628a45178a271912325462b8ba3182a05743f18f1f16be043431592631e6201c4000837b0b02011c41e8ebf1d020bc4b22404780020dec2c082cb108a3e24a7981f3061e59143ac8228808b1854217403785ee0002014c3cf1f790006000809480370f6493a400f88b225ec4c08e8f0d0a00a2003cf2123b1001677188710c362bba000c06f152e00140f2800101de001c00281e501de006c1af915700ea00040078a6119f20bac1908c571e4a469c61481fd1606214436a848b0f9e0e443468a2f144e28545d18c151112222c05d866f19ba0a1c0d482b30eea232429889c902262bac2cf866d1089003e0078226803738e4585800503ca03bc03a8321000221443e78a2700ae3112002ca9701ee001437080750002006c04c80b510a628a462b91a702a63c9464c8b8112de23343468391008e289c5b78a2f1746249c50a8b0b155e0b4476f8f4320d61d0c04e8b0320d204c402281db19e61c6c1f080371dea4444060808e808b233445682d1116623a4468891b170225bc47681b300e6331c58b9189008a234c1f040b58036000407b868d00ea00143708391008e1f243e5809d96162c0c1f586d11b25026634680050dc20e440238007800e2c2a047cb59055e1142023c8531452315c7928153234e289c60a8a2f1746249c50a8965193207f43e78c1d0cee22240a28b8111922344466896f16b223f44cb891b268a06a40ee8291008e41ac38a81b310661b34184830d0992042200dce39161601d44298a27182a03dc1c880010d1a07f43e78c1d11120f3c330808f00362baa02bca27182a1f3c44481fd1452315c1c8868d0132015c5754099944e30543e788890cc20f3c047c2c101322c0a039c2d1017d006e60e87cf192e05144298a2918ae469c5138c15145e2e8c50a85f126a6015c1ed912d19be006a02bc057234e17c49a98b8080af05144b789cb0a5e0f7a023c7cf183a325c33783df26ba07640829111091e1c6a00dc7cf268a01ca00ac5b9022d001e23a806c800301bc003800f003621e4000801515362c7c5598a81293a299442982d1030604cc4988a29145e289c0648c5717462dbc197809d013625c46ea8edf0d9a22b4466878f10e213c47d54015952e001c00d8001002a38e430a888500ea21e402b401580ea21e45858047016a354404787cf1bf630745148a2f05a219ac33483db18ae28540648b59234e15345c04001800e006c43c80050dc2003c0fa80151c722a5c0008b1f15662994429815305a228a45178a271e86032462b8c9917462dbc8d380bf91a223345c0891b00f606cc37a88ac80f7077c76f832f013a1f4a000c015152e38e40fa8007003621e400286e10c2a01d442a8a29145e28c462b8c9912ca00045d189db1e4e469c7718efb0a8e1e3c4688029116623345c0891b133e240c557865505a23b7c7a1906b03661324905830c80334f7c15282b6802b07d4003801b10f2003c585801521c62a6c5478a571542325c4298c1d07ba0f6c3348a2f144e28c474788d9142a2e8c60a88f91186261c03d81f70032125c3498329017d005658581f5000e006c57f887910aa28a462b86311e4e01d48d38855144e30545178a150f9e307400a854d07b601ca00dc00700362a5c0718aff067200144258e39001e21545148c5700022c1477d8ac51606034c17580e58b3e) (q (ReplayFast.packedGroup 6 0xd9c42583f109ea5b740e98f8510ae33dc51787c9012d02a60008023006602a410c8b0310ae1b2c08a8a268153000403f8023006638e40548369155e2c0c42b8a29145e289c5188ac518ae2e8c5b789db05b22bfc56c91ad003102a6000837d01a238e427a8d070bb6215c0f68335145253f48f98c290151036e0008acb20b22b3203fc857004600cc03f80db232e045a08ac023232e045471c4117a04238e451381158d064772081cacb156a3a8457840db80fe008c01997cb1c72215c069ca2918ae0012058c3c510ed01fe0008037004600cc81097cb1c7201fc06988531c0228a451386150c3e188464a8c5716de21cc05083c3119a246408180b10432036c5f08aaf022751443ae410393f232541c9839512ee3d0c2bf85dd0eaa2c9c9448a8481a7000401b82cb06f6008c03f803320425f2c71c88531c0228a4513861f0c42325462b8b6f10e610441e780a10786233448c8aaf0eba51445f08b008163325458d823f05b62aca050c0371596023e0ae91ee80ff000401997cb1c720b8c1b3919710a638045148615192a2c6c9b38b1c80e300043ce86d50a861daca79884505de06fc12287070e425a8a011c02300dd00964298a2f174601fc863808f2c15008e585802500462b14429897d16090196000846d005e1b543d380b1064a028202fc333005a034a012cac500be0094346885300e2289a012c00100be008c012836700ca00b4015833d2dea30bc5a2808110a60bbc5138c1501ff03fc18783bc81ff12d4ae040ed80020c3c2be406580020094562802300be019419b84e50666214c5148a2f144e315c50a80e901a71b5406982f101da4234bd640ed807a0d149aa81bc81d330545828aeb2b820a0c8d491ab017b36ac00b933880cb0004346858d053a0b041988065066e214c272846d145216d462b8ce501621dd443888730786033a058c00118d217ac385405f80462b1442a8a2719123054b1d83d5155e017c2e680452101017e0008023158a00941b380e3066e00ec36a908d01a60bc43b5824529fa4df47c6850b2cc606f201dcb0503fa066c58e4027800211b4160836b0b6a33942d78cbb048a12ac30b94ba8047000456280250dc22004068805f0162009c341803b10a628a45138c2918ae30545b7801b004603b430d91ab262e48c42ca83c309ee4acc3ef80ee8077000405882e306ce0754064803b000200b40158175017900ee0008853144e30545148c29016203240ea83670f7e0cdc01d850b02f2198444487c9104a1c04aed80a980ce48bc575403b80020cdc3df8853016203240ea80d10dc2091401d8b0301d2289c60a8a2912ca1a0c0bc85110cc212ec44485e70c36493a01dc4e510021cfc01d860f18b60854700403b800207541b381790a22135429a950f070a00ec0548e28819300040ea836701a21c8407a801d019200b41268eb508be543c24084b28193000406880f5003a1c840ea87bf066e17a42608469058612cc6599178804f00040128853144e305405a810100461f24013808d0c9603342ad85b508ca53cc18e86fb1089009e00080c908da119401394f30e020c742d28d20819300043df8325019233942da85b3093623da064c0010f7e0c9438581c711ee4efa05ac00105c60d9c0ea8fc30f7e0cdc2368647064a09142da851129761334a87841311ea1042058c855011332240228afe80bf2b144298a270112017c346807080cb000419882c102ea023409785b5019a019202fc001011204044298a27182a009456282570f921f6402f8b030daa1e742a1876b0eda53cc178884505de0b0412282470169017e0008089020200940688ac50e420da405886d50f3a1c1c02f8e43037e0bbc06440898002214c5138c15004a03fc0ea810301ee1efc19b8089066605e43308345068e2224a8780410f920b0c26782a3055503de0008367005a05d419e8eb50986543a044c00101a203d400e80f70e4207543df8337098217a419984690586022428885330ffd040e00081d506ce0b8c1608fc306621efc19b846d048a14442d585b481ff00041b3802501a22b1407881030de603fc3ce8c2f021200aca3e96f5061e0202084c00101a60cda082c00100d6000419b87bf06ce0b8c06982f10ed60914a7e8f370a160ef441d8ea68207000401280f101a2031c562820901ff2bac57f862501fe2c0a063c72101ea058400e842d000203d400e872106ce0cdcb53824d0dae117c25c93eb018e1c1207bc00106ce1c8461782ef0daa07e465989291c6600c422f8081224103d600083670e420b8c0ce84a481e300041b382e305823f0c3df833708da0dac2da817b19ca390a077c3c311924acc13883fa8193000436a879d03f232cc494870708be081406481bf01020db4b7040ed9be66102074c60f01fd038e000836705c600acb558551209d034e01786d5211a0bc4a3e40b5ad4629b423740b190a6289c60a8f4b16de28a462b80b1235a3c749bd8b5911fe24b403f80b519ea2ada064c0010f7e00c40c881c703f261a438688412e16170a063c8210b05011601b8044817300041bd81c5063e02348468566816b289c5b78a2912c2315c9878a7502760b641ea93d9075243a40a740758002011e0c596f4804b01bc5808b0b018e011c03a8853144e009434680b4804b214c5138c15145e2e8c5148c950d86315c0ae80250172) (ReplayFast.packedGroup 6 0x3c74029835900a22ad2029cf1d18ae46b45338051a6f60b9a026ca8106c22992025d7cb235a498c43982312f5618a41e18f1d119236ac1fd4005945230a403a8004808f0f3cb1c40438c4202c2012c00106fa047c0bb82c30592130c209804102ae0d1c06f8179010e5822011cac11586421c56540138c360142002cafb000a2b0a007cc8916160114564897d163d001e00082ef036e3b72002c97d15e9000e03780010026001c01280231c7222140018857145230a462b8b050f7a2bac30d922f1c5a1654438806708821dd4ab180d51ce22c0a001c00100261b840038005004a008c71c88850912003c0218d930daa1ef441e8855145230a462b8965008e46a4575861b1a9617c491891ab10e2165403388cd0eea000c18e9645097604e41cd85ec808f2b0c08e87910759010e0078023004a001400380130086011c71c804b10a6054c5148c572352013430d8577235638b44668a69156e0b640298674809b000455682430c45012e00380231c722b0c566861b1ab1011e00082e306ce0fc427a8cb501c60a6418b83371a9201a40e2833508d2519401f82a7090e440445040438002008c0028013000e009471c888506fa05dc3de8aeb0c36352c03395631b19005e55682d90cb900565948acf15ea2ae4571861b0aee3f3a003c013000a00940118015160a2b14000801910a6001c5148c57235238e40a98a2716de28bc5d18aaf05b23d0c53080171b2602e406a8515021a192c04688c917022e7c066807b0866010c452401790a628a44fc8017160638047cd85dd0e85005601180050026011c0128015000e0212023c00108d6364c1e8883b11ee386a009c023000a00940038b0510a628a462b8013235238e40a98c95144e2dbc5178b01006e2e8c50a87891c2e31fc4d286211702233448c8aaf2aca044a00cc0010b7a022c1be81770536039c2c88020802700940118e3902a6214c5148c9518ae2b2ca0b86c31c2e21cc31080a0801f0094582400780020d9c1f8829908210016037804d004a008c71c805910a628a45138c2918ae003c0028b1f1592299456e8aef2352186c2bb8b6119e2110c3678806800b00944298a2918ae008c71c800f000a28c44ed8a2716de30a408a86e10c2a303c023826f023a46b4054854702a62e040498001004a01644298a2918ae008c71c8c29001e0014607826f023a46b451881150dc2185451380470152054c5c0877513b62dbc5178a152ac607149d3806702320b3c6e994e30a9e169c0038aac801f2bfc000858d009a016401288531462276c5138b6f145e264c50a8a2918ae045437080231c7218547718c0f0eea09bc06c80190a8e1e3c02580d5001e145408680a51589003e771878f1df61854566958f150a2b848218fa7235a0b640098007026a003c24a404b8ace000200cc025022a01640118e3910a628a462b8ee30eea303c06c826f009a28c44ed8a2716de28bc5d186e1159e2b8c55c8a6b235a0b6400c8b31256602e427984f700962a1a06cc0010aa25a9cb7a80d5037e10cca5d4059800204540268025004638e402c8855145228bc5188c2918ae25945d189db000a036458f8ac914ca2bbc8d484470f1e1de42bb8b61245e265c466806705125bd496f867481b3000462b8c2909121b8471c8615181e09bc121811d235a011c05491af0f1e260c5c088cd12fe151c32a84972baa15dc2ca8bf508aa1b3460940a998522bd455c85770b2a0b6450d8470808f011c71c405995fe009408a88531452008c02c8001004638e430a802518ae3b8c607877504de0c4c42a8a2714622dbc4ed8ac5235a2c143c78547014b2e04049caaf2aca08ea02cc0011c720b8c42588551452315c77180e5002d013e0008265163e013c58d404d80de045402c80b3004a008c71c80a901aa214c5148a2f144e28c46148c5717462dbc4ed804d000a1dd4052812b02a61e4408e80932d2e2bbc36a861b0aee0362049c615235a151c049854f095204be34f86671ff5024e5558a7905b22e04049412b943a2bd208ecacf158617c405d40a5800238e4002877506fa30bc171884b014a32d2026c001004a02a44298a2918ae016406a837d022a008c71c8aff000230bc77187750866013208dc00106fa30bc2ad82e31096067442240a980020df408a80231c720da442a8a29185202a4023c001008e2baa054c4ad0001025e0008e3906d20b8c42584f51d4e018c00287752f960894834824b03da33dc36e8f5880c713ac0004059800202a44298a2918ae0e0405980231c7204540e2843507c600143ba870b08825a9c0118e3910a628a4614809700b249b457740598002008c71c802510a628a40e28c57000a1dd408c8a3113b6289c5b78a2f142a185460791ad07864e9cab182cf00ce538c57a8aad00b204d4003806282332aac56b932705b215dc6424115804a045208bc893163d045642980f595fe28a462b82648153016c0004025804a01ba04bc20b231a2b0a03fc00101ea0da2012c00100fe03440118033100202a40129197012e2c0c42b8a2f144e2b144938ba316de2b641528a61155e4f7c11d8a7d07a6076c009838c812f008c012919700fe00cc71c82070d06215c5148b031c3e286a012c001015201fc06880230066025c5628aff10ae289c5b78a2918ae46b4581823b14fa2abc0ed8024812f0004068803305c6)))) (q (q (ReplayFast.packedGroup 6 0x2c2c001834d10a2289c60a88192c75009e5358361150d0076000805700060d340358073003a007c7e082e31f8601c419b8027009a21445148a2f144e315c50a8c150002006c323846d09ca000c1a680d500ca30bc56282832b82156c58283d907ae16d48d48ce5043a451c99c83c51269013632385b90aca07fc07d8fa30d69009e000807100060d3402b806b1f820b8c7e1833708da007c039804d004e214402c82c106d605ea013c851000201c4001801b00ae01ac039804d069a3f041718fc3066e007c02c8ac5004e423401d407180ae000c03580730036007c6d8836101f101ae000801b10a2289c60a8b0b2c762b141ea84eb155d015e02b8b0b00360ff2034c4e300010016272801b10a228a45178a27000a315c50a805f161603a45624057800215440244051955e012e1ac8a608093006c096404586b22aaa018c1e306b206ea014cffd008a2bba00fc18506c206ea00dc06f0002200400180490036007c014804b1f8100a600f801b1002000c0148083008500a6014801b000601cc00f8049016a01ec018402980020124028801f8002006c0248003069a007c7e08369004260ac012c00104320b2426b8024803f000400d804900060d340ea80f7005201cc02b88511452289c64a8c57182a01a400f806b0f7e0cdc41583330f923b540bc406b80020754056807080d3000c1a68029016a00c405a858d0d1a030412f902124c601f443940578006006c1a68049005201cc0648057003e01a4018ca8306c2299a00fc001005203dc17182c30592007c26b80310312010418a90cd037901a6000803700ae21445148c95144e305462b8c2905c61a34001834d013a01a443888730c1e048403584110b1e18b41e783ed2a1e222c00f80fd2042036cb96815d12ee491c1b082e100f1015e0008331058216e402b85af0b62119cb0c4029800207540bb9151003e1aec26b82c9023d007e1a285fa8037000400180d10036007c0148e912d6a01ee5628851145228bc5138c571746305407040519002012e059821900872874575401f80360b2c0248003069a00a4748801f0ad61cbc0388850803f000402480d10052010c001801b05960d3400f8851029a28a464a8c4921ee05bcb6f840519420aa4114840b0342408404f404380020b2c3ba90ed003e053405f8347013100a60248003069a0caa00dc04900522c2c00080d105960274025800101a20b2c04e81d505c63a042728ac510a228a45138c57182a21cc021801b0786232462490f7079e222c3e4921308162c0a014c04916160004001834d01a20b2c04e81d500f600a44288a2918ae21c43078179011243da014cc7d21da1f24028860f00523c22028c00121da001c028850321ee04dca874071944e3054038405181ee0142044c3452a1d01ee00080d105960274171868d0b1a3a0442884e51452315c4388873019e0f0c13589e1159501ce546836114e101c64169349082101ae77e807c80a72ab41ac8a5e80a357ac000404b90a228a45178a2718ae2e8c60a8871262e1884561813d15e10126001804b00a24a1c03588010096014403986e100063f044288a2918ae01d451889db250e02cc5628a27182a3c748d68f4b26f638dc02482570f9204041a6807b00e2014a03dc00101160c7c0e3820f0abe0002039c003250e3f044288a27182a2dbc5178ba314522b1403d835700e62ad2028c001009607d40688051161601ee428807b15fd0146001805114b60d64554407b806e289c60a937b1462276c514896118ae000c0598ac5235a3d2c78e8e8f1c6e25540248363187e0b641ea90e880d70224428404b96162bfc025885100b33224022404b9616000403d880100060d3402586e101e221445148c5700b201346178ac500d62c0c061805301070d8453e406b80020bbc171879d0daa042471981d1063203b40404059800201ec02580f1018e21440b480210dc22004001834d0166152c0358105066e13945628aff00a728a45138c1518ae46b478e80530cd245ec02c4053944e305413a88890c4a493a025c07b000621445148a2f144e315c5d18c1500960134562805306c209cc541404b95fe01ec4288a27182a018c6448003069a2b140258083005a00bc3d082f1012620e47d785711e6e080c0538498812700043d0802f05c63a9c79b85d329da00fc049408380020b8c041830f065a024c75f81c107f1024e000950f0496083489f8b6a81070004041883b224202941de408380020b8c7538f37010620fc0c04083800202941de8083039a0c7c1a185db066901ee57f8b0b000203441658003069a01ec0498ac510a2012c050802d005e1e8417880a910720ec4a3e40a980020b8c10f80af0fd653b2050c001000e0b8c050830f065a02a4a879121081e579cb558daf033102be2db80af01530004171821f0b6e1004106404b944e30545148c5726f6012a050c001144e305464480a5077a448405040a5806e183c0c8812702c6128a050c00101060dfc9f48c4a8127000417184a11d020dac049814b02f6175c1ba4093800212841718e8106d6119c2da859306a20ef203dc03703ea0c8400180b306c625544ae8851121a28a45138a3118ae30544ed8ac51e3a46b40b28c9f1e963a3a03aca8106ae2aca02cc87101de21d2028c8511d2228a45178a27174630540288ab306b22992028cc57235a) (ReplayFast.packedGroup 6 0x202acc650001014eb53800080a3085c000404f98a20002026d4bb0001012e7408000809334040004045973e0002021d76d000100de01b91ee80771e0c00040399dc20002018c037295900be7e18000805b2f5c000402999ae0002013c36700010096046800080472d9c0004021863a000200ec3190001006e172800080330dec000401780020b9436a805d2eda1bfa009c00100220bbc7254011816e3d32007c001000623bc037800106fa000c172800f0632019c15d985f005e0c5c0c980f32f865d9c0088017002605dc20488511452289c6148c15245e2bec02a8001005a000c1728317211a317c2e995010f923982009c0010022005c00182e5001e0aecbb3837d01662c2c009801910a2141401c401780020df400182e5001e0c6407997c330be0aec017831705de2c2c827972902da540442880410822289c3fc80c4802300040019767016620040218001001e000c17282bb00fe0df4c2f831901e600bc18b819305de2114080800101e60bbc1be82e506320aecc2f802f062e064cbe1846306a210fc140859b0909003e001800f002e0044000837d1c7231441f58ed32f0225b418f840f010e05b4203401980020df41f2841112da0a0200bc00100065d9c02d8aeb002e061c0ca80191c720fac319801a8033005c00781a500c2061a00bc00100065d9c575800f0166004471c83eb0c66000c1c88851005604ac514878f0f2200566148c5701750046096800f80de0004001801111de003c40097670166005401080170812047c02c8a1d004900560008037000623bc400976701660e441b4840910a228a46448c9518ae00744ba80b704be498c8108015228d0046037800100060df419580112ece016c059801790a228a46448018801f01bc0008003001e23bc40097670166005c01088571452322400c811f0086009200ccc57192a200400183910032001400eca1d00522bea00cc03724c609ecacf932702425eac362815d1af647ba00bc0010006003c1be976705ca0da41f292f70812005c7968ed91e62072c09283191d7e488cac14017806e214c5148c9518ae000c1c897cb24c6408451d8015ab3e0964090808e801f0004001976706fa02cc02d832b0022003c037401180020b2c62883eb2e8d003e57581f51002003c50e8004801f00dc42a8a2918ae325413d97cb24c64ed4acf862f0c5a06d428e40058002000c05b8b671e9a2c2c1e782ef1fc219840d840038006003c002808314c1001603780010022003c0028e3900060d3400a801706d201642bb861b003a05dc00c8cf10882270406b81968033000c0078015002e016400280b3003100760008003001e005400b805906d201940028e390c362b1405980750032013442884a90a9e00ac6ae84c71462199c3c883c513b6042a00cce391002287200bc001001e00147ab84f505c6000c1a68d070bb60cd418b40158022003c0028003023660f2008c06f001e001471c8003002200547ab80590c36005c0268e5525f9005e001800f0022001400a8f5700b238e4019825f0759005600280110166003c00a801710a228a462b8096802b0014008803300910046000800500c60da400c800f000a018c0018e3900ea18544288a2918ae498c0088026801f00040028e3900060d34007801d002a00c402985770c36008c0e2885119e228a42208c572fde3c5c4384023800a38e4001800f002a00c400e80530c365ad40118e551d0d008e00280230006005400796b51c7200c400e80530c3615dc01987f12f9627940228a5c8047000c00a800f2d6a001471c8031003a014c30d8e551d0e00cc01d401580de0004002801d002a000c1a681c507c638e44288a2918ae008c220870b0eea14a443840238d0649ac5754015802a01ba00dc577058e069a00bc0051c722b140098851025600ac06e8e55145228c43c78791022e2b7c62b89db0a9e12a48d5812e802b000402d804b003a003c0028e3900060d34011801510a21a0c5148c29002e08dc30d8067052644846c94015800a38e400a80230026214400d802b01ba39545148a2f14621cfc3c78791022e2ad456f8c5712ca040c5d189db01d646bc36685472465012e000805b003a003c0028e390066073c068804902fe061c0d781e3032a069c16c80768093001471c803baf9600ae0698850803b00040078003003a10d4028401d801e00740158aae803b0074034802781ea214200ec00f000a000c1a680332042007401896b52f96009a015c04b0005009e00082cb1b42007c0d08843107a43dc1148f7f2801007e00093651b410076037800500665f2c0348e3902aa214200dc0130525003e000855100de00140008b6907e2003c14c87ae801f21445148c9518ae013a002c001000a0074001805700d600ec007834d009230bc00d80271f82007c0398851145228bc5138c57142a30548d491ab0be225f4015805f050602f4ae0406b94f60d8452f402b80020bbc19b802b067a5bd45a280ff010100ee0018a5b06c229da007c8510002000c1a6801b00ae01240028fc1185e038c00f8073001e2b14084803a80cb29e41ab8aaa80b33b4453d404d95720d5c543400580ae0014c1e8002800b01bc0248059009a007400240598bf20002026c0010092067400d8b0b01c60cdc0178b0510a20134562803b211a25f42a0404d80ae006c01f82cd0036)) (q (ReplayFast.packedGroup 5 0x2ab47808677183a4d141ee88d914f62ab40078a5f10a6289c5b78a2f174657546358edf0e361b34456809b0e21004e0068013002f01dc58240138002000c0168006801b2c2c4298001000600b400680130b1a00545138c15145e2e8c514800307220a2c5818d9b0d96360483787e306450056001800f0b8e0162009c00d000620040008011016e004c4ba81008023214c5148c571852000c1c8861b0aee48c450e8e01231a2d8427b8030801b0004001802d10a600345858a27182a28bc5d18003072205ca006caeb00020016001802d000a001e001801f001e014c01383e512ea0cd49f48340800b040400b400180de003400280010006003c00d804f07d602447968ed900c10006000800f10a228a462b80110006001471c801b0722013c1f5801f000e3b647968fc100c20b345a28025009a13940058e6d160a09fc700887300e21884135803680230014019800daf9600040078003000a01b47e088531452315c4398a2f124e38e470086210c3e0e44006803715062ad40ed93a2800b000c0028001001e001c7e08857145e2e8c055800d90ae28a464a8c5720425f2c00183911c02451c0ae8259024200da002c12d001a001400a8aea801b003c0008003000e3f0400f801b02023e1c00c8f370082003470087750dce156c0268075003a0184bc08f2d0ede14acaf2400d8006007c00d800702023e1c00c80411e6e0044307861515fe00d40568111001a39ac3d18068803301441f482508023000c00d8f87001e0b0405b80110362018c14f400785025e0402940018002001c001800f0036006402780910039001e0008aeb000e4084be58003072221448a38a29192a315c4fc92630c5e18b4017400780022bac4288a27182a0054003812c802b21445148c570c36005443840078006006400380b70362008c3308046805f00dc0ae8261165e2c9c0879330803f0f9c127805a802b15dc30d8003072221446ae8cf1145209bc27b801480030064001801b00760004810801f16010006001801b0096006402f804900d6118402a81a1000200bc01d86db1f0e135421f8065020238e4027800b007a1214065807190a228a464a8c5717c205c2032c0030032015400783e512ea4fa419f9284807709fcbe5803b00662c12024c04900c100ee58297cb000600ec3ba800f00360064165805f00960154030800100e201ac032846109aa174c21f81011d5a25d404e8ecd0be501de26e8b0a800315cc00040758b760002039c559000101c62c0800080d7164c000406983320002033c6ff000101960a3800080c734cc00040618d02000202fc1070001016e769800080b35bd40004057819a) (q (ReplayFast.packedGroup 3 0x6c76c8067211a3d940224009800600141f5805b009e0004007801b006600240488057004200e47558129114200fc16195550bb61aac05187bf2e310026002803300060fac02d804f1c72000400780110246052476687bf0012002c2e582a304aa013401c401180361054aaa82c91dca04a401080251f690016002806e800f003c001802d002a3f02002c0050002000c1a6800f005a00a47e083e512ea0a0400393e92c4a04a2006c01115e9001600680171616000c00080130036040466d801d001a214c58281531452315c6148391005a001400c9231262e09bc05d401d85de010c016805c8033214c5138c1515ea) (ReplayFast.packedGroup 2 0x9500de000c000802d0012002c0038015010a00040058007000600b400283eb00b600244b6801f0ad2214c5148c571852001471c8009001a054c001839100561e4405d8aea8017003c0008003005a00141f5805b001225b4005806d1f820212005c3eb009e1b54005807320d20524356400b8daa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438119 : (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) p2438119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h43 h44 h51 h52 h58 h59 h61 h64 h94 h96 h107 h115 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z962,Z3810,Z962,Z962⟩,Z1578,Z2317⟩,⟨⟨Z453,(R (R (R Z3209 u94 94) u122 122) u125 125),Z453,Z453⟩,⟨Z1110,Z4040,Z1110,Z1110⟩,Z1773,Z2424⟩,⟨⟨Z618,Z3445,Z618,Z618⟩,⟨Z1277,(R (R Z4125 u43 43) u107 107),Z1277,Z1277⟩,(R u70 Z1940 70),Z2583⟩,⟨⟨(R u1 Z800 1),Z3641,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1415,(R u121 Z2096 121),Z2759⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2901,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z995,Z3840,Z995,Z995⟩,(R u1 Z1649 1),Z2339⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R (R Z3261 u125 125) u128 128),(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,⟨(R u71 Z1150 71),Z4059,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1836,Z2462⟩,⟨⟨(R u6 Z653 6),Z3508,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1322,Z4144,Z1322,Z1322⟩,(R u7 Z1974 7),Z2685⟩,⟨⟨Z845,Z3675,Z845,Z845⟩,(R Z1450 u61 61),Z2148,Z2782⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 Z2943 121),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1032,Z3877,Z1032,Z1032⟩,Z1693,Z2362⟩,⟨⟨(R Z553 u44 44),Z3341,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1196,Z4078,Z1196,Z1196⟩,Z1860,Z2488⟩,⟨⟨(R u7 Z703 7),Z3564,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1369,Z4166,Z1369,Z1369⟩,Z2011,Z2701⟩,⟨⟨Z882,Z3742,Z882,Z882⟩,Z1488,Z2264,Z2802⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3098,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1065 6),(R (R Z4022 u43 43) u107 107),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1724,Z2382⟩,⟨⟨Z575,Z3403,Z575,Z575⟩,⟨(R u57 Z1235 57),Z4108,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1900 u69 69),Z2541⟩,⟨⟨Z746,Z3591,Z746,Z746⟩,Z1395,Z2043,Z2736⟩,⟨⟨(R u51 Z916 51),Z3776,(R u51 Z916 51),(R u51 Z916 51)⟩,(R Z1558 u32 32),Z2287,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2881 u52 52) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z976 u52 52),Z3817,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1619 96),(R Z2326 u125 125)⟩,⟨⟨Z460,(R (R (R Z3232 u59 59) u61 61) u64 64),Z460,Z460⟩,⟨(R u7 Z1120 7),Z4045,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,(R Z2433 u107 107)⟩,⟨⟨(R Z627 u69 69),Z3470,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1291 u58 58),(R (R Z4130 u43 43) u107 107),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1947 70),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3649,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1419 96),(R u121 Z2109 121),Z2764⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2908,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z999,Z3859,Z999,Z999⟩,(R u1 Z1656 1),Z2343⟩,⟨⟨Z512,Z3319,Z512,Z512⟩,⟨(R u71 Z1156 71),Z4063,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1841,Z2468⟩,⟨⟨(R u70 Z670 70),Z3515,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1339,Z4149,Z1339,Z1339⟩,Z1979,Z2689⟩,⟨⟨Z856,Z3690,Z856,Z856⟩,(R Z1454 u61 61),Z2156,Z2786⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u121 Z3029 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,Z3881,Z1039,Z1039⟩,Z1701,Z2367⟩,⟨⟨Z559,Z3372,Z559,Z559⟩,⟨(R u96 Z1204 96),Z4082,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R Z1875 u5 5),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z714 71),Z3570,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1373,Z2022,Z2710⟩,⟨⟨(R Z892 u66 66),Z3750,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1500,Z2268,Z2806⟩⟩,⟨⟨⟨Z424,(R Z3102 u122 122),Z424,Z424⟩,⟨(R u6 Z1073 6),Z4027,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1731,Z2390⟩,⟨⟨Z580,Z3417,Z580,Z580⟩,⟨(R u121 Z1252 121),Z4112,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1912 6),Z2560⟩,⟨⟨(R u96 Z768 96),Z3602,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1403,Z2051,Z2745⟩,⟨⟨Z929,Z3783,Z929,Z929⟩,(R u96 Z1563 96),(R Z2299 u61 61),Z2834⟩⟩⟩,⟨⟨⟨⟨Z141,Z2886,Z141,Z141⟩,⟨Z980,Z3827,Z980,Z980⟩,(R (R u96 (R Z1635 u94 94) 96) u128 128),Z2330⟩,⟨⟨(R Z469 u66 66),(R (R Z3237 u59 59) u61 61),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1127 7),Z4049,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1812,Z2439⟩,⟨⟨(R u6 Z638 6),Z3479,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z4135,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1952,(R u51 Z2610 51)⟩,⟨⟨(R u65 Z826 65),Z3654,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1428,Z2124,Z2768⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z2926 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1003,Z3863,Z1003,Z1003⟩,(R u65 Z1675 65),Z2351⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3325,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,⟨Z1176,Z4068,Z1176,Z1176⟩,Z1847,Z2476⟩,⟨⟨Z686,Z3522,Z686,Z686⟩,⟨(R Z1348 u59 59),Z4158,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1994 71),Z2693⟩,⟨⟨(R Z866 u2 2),Z3710,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1471,(R Z2166 u122 122),Z2791⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1048,Z3885,Z1048,Z1048⟩,Z1710,Z2372⟩,⟨⟨Z564,Z3378,Z564,Z564⟩,⟨(R u57 Z1220 57),Z4087,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1881,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z723 71),Z3577,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1378,(R Z2033 u8 8),(R Z2722 u61 61)⟩,⟨⟨(R Z897 u66 66),Z3757,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1545,(R Z2272 u107 107),(R u51 Z2812 51)⟩⟩,⟨⟨⟨Z433,(R (R (R Z3179 u58 58) u61 61) u64 64),Z433,Z433⟩,⟨Z1079,Z4031,Z1079,Z1079⟩,(R Z1742 u66 66),(R Z2404 u43 43)⟩,⟨⟨(R Z601 u5 5),Z3427,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),Z4116,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1920 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u96 Z777 96),Z3610,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1407 96),(R Z2061 u72 72),(R Z2751 u125 125)⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z3789,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,(R u96 Z1567 96),Z2303,Z2841⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2892,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z985,Z3833,Z985,Z985⟩,(R (R u96 (R Z1639 u94 94) 96) u128 128),Z2334⟩,⟨⟨Z474,Z3257,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4054,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1827,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3491,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1318 u94 94) u122 122),Z4139,(R (R Z1318 u94 94) u122 122),(R (R Z1318 u94 94) u122 122)⟩,(R u7 Z1967 7),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u65 Z834 65),Z3663,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1433,(R (R Z2141 u44 44) u58 58),Z2776⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z2936 121),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1022,Z3873,Z1022,Z1022⟩,(R u65 Z1682 65),Z2358⟩,⟨⟨Z532,Z3333,Z532,Z532⟩,⟨Z1190,Z4073,Z1190,Z1190⟩,Z1851,(R Z2484 u128 128)⟩,⟨⟨(R u7 Z695 7),Z3545,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1358,Z4162,Z1358,Z1358⟩,(R u71 Z2002 71),(R Z2697 u115 115)⟩,⟨⟨Z875,Z3733,Z875,Z875⟩,(R (R Z1479 u94 94) u125 125),Z2260,Z2796⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1056 u69 69),Z4017,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1718 u2 2),Z2378⟩,⟨⟨Z569,Z3385,Z569,Z569⟩,⟨(R u57 Z1229 57),(R (R Z4103 u43 43) u107 107),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1889,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z730 71),Z3583,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1385,Z2038,Z2729⟩,⟨⟨(R u51 Z905 51),Z3761,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1550,Z2278,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z3184 u58 58) u64 64),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1095 70),Z4036,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2412⟩,⟨⟨Z610,Z3437,Z610,Z610⟩,⟨Z1270,Z4121,Z1270,Z1270⟩,(R u6 Z1925 6),Z2573⟩,⟨⟨(R Z787 u72 72),Z3629,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1411,(R u57 Z2072 57),Z2755⟩,⟨⟨Z953,Z3803,Z953,Z953⟩,Z1572,Z2309,(R Z2854 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z972,Z3811,Z972,Z972⟩,Z1579,Z2320⟩,⟨⟨Z454,(R (R (R Z3210 u94 94) u122 122) u128 128),Z454,Z454⟩,⟨(R u7 Z1113 7),Z4041,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R (R Z1796 u67 67) u107 107) u115 115),(R Z2429 u107 107)⟩,⟨⟨Z619,Z3446,Z619,Z619⟩,⟨Z1280,(R (R Z4127 u43 43) u107 107),Z1280,Z1280⟩,(R u70 Z1941 70),Z2586⟩,⟨⟨(R u1 Z802 1),Z3642,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1416,(R u121 Z2098 121),Z2760⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2904,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z996,Z3841,Z996,Z996⟩,(R u1 Z1650 1),Z2340⟩,⟨⟨Z501,(R Z3263 u125 125),Z501,Z501⟩,⟨(R u71 Z1152 71),Z4060,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1837,Z2463⟩,⟨⟨(R u70 Z661 70),Z3509,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1323,Z4145,Z1323,Z1323⟩,(R u7 Z1976 7),Z2686⟩,⟨⟨Z847,Z3682,Z847,Z847⟩,(R Z1451 u61 61),Z2150,Z2783⟩⟩,⟨⟨⟨Z368,(R u121 Z2944 121),Z368,Z368⟩,⟨Z1034,Z3878,Z1034,Z1034⟩,Z1695,Z2363⟩,⟨⟨Z554,Z3351,Z554,Z554⟩,⟨(R u96 Z1198 96),Z4079,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1866,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 Z704 7),Z3566,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1370,Z4167,Z1370,Z1370⟩,Z2016,Z2704⟩,⟨⟨Z884,Z3743,Z884,Z884⟩,Z1490,Z2265,Z2803⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z3099 u122 122) u128 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1067 6),Z4023,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,Z2384⟩,⟨⟨Z577,Z3412,Z577,Z577⟩,⟨(R u121 Z1246 121),Z4109,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1901 u69 69),Z2547⟩,⟨⟨Z752,Z3593,Z752,Z752⟩,(R Z1396 u32 32),Z2045,Z2738⟩,⟨⟨(R Z919 u3 3),Z3778,(R Z919 u3 3),(R Z919 u3 3)⟩,(R Z1559 u32 32),Z2289,(R u51 Z2823 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2882 u52 52),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z977 u52 52),Z3818,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1621 96),(R Z2327 u125 125)⟩,⟨⟨Z463,(R (R (R Z3233 u59 59) u61 61) u64 64),Z463,Z463⟩,⟨(R u7 Z1122 7),Z4046,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1800,(R Z2434 u107 107)⟩,⟨⟨(R Z628 u69 69),Z3472,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1292 u58 58),(R (R Z4131 u43 43) u107 107),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1949 70),(R Z2592 u122 122)⟩,⟨⟨Z814,Z3651,Z814,Z814⟩,(R u96 Z1420 96),(R Z2112 u107 107),Z2765⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2909 u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3860,Z1000,Z1000⟩,Z1661,Z2345⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3320,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨Z1158,Z4065,Z1158,Z1158⟩,Z1842,Z2470⟩,⟨⟨(R u70 Z674 70),Z3517,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1344 u59 59),Z4150,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1988 71),Z2690⟩,⟨⟨Z858,Z3696,Z858,Z858⟩,Z1465,Z2158,Z2787⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u121 Z3038 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z3882,Z1041,Z1041⟩,Z1704,Z2368⟩,⟨⟨Z560,Z3373,Z560,Z560⟩,⟨(R u96 Z1207 96),Z4083,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R Z1878 u5 5),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 Z717 71),Z3572,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1374,Z2023,Z2712⟩,⟨⟨(R Z894 u66 66),Z3752,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1502 u32 32),Z2269,(R u51 Z2807 51)⟩⟩,⟨⟨⟨Z425,(R (R Z3104 u122 122) u128 128),Z425,Z425⟩,⟨(R u6 Z1074 6),Z4028,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1733,Z2392⟩,⟨⟨Z590,Z3422,Z590,Z590⟩,⟨(R u121 Z1255 121),(R (R Z4113 u43 43) u107 107),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1914 6),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z769,Z3603,Z769,Z769⟩,Z1404,Z2054,(R Z2747 u125 125)⟩,⟨⟨Z935,Z3784,Z935,Z935⟩,(R u96 Z1564 96),(R Z2300 u61 61),Z2835⟩⟩⟩,⟨⟨⟨⟨Z161,Z2888,Z161,Z161⟩,⟨Z981,Z3828,Z981,Z981⟩,(R (R u96 (R Z1636 u94 94) 96) u128 128),Z2331⟩,⟨⟨(R Z471 u66 66),Z3254,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1129 7),Z4051,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1820 u44 44) u52 52),Z2444⟩,⟨⟨(R u6 Z641 6),Z3483,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1298,Z4136,Z1298,Z1298⟩,Z1958,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u65 Z828 65),Z3656,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1429,Z2126,Z2770⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z2927 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3864,Z1004,Z1004⟩,(R u65 Z1676 65),Z2352⟩,⟨⟨Z527,Z3327,Z527,Z527⟩,⟨(R (R Z1184 u8 8) u32 32),Z4069,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,Z1848,Z2479⟩,⟨⟨(R u7 Z688 7),Z3524,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1354,Z4159,Z1354,Z1354⟩,(R u71 Z1997 71),(R Z2694 u115 115)⟩,⟨⟨(R Z868 u2 2),Z3712,(R Z868 u2 2),(R Z868 u2 2)⟩,(R (R Z1476 u94 94) u125 125),(R Z2167 u122 122),Z2792⟩⟩,⟨⟨⟨Z391,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z391,Z391⟩,⟨(R Z1051 u69 69),Z3886,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1715 u2 2),Z2374⟩,⟨⟨Z565,Z3380,Z565,Z565⟩,⟨(R u57 Z1223 57),Z4088,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1883,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z726 71),Z3579,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1379,(R Z2034 u8 8),(R Z2724 u61 61)⟩,⟨⟨Z898,Z3758,Z898,Z898⟩,Z1546,(R Z2273 u107 107),(R u51 Z2813 51)⟩⟩,⟨⟨⟨Z434,(R (R (R Z3180 u58 58) u61 61) u64 64),Z434,Z434⟩,⟨(R u70 Z1086 70),Z4032,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1743 u66 66),(R Z2408 u43 43)⟩,⟨⟨(R Z602 u5 5),Z3432,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),Z4118,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1921 6),Z2568⟩,⟨⟨Z778,Z3611,Z778,Z778⟩,(R u96 Z1408 96),(R Z2063 u72 72),(R Z2752 u125 125)⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z3791,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,(R u96 Z1569 96),Z2304,Z2846⟩⟩⟩,⟨⟨⟨⟨Z187,Z2895,Z187,Z187⟩,⟨Z986,Z3835,Z986,Z986⟩,Z1640,Z2335⟩,⟨⟨Z477,(R (R Z3258 u125 125) u128 128),Z477,Z477⟩,⟨(R u71 Z1144 71),Z4055,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1828,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3495,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1319 u122 122),Z4140,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1968 7),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u65 Z835 65),Z3665,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1434,(R Z2142 u58 58),Z2777⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z2937 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3874,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1684 65),Z2359⟩,⟨⟨(R Z550 u44 44),Z3335,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u96 Z1191 96),Z4074,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1852,(R Z2485 u128 128)⟩,⟨⟨(R u7 Z697 7),Z3546,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1365,Z4163,Z1365,Z1365⟩,(R u71 Z2003 71),(R Z2698 u115 115)⟩,⟨⟨Z876,Z3735,Z876,Z876⟩,(R Z1480 u125 125),Z2261,Z2797⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3086,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4018,Z1057,Z1057⟩,Z1720,Z2379⟩,⟨⟨Z571,Z3386,Z571,Z571⟩,⟨(R u57 Z1231 57),Z4104,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1890,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z732 71),Z3585,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1389,Z2039,Z2730⟩,⟨⟨(R u51 Z907 51),Z3762,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1552,Z2280,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1099 70),Z4037,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u51 Z1749 51),Z2416⟩,⟨⟨Z612,Z3439,Z612,Z612⟩,⟨Z1272,Z4122,Z1272,Z1272⟩,Z1926,Z2577⟩,⟨⟨Z792,Z3632,Z792,Z792⟩,(R u96 Z1412 96),(R u57 Z2074 57),Z2756⟩,⟨⟨Z954,Z3805,Z954,Z954⟩,Z1573,Z2311,(R Z2855 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z973 u52 52),Z3813,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1586,(R Z2323 u125 125)⟩,⟨⟨Z457,Z3211,Z457,Z457⟩,⟨(R u7 Z1116 7),Z4043,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R (R Z1797 u67 67) u107 107) u115 115),(R Z2430 u107 107)⟩,⟨⟨Z622,Z3463,Z622,Z622⟩,⟨Z1281,(R (R Z4128 u43 43) u107 107),Z1281,Z1281⟩,(R u70 Z1944 70),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3644,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1417,(R u121 Z2100 121),Z2761⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2906 u128 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z997,Z3854,Z997,Z997⟩,(R u1 Z1653 1),Z2341⟩,⟨⟨Z503,Z3317,Z503,Z503⟩,⟨(R u71 Z1153 71),Z4061,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1839,Z2465⟩,⟨⟨(R u70 Z664 70),Z3510,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1327,Z4146,Z1327,Z1327⟩,(R u7 Z1977 7),Z2687⟩,⟨⟨Z849,Z3684,Z849,Z849⟩,(R Z1452 u61 61),Z2152,Z2784⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z3879,Z1035,Z1035⟩,Z1696,Z2365⟩,⟨⟨Z556,Z3352,Z556,Z556⟩,⟨(R u96 Z1200 96),(R (R Z4080 u43 43) u107 107),(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1869,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z706 7),Z3568,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1371,Z2017,Z2706⟩,⟨⟨Z886,Z3746,Z886,Z886⟩,Z1491,Z2266,Z2804⟩⟩,⟨⟨⟨Z417,(R (R Z3100 u122 122) u128 128),Z417,Z417⟩,⟨(R u6 Z1069 6),Z4024,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,Z2385⟩,⟨⟨Z578,Z3413,Z578,Z578⟩,⟨(R u121 Z1249 121),Z4110,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1905,Z2548⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3596,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1400 u32 32),Z2048,Z2739⟩,⟨⟨Z925,Z3780,Z925,Z925⟩,(R u96 Z1561 96),Z2291,(R u51 Z2824 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2884 u52 52) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z978,Z3823,Z978,Z978⟩,(R u96 Z1630 96),(R Z2328 u125 125)⟩,⟨⟨Z466,(R (R (R Z3234 u59 59) u61 61) u64 64),Z466,Z466⟩,⟨(R u7 Z1124 7),Z4047,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1803,Z2435⟩,⟨⟨Z633,Z3473,Z633,Z633⟩,⟨(R Z1293 u58 58),Z4132,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1950 70),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3652,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1421,Z2117,Z2766⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2910 u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z3861,Z1001,Z1001⟩,(R u65 Z1670 65),Z2346⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3321,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,⟨Z1163,Z4066,Z1163,Z1163⟩,Z1843,Z2472⟩,⟨⟨(R u70 Z677 70),Z3519,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1345 u59 59),Z4151,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1991 71),Z2691⟩,⟨⟨Z860,Z3707,Z860,Z860⟩,Z1466,Z2161,Z2788⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3050 u107 107) u115 115),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z3883,Z1043,Z1043⟩,Z1705,Z2369⟩,⟨⟨Z562,Z3375,Z562,Z562⟩,⟨(R Z1212 u72 72),Z4085,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1879,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z720 71),Z3574,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1375,Z2025,Z2713⟩,⟨⟨(R Z895 u66 66),Z3754,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1505 u32 32),(R Z2270 u107 107),Z2808⟩⟩,⟨⟨⟨Z428,Z3158,Z428,Z428⟩,⟨(R u6 Z1076 6),Z4029,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2396⟩,⟨⟨Z596,Z3424,Z596,Z596⟩,⟨(R u121 Z1257 121),Z4114,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1915 6),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u96 Z771 96),Z3606,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1405,(R Z2059 u72 72),(R Z2748 u125 125)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z3786,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,(R u96 Z1565 96),(R Z2301 u61 61),Z2836⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2889,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z982,Z3829,Z982,Z982⟩,(R (R u96 (R Z1637 u94 94) 96) u128 128),Z2332⟩,⟨⟨(R Z472 u66 66),Z3255,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1130 7),Z4052,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1824 u44 44) u52 52),Z2450⟩,⟨⟨(R u6 Z642 6),Z3486,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1303,Z4137,Z1303,Z1303⟩,(R u7 Z1962 7),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u65 Z830 65),Z3658,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1430,(R (R Z2138 u44 44) u58 58),Z2771⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z2928 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z3866,Z1013,Z1013⟩,(R u65 Z1679 65),Z2356⟩,⟨⟨Z528,Z3328,Z528,Z528⟩,⟨(R (R Z1187 u8 8) u32 32),Z4070,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,Z1849,(R Z2482 u128 128)⟩,⟨⟨(R u7 Z691 7),Z3525,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1355,Z4160,Z1355,Z1355⟩,(R u71 Z1999 71),(R Z2695 u115 115)⟩,⟨⟨Z872,Z3713,Z872,Z872⟩,(R (R Z1477 u94 94) u125 125),(R Z2168 u122 122),Z2793⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z4015,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1716 u2 2),Z2376⟩,⟨⟨Z566,Z3382,Z566,Z566⟩,⟨(R u57 Z1225 57),Z4089,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1884,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z727 71),Z3581,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1383,(R Z2035 u8 8),(R Z2725 u61 61)⟩,⟨⟨Z900,Z3759,Z900,Z900⟩,Z1547,(R Z2274 u107 107),Z2814⟩⟩,⟨⟨⟨Z437,(R (R (R Z3181 u58 58) u61 61) u64 64),Z437,Z437⟩,⟨(R u70 Z1089 70),Z4033,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1744 u66 66),Z2410⟩,⟨⟨Z607,Z3433,Z607,Z607⟩,⟨Z1263,Z4119,Z1263,Z1263⟩,(R u6 Z1923 6),Z2570⟩,⟨⟨(R u96 Z781 96),Z3613,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1409,Z2064,Z2753⟩,⟨⟨Z951,Z3792,Z951,Z951⟩,(R u96 Z1570 96),Z2306,Z2847⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2897,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z990,Z3837,Z990,Z990⟩,(R u1 Z1644 1),Z2336⟩,⟨⟨Z480,(R (R Z3259 u125 125) u128 128),Z480,Z480⟩,⟨(R u71 Z1146 71),Z4056,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1830,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3501,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1320 u94 94) u122 122),Z4142,(R (R Z1320 u94 94) u122 122),(R (R Z1320 u94 94) u122 122)⟩,(R u7 Z1971 7),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u65 Z837 65),Z3668,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1439,(R (R Z2143 u44 44) u58 58),Z2780⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u121 Z2938 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z3875,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1685 65),Z2360⟩,⟨⟨(R Z551 u44 44),Z3337,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1193,Z4075,Z1193,Z1193⟩,Z1857,(R Z2486 u128 128)⟩,⟨⟨(R u7 Z700 7),Z3550,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1366,Z4164,Z1366,Z1366⟩,(R u71 Z2004 71),Z2699⟩,⟨⟨Z878,Z3737,Z878,Z878⟩,Z1486,Z2262,Z2800⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3087,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z4020,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1721,Z2380⟩,⟨⟨Z572,Z3388,Z572,Z572⟩,⟨(R u57 Z1232 57),Z4105,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1892,(R u121 Z2532 121)⟩,⟨⟨Z735,Z3586,Z735,Z735⟩,Z1390,Z2040,Z2732⟩,⟨⟨(R u51 Z911 51),Z3763,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1553,Z2281,(R u51 Z2819 51)⟩⟩,⟨⟨⟨Z450,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z450,Z450⟩,⟨(R u70 Z1102 70),(R (R Z4038 u43 43) u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u51 Z1752 51),Z2418⟩,⟨⟨Z613,Z3441,Z613,Z613⟩,⟨Z1274,(R (R Z4123 u43 43) u107 107),Z1274,Z1274⟩,(R u70 Z1935 70),Z2579⟩,⟨⟨(R u1 Z795 1),Z3633,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1413 96),(R u57 Z2081 57),Z2757⟩,⟨⟨Z956,Z3806,Z956,Z956⟩,Z1575,Z2313,(R Z2857 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z2880 u52 52) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z975 u52 52),Z3816,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1618 96),(R Z2325 u125 125)⟩,⟨⟨Z459,Z3231,Z459,Z459⟩,⟨(R u7 Z1118 7),Z4044,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R (R Z1798 u67 67) u107 107) u115 115),(R Z2431 u107 107)⟩,⟨⟨Z625,Z3469,Z625,Z625⟩,⟨Z1286,(R (R Z4129 u43 43) u107 107),Z1286,Z1286⟩,(R u70 Z1946 70),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3645,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1418 96),(R u121 Z2107 121),Z2762⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2907 u128 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z3858,Z998,Z998⟩,(R u1 Z1655 1),Z2342⟩,⟨⟨Z506,Z3318,Z506,Z506⟩,⟨(R u71 Z1155 71),Z4062,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1840,Z2466⟩,⟨⟨(R u70 Z668 70),Z3512,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1333,Z4148,Z1333,Z1333⟩,(R u7 Z1978 7),Z2688⟩,⟨⟨Z854,Z3689,Z854,Z854⟩,(R Z1453 u61 61),Z2154,Z2785⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u121 Z3026 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z3880,Z1037,Z1037⟩,Z1698,Z2366⟩,⟨⟨Z557,Z3353,Z557,Z557⟩,⟨Z1202,Z4081,Z1202,Z1202⟩,(R Z1874 u5 5),(R u57 Z2496 57)⟩,⟨⟨Z709,Z3569,Z709,Z709⟩,Z1372,Z2019,Z2707⟩,⟨⟨Z889,Z3749,Z889,Z889⟩,Z1499,Z2267,Z2805⟩⟩,⟨⟨⟨Z421,(R (R Z3101 u122 122) u128 128),Z421,Z421⟩,⟨(R u6 Z1071 6),Z4025,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1730,Z2386⟩,⟨⟨Z579,Z3415,Z579,Z579⟩,⟨(R u121 Z1251 121),Z4111,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1909 6),Z2551⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3598,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R u96 Z1402 96),Z2049,Z2742⟩,⟨⟨Z926,Z3782,Z926,Z926⟩,(R u96 Z1562 96),(R Z2297 u61 61),Z2830⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z2885 u52 52) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z979,Z3826,Z979,Z979⟩,(R u96 (R Z1634 u94 94) 96),Z2329⟩,⟨⟨(R Z468 u66 66),(R (R Z3236 u59 59) u64 64),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1126 7),Z4048,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1806,Z2437⟩,⟨⟨(R u6 Z635 6),Z3477,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z4133,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1951 70),(R u51 Z2607 51)⟩,⟨⟨(R u65 Z824 65),Z3653,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1425,Z2122,Z2767⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2911 u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3862,Z1002,Z1002⟩,(R u65 Z1673 65),Z2348⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3323,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,⟨Z1170,(R (R Z4067 u43 43) u107 107),Z1170,Z1170⟩,Z1846,Z2474⟩,⟨⟨(R Z682 u94 94),Z3521,(R Z682 u94 94),(R Z682 u94 94)⟩,⟨(R Z1346 u59 59),Z4152,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1993 71),Z2692⟩,⟨⟨Z863,Z3708,Z863,Z863⟩,Z1468,(R Z2164 u122 122),Z2790⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3052,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,Z3884,Z1045,Z1045⟩,Z1707,Z2371⟩,⟨⟨Z563,Z3376,Z563,Z563⟩,⟨Z1216,Z4086,Z1216,Z1216⟩,Z1880,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z721 71),Z3575,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1377,Z2028,(R Z2721 u61 61)⟩,⟨⟨(R Z896 u66 66),Z3756,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1534,(R Z2271 u107 107),(R u51 Z2811 51)⟩⟩,⟨⟨⟨Z431,Z3178,Z431,Z431⟩,⟨(R u6 Z1077 6),Z4030,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1741 u66 66),Z2398⟩,⟨⟨Z599,Z3425,Z599,Z599⟩,⟨(R u121 Z1258 121),Z4115,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1918 6),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u96 Z775 96),Z3608,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1406 96),(R Z2060 u72 72),(R Z2750 u125 125)⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z3787,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,(R u96 Z1566 96),(R Z2302 u61 61),Z2840⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2891,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z984,Z3830,Z984,Z984⟩,(R (R u96 Z1638 96) u128 128),Z2333⟩,⟨⟨(R Z473 u66 66),Z3256,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1139 71),(R (R Z4053 u43 43) u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3488,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1317 u94 94) u122 122),Z4138,(R (R Z1317 u94 94) u122 122),(R (R Z1317 u94 94) u122 122)⟩,(R u7 Z1965 7),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u65 Z832 65),Z3661,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1431,(R (R Z2140 u44 44) u58 58),Z2775⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,Z3868,Z1019,Z1019⟩,(R u65 Z1681 65),Z2357⟩,⟨⟨Z529,Z3331,Z529,Z529⟩,⟨(R (R Z1189 u8 8) u32 32),Z4072,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩,Z1850,Z2483⟩,⟨⟨(R u7 Z694 7),Z3534,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1356,Z4161,Z1356,Z1356⟩,(R u71 Z2000 71),(R Z2696 u115 115)⟩,⟨⟨Z873,Z3715,Z873,Z873⟩,(R (R Z1478 u94 94) u125 125),(R Z2169 u122 122),Z2794⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z4016,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1717 u2 2),Z2377⟩,⟨⟨Z568,Z3384,Z568,Z568⟩,⟨(R u57 Z1226 57),Z4102,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1886,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z729 71),Z3582,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1384,(R Z2036 u8 8),(R Z2726 u61 61)⟩,⟨⟨(R u51 Z902 51),Z3760,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1549,Z2276,Z2815⟩⟩,⟨⟨⟨Z440,(R (R Z3183 u58 58) u61 61),Z440,Z440⟩,⟨(R u70 Z1093 70),Z4034,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1745 u66 66),Z2411⟩,⟨⟨Z609,Z3434,Z609,Z609⟩,⟨Z1269,Z4120,Z1269,Z1269⟩,(R u6 Z1924 6),Z2571⟩,⟨⟨(R u96 Z784 96),Z3620,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1410,(R u57 Z2070 57),Z2754⟩,⟨⟨Z952,Z3801,Z952,Z952⟩,Z1571,Z2307,(R Z2853 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2898,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z992,Z3839,Z992,Z992⟩,(R u1 Z1647 1),Z2337⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R (R Z3260 u125 125) u128 128),(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u71 Z1148 71),Z4058,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1833,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3505,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1321 u94 94) u122 122),Z4143,(R (R Z1321 u94 94) u122 122),(R (R Z1321 u94 94) u122 122)⟩,(R u7 Z1973 7),Z2684⟩,⟨⟨Z840,Z3670,Z840,Z840⟩,Z1442,Z2147,Z2781⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u121 Z2942 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,Z3876,Z1031,Z1031⟩,Z1687,Z2361⟩,⟨⟨(R Z552 u44 44),Z3339,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u96 Z1194 96),Z4076,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1858,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z701 7),Z3563,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1367,Z4165,Z1367,Z1367⟩,Z2005,Z2700⟩,⟨⟨Z880,Z3739,Z880,Z880⟩,Z1487,Z2263,Z2801⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3088,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1063 6),Z4021,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1722,Z2381⟩,⟨⟨Z574,Z3390,Z574,Z574⟩,⟨(R u57 Z1234 57),Z4106,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1895,(R Z2537 u115 115)⟩,⟨⟨Z739,Z3589,Z739,Z739⟩,Z1391,Z2042,Z2733⟩,⟨⟨(R u51 Z913 51),Z3775,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1555 u32 32),Z2283,Z2820⟩⟩,⟨⟨⟨Z451,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z451,Z451⟩,⟨(R Z1105 u94 94),Z4039,(R Z1105 u94 94),(R Z1105 u94 94)⟩,(R (R Z1768 u3 3) u43 43),Z2422⟩,⟨⟨Z616,Z3443,Z616,Z616⟩,⟨Z1275,(R (R Z4124 u43 43) u107 107),Z1275,Z1275⟩,(R u70 Z1938 70),Z2580⟩,⟨⟨(R u1 Z798 1),Z3635,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1414 96),(R u57 Z2083 57),Z2758⟩,⟨⟨Z957,Z3808,Z957,Z957⟩,Z1576,Z2315,(R Z2858 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438119 ok2438119)
