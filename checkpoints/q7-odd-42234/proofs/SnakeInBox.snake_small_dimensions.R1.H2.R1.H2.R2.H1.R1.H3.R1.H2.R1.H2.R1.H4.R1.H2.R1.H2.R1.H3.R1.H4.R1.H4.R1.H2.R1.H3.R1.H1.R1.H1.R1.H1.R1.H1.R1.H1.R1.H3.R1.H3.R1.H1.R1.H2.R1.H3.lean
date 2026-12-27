import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2115874 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 128107132035269) (lf 131407411765419)) (node (node (lf 401425) (lf 12483338298) (lf 401425) (lf 401425)) (lf 7583703087) (lf 8855378520966094717072) (lf 140203773452463)) (node (node (lf 7969822186296669536392) (lf 16107044881) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584825526706189451290) (lf 69825498701911) (lf 140754603065566)) (node (node (lf 11208532131) (lf 1786068) (lf 11208532131) (lf 11208532131)) (lf 97322144410151951708749891) (lf 128108474425541) (lf 3309861))) (node (node (node (lf 303109) (lf 3359079) (lf 303109) (lf 303109)) (lf 837765199746654370) (lf 129207314768067) (lf 13429720636300764741676)) (node (node (lf 12013707411) (lf 15704563818) (lf 12013707411) (lf 12013707411)) (lf 3557187619) (lf 1540282755446259734) (lf 132507192107241)) (node (node (lf 4093878299) (lf 139648178307096) (lf 4093878299) (lf 4093878299)) (lf 4094124061) (lf 122610245099679) (lf 3195139)) (node (node (lf 88255274378863047984037892) (lf 15034171488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377182403) (lf 1612345298024710182) (lf 3309873))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686309) (lf 1679557) (lf 1957999)) (node (node (lf 117110136348821) (lf 14362001415) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447603) (lf 136904298930389) (lf 2039929)) (node (node (lf 4228128799) (lf 14228553780) (lf 4228128799) (lf 4228128799)) (lf 4228341791) (lf 15101321377) (lf 3293449)) (node (node (lf 56627600613411) (lf 136354743648356) (lf 56627600613411) (lf 56627600613411)) (lf 56630687883331) (lf 132506789404873) (lf 3277117))) (node (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 16040714443) (lf 110620845065368920025317422)) (node (node (lf 963853893275631750) (lf 17046757502) (lf 963853893275631750) (lf 963853893275631750)) (lf 170428463464486) (lf 15101288661) (lf 2105581)) (node (node (lf 14966579351) (lf 126456320278586) (lf 14966579351) (lf 14966579351)) (lf 139650796044446) (lf 15504023779) (lf 3277077)) (node (lf 26940786647049) (lf 8486466157489704943750) (lf 9150666052579048063144) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 128107668906121) (lf 1071986469458493610)) (node (node (lf 1450129) (lf 1736837) (lf 1450129) (lf 1450129)) (lf 91882494582086001678942224) (lf 5839151123) (lf 9372026984762365821102)) (node (node (lf 32437673631771) (lf 98966247473176) (lf 32437673631771) (lf 32437673631771)) (lf 105015911276715) (lf 69825364418639) (lf 140203706269886)) (node (node (lf 11476983971) (lf 15705210986) (lf 11476983971) (lf 11476983971)) (lf 13624729795) (lf 128108474179749) (lf 3309863))) (node (node (node (lf 1351813) (lf 3506535) (lf 1351813) (lf 1351813)) (lf 3020251173) (lf 1679437) (lf 132507057873069)) (node (node (lf 801725406134829203) (lf 16644087928) (lf 801725406134829203) (lf 801725406134829203)) (lf 417811) (lf 999917878962077846) (lf 141303419314353)) (node (node (lf 10805813403) (lf 14228455464) (lf 10805813403) (lf 10805813403)) (lf 4094074909) (lf 140202699579551) (lf 3293443)) (node (node (lf 125905692565667) (lf 16107913328) (lf 125905692565667) (lf 125905692565667)) (lf 125908377247941) (lf 128108608413863) (lf 3473717))) (node (node (node (lf 6198790635083801870468) (lf 3359091) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 5436465223) (lf 62129856929839)) (node (node (lf 7822230220957885309060) (lf 15033171975) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996995733) (lf 136904298930377) (lf 3080313)) (node (node (lf 6375596059) (lf 125356405981236) (lf 6375596059) (lf 6375596059)) (lf 1040447) (lf 17248821409) (lf 3244301)) (node (node (lf 6912532515) (lf 136354877866086) (lf 6912532515) (lf 6912532515)) (lf 118210990497987) (lf 128108608430249) (lf 3440961))) (node (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (lf 12819243183) (lf 8781650092566125297862) (lf 132507192090799)) (node (node (lf 13745439023113) (lf 12080783412) (lf 13745439023113) (lf 13745439023113)) (lf 1396149972701069334) (lf 14698586269) (lf 17181802684)) (node (node (lf 2214846489) (lf 139650460008506) (lf 2214846489) (lf 2214846489)) (lf 4094042145) (lf 15772475619) (lf 3375385)) (node (lf 1333091880732491784) (lf 1477224663142154308) (lf 9150666052578913616040) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 8560262138234951729288) (lf 62129722712165)) (node (node (lf 1812111379) (lf 1785989) (lf 1812111379) (lf 1812111379)) (lf 132503030833321) (lf 1761367) (lf 62129856946225)) (node (node (lf 102815008776339) (lf 117657945423896) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844221098) (lf 123710025195727) (lf 141304358969585)) (node (node (lf 1351717) (lf 14631485526) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 1062975421309026468) (lf 3457321))) (node (node (node (lf 319495) (lf 3195245) (lf 319495) (lf 319495)) (lf 7315267629) (lf 7315497029) (lf 15906726093)) (node (node (lf 29139004497941) (lf 11274616839) (lf 29139004497941) (lf 29139004497941)) (lf 12550824099) (lf 123709622509781) (lf 9445818464106941382832)) (node (node (lf 10805813397) (lf 125355600674856) (lf 10805813397) (lf 10805813397)) (lf 12685107381) (lf 9371954918371161129118) (lf 3449251)) (node (node (lf 125906229469349) (lf 126458870415456) (lf 125906229469349) (lf 125906229469349)) (lf 8412670172896167501956) (lf 1044962122311188646) (lf 3424567))) (node (node (node (lf 368657) (lf 3252619) (lf 368657) (lf 368657)) (lf 3288719403) (lf 7449731143) (lf 69826572574799)) (node (node (lf 2080563219) (lf 15436144742) (lf 2080563219) (lf 2080563219)) (lf 828761849185206420) (lf 8265118743802991411352) (lf 141303956054201)) (node (node (lf 10805829787) (lf 136351522422836) (lf 10805829787) (lf 10805829787)) (lf 69823216705583) (lf 6913040483) (lf 3211535)) (node (node (lf 127005338443943) (lf 139653681234026) (lf 127005338443943) (lf 127005338443943)) (lf 127008023060679) (lf 136904835899593) (lf 3547567))) (node (node (node (lf 1433735) (lf 3506559) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 62128917192783) (lf 140203907735759)) (node (node (lf 101715631349911) (lf 1736849) (lf 101715631349911) (lf 101715631349911)) (lf 136901614182553) (lf 1843413) (lf 210015244632126)) (node (node (lf 6509830169) (lf 123158724870216) (lf 6509830169) (lf 6509830169)) (lf 175925887369248) (lf 15772442787) (lf 3162395)) (node (lf 101716168335497) (lf 1477224663142137864) (lf 13355938164705535475786) (lf 3178833)))) (node (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 1486230763086635074) (lf 62129722662989)) (node (node (lf 5570224147) (lf 15301910628) (lf 5570224147) (lf 5570224147)) (lf 1080961228892078224) (lf 52232641372183) (lf 1657386792662171696)) (node (node (lf 837756402579759250) (lf 126454038577176) (lf 837756402579759250) (lf 837756402579759250)) (lf 855786745484361882) (lf 140202833862871) (lf 141303956250849)) (node (node (lf 55528357437477) (lf 128657222615126) (lf 55528357437477) (lf 55528357437477)) (lf 11953832472922519257092) (lf 56631493189671) (lf 3260715))) (node (node (node (lf 1368199) (lf 3309935) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 15906480331) (lf 16175177901)) (node (node (lf 99516339626131) (lf 12483354682) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136125476) (lf 136904298930391) (lf 679987)) (node (node (lf 1548445) (lf 136350717116456) (lf 1548445) (lf 1548445)) (lf 12685058205) (lf 193520556818464) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 139653010145376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 47834058006599) (lf 136904835916005) (lf 3391803))) (node (node (node (lf 630829) (lf 3449251) (lf 630829) (lf 630829)) (lf 3154468903) (lf 14966989007) (lf 61030076833839)) (node (node (lf 118207768879251) (lf 16107233392) (lf 118207768879251) (lf 118207768879251)) (lf 4228276247) (lf 14967070875) (lf 140754200232120)) (node (node (lf 10671579287) (lf 117660227125306) (lf 10671579287) (lf 10671579287)) (lf 140200551866543) (lf 7181492323) (lf 3326223)) (node (lf 1035923583015338118) (lf 127008023109831) (lf 136905372803241) (lf 3342661))) (node (node (node (lf 1695919) (lf 11274616837) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 62128917192777) (lf 131407411994799)) (node (node (lf 101715094446217) (lf 15033171985) (lf 101715094446217) (lf 101715094446217)) (lf 136351858360472) (lf 1745053) (lf 141304358887647)) (node (node (lf 2617548835) (lf 131954818023496) (lf 2617548835) (lf 2617548835)) (lf 5570601027) (lf 1603340847750594628) (lf 3277089)) (node (lf 101716705222793) (lf 128107668906183) (lf 13355938164155175485482) (lf 3359063))))) (node (node (node (node (node (lf 548883) (lf 3211615) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 128107668906181) (lf 129207851638955)) (node (node (lf 663569) (lf 13422362629) (lf 663569) (lf 663569)) (lf 62125695672361) (lf 8855446076609906966672) (lf 9372026984762366017742)) (node (node (lf 7969822190145161576584) (lf 16643981329) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834533905444192282) (lf 53332690001951) (lf 140754603065534)) (node (node (lf 11476967587) (lf 15034122336) (lf 11476967587) (lf 11476967587)) (lf 13356277955) (lf 128108474425509) (lf 3326245))) (node (node (node (lf 565253) (lf 3408231) (lf 565253) (lf 565253)) (lf 1053937981860438178) (lf 981897982156300482) (lf 132507057873125)) (node (node (lf 10403111059) (lf 16107044869) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 122610110881991) (lf 141303419363561)) (node (node (lf 2214830101) (lf 98967321215016) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 140202699612367) (lf 3219847)) (node (node (lf 95119098552483) (lf 15302606948) (lf 95119098552483) (lf 95119098552483)) (lf 117111747322053) (lf 1612349146650951718) (lf 3375413))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12685025453) (lf 15906480325) (lf 62129856929895)) (node (node (lf 6641530511650192507012) (lf 14362402902) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973740197) (lf 136903762026697) (lf 3080313)) (node (node (lf 6375612447) (lf 117659824472116) (lf 6375612447) (lf 6375612447)) (lf 8523341883) (lf 123710025179345) (lf 3326217)) (node (node (lf 3154452519) (lf 139653278580836) (lf 3154452519) (lf 3154452519)) (lf 56630687948871) (lf 132506789404841) (lf 3350935))) (node (node (node (lf 918828892453732484) (lf 3219847) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449600047) (lf 14966972615) (lf 132507192090855)) (node (node (lf 963857191810515078) (lf 10200743953) (lf 963857191810515078) (lf 963857191810515078)) (lf 170428463464470) (lf 1843419) (lf 17248919741)) (node (node (lf 14966841503) (lf 128655343566906) (lf 14966841503) (lf 14966841503)) (lf 139650795946142) (lf 15772459235) (lf 3211543)) (node (lf 1333091880732508196) (lf 1646665) (lf 8855486620552901755048) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 8560262142083443769540) (lf 1062978719843958954)) (node (node (lf 1712273) (lf 14362001413) (lf 1712273) (lf 1712273)) (lf 97318524526761) (lf 1522263958621798418) (lf 9372026984762097385646)) (node (node (lf 1270031589472165906) (lf 102264782405656) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 105015911276699) (lf 69825364418591) (lf 17249067257)) (node (node (lf 12013854883) (lf 16107864176) (lf 12013854883) (lf 12013854883)) (lf 15235342531) (lf 1062977070778040516) (lf 3375401))) (node (node (node (lf 1613957) (lf 3539303) (lf 1613957) (lf 1613957)) (lf 4094009387) (lf 7315497035) (lf 15906726117)) (node (node (lf 1220629) (lf 17046683653) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 122060287959190) (lf 9445818464107210014928)) (node (node (lf 10537361557) (lf 117659019165736) (lf 10537361557) (lf 10537361557)) (lf 11658617006051033448476) (lf 9371954918371161194702) (lf 3326211)) (node (node (lf 125906229436579) (lf 16644784248) (lf 125906229436579) (lf 125906229436579)) (lf 7822338331541218279556) (lf 131407143526599) (lf 3522869))) (node (node (node (lf 7379382255801213173892) (lf 3391859) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906349229) (lf 6376005711) (lf 69826572574823)) (node (node (lf 1237015) (lf 15033491552) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 136904298930329) (lf 3080313)) (node (node (lf 4228112407) (lf 126455917625396) (lf 4228112407) (lf 4228112407)) (lf 8523341871) (lf 141302345441441) (lf 3260685)) (node (node (lf 6912598055) (lf 139653412798566) (lf 6912598055) (lf 6912598055)) (lf 127007083520195) (lf 136905372803301) (lf 3473729))) (node (node (node (lf 647215) (lf 3408255) (lf 647215) (lf 647215)) (lf 16040468655) (lf 1712209) (lf 140203907735783)) (node (node (lf 1261025489527685140) (lf 12482723857) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101716973658265) (lf 1794253) (lf 2089087)) (node (node (lf 6509830175) (lf 14228717640) (lf 6509830175) (lf 6509830175)) (lf 175926021685296) (lf 15504007363) (lf 3424537)) (node (lf 101716168335525) (lf 12101424440460528091144) (lf 1925227) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (lf 102816082665643) (lf 8560262142083443769480) (lf 62129722712141)) (node (node (lf 3422724115) (lf 15033171973) (lf 3422724115) (lf 3422724115)) (lf 797232803100295312) (lf 52232641470535) (lf 62129856716849)) (node (node (lf 120407194820755) (lf 14630977560) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844221082) (lf 140202833862875) (lf 17249018097)) (node (node (lf 29139809902627) (lf 123159664394326) (lf 29139809902627) (lf 29139809902627)) (lf 55530236715075) (lf 1062977070777794724) (lf 3506473))) (node (node (node (lf 581639) (lf 3309933) (lf 581639) (lf 581639)) (lf 4094009381) (lf 14027432139) (lf 15906726061)) (node (node (lf 10182728842672787832836) (lf 11275395112) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12550824083) (lf 119311441764553) (lf 9445818463007429755056)) (node (node (lf 1319069) (lf 126455112319016) (lf 1319069) (lf 1319069)) (lf 12685107373) (lf 9371954918370892693662) (lf 3482023)) (node (node (lf 125906229502117) (lf 128657893703776) (lf 125906229502117) (lf 125906229502117)) (lf 1630279) (lf 1071984270166769830) (lf 3473719))) (node (node (node (lf 630801) (lf 3375481) (lf 630801) (lf 630801)) (lf 3288719399) (lf 7449862223) (lf 69826572574767)) (node (node (lf 5838659603) (lf 15704342535) (lf 5838659603) (lf 5838659603)) (lf 846776247694688404) (lf 9150593986187843240088) (lf 136904835801273)) (node (node (lf 10805829783) (lf 139650057355316) (lf 10805829783) (lf 10805829783)) (lf 69823216705567) (lf 7181475939) (lf 3244303)) (node (node (lf 127005338427555) (lf 136355548954736) (lf 127005338427555) (lf 127005338427555)) (lf 118211393151171) (lf 136904835899561) (lf 3391811))) (node (node (node (lf 1695879) (lf 3539327) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 53331750395977) (lf 140203907735727)) (node (node (lf 101715094462601) (lf 14362001425) (lf 101715094462601) (lf 101715094462601)) (lf 101716906541208) (lf 1843405) (lf 210015244501054)) (node (node (lf 87046200935750735069642768) (lf 125357748158536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1597507) (lf 8634112179769926238370) (lf 3195163)) (node (lf 101716705222821) (lf 119310502125765) (lf 13355938164705535475754) (lf 3195219)))) (node (node (node (node (lf 873787397950718084) (lf 3424613) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167038635) (lf 129207314784459) (lf 62129722662957)) (node (node (lf 5570256915) (lf 15435874309) (lf 5570256915) (lf 5570256915)) (lf 1466419) (lf 1540282755446358086) (lf 13577312605488510795824)) (node (node (lf 981871590655615122) (lf 128653061865496) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 123710025162911) (lf 1157564758855909600)) (node (node (lf 55528894308389) (lf 131955757547606) (lf 55528894308389) (lf 55528894308389)) (lf 11953940561512599404548) (lf 61029808136231) (lf 3309867))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 14027432133) (lf 15906676941)) (node (node (lf 117110136283283) (lf 13422878792) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674136125460) (lf 136903762043081) (lf 203416228479026)) (node (node (lf 1302559) (lf 139649252048936) (lf 1302559) (lf 1302559)) (lf 851282596235411612) (lf 1585320401457250336) (lf 3178761)) (node (node (lf 8412526040113556504708) (lf 126459138850916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 56630151028807) (lf 128108608659657) (lf 3440955))) (node (node (node (lf 9887797121271134814212) (lf 3473785) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243499) (lf 16040730831) (lf 69826438324271)) (node (node (lf 118208171548823) (lf 16643981319) (lf 118208171548823) (lf 118208171548823)) (lf 3422871575) (lf 14698504347) (lf 136904768684216)) (node (node (lf 12819095707) (lf 14631256122) (lf 12819095707) (lf 12819095707)) (lf 140200551866527) (lf 6913024067) (lf 3178773)) (node (lf 1384489) (lf 7896134315035445444742) (lf 132506789159081) (lf 3162439))) (node (node (node (lf 927837191354318982) (lf 11275378728) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 101553901283135817486237712) (lf 140203773485263)) (node (node (lf 6789122479188201341064) (lf 15033573472) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 1008926177527169180) (lf 141304358887615)) (node (node (lf 2885984291) (lf 136352864600136) (lf 2885984291) (lf 2885984291)) (lf 6644342851) (lf 1603340847750594596) (lf 3178789)) (node (lf 128105521225897) (lf 119310502125705) (lf 131407546245323) (lf 3408215))))) (node (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (lf 8560118005452542083208) (lf 128106595131529) (lf 1071986469458690250)) (node (node (lf 1187977) (lf 13422862408) (lf 1187977) (lf 1187977)) (lf 7583703085) (lf 8855446076609772716176) (lf 9372026984762366017710)) (node (node (lf 7969822190145161560200) (lf 17046683665) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559979) (lf 69825498701903) (lf 140754602934462)) (node (node (lf 12013838499) (lf 15302557796) (lf 12013838499) (lf 12013838499)) (lf 13624713411) (lf 130307497681061) (lf 3162407))) (node (node (node (lf 1122437) (lf 3424615) (lf 1122437) (lf 1122437)) (lf 1053944579064422562) (lf 1053955576194228418) (lf 16175177963)) (node (node (lf 12013723795) (lf 16107217008) (lf 12013723795) (lf 12013723795)) (lf 483379) (lf 122609976533143) (lf 141303419347177)) (node (node (lf 4093911069) (lf 102265856147496) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 140202699612319) (lf 3227907)) (node (node (lf 125905424130211) (lf 15436824678) (lf 125905424130211) (lf 125905424130211)) (lf 125907840344261) (lf 128108608643271) (lf 3391797))) (node (node (node (lf 79791760605864921497911300) (lf 3506545) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906250925) (lf 1941709) (lf 69826572574827)) (node (node (lf 7822122132367603810436) (lf 1785863) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973740181) (lf 119311307448473) (lf 3080313)) (node (node (lf 2080595991) (lf 14631206964) (lf 2080595991) (lf 2080595991)) (lf 516143) (lf 141302345490641) (lf 3178765)) (node (node (lf 56628003282983) (lf 128658296356966) (lf 56628003282983) (lf 56628003282983)) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3375425))) (node (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (lf 11879702699) (lf 16040714439) (lf 140203907735787)) (node (node (lf 1253401) (lf 11274616849) (lf 1253401) (lf 1253401)) (lf 170427658059798) (lf 14698586317) (lf 2105533)) (node (node (lf 8191210140627843104918) (lf 131953878499386) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228358193) (lf 15369789635) (lf 3227927)) (node (lf 1333088032240467976) (lf 44535120453701) (lf 9150634525732254580904) (lf 3490121)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (lf 58827831861283) (lf 7969930299079227113608) (lf 1071985919098699946)) (node (node (lf 1204243) (lf 14362386518) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 14295802005) (lf 1974385)) (node (node (lf 120407194837147) (lf 109961363914776) (lf 120407194837147) (lf 120407194837147)) (lf 105015911211163) (lf 12913288357382309134366) (lf 17249067249)) (node (node (lf 15235080355) (lf 16644735096) (lf 15235080355) (lf 15235080355)) (lf 15235375299) (lf 1062977070778040484) (lf 3408169))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (lf 3288703013) (lf 5436448837) (lf 130307900350669)) (node (node (lf 29138736029715) (lf 17046741118) (lf 29138736029715) (lf 29138736029715)) (lf 12148170915) (lf 118761685827734) (lf 9445818464107210014896)) (node (node (lf 12684861595) (lf 14631108648) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 8265145767599913156766) (lf 3350935)) (node (node (lf 99517413531813) (lf 17047437438) (lf 99517413531813) (lf 99517413531813)) (lf 8412634141899923931268) (lf 1071984270166999238) (lf 3359031))) (node (node (node (lf 7379454313395251101828) (lf 3424627) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709976289488486564) (lf 5302214727) (lf 62129856897103)) (node (node (lf 2080579607) (lf 15301640199) (lf 2080579607) (lf 2080579607)) (lf 846777897163571364) (lf 136903761928345) (lf 141303956185305)) (node (node (lf 6375596055) (lf 128654940913716) (lf 6375596055) (lf 6375596055)) (lf 4228341791) (lf 9445746397715736690848) (lf 3293453)) (node (node (lf 88859811084653856798556166) (lf 131957099724906) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 118211393167559) (lf 132506789388489) (lf 3506497))) (node (node (node (lf 9961593105864873607174) (lf 3441023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 62127843434573) (lf 132507192058063)) (node (node (lf 1261021641035644936) (lf 13422362641) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280873) (lf 1794205) (lf 69826438225983)) (node (node (lf 2214830105) (lf 117661166649416) (lf 2214830105) (lf 2214830105)) (lf 175926021685280) (lf 15504007331) (lf 3473689)) (node (lf 128104447402149) (lf 1477220814650114056) (lf 61030211084331) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 8560262142083443753096) (lf 62129722712109)) (node (node (lf 5570207763) (lf 15033475168) (lf 5570207763) (lf 5570207763)) (lf 1080961229026328720) (lf 52232641470487) (lf 62129722499121)) (node (node (lf 120409073901723) (lf 123155503644696) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844155546) (lf 123710025195679) (lf 17249018081)) (node (node (lf 55528894275619) (lf 125358687682646) (lf 55528894275619) (lf 55528894275619)) (lf 55530505150531) (lf 1892455) (lf 3522857))) (node (node (node (lf 1122439) (lf 3342701) (lf 1122439) (lf 1122439)) (lf 7315234853) (lf 13758980293) (lf 16175177957)) (node (node (lf 99516071190675) (lf 12080021511) (lf 99516071190675) (lf 99516071190675)) (lf 837768498751226002) (lf 136903762043093) (lf 811091)) (node (node (lf 12684861589) (lf 128654135607336) (lf 12684861589) (lf 12684861589)) (lf 12685107357) (lf 53332689952801) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 131956428636256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 47833655337027) (lf 1071983720075411622) (lf 3506487))) (node (node (node (lf 368669) (lf 3408249) (lf 368669) (lf 368669)) (lf 4228259887) (lf 14027448523) (lf 69826438324327)) (node (node (lf 5838725143) (lf 15704580202) (lf 5838725143) (lf 5838725143)) (lf 846777897163456660) (lf 9150593986187708924056) (lf 140754200363224)) (node (node (lf 12819112095) (lf 109963645616186) (lf 12819112095) (lf 12819112095)) (lf 8523341871) (lf 6778806339) (lf 3260687)) (node (node (lf 783718705347707014) (lf 139654083887216) (lf 783718705347707014) (lf 783718705347707014)) (lf 127007486173379) (lf 128108474212521) (lf 3178821))) (node (node (node (lf 1433759) (lf 10200743941) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 62127843418185) (lf 140203773485287)) (node (node (lf 119307280507017) (lf 1785873) (lf 119307280507017) (lf 119307280507017)) (lf 136351858458792) (lf 1843357) (lf 1720444884026638398)) (node (node (lf 1008894837821505680) (lf 126457259802696) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4765294659) (lf 1876069) (lf 3244315)) (node (lf 101716168319113) (lf 128106595147973) (lf 13355938164705535279146) (lf 3277139)))) (node (node (node (node (lf 73733) (lf 3457381) (lf 73733) (lf 73733)) (lf 129205167055019) (lf 120410416439491) (lf 13429734148749317144620)) (node (node (lf 10134659219) (lf 15436128358) (lf 10134659219) (lf 10134659219)) (lf 434227) (lf 1540282755446358038) (lf 1657386792661942320)) (node (node (lf 2214830107) (lf 131951596797976) (lf 2214830107) (lf 2214830107)) (lf 4094124085) (lf 122610245099727) (lf 3162371)) (node (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (lf 117111478853827) (lf 1612349146651181126) (lf 3178801))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (lf 12684992683) (lf 1712333) (lf 15906676909)) (node (node (lf 99516339658901) (lf 1736711) (lf 99516339658901) (lf 99516339658901)) (lf 1387137825643986964) (lf 119311441666201) (lf 1859763)) (node (node (lf 2214846491) (lf 102266661453876) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 1585320401457250336) (lf 3211529)) (node (node (lf 1368103) (lf 128658162139236) (lf 1368103) (lf 1368103)) (lf 56630687899719) (lf 128108608659625) (lf 3522875))) (node (node (node (lf 1417373) (lf 3506553) (lf 1417373) (lf 1417373)) (lf 7449468971) (lf 13893198023) (lf 69826438291535)) (node (node (lf 118208171532435) (lf 16644104312) (lf 118208171532435) (lf 118208171532435)) (lf 4228177943) (lf 122610245001371) (lf 1153058409375531192)) (node (node (lf 14966579355) (lf 123157785346106) (lf 14966579355) (lf 14966579355)) (lf 105015844126878) (lf 6913024035) (lf 3195157)) (node (lf 26940786663461) (lf 8486430125394151096454) (lf 136904835670185) (lf 3342663))) (node (node (node (lf 139273) (lf 12080021509) (lf 139273) (lf 139273)) (lf 3288719401) (lf 132506252353743) (lf 140203773485231)) (node (node (lf 7969714099905612644488) (lf 15301640209) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455804051498) (lf 1826911) (lf 141304358756543)) (node (node (lf 2886000675) (lf 139651399532616) (lf 2886000675) (lf 2886000675)) (lf 5033746499) (lf 1603336999258325028) (lf 3195173)) (node (lf 128105521160329) (lf 128106595147913) (lf 130307900334283) (lf 3424599))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 119311039013001) (lf 1071986469458690218)) (node (node (lf 1319057) (lf 1736709) (lf 1319057) (lf 1319057)) (lf 7583703081) (lf 5839151171) (lf 8855513644349823500462)) (node (node (lf 1269787) (lf 17046839422) (lf 1269787) (lf 1269787)) (lf 103916399648939) (lf 69825498701855) (lf 1153061708313116862)) (node (node (lf 15235063971) (lf 15436775526) (lf 15235063971) (lf 15235063971)) (lf 15235326147) (lf 130307766132933) (lf 3211559))) (node (node (node (lf 1220741) (lf 3457383) (lf 1220741) (lf 1220741)) (lf 1417261) (lf 1053962173398221003) (lf 132507057873101)) (node (node (lf 12013756563) (lf 16643981317) (lf 12013756563) (lf 12013756563)) (lf 417827) (lf 122060287959238) (lf 141303419314385)) (node (node (lf 4093878293) (lf 109962437656616) (lf 4093878293) (lf 4093878293)) (lf 4094074925) (lf 140202699579599) (lf 3260675)) (node (node (lf 99517413499043) (lf 15705260138) (lf 99517413499043) (lf 99517413499043)) (lf 125908377215173) (lf 131407277777095) (lf 3424565))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 1695823) (lf 62129856929871)) (node (node (lf 7822230220957683957892) (lf 1785991) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996995749) (lf 136903762026649) (lf 3080313)) (node (node (lf 4228112411) (lf 123157382692916) (lf 4228112411) (lf 4228112411)) (lf 516127) (lf 15101272273) (lf 3195149)) (node (node (lf 6912548903) (lf 131956831289446) (lf 6912548903) (lf 6912548903)) (lf 98531217785703672605851654) (lf 136904835915945) (lf 3408193))) (node (node (node (lf 385041) (lf 3359103) (lf 385041) (lf 385041)) (lf 11879702695) (lf 16040845519) (lf 132507192090831)) (node (node (lf 18143619768341) (lf 12080021521) (lf 18143619768341) (lf 18143619768341)) (lf 170428463366166) (lf 1794261) (lf 1941693)) (node (node (lf 1318945) (lf 136351925076026) (lf 1318945) (lf 1318945)) (lf 4228358177) (lf 15369789603) (lf 3277079)) (node (lf 1333091880732508168) (lf 40136939708425) (lf 9150666052579047833768) (lf 3539273)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (lf 10994520702001000833058) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 1543675923) (lf 1785861) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 118761551593620) (lf 62129856946257)) (node (node (lf 120409073885339) (lf 14228324376) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 123710025195735) (lf 17249067233)) (node (node (lf 12013887651) (lf 17047388286) (lf 12013887651) (lf 12013887651)) (lf 1017924579749298371) (lf 1044961022799544484) (lf 3424553))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (lf 4094042157) (lf 7315529805) (lf 130307900350637)) (node (node (lf 29139004465171) (lf 10201653272) (lf 29139004465171) (lf 29139004465171)) (lf 12148170899) (lf 122060220711062) (lf 9445818464107209818288)) (node (node (lf 1286299) (lf 123156577386536) (lf 1286299) (lf 1286299)) (lf 103916399665309) (lf 9371954918371161194654) (lf 3416479)) (node (node (lf 125905692598437) (lf 125359358771296) (lf 125905692598437) (lf 125905692598437)) (lf 8412670172895966150788) (lf 1071984270166999206) (lf 3408183))) (node (node (node (lf 237585) (lf 3539315) (lf 237585) (lf 237585)) (lf 1433647) (lf 6375989319) (lf 62129856897071)) (node (node (lf 5838675991) (lf 15301927012) (lf 5838675991) (lf 5838675991)) (lf 846777897163571348) (lf 9150593986187843240136) (lf 141303956185273)) (node (node (lf 6375858207) (lf 131953475846196) (lf 6375858207) (lf 6375858207)) (lf 8523341883) (lf 1859683) (lf 3162383)) (node (node (lf 127004935774371) (lf 136355146301546) (lf 127004935774371) (lf 127004935774371)) (lf 127007486189767) (lf 132506789388457) (lf 3522881))) (node (node (node (lf 1302663) (lf 3473791) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 53331750412361) (lf 132507192058031)) (node (node (lf 1261025489527668744) (lf 1736721) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614280857) (lf 15101239501) (lf 210015244632158)) (node (node (lf 6509830173) (lf 14631370824) (lf 6509830173) (lf 6509830173)) (lf 175926021586976) (lf 15772442819) (lf 3490073)) (node (lf 101716705222823) (lf 1477224663142154248) (lf 61030076801067) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 1663051) (lf 59930565189677)) (node (node (lf 1812127763) (lf 15301640197) (lf 1812127763) (lf 1812127763)) (lf 1080961229026295952) (lf 47834326425623) (lf 1657386792662171728)) (node (node (lf 120409073868947) (lf 125354526933016) (lf 120409073868947) (lf 120409073868947)) (lf 846779546229620890) (lf 123710025162959) (lf 17248952545)) (node (node (lf 29140078370853) (lf 126458199326806) (lf 29140078370853) (lf 29140078370853)) (lf 55530505183301) (lf 61029808365607) (lf 3195179))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (lf 7315365933) (lf 1679563) (lf 16175177933)) (node (node (lf 117108257235091) (lf 12080701492) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 119311441764505) (lf 811059)) (node (node (lf 1286293) (lf 131952670539816) (lf 1286293) (lf 1286293)) (lf 12685058221) (lf 193520556818512) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 136354475212896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56629748359235) (lf 132506789404901) (lf 3522871))) (node (node (node (lf 630813) (lf 3424633) (lf 630813) (lf 630813)) (lf 7449485359) (lf 14027448519) (lf 61030076833871)) (node (node (lf 84023517438318590189256710) (lf 16107044871) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228276263) (lf 14967070923) (lf 140754200363192)) (node (node (lf 14966595743) (lf 14228602938) (lf 14966595743) (lf 14966595743)) (lf 8523341855) (lf 6778806307) (lf 3293455)) (node (node (lf 1035920284480454790) (lf 139654620758136) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 127008023044291) (lf 136905372803273) (lf 3195205))) (node (node (node (lf 1695903) (lf 10201636888) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 62128917192781) (lf 131407411994831)) (node (node (lf 119309428007063) (lf 1786001) (lf 119309428007063) (lf 119309428007063)) (lf 136351858458776) (lf 1745101) (lf 1720444884026638398)) (node (node (lf 1008894837687255184) (lf 128656283091016) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 5033730115) (lf 59930162274341) (lf 3277083)) (node (lf 128105521160357) (lf 119311039013063) (lf 13355929156955920744490) (lf 3342675)))) (node (node (node (node (lf 172037) (lf 3539301) (lf 172037) (lf 172037)) (lf 129205167022243) (lf 129207314800843) (lf 13429734148749316948012)) (node (node (lf 10403094675) (lf 15704342533) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 1540278906820018198) (lf 1657386792527724592)) (node (node (lf 1946378261) (lf 136349643374616) (lf 1946378261) (lf 1946378261)) (lf 4094124077) (lf 140202699612375) (lf 3187075)) (node (node (lf 88253503491431971867082756) (lf 139652339056726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125907571876035) (lf 1612349146651181094) (lf 3260721))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 117110136316053) (lf 1736839) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136010772) (lf 136903762043033) (lf 1851570)) (node (node (lf 2214846487) (lf 109963242962996) (lf 2214846487) (lf 2214846487)) (lf 516155) (lf 193520556703776) (lf 3227913)) (node (node (lf 2751782947) (lf 131956697071716) (lf 2751782947) (lf 2751782947)) (lf 47834057990211) (lf 136905372803303) (lf 3178813))) (node (node (node (lf 1679517) (lf 3539321) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 14966972619) (lf 69826438291503)) (node (node (lf 711652314142883974) (lf 17046683655) (lf 711652314142883974) (lf 711652314142883974)) (lf 1396149972701069334) (lf 122060489179290) (lf 1153058409375531192)) (node (node (lf 12819095703) (lf 125356808634426) (lf 12819095703) (lf 12819095703)) (lf 139650796044462) (lf 7181459523) (lf 3227925)) (node (lf 26940786663433) (lf 8486466157489772093574) (lf 9150666052579048063176) (lf 3375433))) (node (node (node (lf 270353) (lf 12080685108) (lf 270353) (lf 270353)) (lf 62125695688745) (lf 8265082710607389065360) (lf 140203773452495)) (node (node (lf 7969822190145161576596) (lf 15704342545) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11584834534455804051482) (lf 53332690001999) (lf 140203773386943)) (node (node (lf 3422871587) (lf 14363033686) (lf 3422871587) (lf 3422871587)) (lf 5570617411) (lf 1603340847750348836) (lf 3227941)) (node (lf 6789194545579406164104) (lf 119311039013061) (lf 131407411962059) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p2115874 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d3e2a9857a969b109426f4b4b8e1a1ba25a4ca1b0af51f3e00a80170ae61afa39bc7370f9d2d1e32a859c968b19145a1c5010ddd2d0619882d2967f071c2cf4b3d88f21a5a59dc4790d3d2ce632a859e966f0b840ee836a966b0e4c1da83ec9667121c38f4b31819e2cbe19f82e2965b071c2d04b2b8b7e1c4c36b4b29854a1aea593c349164b0b8452187b082db154c3088578816305b405880ea8e43218c39049fd93fa01b2119c233045b08b41b54b238766127a590c0cf093d2c7e3b683e893cf0ef423c8697107621a44f34b1d868e035458dc29d05c510ae2fc85f30856106258cc65515512c5e0b5834706dd2c5647884e711ed2c4e05882ba9623167c4f5c9eb10412c3e18e836c961b0a7c18e82b893f317242d647458e8a016a38fc71f13f120e61de849a8cc301b43308757100a20e2585ca6b0af51fa643087e896130e1421a83ae960f1ba427c8a4a960b1ce443389e49607029406f4b018cde074c2d74aff886e108a57ec4f500c52bee22083aa95f311041d74af78cde1ac257ac037007612bc4614af38ac2163a578c03f01dd280e2768a0295df0f3c2d64aed873e163a3f1c8430fc52bae307858a95d306f42da4ab7869e2b5a558c24700c52aa61a486f0954f0bbc36c4a8f85de1b5a53dc5690b5920a6414859c94df192c53747338ba217143994a258cca2892534c50111452916434881691470d24379489b8a022b5c441ca4509351ff642c87fc8ff321a43fc47df850e07a23b7ca39102d0fae06783ea8eb3156439ac3bd0b3912c62b186be87d7032c1f588a71116007c00e86c710ba1cd43b780ef02e2224c3ac88ab0962221a3acc01d003e1b1c42e87350ede03bc0b8889311160d2453d472d80da1cb43ac43eb819e0faa3c8c4790a791db641088690fbd1da635e86068e67226c570889687d7222c1f584b5110d0fae065888b07d6221c00f801d146612b427e87910e661db40778171112612c445583490ed11e4636a84ad0766008c00e87910fc60fb44418aa9151d1da61d9876890f30e0c1ee47698046007455b86d50b8a177444d8879038e2ac21f5ca690692222c0658023003e00743b484b90976224c441817101de1dac3b687310e6620343f18713114611e429e83eb09fa0ecc25747698ed229a638588aa8ed3222c065876914d2224a3b4c01f003a05c40778aa70ed12b9e08b83188f2b1cdc3ca4ae58cba1bba3c7c8590f1d2b8e532881695c3008c0108a5a957b0e9c2c54a4b8c6e2af2414ca4b10512b7e3258add8aa2167256dc5510b412b662a8864b0b3d2b5e28086f295ab20643c64ad38a4e2b4633f8700959f0f442d64acd8a721bbc565ca65101129c63818a710e092b26139807a958f1cc44064ac58b7e1b52561cac10f8d2a3e010801d0bba2a3a560c8650f492afe52b86ee955312ec554481990ca206255ec63900c52aee4f8878a9573204c3b74ab78de6220c52588709487290c3784ab594722022558c6d90daa175c2e28ab11146226c32586f09567175c36a4ab180420074433886d0e721cc43c587b103ca0b8443c829d05da21f2557c7ad10d21f12554c6d514762aa2556c73110ad1dc643087709557215c42c87c89553226c2ee81c710f12a9e39c886715021bca552c7c915471cc442b86c4954317745364a9f8de6114c3784a9d85560c4a3b9c8630ee52a6e3d1873910ce1bca54cc33106252a5e1d48062952b1ccc3c84a938a3a107c26f4a918c7a018a547c1e510f12a363358702951712d436d4a89896a1b6253fc4b914fd2a1e25a84ac950b12ec36a4a8393e21e8a540c4fd095512c62588a7f8a3212aa52cca590f2129f629084ae94f7214c39c8867110e12c425584fd0a321bcc4554a7993d61eb253bc6410b5d29d651e82b894e70c7417e47ab8e6e1eaa538c5290ce601ea537c73910ce1bc2536c2ed0db529ae40e87a894d312ac287888e94cf1bc44298a6590d2219a531ca3910a529862be8a1b94361b2252fc6bd0599297628f84ae94b715442be4a599086216a52bc9eb10cd2956010801f0579294e1e88a3e94a31f943c9475180da1c8c3a84a4f8b721b52526c85d14970fb43f2c7350fc9292638f87710215291e31586e88e471c8c3b9810a948b1ff4521c85910d929061e885b0947f12cc2564a3d8d92286650c87a494770f4425d84ac8f331ddc41b8798947321a44104a378882018a51ac5510af528ce25a84aa94630a74433886d0e721cc43d187c50f620aec1b680e705c528be2c7858d08860eaa513c465144d28b6340846500f528ae2a986110be528a60e785c70b6120b6434882c944f09dc03d4a258e221c02511c213062928861ad835900f5287e2b686be943b19c438687009437206450cc86510a9285e36289b6942b03540698a0e94271ecc508c843104d283e0e481cb13bf277c0034a0d857206442c84a0b814a1afa40ec7331039282606782e2940f071c1704a058ad21afa501c4eb00c52806303860d049610e403149ff8e161c124fec7510e8f016c391874693f7190c2cf49f98e3a001a4fbc56f0842182a4fac6c905c227ce42989f190d21eb24f7c70b0e0127b6385870293d71ce44f4c8530d85279e410859c8c6318cc318806293cb0d3c37849e387a2129a4f0c41d071d277e036872110c61d424eec75100d9276e424886910a527661c383850c09) (q (ReplayFast.packedGroup 6 0x1ba2613c21b06211d3e3a7806c984b08fc1114a7f877a29fa611c4410b210e6e1f783f106ea0e6a130c26304c20b82610c357183f141c379474d80b620143a64c1d8d32210e551883e90832104421880e98370a7406782e510021282390c721000d1da63b483109833095412982e0982f192c5a14c158d722d5a3ebc8630fad304e2ee86d6982318444c446dd8bba133436e4c0f813e04ac0634c0d830606ea0c4c18b03120c42605c8670d31302602384cd0205301e067890e980b133436d4c038cea1c225fec1c90aba167a5fcc6550ddd2fde10f831097eb0f242564bc585560c425dec2b317892e361e484a69717147c3844a7f94fe167257ec5d30dad2bd634b882197162082564c5dd0db529fe35a849e825b0c64188812d140129c6307869e8fb721843ed482590b220942cf4a6b854a0d3c17f463f80be017431f436182be058c519435f86c201d41af4a4386ae142c3794a2f971a2792512ca431049288649789b513722574434c28706860daa425c4f909ee018a0fbc4f315f907d60fb81f50829209e02f806106751eb6517802b0b1d1a8621f847e85832b2446382c08cd70a9428cc33f05c10b1e2ec8b54858329fc58a871114e229fc3888ab3162a0b0433982690e0214645fe85d9159219ac4d28711162a2acc53f8a6b14420b0433982690e0214645fb86af058e220449e8a4b06722c1c4ab42c78e222c545598a7f15920b0433982690e0214645fe82c7054a1a8449646e790961aea350c1c70cd60b0413486730e222c54380851914fe2acc5fe8bf70d5e18945f784fd00ea0cf453582e10f5a1ecc4348843102e202441385a10dce289444486a0944b12d460246a18c1e292c09c83b315662c1c09b894112d6260c1f2857f03220b5416986d305de2c0c25643e587ca14da163c5cb13450b0658a8a7f00f61c4429487010c82057c5198a25162a29fc510833d159219ac5598bbd095e0ecc43c83dd07161afc14d86a116960b1c1608bff0dae17645fa8bef134a2bd44964829807e20a2350c6410c6a1a8436b82ed17ea2fbc4968af5130d2fd64dd89bd1262156457ac1c717ca1672564ca7f162a1c44248851f0e0a1c045128af50ce601ec0ad815f09be12bc2758c0294d719ac53f871115662c5424882b714d6147c382870115ea2884339807b02be2ef2335ca7f162a1c443358bbf158a16fc3818529094616cc543c039159129ae53f8711162a260425a8a6b17f22a1c5fa4bf98ce60d643814a7f8a4e2872535c71114fe2d2c31a860f162a2b1436a85d90d421c0428f8c05053a29ac5fc4c05960e2fee013802b091d29ae535831d12b52fe64af831d053e2fe2559c4bb156529fe5fd86730ce2199458a8711092229fc28f84eb0e0a2bd403d815b02be137c2578c038712109253fc1390e222c545fd86710ce6300c0308a8700f614a4382815f14fe28cc27d4a87806e00ec5434c0382720adc19d4c01918e01ea5ffc5cb0b252fee58a87110e021c0c28c85270a522fec36a84bb06ba09a45fec6ad0d6218dc23f4bfb8e222c5438187010a4e14a428c85d717ee2fea543ca87117d2fee1ae82690dce1aba5fcc9a314d724b4535898697ef10f423f4bf580f62884294870494d7066c5358b8097e7237403d4bbd977a12ba5f8c01700322ee25f7c5510aa627125f6cad503c91d3e430874e94d729ac15c4beb870a10925f4c9ab098625ba3b7c59d0ede15e23fdc6bb0ff6126a5f3c29f05712f9650982e097c7064451a4be182e20db25efc7110da92f76143869e97b71674410886910762f66143869c97af0aac35f473982e21ce429c481b90b2206a3b5c8590ed52f3e5e7886e97ab180c26f47e190b21f825e9c4b313c52f462ac8655167d29e653c82e68f6f1f443db4bcf942216725e6c01701462d325e5c80d17812f263018318978f190c2ce48578d86215c42c886d15512f160518312978711e45e0c1710a7d2efe386866b0e011ffe50887fe977b0f7400b801917770e2c5dcc2b50d7d2ede56f8b6f0de52ed65b786ee97670d2458d4bb18b7216ba5d7c84310812eb615786be975715840d885bd0b1d2ea61de8adc974f18445a748838c960ef444186ee974b0b742d14ba38d6e0b825d0c2e3142a0b823a9c75300d92e7e5658538973b2dc417148138a7e204640988109737005c08b8b4c8e631cc405587a705752e6606582e2972f10844fb830f09bd2e563fc88089727071c1724b9189fa2da25c7c55116592e3634b886790ce2e2e434883a971302fc0824b5d8c8615642ce480b853a0ae23d2c3b316b91cbe405880d0e5e1cc43d287e1057a0fc45c1c0ab17051eb63d6882105c2167c19e86410e052e1e05d82d2970b0bd405f82f897070e442474b81833628d2522ca450f592dfe25f8aa696fb0d2437a4b7b8c1e15e2563cb75158e1b0a39cc73910112de61e885c50976104a5bbc4bb0db52dd623c853696e70d2445182e116e321b43d8c8590f612dbe4368b6d90b220925b5c5690c092da636388530e731ce443388a296530c7417f48019002204c3da49db93b62ca2424c73910921aea5b3c015002e15ca3fdc7fb10ca212a5b2c1710d8e14e4563cac710ad2d8e14381e696c30a1c34c4b5f86360ae25aec6410b392d6e54182e296b319143774b57819e12725aac2ed0dad2d4e35d89db93b61b225a8c1710f21) (ReplayFast.packedGroup 6 0x192c57f89a70ab21674508886f13c92bfe57f884a83bf12d436a85d10b72172c0ef89531246251c4a7894b127e230c3258c8388f221bc397cbaf17b1077e14f84b50daa17442dc85cb17f6320c4dc8907127627544e5897d08f2212c29b8aff101a203c4e88b6d175e1564321859f0d3a07740ef872e990712d436a85d10b72172c46188711022320c29b89a908f225ba641c92f18de26c2640c9cd08f225da57fc63d0ac61ba4123823d0b22181c30583a108c22bfa635c5b90b9631ac23c89c698ff204429b4c7d935a25146068b37125931ee1c8819115e52cde14f88a3069e0c7443688730f4e1ec439b8b3717cd31e62b1862b0dd2162c2208c77827213ea63ac01903021eb2639cad717c231c639b887298df230c1a781c716e22e3a636c28706d531ae2dc85d112e931a6436886b10e61e9c3dc873718cf0aec17f8be106da0474048813d021602cc3af877498cb0d3c1714c6388ca0f6a630c62b0b15317e2b085b90b5931764be82871675316e4d58c598d8e214c62bca651185315622b847e98a728f4442476181661c9c3b04c518b8a1b52627c08300fe14f2600c8f71801313618e8863850e218a625c5510aa6261c33a8988989315442a989a50cea269a623c29f0dcd310e392877498831d943a94c2d886e11041c74a9b86862a6c442c31d110930364d689a1181314044c84b8f854a0b8259cc2150c11285629385290025116622c8463082504b610f812c91c311dc23889fc91bb033c25048d982ba046a313c21f0c4e181a46ac6270c0921de30688770441234601d80370959233e2ac8b389197190c2f848c78aa615e2461c34f0de522fe4e1893b171e272a295c52b08ce14c403a81610d16169c25648bb80ea14ca45cc5710a5f0ab435f452b8a5e01dc29548b780e601bc29948b38d461a9430248af8ade1afa456c16101c522a62b585ac810b0ab435f818705990136042804c914b033c48948a1826e123a11cc2390c0d225600a82af1129227601d80390b69226637385a1092e0b92432c18310c9225605d82d1059e091c0db488d8b8a1b6a442c29f03360ae2440c33f06d521fe210838e90f7174436d48778c0a08fc3064865847606d2431c2a5067e071c1708861955e0daa0ccc1991469210629d88410d3d216614e8c428037229400d4851911a218a427c88910c1213644a8858906f22a44284831915a213a402c8a110991fde44288368feb21fc41847f390ee20123f7c89d0fed1f0e44c87f48d4321ec3f9408991021fba01ac8910f8500960128034805300a4350407b84ca0222026c02500990126012804880970094025404380fa010a020c07d0081011603e8044808700b40214041805a0102022c02d0089004e009807a8023004403d400f801e01ea00dc8d90035218e461801a90c322fc00d48599196006a428c8dd0035213e470801a909b235400d48379176006a418c8b700352016457801a8fef234400d47f5919e006a3f9c8b300351fbe45c801a8f87231c00d407180e2006a037c06f003500ee01d801a807300e400d4035806a006a039c073003500de01b801a800f1f0c00347838f861e0a3a1c7c30e8501b6402806c8e53201439447eb900a1fba3a0c8050e811d2641b87488e5720dc3954727906e1c9a3cfc8370f3d1c9642887248eff21443bf476590a21d923afc8510ebd1cfe428873e8eab218c3aa47d390c620c23e8c8630fd51e5e43187968efb218c3be475d90c61d723c2c8610f091d5e42c87568dcf2194373438190ca0e023dcc8650f711ef63e887bc8d77213c35d4757909a1aea245c7f509151d563f9848a8e971fdc24543818fa60e02036c75700d91d263aa806c80b71d2402d472b8e96016a003c72b000d1ca639480068e4f1c9c00347258e4a001a3b7c5510edd00be0178a14941f00c450747cf814e1f3a38ec0210e392dde2b18c2c9607190c3ac46dd85e21b72580c2f118112a661558a9895f715b45804a2d807628b206bc02f01ad0a26040828882e701fc0b940b3803e02ca0cfc021033d068601081a0839b00c40e643c580660f121e3c033078d0e660118398945315b45144043803a010a020c01d008111ee041847a808b00740224af98ba22dda350c23b181902260448c408117022c3504879807621e2015c02b15f512160158af8890700dc58143e180760f821edc03b07b50f7e01d83de87bb00ec1ee404d806a0132240c08b090911fe045847e8533022c24140c381161202013c0270185031601380c4818f009c063429381120a4a14bc089052d05de0448298809300d40244087810e05da025c0350095289e01d8a2681bf00dc06f40e1806e03820eac03903a9038e01b80e2875700ac1d540c9804e032214ac089052905d6043817483af00e40eb41d9807207621d7c02b075d0eb601583ac876300ac1d841bb805206ea0dbc029036d06e601481b8836b00a40da4c0f804e303a5f5c43517d52c260158b08988b174c36d4b2385ce0b8c0de86b9164616ca38ec5510ab6157400381a10e3a21843bd4c438d6e0a9c0cf857a988308e414a4c3f90ce1bc261ec6ad08b61aca61dc5b1037a2c9261cc3830b6130de565853c986b0d543784c33837a0ecc2d847a790b21e9a618c1af0b1920be432882e985f0e942c94c2d8c5a181421a858a9857057418946278c4e18a40314c298c62))) (q (ReplayFast.packedGroup 6 0x3364498862b0c0e082c66d82fc99b30c7414f86c510aa2b043dc8b0d05fa0bfc0ca819d02923362571cae316b133760418cfe99af0d4432986f0952318ec5484c599962066c47e49078c8a1bc239dc73b0085235e2b08cdc8ea30a7c62c875111ae236c4818343120d235e362885f0e6e2e623a8c29f13a6235c4808343063a1b1442a885315821ee453282bb05fe0bf454f86f102921d4262ccc590686285c63886f298b331644e94907920e0c743e487c70f8a1e9c3dc8a6506462f9c17f8cd705f9346e44289a2920f0c744834d19877a345e2ce86b5093534460b8836e823b047468889409a2b11cc29f455d838e2e3a0e0c55d0382167a689c385086a0eb2688c11d09ce2512687c34317c133462dd8cd0823b04744644d0d850e2202684cd091109342e39f805a919323244c74d0995821f1c4404d078e6e2052611c5371443050c29f48f18ac6308c2b185910b1a1a8c2e689d90755232627389ac83bf023c06b411d83be047447888c890f7133443d48c9925e23e4464829f05f61c4c4da8343063a28843e487c70f8a1e9c3dc8a6506462f9c17f82fd0de6335e54f86f10326052412e89dd0c8a335a682c0811101340e2c685910ba20eaa5e7c65d07762f3c5724d01890e126a67fc0810d39238604188e099f312d4670c5b90db523c6478892919c223c608e81df11e233e267ec4bf0db533ee2e28ace99f31c4c67c88730e6e2e644c5488d899a223267cc29f1316230c2838343063a0a1c378836b0ca619143e487c70f4e1ee419182bb17ce0bfc17e8091023e064c3cc4cf788f21a7267ac6e10c09278e25d89e291e3139c08e81df0e2623c4439873713522e661a18a17863a31b2478c1df023a1c4c14f89a906860c7414386f306d613f460687c914661ec45cc411d823a21b455688f1142d33ce2c88cf190ca182a677c13f05c533b62db85610c6a1632674c34318cf0c745f048f191e20476633811d19d133ae23a86130d2d33a627389a099cf15c435f411d823a230a672c15d0151338e095809f004d0476633811d09ce26aa08ecc67023a3386273892c823b1b1c282850718ce139c46288f5023927ce1a781c70d8a27cc5c74cdf92de2f4c4d24c6798ce260a66ec5bb159d336e55187ba99b3277466bc797042133561d983ef11d9319e46189290a0a141c47788bd18ce2632669c62b0b212c4e14f8325162531963b5880c93eb0a9463248e9838e27d23fac8e9001e004c00887f499a3158455e4ccf930e192c4c54ccd828a025c0854ccb84aa079a51eca3d0575332600886a0998f004441b446f811e122424e43eb88de14f2076c01f003a0fac076475f87e223b22f7c5ef0421077e0ef875f09ce2502662c5690b69330e4a7864b129533062358536995332a43744cbf811e0b8a65ec5570aaa1c823afc1df0ebe32ee2738982997326d432289b2996f158c2c64cb58ac2317c1eb87ac95031ebc43582e30de6032c5404ca5899a3292659c4bd07a212b2658c07d010207a21bdc37b0dcd32be18d810705fd310617182611882035a656c5690c0d32ae25d8c50995318f4501479982161e641084ca7937e19144de4ca58ba21b52651c4cd18a1328625d8414993f2b0c15d4c9d8ae208643034c9b863a05ac1b64c6982de14e23afc1df0ebe31a264cc013001e00e264bc7730f2e08441808091021532562b1862f0b21324e01f83f098d322242738c691319323630c84770d2d31a649488bd11de31a4283850518cf1b1408ec85510be2b043dc8737053e0d0c18e811c98b71d740594c55833628f45f3475f8ebe077a478c8730e6e21ac3dc886d0f4e0a7c1a1831d18cd1d7e3af888989ce263a3afc29f09ce23c4444892911de22f463484fd0a0e1414280897f09d6280c62d89850c7a0d0c18e875f18aa1bc43e487c70f4e1ee415d82ff05fa1d46048811f04ba1d423afc31d053e21b443588730f4e1ee439b811d85760bfc1b58be106da024408e827d01661d7c3a94c5b91e2222463484fd0a0225fc50184ed09d632343e4886d18aa18c4525898918b6262a62ac6e90636090c1a1836b17c21bc4143890f0c82262c25f8ab30d5e31542534c8d83362224478881b0f4e2f9c18d86e90c1e13b43188b4f131131a614f8343063a31a43794c7d8cc616b262dc64513c91ef63de8872970726c432589b496b70e0c25741df83be2602191c29f06452a0e5418884960b11e45ec4a9b89fa032c51941df928a26b40ef8c7d125a2a6c62989a29537268c54d829f09fa26ac51980cb06862d6c442439b896a1b520f0c819158215f45c182bc83bf268462d84fd03be31f44d685070a0a224449688f7128a26ac57f89a703c22f4c4d286550d8a2c1442941e1912223dc57f89a711ea2314447857512de1b1c42a885b10a62b045d787e314ca09fc4d2856103c226a431a85b7191a16320f0c4790c8a078213fc65513c9078614f869d0d2e0a0c13f86130e9e1f543a2839b064a078415c4c91838a07044ef4c5b98b626b2647c31d057532360c88b0c9917195455f4c5b83be316a644c6c31355321e2398536990b163c2c5824903692fee32289a897b718d43554907927231b44e943238646065e0cb82b883bf31f425a86d50ba216e42e58bfb03be13f425383b3190a26e4483893b13aa272c4be8aff08f227442ac864317b5321647b89a9134a) (q (ReplayFast.packedGroup 6 0xcc59b4e1d8cea33126f8c45d1be136760c18d9c992f028c64b4e1b962a004400780130fdd2bbe577889d962a003c009801111392a1e58a8a869933004464c4e19836a164270bc559162138561a78b8e9c270ac435f4d9595963652708c6431a55383e23c864315ea2c0a706c015004d2b962828ae49c170d246d84e059c0a075253bc1bd14ed326e64d882a836f060c0db47c18f820caa704c21f0c0d381e0658a5c84ab0db41b88255051138160c586be9c070a7417245578aae05e42bd4e018e161b526f2c5531bc937fe42a8551103215e26fec29d14111bd65b786f4992700fc0b8828708f214f4406880f0f1e1f845d781e9192615dc59d4dfb885e14fa6fcc22f05110fae28283ea9bef15442cf4df58c361d126f9c3490aa2071c512859e987f191461f8b609be30e241ee4af195e20a226f7c68b0c0d34061408d009bdb06f46d84deb8b721b5a61ac653186937a61a5865f0de11f7e01f87de95d70e44575444b8896114c34b4de7869228226f2c6111691378e1528b2e9bc30e2c1ee4ddf84620daa3b7c6110edd377619e8be09bb7045c18b40c9899a130c0644dd98a6212aa5cfc171173d375e1c383ae9bab0a1c23c869d107e374e5b68b3e9ba30e1c1d64dcf831207526e6c5610d7d372e0818105013a038a6e4c3e107160e243024b0b83362c2c4424bc586622f126e3c6110be137164b48bd112c5370e15582cd065f0cb41978062826b0ab42b382d1059a16342c781350886092c0314d1794721fe468b4dc185da0bbc0244c1d850e30726dfc4450272018a6dec2ab1a6d07de27a81f7149636ee19986e89b7307442d74db797a6294c6dac16101bd36ce3788a9f0286095c4ee457f804600842bf4ae9869e2794170864115d136c614e82e09b5f190c4a64dad9246252c4a78863127936ae201802a99cf07640c58ce69b53080c36981fe9a030a144fe4a3786ea3402004c009146d34d60048d3491ef002447b4a9180122a42316c0090c5930a60048c28956300245584a6f801229ba654c009195132660048c9895ff002457f46278012189a096c009025901c60048070916f002445b48d580122352037c00900dd00de004803680e700240394039801200e2468c00911a100ee004803a913b002444e484b8012212a0fbc00903ed2c1e0048b06949700245254a038012280a031c00900c528060048a008c6300243184da7827204bc18a4bc793d62c0a50dca1b02d92c7e2ac83bd163e2f1a6d0c0091b41369621a84229b47090c14a4da1896a23426cfc2250499367611d82209b3704bc08d4a75853a29d26ccca571631365e16782d305da06da19cc339026e0b3a19cc33905da06dc09b82d29b2b140429b4d93819e03aa6c8c5690cf235426c7c6750e05363638687029b170f742574d898caa1bc26c3c27b06d536160de82049b0705c40754d8182d627f26bfc70d0e0935f623386049af719ec2918708828705040a186f29af31c2435187049aef097c6bb417f82fe05e415c4d7784a60daa669c56319a535d640987cc9ae70c6c5f04b238f621ff45914d7190da29a20cbc327032d08b6193822d0571015602a832906e235541444d6f865205bc5524d6d896e123a685cd0b008135ae13b83629ad308741ac83189aa70d2414e8d52961f0cfc5874d6782a6038a6b2c5c70db5358e36c86d50ba60bca60dc1c7077a306a6b0c6451455357e0ea85ae9abb07542da435786ae0b8c0a686f28f831cac3e0437786ee106264dc7b705c92c460e38b10983f0d0464d435386a6307a092c36f024a0daa6adc4bd0955356632885050ddd355e14082610d31355623c853e86ab0d546a9c2610de1354610e86069a9f0d241704d4d83362d226a5c16302ba0c52552caa506d93526082810101b605d2410c287038e20842cf4d47897e351617886d89a870a1c0f14d41838e078a690c19b050e34843e4836a9a7f18943024d3d82b6137a006c67710ed002e0ad835c8013003400580091a77213c01ac4e700692d3e0ab81748c5f06745a7462d8c5e18b40314d3985de34de05f82ce8edb1db41f749df87820f0c4ef4d35866e0ce40314a378dd20cdc19c8a3695631ba42c68139156134ce3db86ba9a630e0c1f04d2f867e25a2696c313047a0c62695c8430d2d34a612c817d041d309654e831704de3092693c1b10b1934962a986450af2348e5b0883d903220f2690c81b0f4e15ec35b82b891f723ec008800f109931f62b48c7c8543155c15086e69a3b00cc68e4d1f896a129a68ec747166d2086410869899af149c33f8708992f056406f4b37889e053c4ee4a9785c6097c17243b5890e0ed424f4a6f891e04e454b49fb8ab227ea43bc6bd10ed23de0088013006d224624387208ebf12b423188788ea3119443c432389c623dc1914509810601f43af4323912207da108c17b045208420c9c11d0326138c49641938ea2047459b8cff0646130425c84e3032625fa191ccff09c60c8c56087c717310c8e38a8d1b0686285c52787c514de26920c9c29f0a16142446288f506860c7450b87c90f8e1f143d387b914ca2f9c15d832305fe335c3788193023e27743228c9699ff138c4d44cdb891e13bc66cc3f507060eb25d3cb6d0ffa3462458c19b174d1d4614f875111ca22c449c893706860c7452b86f319ae1bc454f86410c8a192c49a89330ad2) (ReplayFast.packedGroup 6 0x25f449d89cb133e24841de86c7007e2932793c4af094e12fc64b4dc592c237144924f258d12227221ac435070a0eaa791c96713ae064c4a84f21936a26c44d98f0d125d3c7e4b38951053e0bfa78ec9590326250a43ac9d7139e25ec4ce89c91b120ef45b78b4681db03b443a4b29853e2ca278dc11d12d13c665f5807906b93c5e5f5838500e538b6716893c9c8339044a54f1587060f6a789c2eb059d1006200843b08fd3c462e38d5c9e1f0c2c35f4f0d838e27ea785c7b116353c264e189d102da275277ac09f1de93c1e200843b07613c165308f009837271c49b8979123a306c4cd4f0386b20d6c0084f01926226ec4de8d891dff2dbc5e849df93be271a77ec989130a262c4c389290c8a37ca77dc6f30de23b5c3258ed89df30a74362885f0e6e3ba447489289def09dc13786069deb04ac08c4b1f88f22c7a779c94b12862534581893e9de301e403b835c9ddf24cc4b08a1712953bb608081030262031a775c5590b3d3ba64d889611296319c48c4ee7931215644c34e6d9cda24ba772c40307ea129a771c9bd132a26ec4b983bd168d3b864de865513753b7676e89529dbf29844e14edd93ae24ec4e1819b14c13b6e17682cc9caf0a7472b4ec79d8e265276cc9b10a02265a76bc9d5133614044da4ed5852e0932769c3bd13313b464e589b1132e24cc4e28919168a31c46884ecf982e2c0a766c9d5138e2ed44e64ecb938e0ef44bc49df93be27125f7cbef137a15644dd4ec980f201dc1b14ec78a0226ba762c5671c253b0e14e88e89d831ebc42a86c3123e37f44ce4ebf87fe10ec1d54ebd941e0b8275dc27306c505660ac80a301c53ae60cd81e493d727ac6fb4eb78ac212b425584631bc13ad60e286590b3d3ace19b86390dd12d061558b409d631aa41694eaf8d7e0ab4157803a9d5b15842d685b50b7a0752755c28710852bae5d787e30d2e2bac1f44ea99d4e02fc220884b1a6a06b416a4d0b82de05c46854ea7817e35b271bce3706dd210e4218b3a9d4b16d42d985610bd13a8e2b085bd0b5d28561e88a149d432c242074c998a52326274fc70d0c6d32662938c989cf7158473d4d23916218446914e9d8ce63632721c4b31c85009e24788a1004d0f3e2e483ce8a97004c1e9854a879f19fc1e74e9b87ae00ea74cc3d70b693a5e33c867711ed016e3bf805a90a3004c007801110a13a5609b80c49d27081c102824105293a462b6856b006d28562e485b28a9728542574129820203ec09481750a961c023c2c17904b208a43c246a9855e0ab441846a58d521a941264785839a1e140d04e8f951e2a9c26685e29d1b0dac56182b8984f0ccc6134637960e18dc745c6e909ee34d2744cb1711c12ed632a8bb5119d34461438d108c6f18dc69a4c638b5e318c2d84e8780921032742c33705a53a0e2ac8b529d0316d42d785bb07b539fe34087029cfb0c5c0ad811a9cf716ec5774335866a0ccc0314e79866a2a426efc33310952e161668b8505a507de38b81f68cc31bc454f8660846f08dc6ef4dbf9b7e15bc2b886a09b7f181430582710cce332258acb151b7d370658a8dc09b872c546e141f7962a07da09acb150269002658a80089a6b2c5469a4a91962a2a42316cb150c5930a658a8c2895632c545584a6f962a29ba654cb1519512bfe58a8afe8c4f2c54313412d962a04b246acb1511a9004658a8010801f2c540074013962a004a50acb1514292c1e58a8b0694972c545254a2d962a28b2024cb150091012e58a804a944f2c545134063962a018a500cb15140118c658a86309b370c5c188815b1b3539de0ce8a35046e0ae21e7c3cf0b6513a6312860889cb2c5427484e500c5042602d81090ea539d62b28567106d39ce58a8d350dd239c612482d2998f2c540098cc697e72c54291852517e5212e58a884a9cdf0d244ea4e6d838e26c2735c34905c5030e2a6843d018539a65ae8a1305c50cbe58a832e9ccf2c542e2840f081613340244e65962a18c43034e63894e12bc25e80de94072c545014e61962a0ccc5014cc9962a004c6644e5f88c2397626f8a5d1cb704bc7134e59813a037a615c16318552fb65f68a5a9caf071c2a8819b0afa205c40f89f10f2a1eac17081e306ca0ae272ac6bd0b6222a4729c27503a91bd632586f515b10886305860504e20882044cb150022003c00980889c9f181472786089ca30cfc5d04e4f8ae209bc1104e4d962a13ac2768d351851305e508886f182d220e28088828fff0ef458187ff0941339635e816119c9392e22e8389084529062e48a409c931a043844e2782b2389a723c5b70b5d39162dd85ae9c870f342534e418caa25323c2c7850ef538fe23a839707d138f602384d29c7719c43804e3984160932146c28d0d5d07e658a81f900910ba61a782a505d138de0b588e09c6b12e42534e338caa37ca718c2a5127938be21b84249c5b257c0cd89249c57057c1ae4e2989be04bc08c4e278146046247bcb15001e23da6d7c5510af111564a78daf129510ce22a8433053138960b38b009c47149c33d87009c4309dc3434e1f8822104c21d83ae9a4b09a41034cb584ea326658a8c9895d30a9457449df8c2234920c9c6eb03251a162dc8cb48c5f185c31746838d0601e434248f18066277a0c9c2b70325188e31188f0992300c46484cb591ae32d26e3c5531b8d2d1e2ac8b46966f)))) (q (q (ReplayFast.packedGroup 6 0x3ede10f83189e030d247804fb593823b8455f4fb3932e24ac71989989f6318147c1868a9f5f3e745564f0f9e1e3c027d6c11d1f223e4c4af8925127a191469148bb80f222ea7c0cee11f013e8e3258df29f3b139c7ce4ecb9e76279443688730e6e29544e38d0d126529563f08b6d1e4229545a388cf1f463b2c4cd4fa396da3e8c0e383bd12553eae4b489cb13aa218c49d4f1d9e363c7408e8955124a25744b08965077a305c0e3864b0b453ea64a58f6d12453e9e2c086be9f333e6438584e70dd211042428a03048e16046814fa5937624cc442894a9837306c4a74fa392ee3c344934ed5867e3bba300c4d70e123dcc33e86011da93e863d18f9f93e23db27cecf990ba200aa7cdc2d3059a0bbc0624f99955a139c01585d50b76263427389570d86214c4f889871eda24a27bec737142d3db60e3866a96630a9459848699f261b1442f873710d23db44924869832621a44914f6d869231b2531c11d14c61b12645c0cf13e927ce4f989611eda3df24f9cc8b12c627cc49a427f936209fc4ae4f8d9f1a275a76fc6f31dbe19547c74f9788c60f727c5c8c31f16258a794c967069e3ca27cacf3b157d3e4e4b28193129d3e464b181931299298e5318dc49f1f0d0c4b04f8d92ce0d3c43a4f7f9efe1bba7c5cb5912c93c2e785886c9afb107c6be4ed38a02256252ac9c512ee320476983e8828f0c0417e8147021508c634e82310d2d21f652a887c9f1328445964f8785ea03ea5c9c987172624a2627cc4f11f1016e53085790c36016c0cf4f85813a00da7c1c60504e2182a7c0c9e512bd3dfe7be864b118625927bec8c312c13dee33e8b389ef3044c0374f77835a0b327bac2ad143d3dce2308bea9edb0d3c2ae886c9ecf12b404e88d09ec315c410c860a9e930cfc1814e31853a38c26b3c99913663b7c56b4895820a22546b381009e6312543734f0f8686257a76fc34312c51a86007811889cb1a842728385070e3d2479e8edf0b123c3c5018f3106c525e679d86f116de25e279dcf3b0c9619144e249798de221bc5d7869d138e25e44cd875913993cee4e3865513993b7e27386a109ca3d2479e8387070a3b7c22083b10bba3c3c501833306c63dc47a286be89cb3b7c35084411e763d9c55685810b1216e42e98d0309ca3d847af4f6788823b7c79d86a1155a16042c485d31a06139479e8f6106c63b7c2208aad0b0216246818f6709c92ab62208aac9e8b0aac7a24f3b8b96175c1d64edf8d42110479d838507063d2479e8edf0b120e7c50184e3066632a47b880131ee6120438d8f6d0df611a27b9cf3b0d423d2479e8edf0b12280c1998f7116960d8a7b8c26f04d20932787cf6d1e1d3b7e3508f3b1e92139c76f4f49870e0e143058ef713b20c3426f81631e913b7e76f83911edf20744c2898b02da26227b6c3590a46004a76fc4e71e760e1c1c286a114063b7c7b4c21b0c153b7e3508a0308820ec42ed85c11e0e3cec1c1838507223cf41998f6906c60cf41378269049a064476f8f059382275c4e789391c66272276fcbef1e0a3b7a787cf0f09bd3dae23480129ed30d641ad80130a4619c42344f3b89ce3cea7b3c5890b021a84798c2691e613d961b18f3d82c63cf27b1c6bf05660ac44684f45856206e2761c6bd0ae23d1241bc00f0fea386c6648ec3106d3d861ac82971e613d6e28f84a69e5b0aac7964f3b8d42121401585cd1e76138c7ad4f5f9dee086c303860b083e1a2a7adcf5b09093d760af88f69eb7280c7acc3330e3632a2794c9d7139e24e44e48f2913a53d5e38d80089eab280c1998ca89e77121401585cd0baa16242c086a106b20a5c5018f3186663cc41264f1d9e3a267a6d5c4d70c0a119c34546a186be36ac79d85810b1211047a98f350d42139c6814f5389ae1bfc3024f3f859a0b5415780c48d4336ac79a84e71b563cec2c0802b0b7617542e686a1067a15743e489571252262c50b89408d430cf435f88b905360abc3f7883711d21a8279ac01708423cd2776c96b13062dd44c54dab9b560d7a760c1630a3a2a1c00982770b6936ae79d8dab0032005c76085810dfa1afc00482b49b57139c7608f3b0b121604220802b1b56340c20285bb0baa1734776835e9df30ab415788d09ddb058c19e851f0a261bf435f84ed195200245a7831b1dda029405082f51b5a03ec77c4eed867a038c17a8dad1dda3be677c898c9d833cfc7604f519312263c6c489869e9f04dc09c82d29e9b2564067890a9de73bcc4a74ec189ce3cec2c48581005636ac20283f50b7617542e68ec09e9704744ab4f1992ae263c0c989409d83110468184a71406138c2768f191e7a0cf40ba835d00f209bc1348beb049a137c18d8d35020e389c6d680fd053a255c17f87b91d813c6679e8ef51e32137a7a4c46700253d1e5d688b900dd3d16054806e955b139c1d7455d8f622ab43628967127215744e44f3b89ce3cea7a1c0fd05e53d062a785b517dd3cfe00b83851e693cf603b815b17d6137a79dc441161212146eb80171e66137c1af8019002e1bf43748f399a6a2ee240ec81d1e6f216c361898c93bf24cc4ef89ba9e6b137c799c12f02b60462798c3090d7d3cbe303830909613cb619782d29e57175c2e2868a9c9f09dc59c8e4e9e533c345c3cb6f1b11247e1578b869053273c4bd89c91272267448f85590caa0ef44144a4d93ae) (q (ReplayFast.packedGroup 6 0x160472e86230e123e9c343829b13ee082c4c689570d8621543dc8f488c470e7c2e78b1f0e1a1c1c320898d0d8a216c50886010eb2261a2c0c30f1f3a005c2768385051a137c08c807709c60e7c2c084e707222d6c3118fb11339188e273830f1f3a162400c83851406005c276828d09be046403a8c690c4627dc11e86e898d316242c0822508822ee479c86a500112d6e1878f9d070a13b414684df1c4e2d6a60dc34f1a5d2c664b1896916322582533c04d1f0d295632a8a668c0324ac4cb8999038e3baa187c28d09ca29544ff8a5518d216242c084e514060ccc18785d5183618047b44c1b89ca280c14688ad09b62954187839f18d20a3427284df022e3e9c158870900e601c4343430f94060ccc52a84e318d216242c084e7051a139421a84df0d7e1c241878641049a09ec4c5898d0d86216c5d7869d1797260c23c896a94ab31a42c4858109ce0a3422083911a26174c2e88d03009a10d400b838309be04bc08a80631ed235f4271833302ea32a436686cf1e4e372c7688c1b1796263c4c18a551ae12f2e768899f132625b44888a5508f22f2a60dced7183535f619782ab1f35344e6348c879406138c7ac4c698b12139c14684410b9a10d41d5838309be04bc08a8063066632a435386a3149a1a925e7c1c712511d663ac8a111e6d1d664c4875912d52d3e79682ab04763eea58fc66513b10c1e7b4821b09b6107c7e88d2d060e0c52526c2131ed5277e01d8037095122b626f8fd11a5a0acc78b45118b7217141d8450f8b96175c1d843f5847a182a146c28d09b2135c27e844109ca0e4428888ad0a3e147429084e70a1e100c1fa85d10bba17142568dd711ee3ec455f8a4d15c629345f78f3b1e1e277c451886d10362db42bc8df70c22071c49a4abf899e280a287c4e7115a148428e851f0a1e0a3428884d909ae13f422084e507620eac2c085b90ba6004c7d88a03099e293455f8ae3939624ec4e889691e1a284c7b64abf949a228c43688710f622db4408840116ea3c82526c937138e071c76648ad851a11044568a030e161ba41998f99002e00641c38f38916f24a44c489851a462502456c511051a110450184e309ce22dc45d8387115a0ec42ee85c51b56288e77e898e93e73eb478d49b79da23bf47de48ad89c6280c45b8387003222ec2738511051a13f41c885890b72174c2e88dab131e3cec45682250dde21b45b68297049a0c6c7658dc4915b139c288828d0b7213f42e884e3140622dc1c388bb1b56263c2e9804d002e13b426c84e507220ccc54c8ca9018e22b436686cf1a2522de26c84e51f5e3f4469682b3116d144614684410b96175c27383b0880325544938f6d12e90a3628884010a3e139426c8a031fa63f3c267828d09c613f41c889b713e613f4361885510a620645328f8b1e1127ce57189d6936f0e7c4db85bd1eae27cc791426d84e209b42da49f39e3604747c98955158e25724dbc9f3136e274c4bd89d716ea2b2c7e349f393e61b0c4298a651f8e26e4563897c93e73e544ea440189ce0a3428883911ede0a342718a0309ce14447e98387070613941c88589073e10042918525002626743408e7f0b6a1b941368fc8933b262c4c4896b130625fc58f898688033f4c1cf84e309ce0a342888383003213f427284010e3600247a585bd149910062718a0309b213f426785151d5a263c79d8abf136e273c4ce89c913a63b3c4bd428d8a220a3427284d914063f4c2008fcf099e139c22089f3076217042ed8f0509fa2d3a4f9c511051a139426c8a031fa610047e784cf049e089c27184fd073e16dc4f988a711b6240c4db89cf13ae27244bd8edf0ab22f3c4388811190e31a46c0853893e716dc2e78fd30a22139426c8a0308023f3c26784fd13e60a342db85cf09ca13645018fd308023f3c267893b139620a64b486c31f3e214a267c3331445100614684e309da280c27385111fa6136422084e5099d0a362718a031fa6148c292870d0802004c339828c899f13f41c884cf076217042ed8829131a2d3e3618fcd10a520a65f78333153a3b747208f01139224e472b8950899f005c27e8391073e173c2db84cf169e20a4526cfcd10a61b0c7c64829809a0ccc54e80c705ea04145268b69105114467e983870032135c22089f71afa3e0c28880130a4a139c7ea8221047a22cc7d88fd7076217247eccf571e953f5e38d8a46916722cc3744fd58436280a7e9c4d909ca3ebc5568a0309ce3e9c7e882b3109d3f46158821706313f3e28e85210025145623386888a23144428a80129f9b29944c78edf9dbe1bba7e5c941033624a2571c9cf1382274c3088ae29e8b3d143524fc984ce09327ddc32f06213d167a2831095c7273c4e089d315c6231a795c01303ae09e20f6c21303da0932771c995137e270c7718c17135d37be4e289d112ee26644d989cd1e76305c39a4d139e7604043778fbb1da12f263458f2b0b72344a26ec6bd09ba2f225fbc2b117ed0c1e159830700e237ba7dbc2b11f6d3ed60b782549c831b1442a881917de2afc7da8e410afa066c499865512693f1e79d86ee9f8b0acc35f489193ba12244484c0b96b219146054fc388c6119c2da4fc18ada384a7dfc2b11f713ef64e1893b1cae254a768ced113953eee52a886c9da3271c1a48ed0910725dc4e68883136507b60f682789f7301c4039806f1e49) (ReplayFast.packedGroup 6 0x20640b88dfb0a7e10b46d7455d8a0e216c50881c50aa200c428289dd0fa61f5c42a881915c2217c39b861f0e8e36bc51a816f07320dd42ce85a10dda07741b744e18ade21fa0e2c1c50cbe37da0ccc85f0e6e215440c81988067086c0314031806600c42d044a982120f144dd89310d86214c4f884a91eda257a254c6251406086c19989f707a61f0c2b882b117ee143c311831702b6004202dc39116f6016a0dbc23b036d0f161e284e71311066611b81988927214c4f8885b1422071c2d082e70766032c25443c59b32139c4c341f782de14fa0a2c44f09260dfc1e241098212275c52681450ac618ac0fb859112d206441d78953069b1b1c50c8b0c828b1574414810909c217544be89cb13a215642ae89d513ae237c455890512a61b1c42a885b10a6217c56087b9142227c439b8b5d13f60edc1dd89ff12d22c344ed829f063a05e451e8d77012a1c844ee834d02891386270855d105321d42e7c4eb1a691386084855d13aa24ec14389d71396274432186c710b62ebc34c860f03ee3c6c270898e8abb04244eb863503ee272c2e7882912750426526855d13fe04242b1862b0b2221a44e489d30c96267449c896713a621d44f2834312f621cc7be895090d32934084862b0ac616444ce8a4d021218ac2b185910aba27fc43a831b10d225ee123862b0ac606ac69a841b04411a8e4f289568213157479d89ff149a298c4e489d312ce3ca44e782a5069e17542ac89e512f621b4435886f0f622db43dc882f175e0a342cf8bfd19d60edc1dd81cb17ca1a8c0d889d31206236c45385911cea023439287ed083217c430a810905fe0c6c43a4be592ce240c4538951028b0a945948b2f028a025c5074bd197961a5a5d2c9e512c9298e2ae89ff14c52c664f28b1894c71b0c4298a6513b20d3c58c49ff83ee1a8e2768a908abb293431a86a30aba158c1d785908abb18d40fb85cf13fe0d3c2ae886d09ce3d424ffcdc516de2c62351c4e30c6a07dc2e78a4d13fe18d42b185910d4632a41238a0293ff298c4ff40bd817a0b525c8c55b0b392d964b089251c2e258a5adc0070e952c7e25783f909552c4e1de8ba514fd29560e28cca949b161c02d49ff9c6227244e7893912ce2f440e3834f17c9276679d86f0936f0d244eb43078a4638ea0fbc15103ee158c2c883af1eaa1a8c4598a030ac63d7c18346a38ac6173c35188650c0d07de0fb8c86933b06bc501487599520c06271871a83ef222418085830ace15940fb85cd0b9e26dc73a8117133a2d0454c84e71f0a02d419e84d51d6e21d24dbc3011722159c2b286bd136e13ac2738b9b080926de03b807900e6045c50183631a590c0644481510b220ebc2e78301133b27244e7893912a21a9e0e38bd1053a284c6a7430182a2164418081a914050c062e781510b220ebc43281b5048e0f4c5c8830087a70acc6ed43af8366280a180c1510b2207dc2e685cf036a091c65484e70d4e1a8c42786c510a6299418083af067a3d421d7c1b5048221941d781151e550c0620e846907a60c0476c8b6886030d2418048b388420e3c30284651f61207613a868a8eb30f241c746a59e76215a1d7c865075e06d2341c00f198d188e3348d508b1337c42574581802623dc6c5450f883e199c30244e5883a004a202c5650ace213a201ca9d062e09bc1114301860225dc4cc8935077a1b24474885b0d6e3e221d7c24706290c3e2b28567006d0c0652a86c4851b27245a389ce82a3110402d815109ce14420f6c6891e21054602d828d09ca0e440a88c031af2139c7b78151051a139402d87050dca139c5018c030e123dcc33f8d791c9216242dd85bd00560a5c00c8d9f02b3004c08a84de82a3016c273844102b20ec42e485c109c605447ec415989ce138c02d81510b6e16f47ec415189ce280c02d84410722344c5848dd707623da42e08f6e80b70a34272805b13fe016c14684e708820c3c1d883af0bba143c58484df09da005c6eb8151023201dc7d88a2282a30a342738441061e0ec402d8ee50a1e138c2ee8b0909be13b450184050806375c1c883331ed20454374817502b21b3c35f8103055626da02dc4e7061e2c2422083af051a137c0838a03044e138c2768017076210142018dd7072207b42c08e270232054431185e11ede27644fb820b0d7e0a6c32081db13161a0c15b898d130a262c40e864112ae1b1c4c3885510b615445708daf13d61ee45d7857d0c3205e466e805b06420c02341c985103a031c07e898d12ae1b0c42a885b10be2b045d78a110e6e260c66e8c8d130e1544570859d1bee2504487831d16ca2f845898d771a39188e1d883af07222c7c38685db0012188a2c0c3331ed22d2c7b741ed89ce0c3c5848441075e0a3426f84ed002e375c1c881ed023201dc2c08fb11edd1606273830f161211041d7828d09be005c27681ed023201d42718a031bae16044fb823d116516061d885db075e00641c88bef044a20747a580091a6a1a940c8857d130907b6273830f161211041d7828d09be280c7838dd719b213941998f69022a16042f0868308d2004c14581ec8b03139c1878b0908820ebc14684df022a280c19983b11e0e336427285db0b021ba2311cbef103a26147e5857c8b031a8c5268f44861f0a34272830f13fe1602187c30f1f3a0e0c1c2801709ce0a3427284ed09be041c08c807700ea))) (q (q (ReplayFast.packedGroup 6 0x2d944b089650c86258a2c1c6bd0b060b32531c107060528662b18a189197156446548999336273444c893692cf32542c88a63049921461528e508b9b372c0aa815f0205144e58f8f5b1c4e0f245a640898212022459b8851011217340848b190a46144c5f986730c6a1c345a58a0309d6090c4b34b8d877a3db45098b2c96f70d745c54851811204244288b378e1a3d52428c0890b9a042458c84fd0a46149428f85130c6a1c345a58a0309d6090c23f86c30d5e216c4298a110ff219043398851001e386c00880131a321fda58cc0890b9a2934084863509c61c344a88b4b13a6280c27584ed0486091c23f85910d5e15943398d790d42109469e48998ab22262570c957179e2e3a531c567044928d62b18ef71433181c6ce859093ff280c31c8dba8113022449c49db84de135c27449518e1a254244cc85313e2216c5088855038e0a9444c49b7867a1c1a3e1c01100261f0a044c10901122246501863906662d2a2f2c51f0bca2242444c3cd0452398a16dc5a105b62122044c4e30112176c44484e70d8621545608a031d66255c4c28941110a24a22f2c8db163e0c1c6bc86731eb9022608488890d86216c50885e511220224291852513b2280c31c89b693b319043398e1b0022003c00988510fee2ea43e140898212222444885e509ce1b0c42d8a1101122fbc501863913a626dc32089d9137625cc39a899493b31b0c42d8a1113af261c4bf8ba912d5274e03b80790ce20d7438349cf802e00641c68bb88d431a840098b4c9123147c46d83071af219cc4e0858082ff2b0414f831d183e1b9c0bf88909383147c0af815b1382137a4e4c1711b25270658f8588825b0d6409680708113189404485db0212199444484e3060e26de50184eb0522259e23f86ae92a3199438048898e1a042241bc11717aa0f4a044c8890d8a21545608089140513762b88607031e1afa044c1090cca327426e870d060e1c04381852509ae393c3fa8013001e02246df88850f8513760848665193a086c4fb86070c12107c26e833d06b20d6c41b44dd89ba35e2444c8890211236e28f870091131c3472647dd86b63c0c00982d7801e213a12fc0d9006d0966269840c833328445d7864f1bee094c34c41738c9e1a3c61189dc821304244444145963a1d3a09fc13f02e5042608481990bbe0f8c12c88fd119a26fc4dd89c109c626bc46d8bef137a1b0c42a885b10a628445328b4713f62fe46c48d590a0e097c39687dd028a0b5c37348db84b204240cc84e3137626fc32589c10e361b1c4298a6513ca257c453c99d06ed096612c89388e5310cc14c845b0c0917c610d83d286ef13ac19a86e8851b18447e38bb5181621b40de827b10362f8c0ff425983321a9414681990bd617c44e489d306ee0c6c730864b0aa2254446d88a712ce0d0c14f89e510da21ac3d38b6d0eae1ee456c8adf06fe3c7c17e809b02fa0964394879b0422202a4cec4ed0c6123ee123824303fd1fae2a88b488be306642738a0306ee0ccc362885314ca333c35143778332138c38d84ed18510a2e319807b0516399430584610d150a3647d819913a60adc08485e103b626744e786111392192c2a889b71b1221b4435886f10e6206c5b6882f175e1cdc2bc857b051a2ff42f88697085a08cc224819f06ee1fac3c0499d83320c04726497b835a3cfa13fc9e51da609fa47dc4e303321c6c7268f3b09d6280c69a86e9047e1b1c4298a6513b22c6419e8bc491ab2e3477c41998332222241ac26f06251f4614f88488917084c188442b802623ea1dbc01501890666273819884532d9c7e24199931a122c0cc85db02122fbc50184e309ce089c361885314ca0edc1148f80876f1b0c4298a6510b6284442a882f17de0bec11488fd13763b844b989bd135e1bc4775859d17f2141412f83b7166e1e5c3e88d29085508a64298a65130e08a45fc8988845325ac4c488ef0caa08a2245c48b1271188e50184d709b2187e199821b1ed21af418b448b96d224e408484e70332122c4c24493863a0daa245c4e70bb618940a884930916138c76c450f92ba0a7c4a3448b89c618940a885db091614044c1449389ce261c24884e309171b0c4b584fd0aa2143c42d8a1110a6299427686230d46280c361885d102218942f586410dda114c32f8c9d1306141c245808300fe14fa245ca03044e1544361885b142200c442a881915c21f8c429868d0e921cb441a8957109e02342498941053e21242458393076e15e41f484730c3d124e501822709d6217c39b885314ca076c3468d35035a0abc16682eb092620a4487450f8c4a143c50183330522086c0d183d3109d233e461893c8c2f072c6fb422990aa216c4298819105e284453288cf168e362412f844f166e0edc3cb87d108560d3c6948617045215ea3d2c32d035a0aac16646238ade10841c787a511a9068e0d182190499143e2b784210a1e188c0ac419989ce06644c6493989ce263243fc521043a003a096c571056204b232ec65d0786167243ac16b0a751d662b784210eb10666273819890d301fc040836e833306645b4455d823a257a254c00f19910f16224859c833304241e285e50952261c0cc892889271bc432f89dd0e9e1d1c3ce82890249066636284e3130623bc2f583e30d1a0d240cc855d130614044bf855109fa20a448784bd092520a642e881110aa) (ReplayFast.packedGroup 6 0xc42ee88ab130e2c6445f8176806300c44c348d58c2230fa228c451004505de0bb8ee2917f11447268715130a05de4c7864b117e25644aa817712b922fe32589e510da2db44eb48ab80460bb42ee865509d613b450184bf1a6a25ea228cb19131505de60b8ba88063008c58c85e302ee11442718031163e12ec26984a707121174399c4eb084911464ea8f3b11a905de0118b1902ee393438a898b006300c44b4895f1f462492018c031033326bc4dc8fa3125d00c62f1892908a200c47d182871156237c7d58f6d063e0c843d987b1175e06643e48e8917b900c6018845193863b1c63740318aa2186c30c81c71eda218c19f87af0f661ed43d883211032284440887c90e662b6401888bf167e21a43a3845102e52c663898aa39d66280a50cc2871d1921864308db09427284c6fe41d783ae008a300cf9313a910065b684010c0127062b3852e831b0ab404286bf031a23ea44dc89b0e0926de79d864313a1259e5e58a2e91ab273449b8eff17491db63b6859c910737bc4cc86b5110522ce2b18591116606cc0d58221083e23545d6807091ab1a2c50c424196da1ff44c1897f0a0234620ebc6550d9a1c142c187011382388c13b858082ef178c01184bb094e0f241e688d5163e3b9445c86bf09a6332c0eb8f850bfe180c1af827902ee090412182d291371c047788e208f87003c3e14899955e3db244ac0bf05de131c44a487d877a226a32ac655095520b600b80de8f070d3c4ab4655894e37c426945e792ee19544be45e1931219544c744018f622db439a84008bbf25ac5c689288b071c043828be51c41134e72d84de83fb1e0c0cf41fb9de22e2a084c82d1075008e011893881ff18f40d48590804702240fd85e7021207f40118a4d01fe308c2738641140613ac276863d09a6177c0d983370b221af42c145df96321b14718885510b6214c42f8ac1142227c439b887d0c020bd44a088990bbe156476a45df93e21f44243833f16c9160e2b282d30a263bd426f44d3984617820fdc109011207f401185d5149a03fc6118a0309d618f40d785910d7a1594269851309be041c77a8e8503f5144e230842489a72f945da4409938e0be67b6893685eb27147b6893484b326cc0b8891a83f7302c19f86c31546216c60587bb14222ca477940ff811207f4084802304b22934501863d03f603fc19b81b30b221af42b285670b061c2416982f9198e02d403740ff821202240fe84e3004609640fd84e709da13ac17a85e7149a04243848ef1053203fc79984df084a05d600c8565177103fe0848709002e2f5421283e109be134c607815b025205d420480fe83f7280c31e8a4d0baa06bc2c887010e121b9419e8f7112ce09ec0fd85830d862a8c42d8c0b0f9228442498ef284b304245a68b8b09d613b412c85e71de2144a12cc7010dca280c0d789b6804702240fe82591846177c08484e709d613b401185e197ca144a0bfcd7702fd096612c80890bc2280c19b81ad09ce07f408489b700473dbc5f789571312262c15286c310a627c442d8a1110aa008c66486e706f22d964c3897f16ca298a4dbca030e022e2c5a686e1198d09660fe80890212139c12c86e111b61c1c19e8e31136e255a531c987117a23bc5d0897e936f1b0c42f873710a627c47b7894109263064011831d1799096627684eb1406139c04481fd0bbe0424531807900ea093c2898e310d8a21545608957128221f412c831d0dca26dc5e6c6c510be1cdc1b6886910b6284442a87b910a62fbc51e89890fa2262c17e82ff012a083409e898712fe23c45ae4513963e144c25e8bcd01bd298e04481fd0212298c27386c510aa255c41784eb09da1a8409d8a0304b20c6c372870702b6137c20b842506e6310c4a4894d08aa371c4a74c438d8a217c39b833d06da38c442a8ac110fa1ee44298bef147a048c4c487d105fa0bfc04a820d021622f46214b6587862d725a6c9c11715298e50184e7021201dc1ae8d130e0d046603b8017083a046426f41fd811207f42f085630c5629342c88191075e1b1442d8a9514c6214c4f8885515822c347d44a6392c22594492828716c907f60fe8a4d169a280a0fec4e3021207f433e867b09ce280c3198d1d12ae1b0c42a87b9054a3324694842113ee137c1058a629a5322e416b8f470bfe2fca665cb1f1996037447b4d1d9406089c27684e70bd6347461486c30636215442f8ac10f721cdc718895719920bfc17e8941057228f40bd8091023e1e661b5836d04a204f43cc4d1d940618cc2738d138dca0966362885510be2b043dc873712ae332412c4ccb8eb200dc58f45fd929215444a541fd8212139c04485df03fa0424361885f0e6e21543dc8ac109ce255c50186330bf9332619f89568bfb1c0438486e5067a09664a0829f161a0c74249819105fa09ec71c41fd8bfa39340848a0309d61b8437281ad02a23274664807705323724270806f055e0b4c16680b503fa0962664c1ad0e12331e7b8835c8bfb39347728759163e2e2c45c8e2b006e0abc05186bf09be17f450186e5035a3dc2643c31d129d31a62328461071e01ca611c07700ea1a1a605c96112ca25544ac8bc712c52fce26f8f611ef12f962328e5e97c70f247314bd581462f3421b84de976b15946f084251cb9134e2698e8696cb35044924b4d835e325244cc899138d2cde1e68f5a9633)) (q (ReplayFast.packedGroup 6 0x21545608b0d10be1cdc40c831d053e315473b819516661d6c3ce8fb5016505d64ab828d0046075c27181a3127a05d40fc86550c0622fc25f89871306243c5e5864b02e214fc56589e48c07075c4c541f9897612ac36d84d31b8210cc58484148347075c146802309c605d40d18655097e22fc4c58b4d130d07d64b8893f19d224320d1c4e3097612ac25386db0daa134c1e4843308361e2c5848ca101e60bcc0fc81f514061b9437081a3049a277c3018a0a8f17158c3158d030d7e02940c282b482eb075c14688bf02ea008c394898b130e237c4c247298ac618ac2c58b8d0b1905d6011817514be22fc0eb898b12ae07a64c3864b13ca21b43d8830e82eb22fc0ba828d03ae008c56c85630c56162c2c683a503221ca42e7889b099a180443286070c1619042308d31082600f408e895d12b22494280828716fa29943c581e895b322fc0ba81d700462b6444d855d963e157256cc1750b9d297e1778c04927b158c31583af0b1922fe0ba898e91370bc460247bd868627943de8b2890f70bbc120887b12d51a9e3d88e3112822b841208b2f161e25ac0658e2488031b8c6178d34861f25fc598890e851b2ed438a81d702ea008c50186e50dc20a3418782ef19fa10040d98a5f0b1910064ab82ef131e262c79d89e510da2db44c38985117e3bf456c81ad008e3612187c28d176a1b843728a0309d61c540eb8023061e06cc2c685930d7a159476d82cd05a60eac02486d10eda137c2198beb08ba104a187c28d176a1c540eb817500460c3c4ab898f13163cec4c489851dfa184453684bb12cd0c3e38a898f12ae3cec187898312fe243c4c48501173e2d12187c9b5123a3b5c5cf89e4851b280c5da86e109d61c540eb817500460c3c14684011e363e4408e88ab127a1a9c492440185e206bc2c685930aca21ec1d5428d93e60bc467e898f13e60bc44c5828d008e22fa146c98b130e260c4bf8989130a1404146430f82ea2ed43708a030e2a008c44d85cf061e06bc78d811d12c2100449e430f8b1a164c2b2802b097612ac25383cd061d226e0ba8bb50e2a226a5dac4e302ea008c27584ed14062ed465481771522091c55885930aca1b5401584bb099a173a5dac1d702ea008c5da8a8f150627ca45fc987131e178445f8984976b075c0ba8023176a2d545114bb582ea226e4c285cf131e255c0eb8f3b02ea262c60d89e510da21ac4398b6d105e1cdc7748adf07663c9c26f84171b8e26222e7ca1912ad101e38984e30522173c38986250dd2280c58c84e30522090c35686690d66091c36b86d505e6101c673820283af138c0eb47cf8e2632a431a87cf0aca280c123824317fe3afc35941d78e26008c0eb82910b9f133436a429189d613b45018a4b0dd2090c2c141d796321c4c01181d715661b5c17984eb09da280c1488a4b0b071acc61e847e83af05d44ab8b19143105d638581750b9e008c38586d502ea160c36b89ef0e0a09dc19e889b06ba13ac2768a0309c63cd43188bf30bfe2ac45da82f1099a075a5dac957174b260c4bf8941121e319c5578dfc91371c2c44d817596321c2c4f7870504ee0d740ad81748f9f13ac31a8ab083af075c4c34307980e25fa0bac30712a2137c0ba84eb09da1f3c2128a4b00320e3479c8b4a8b132dc44fa430f861e134a2c1c7010b061c14711867d0b112e8e3808705060e19cc2c44861850e2182187cbd517d6109418784390b152cce2448b32826b06ac09a42418c9609025d0c1c717462cfa3abc0b5059d0bd63d887570ab20bd25c6c43516cb3e0c6ce860a95070bc436b4a19930625fc4c7894113af243c1a18ce918e22b5a4bcc2ef10f523ee7788708913315942c54513830a16320bac4df086e1094289817491072abc5984863913234422c4c4bb0b02056c0af858909bd20ae4618c4710d51ede12380628edb027c09580c48da70bc436d42f9935e26e44978e331365075e4ab898512fe15442ef4031888a10f4359402389ce008c0eb85cb00621c2c6548a4d1406091c64a889a83af138c4418023006227bc3858705067a190417c85dd0bb2075c44d84ed140630a44a0898713161b4c178898512ae260c4eb890f10561cdc63346d3930a15444b5897f1796275c1de876d105600f43db8ded11f50be601180310e16220c36982f90e0a226c718833d09da30a418d8dad10c624947168a1890c70be44318eef15863e92431c863125124de0cd8e8c85f324dc4b289c7137e253c54182f891672524308894c8f9f1f3c28946d39106008c01889ef0e161c1413b85d70582254402684eb09da0d74715815502b6144c06388b30da63d0a459c6d901f61342289c0170a26137a441c02300621c2c58c85cf9c9a226a228c4eb140634d412486e88063138c01180310ba617442e58a4d04fe19543668ca902ee0c6c5018247192a22ac7d58dad023a100649286a712c509fe2e585d30ba23c742e885cb0ba62934228898b15c609fc1a48933136231ac143897884ff3cec4418559080221b413f88a288a318ac45941778b9e32a2018c4e30062008c22881770bba176432a84bf1316261c4c78b4d8c96255c4a0833f121e279418e8a30963f047449288ab1f461802228c02308a217742ec89871316261446f898e92f71cdc58748df8c9622fe4bf8983182e275a455c11d12c1114627181779e9600c601184e308a2) (ReplayFast.packedGroup 6 0x45c37283d3106e0c4c014807b0a423aec0ff462391a200e403886cd1d25081635f82b108a21b3436884bb0096081401481bb00ba18cc7b4828b1cca107c40e820688a30ac415988d10dc2188c5cb424190163da20d3c241163221f443d86c1026a09040d382ab06621c2c374863f1406114411f83d31f35069e39a86c1026a09041558331002a13b450181a71f351cd643e887b0d8204d412082ab06621cd45b389ff133a043c7cd81b7178a0cf4541c9851316263c4c488d5125129364d789b51366235449749ff8d8204d4120833105563b6c4edc1ad140506664d881991369276678089c2933b0aac201831700c201740db8d7c929b37cc494487d848221f43858e4c90fb1b0409a82410e6a15bc2b885f185560cc450185f1184e01c4037836290f71b0409a817704811cd6360813517ae09020bbc2ab02ee0cc439a883b0dc213ac2768a03075e3e6c6e1811707a61b3c54c82131eca164a41dc5630c560ebc2c881510b190906120897e9043158c3158f550dca280c10d8f691ebe202e26d83148feb34b411147dd868a0a041b747cf88f2340434e46dd87822e42146c52506b61c12120c28d0d8204d44c386dd048221b43ee898316861f3a120c28d0dba09043608135130e1f7632587cf8e6a263a120c28d0d8204d44c38735131e1ec44a08241179e382a120c28d0d8204d44c386dd0e6a263c120896b0d62260c280890f02e22b3239ac70b1ea91b7632b898a86ef08d4405428d851a250216bcc5911c907de0fb8746851b0b5c146897f130e260c4c2898f1316192c280855111de221c5be886d0f622db456f865d07820a741a48b9e851b250436081350e160ddc4ce860f05ae0a32369c2810d310a36385897f130e221c45e89831316262432186d3116e1f24406883f0d321a5c142828117961b744878171051a14e447084fd0652377438246d396da1ec43b5897f130623bc44389891606190c5ae89fb12d622dc1e183c10dba243c58e8a0f02e202b46c9412d825a0acc08b8d688d6313342ee86d28bfb10840ac412d8cfa0874096856f08421832186c30d0c1105162a8859d05ea0f0c0a287d48b9f0d643ee42f58aa21cd42ce8c8d07820e6216bc6c1026a09fe38989fe848b18ac1d7893d149a164209ac13513190816104820504ce07620f4c4d714061b847bd41578e1a2a8a09ac98712ae07a42ac85510d6e1ad40ba84fd05ae09143588157130a09fc49e89d11dbe21b409a82f482af05d408e85fd129a09fc39481570b9d1ac60ba85230a4a1ac43858e4d02ee2fba358c5590a9e17f44a687f50e161ac2122cb190cae17f20f4c98703d2255a09ac2ed02ea22ec13f81b1026a07641008da3052a0b3412286bd1a4d1e8e1768c1283d305d427e82d712821e8c4c788c310da2c644c581e9130a1ec443d830e83d3263c1a1898b09fa1bd4461886d048225ac0f48157179d1e8e4c1817509fa2c64385898b1c9a05dc4c489850c8618443d187cf1042177449447a392fe25ac5e583bd0f451f3e19f8a8f0dae243c18782ed0f6224a43e48d1085af0b5c4c6460393b63a7216bc4e30c060b5c3e789868ff718ac32a8d9d0c0d1f3e3e782b70d6a255c4bf8983131e047450c834302ae21f44b546b18c5619f477b870281171ac404586ac8f9f149429185510a9e3b9c4c287a90cfa1c2c31587ce85af0b5c4c347cf9ea61c0a3d4c00f00261ea2353c7110ce61c0a16bc2d712ad101e7d0888485af180c20382d682af133402385dd08b214cc0b081571601177e3158a3489d3003c00980110fed0b5e27e82b713160b5c4c783431186286443688730e6e1a9a16bc97f0e162f3416b8ca50bbe0f7e1788afc85af13f45e6870b0a4625fc4c284e9179625ac1ef83bd0f460b5c4c447a98022213a3b0c80b057606543b042d78a4a148c27584ed09ae280c1d886311ef63d8427082d68f47190c30886971a2e20ea274c6dd189a24a2203c9570c06195c4bf84fd09d22f344c7840716de230a32bc7130b961f3c36a44078e260adc4c2811d0bb21b744b584070bc22ea2274c4e90b961f3c5ef44e98a4a148c443898312fe23bc14f84fd130a2f345f5896b077a2a0c494888516161ea43d18ac10c1e284468b87c71696276456d8c1f09ae280c11e865709d2262232bcbc90ff6122432b8c9095071c4c2ec8a8297d7175c2668bde979b0adc19f8ba4887f10fc14c4bc9890e0f043fd4bb98dd63bea5c6c2b317192d3603f8b4c8c3f18cc30f4aa587ae2a925dac56f1d852bfe1758ea8917f1a3445f48db89ce2bfa21cc67511b615a46c78ad30e0214a454385b5113a09bc3068ef70872392a5cfc2e301aa034c75e405582de0152094cef50251298e4438a6290b302046d9457f8afe2162148c4e305212e3635e8fbe969f11845e444038556100a5a6c01d1a152c7e0308e72962b0aac61249d38e1a274a56cc061169d2a962b58ec094bf156475a49df803239524dbc51f1cb9243614e8b2e91bf2bfc63c412d8cfa04b245fc595136d226e2b08e448c4f15c4313478b85f6306a07fc56701fd1d6e1c28da48497092c58a4341868205ac552465980fe02041b846558c5632da0bfc6c710be1cdc42d8a1110aa0c7445e88ef110e261c4c48ee716ba27ec1e1817e8c0705d44c6428d8a0605ac29c41f98c9a27720ebc65903963baa0d1c4890d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac1d886bf05620acc5c68c6907aa139423442758b6216b413a86888fef171c0e885b082b305d446681588caf0f2c4ef44cf940609041c784db099e07b20acc2410136056427583350cae1fda469c645131122ae65c89b88fef21f44c4898b0c8a263a0acc09b02ea171c3fb81590ad615b42b484eb155a0a645cd803b004a103a0acc7f702ea171c35f8241171a0f2c45585b103a20562120c4eb066a280c2768631043609023fbc1750fee23362b4889f116713ac5cd489f8ada15ac42747f782ea171c27686bf05620acc3fb8835113e22ae501838909b616b42678688913f05d42e3815903a216bc320898b12fe260c4c78bcb1b2a2d0a431cc11130920d63188b96901716c465a85ac813705d42b085b910163b1435f82b3006e3a6c2d885ad0136277c0e8846108421a22405c1750b721584405882b00f2207441a483b88c211742d6483589d60cd46e7482b8b5e11942d8458f8b1e39e42c5480b82ea16e42b0882b103a20d441d880a906b16e42b08a030be20e7c5c686be9017229c31586550dca2194405860a905720ac0ba85b90ac213ac50186bf0be20eac78a89de905705d42dc881d8ac220823fbc3db007216c23f9c4df022e0c2c3ac86be8f7b15942b380708eb315942b380728d570acc573458f8b1e321443286aa8deb0d2414e81a5838e192c59241899d2607640d281891b460822355c2b10621195e1558a9d0622043c08b81b71f35180600c8c8482eb138c0ba44cb899635142f186d48bfb1c5445345f18b1e09242c545e580ea01dc2fe41a785e231120bac1a700b6147c0ba87110bca2e8c36a4175834e016c28f81750a3e1c2c4f788a70e0a0a347108a2708c2026a2f0c4b11af60c2c549455d8bc2261a23fc89f11a623fc4fe4291912e233447e89fc806f00ec01b84ae80b7016c58c81a70aba05d428e805b0cae1c4c55984eb09da280c148847f1496176437482430d5e190478d811d103a25822f3c835062d157613f805a88771acc355826b0525104e4b989750bce37cc493440989da292a0ccc8d101be2fd204dcf2709bd01ee25384ab1be217c202dc07b0136016c20481990f7a25a469789cb13aa24ec43189208813026c03d87bd1e3627543f98ae28207104c208843b0531016e04d807b034e12fc3fb810312d23c6c4e589d512763eac57182ef12f23db414381c7063622e436d89c30f5e1ecc2a88819152a284402d85a103c61d641d981911ece3ac2081c7f7034e12fc04d807b02ea13f47bf886d0f6218042ae82ef0db6040c204896482073dfc439873710da1ec40818783130a2f3c37a41039f1e24cc4b0828713ea0dbc0658167095a0ff4081481d924a37cc4af460180f605d427e8f7f10da2db43fb809b034e25e4300881d023a3e444558f0d1249207628e85630c56135c7d847f7834e12fc04d807b0f7a3c6c4ea8ae305de1b6c2f187f38ac609123dec09b00f605d427e8f7f10da1ec44c3878315c1026e03d81a7013612ec55087bd131e05d427e89831efe21cc39b8783121e250463389568f7b1774270c2f119f9026e4c1807b013605d427e898f1316243c5e5895702e230dc461409b80f605d427e81a7097e0bc467e8c450136263c79d8985131626244ab861112cd09661a48b1b128d08a658d89408137124404d88b9131e261c3c1898513162f2c4ab864b145e183c5db8151076612b427080d9109d026e4c78987110e22f43c18985131625044ab85510dea192c41581c90f7a2edc1bf809b16b508164aa8b05124905de71784de80f708140bb82290fe6263c51181a70976261c25f807b09fa3f1c438881104b2260c4c5890f179605c447b425993660964640853c80f7069c25d84bf045213ac2768a030fee0cd406283b300f51fde5f78f3b130e167455a87f7069220c23fbc9b304b2320429f44819e760d243fb407b897e12ec0258f27095e037c03a815f062a3f4456c802900f607646d4446988d213ac24047f3840a05dc0d387f3103a13f429080df095a0ecc4c78fc710da2db44c3898515be262a40ec4ab103a325c06f84df00ee38ba43ec8b713150e1e20883871c3d21364d989cd12ee246c649893490632e1c5a347f7937626f45128b468fe705dc10281a7130e26144c5898f131217843088efd06920bc47a88cfd10de17745d78bd08b0322cc4a7417782ee21f42b38565040a069c25f84bb0b0213ac2768a0300560cd45488ca907a61b3411d85928fdf06bc2c94581900a213400d88310fde01cc038806f0fe61fdc2c0817108f213f447bc53d15962fe20bbc87d0ace15940bb8205034e234408b88f70a3a1484007899d129a358a4cec5650ace234408b88f70a3a148400780d91d6e32944a6ca030dca084c1e948f7894e12ac5ea845d09bd21f610286bf0536261c4c785e106922c9443e8bce90ff0d245ce487d8ba620862768a03152230c240ec4a709560e242f8cc9709bd081610282ab117222bc2f84205834e20844c389851316263c325881d040a253243dc4430761207645384bf08a21afc457857111a2036408b86e509562a4c43f83d28e6b12ec311c5dd0da9081645381a71042081435e856f0ae2188c25d88d1022e1b941e988370626087429083628c47069c41082050ae215bc02586230da2234408b8a931bc21b9425684a707a6058410e88f68c4715c42b786bd0c46) (q (ReplayFast.packedGroup 6 0x2f6a0d1c29f063a1b1c42a8ac105762c3442f87371032214c442862f0a26068c3ce817104a900a60bf80290b6e1584291852506123a72014c17f02ae05fc2738307170e0f1c24e8afb051e07440148b9105ee27aa014c673005206ec13c82490dfa1ab2183c51f02fe148c18383c709ce12764c68957130a25046298928878f0d6474e43078b862ab20bfc4e702fe262a17ac83d167505fe273817f051a05d4291851f09fa26244ab83c705ea139c0ba85250a4616e42b0830912350bd64c2861112fe260c340833f05ea25ac2e288ff121e0c1c59187c90e1634443d1892885eb0f8c23c82f512522f74422844d90222dd21e3c68112820c741e385b90ac216bc0de81d1067e218449443c7928226142a98611078e25ac4a0831d067e34845d286b112510f1e1f18b0b12520bd62e38aac82ff05fc17a84e70a3e136409a42f58a3e139c4bf84e71312139c4c5817f09ce13f44c3864315fa0f0c1e086c311de221c42d8853142227c43fc89fb179223bc44381fd89121ae45ad8b9e82db1b0c42d8a11175e215440c89831312262c4c389850c2237940b6864313f60bd45b086990aae1f6414281fc82ff139c4c684e71312139c4c5817f14fe139c27e851f0a4a148c4c1897f12ae0f1c4c2849d089a25aa24ec5610b76202c1e58eae889b139c4c184fd158d0f1e45e88870d86217440888530ff227c442a88190b2a18440b6842d146e2b1c1cc87d50fb22f343ed88530ff22154417849d09422ccc1e3820d0c8e11342fa4bcd917a221c552c2a5067e034c1708557000d29fe1ac82ab1532045c53f417f927205fc273898a82ff139c28f8aa509b2260c4bf894102fe255a5e4c02f09392a96273898d09b21a045e484e7154a226c0de8e310d8a214c4f88cc905c12a964c584fd0d86217c39b885d1022215440c824f110e22f44c18989128226144ab862f183e14e455285369793139c27e898d0d8621744088eec97472f2c4c544d986b21362573c97f131625ac58189868d43005c57386a0973b056c5cdc5f909bd2e5e1ad8708972307445c6c04704052e1e2e0808885af0b5c4734b7d849639c25b7c2f7040117c62dd85610be117e622e838902ed122e1ac848a88ab11542fc45138aa6144c3e8442d885a14da44fc5c903a2227c2b685ae96cf0f2c1c74b218a9e1afa53fc6bf00e315ac2b6807093d7172410041138226137a129c5630be108c623c823119ee15444f58c8d0b3a094c3a283bb0e9d16864c98ba9135d0ed61de80cf16420ed453f86b50d72122432685a114122d6e1a38a0e968f166c1f441a98ace06a42c64b4386b21c22580cdff0d852bf668b89e88213042434b4ae7822605da2c3c56b0ada01ba0a8c58702a12b6e03b815b02ee137c00c856b07123572556c68103a216bc55685b2959b18446954acb81762ad2234c56b08d2004a01ac2b100691cce0e88ea289a71ccc2694abf82de0db255ac2ab1e5a0cb411d831691070cfc4418d10956719fc47d4aad8ad60f6a552c16f11c12a8e6988102949726c45ba8974944f131c0d34025801e004c0124513832a2cca086c563021a044c31685130569288e00b8019056a22ba4ffcef106ba2a1c69240b7816e123a4e7c299081526f62618aa0933b131c6a247a585da1e9237fc35d0dfe056c26f89cf02ed188e261862292ef148c5684967929a0ef435a8b20929b0ef40e380cf19362cb233cc6791b7124d61ed880a92671eb464281b500c20eaa288c83b0712202a1c3c1750a220542146c09b070e1c2c146491b8e1639fa47fc2ef11190e1e04d83870a4605d438587a906b239fa44fc68100e20f2c454438782ea026c13f87a9013605d433f89ee84ff0d64724409b82ea026c13f856b0ada15a444f811502c60ec2079c56107a212ec1c384ad0db603cc024489f82ea09fc44f81170ad215b435e88cd1cc2179a466c36304d5132626486898e2a1b521d8c07500de0acc135431988820ec213fc27f0631114623184670b590c660ba8fc102ea233404d84fd0632058c12086890b721142344c09b119a0c640ba807509fa1a242d781d51042114627583351a96082c4c788a3130a21ac417898b1ac2262218cc1750d7e3f1404d831911fe17f445385330d9a114247fc17501363f147dc8f2509c614cc55284d989b22afa288c4430a210c66271831891a7128c1eb8f628feb0d2446a43198a663a6c405426b8fea0c62133c26b04ce16ba2a1c5430a8a1b52466c09b02ea01e47e1846308ce16b42e38e04915b267c4a98dfd124120d6469898a89cb086c31486068137138c04d41ed994e270a04dc27f01363b240f644cf842e0c5a185cc6d12750c264058a87144e16ba0f6c175119a026c0ba8fc11f8a133c35f830b09be13b41848fb9071207b413b82730b690c2618488351cca01bc6b544cf80721afc18584ed09be20d41c48274813709fc04d403b810e059201cc039007616c2234c3d513c105660098011006d026e0ba8159013613ac19a84cf07b2129c25784bb177a23dc23444cf89d6133c2b48b9b11ed133e50184eb04821afc5cd82b1171a139474d88ad099e09d247bc56b0ada00da272c6bf05623a6c793415982ea056427286bd0ad615b403981171a5a280a272c17502b201e403b84e50b8a2bbc320882b037a1afc14d8b27131d13960ac809b08d305d4120807900ee) (ReplayFast.packedGroup 6 0x25040de84e70276260c45e88870ac21afc4e082af109e022c320817712520a1c63681c317b2049410641778ac216f461c8baa8117011c01487091d462b6a01cc31d161a285c3c282fc803700a45df84e71316139c4c684e70022221c45e898312fe255c4c4833f130a0a9436285530c22214c42489f105c6125424b808a802300a45df804709ce004419e835b00363d542b086fb113a39ec223803917ae26344c586c510aa216c4298ac1175e27c444388ef117a260c4bf8989179625ac4a0892917b235bc14e8b1d1d5619240cb861313f900e62de881c8037139c0238029177e004419e835b00360bec4c6888711de260c3d48989131626143088de50d8a216c429885f175e27c439b823300720adc0bb8929050e31b45ee812508ee1f0201cc9411f9636c40de83ce803700a45df84e70406139c008835b067a00a45df80470035009601c82b1004a01ca101c98d130626244c5898512d618440bb8eab125105de19882ab131a260c4bf8989131626143618de510ba064455c812996820b3405582eb1392243a01cc025143e01ca012c4e7063211a200dc98d110e23bc45e898312fe1ea44c4898b130a25ac4a086c3088e184450d8d6f10a6210c1cb89f1163a3402008c0290e1219fc459812900223b142dd856117ae05b401c839f0b1d004609480290e1219fc4598641177e139c0238011022a161c26f8a9902ee17e435f801b0346277a00dc5c910f9004633f86410d0628b400980110f860094402801b0c22286c60e8d2b072212a42358254825300a4384867f116619043828bbf008e04a47628561040604541d884df14060e1437086e50b2208ec18a42038ac21a0c215801309d224d400d86c308f216f442d872f095104a6273898b020f26344c48bcb159a2612023c02909ce011c0ba868113dd022600b8be2808f139c023898c80ab1584723404780aa01e40148089020e19f4094804717160cf413982691e6a07a62738023130e255c15286c711d2214c49489f105c6032c52e84ab07ba12f41fd82070406276c17b41a3961210cc2508e3d081504a60148089020e19f4724856903d102265df8088820f139c4c584e7131201540238107025104b619f895c8253139c4c38957067e0a94365885b10a628444f88b5d05c60ecc7034107808e015403a80790052139c7248681067a09cc14784d302ee297425583b307a213544c5810712ae26244b58bcb054a1b2c42a885b0f722ebc3f18b2906060fbc4a0803d02520bac4948bd90bda2f72023c04703a10156273802904de09fc044812d008e01e44c1897f130e2624773894113161b1c32188b310b628442ce83b314ba032c32186c710b628442ce83b310be1cdc42e881110a627c45d788bd11de221c12780751cc60a7458882e312d60d1c1dd874f03761e7402a40898ce602240d1426f85560cc41e041bb99d61f3a038c0290e11011e038802904e2008c023867303471c34207826908121ab2023c4e704e201c401480231306068c27f898d008e06ec2738957127a19544a08191069906ee273898b131a255c4c388bd11de221c4c48643030f1b2c42d8853142227c436e8850808f139c4c6807104e2255c01480231306068c27f88ef049e22f428187530e7e261c443849100ea01e44c286c3028a216c429867d0fc627c4187833f1eda2cc442882a50a322b840208373166a06f41f0896b008e1284384826904de27fc72782030c1a0bac3198187037512862198ea084e3093c2738071130e2634014812d06b23b9c207827102890f062458a0284e3139c096898906b2103c4c586430d862f1c42d896b1422167c5a182710d561ef45e7816d8baa20820a2c9871312262c321898d130622f447789850d8605b4308885b10a62c045d78a1113e205120d1c3c100e2139c4c3898d0922093c09a80290046139c339870d02ae25440d143c180e2139c4c3898d00520d64207898b025a26243218afd06b2103c4c588ef110e2634361885b10a628444f887f913f60f041e181fd1791103e339870d0e0d0f1e4348d010e8e0c7c1b54307863e1d1a147c0170ad616d41c48e2880e312440148e4904de09cc19e8bbf0d0209fc273824f00f2263444388ef117a260c4ab898b054a01c400b808d060e2614363828f10aa214c28184ff13e227741718cbd1e610c1e2b08e80851f0a9445e88870aea1b1442a885313e20b8c147808b0766125c70e8f410dcd0a3e3078611195a2622038c4910d02392413980710b6a09fc03a807909ce38a41c4884f07b6227c44d852f093900a601485250a46139c3d442558b92103a0bfc5690b8e19e209ac97f051e262a014c02904aa00a4096851f09ce05fc09a824f09fa25fc4c58987051f255c13cc8bd11de221c19f82a50d96214c4f887f9171e0b8c0e480d301aa23c468b849b0c9a121c42842558cfa180a106c31f11c105fe01485690cfa05fc0f4c26f09da39920bfc02903d2363a045c8530ff2126c24386b50942217440889f110aa20642bc8aa5085a1f6456383988053148c273817f0ce600a40ba86a70e2216fc1398269158a16cc04583f715ed00a628f802903a3139c4bf41478ee21ae42448b33041a051a014c0290a3e139c26c813502fe022433984fd0e1a055c0d1c68d110e22f44c189891dce261c4ab89410d8e0a7c42a885d0dce20440d189851982))) (q (q (ReplayFast.packedGroup 6 0xee01e83f0807318a411c86ac806f06cc2c640298b7a349a012c6810e01002e271800a8047171c5aa40139e9e3e6a008c38907b5002e273800b02ea1c2c00885b90ac232a4275824b15610046014800b0e161c14009815b0022139c0ba89ef0cea19045688bbf051a011c79e86ff09be280c20b8433066e1ba430780230f46399a011c989131626145d181091b8d004e273800b02ea00a43858ad1008e1ea2008c4e7001605d401489ef0cea1c2c3828b9d1459002e49c800b0026004401480250bc2008a012cbe503f5008e0058013002200a450e8077008e139c7aa8ec50046009452e84a7019600dc04484bd1cc63e1464b848309be1afc1358a0309d61b9420b854f067a2ad41e986c704162154429882f13e2262458d8454806f00440148013001600942538a5d0196011c7628023143a139c01b80f501ee03643ac80730d7e10744f0829b0fe60544363818910a627c45c9402588ca11743f98b8a80470f6433f8eac8017004c0088029008e008c5498d7b0116002a011c013002200a403b804700462f945bd40238046004c03b801100520094444803789ce135403d40258026004401284bd166d00960148013143a008c2738989130e262c321810680470044014801307b22974065897719ae0cf42738a1d00ee011c5598023192e120c72c86c709be21544298a0309d61b9420b882f13e22ad418b8b211312082c58d85810bed008e1ec84a714ba01dc06c84bd0049004e0378029008e004409a8013028e008c01b8f3502be29742558a0307ba0fcc12980290022011c09a8037028e057c52e83b309ce1b1c42d8a11007219040aa4039808e01bc0a38a030c6632740ec80110052011c09a803702be01bc0098f35028e29741ee817709ce1b1c42e8ab901da217c39b885313e2216c508895107660cf409d88ef117a260c4ab8987131626140aa81e9121e0a94130864d105209ec01c89dc806f00a4023801100de004c0a38023026a139c38286e10226158c32a82450e52162c35f8177073e061401b810d09da037401d411380de00a427380111716011c009813502ae26dc53e84210196044c3638e3110a627c40a24187867e01c2089cf47117217fc089803682ef036c6ad4159867e3ba20abc1470d86139c0088b8b0c820ecc42d8a1102ab261c56e8984828f00a4023801100de004c4a8813509ce300c33a856908723cd40af815514ba12ac50184eb0dc213741d983d1044e0eac35f8f47146a00dc26a80a10d8e299c42d885f03b61f8c39b898312ae262c4c28ba312d625045878e3f169a0fba037c0110052011c09a806f02be056c5cd8a5c80df011c0088b8b005235fc343864100de04d42738957067e262c0a384d314ba0ecc2d383d10b562e8c4b586cb020e2bac42d414789ce255c15289890c820f5c4db8a7d094e105c7b980cb01b60b8c26a8a030f5e17c44178dc7130904d600781588027280c319821b06660f4c4fb801317ee00da037c011008e00a4459806f00270d6c7818013006d01be01480111166011c5c58d7f0d0e23dc320870509ce1ea44c581150d8e2a6426f85f910a61afc5018f730dca1b8453e84a713e20a6c18a80cb01b608ec17284d50b2206f452088b68023004449c402f8c9e185a008c029002201bc017867b11f501c64c1894118ce243a017c1d1002200a44a8806f09ce011c01786410cea008c03885630c5619542c58d9d1a621b1c30587a910b604ec508898717fa055a038c011005e01bc27386c310b6284433a8641110e23bc45e8957130e2614625859d0786061a017c029002201c4023806f06ba002c26f841702763cd419e895109ce221c47788bd1306255c152817700460f844c386cb10aa214c4f8851905c62b840e581c901a604d447884ff092a061c017859707020e442ef814682ef0d740aa8e2b0ad205dc3158a3502a21fea0bbc56909ce255c15286c710a627c41878519037a16d42d783db07f20ff42e480fd0b9a12741628a0482db0cfc4344157882e221c4778983130e255c19f82a50d96215442989f1171e2b8417181cb01a604d447884ff092a298c2ad8381072231840a3c98503460e4c4b54145965e255a045c67b01161c02037c06f0021022e20f8a030dc2086c304406f808e00a4273808b0cf6173c3d485e5022a3edc453806f0dca20dc120408b8052011c2738b970e121c043d4841f09be1b84186406b824a38da008c939008e00a4035801101162732008c06b008e00a4008899b011722444e981570e1a35fc37f87008023004403584e7110e22f44c189871dce262c0ab89410d8e0a7442a885310be2b043dc89f10e6e22444ab833f171e3db43e8831d1ade08b424981cb0512051c3ce406b89ce262400884e7011625fc44388ef117a260c4c389570c86061c03584ff04f1022e273808b12fd04a614286150d31022e0a2801109ce022c365885b10ba284455c83310556260c4c389fb179e06c4094414580221b1c42d8a1110a627c4045868d09ce221c47789871282190c5ae86dd1e1a27ec58e8ae7078624a4507808d080a05b2045c4e70d8e216c50880110d1a261c4c281450c86185a01cc125078d00460148bbf09ce262c00889388037185414186988023139c0088957054a0cfc023802915661ea400d85750b2a1b1c42a885b10a6217c56087b9175e27c439b82e10072) (ReplayFast.packedGroup 6 0x57e1a48d2e82b32e3c7a682e681eb22944c840db8f162e3a04ec1f110f201dc72c404391460d24785402782c2129a007c4b503c2080c385871501b61b6c2708a6d001e065c02184f709ce1b9401386bd0ad615b46e8848f01563e147b38a3307b213f42988c2b1c6205640c480f51146027416e886d10e21e9c408815f1212323c485415f841a07d40af8b75191e251a0afc94f190e057a013c4b50d7e06bc228853102c212b41eb83ad091e028401341af896a347c51983d7014a0eb401341898f8a29943e487b111462a6c735415993aa26e44be892112a625a40b884791aea2c3a07ace3116e5027607a809d1145037625684a702c207a2021c0db0406003c2b0884b0dc230c2007c4b501b629b427082030e2a1c2c0f0800f00860e9c1d081f1192e032c42586e50dc206bc0d4858d0caa234435e80dd02b2179c466415982b226e4490895312d205c45878aaf1219056679d8aa9013b21b43d881fa8087036c101884b0dc21fba007c4b501b629b427082030e2a1c2c0f0800f091e139c01384f7109602ac6718015002e02740508f6714661afc1d98e4b09fa15cc30f8e3103b226e4490895312d205c418e8c9f161d003e06d84e1096a29b40c682030e161c540f0839d0746003c51f8a3307660f3427e84e70a620d840ae804317de07fc0c488a31e7621b44398b6d0e6e07bc2ce815883130e444ea89c31396274445f876e8087063451f83cd0e1628cc38a84e70a6201d4345815d06c20e8c725839d031202ac02181ff866a00d41894043946613f40c68a3f076607640214189976a33d2021ce31146605744ea89b912a625a46978043063a06245da87310f9107667bf886d10e62db439b81ef0f1605640ec8949176e253a0f7c96512be2b7c4b041d99efe21b43d38e31191d003e27380db09c212d4536820303c213e40c683a303de347c7258e43192e0e74385806303b20374052800f04721b942f3835e83b3325c065818d0e161c5425a88d10dca1b847b0822503b23cec0ff42399c86032c3858715002a0374052800f0dc234b435f81d90ae62ce432081ff83f61ec443681fe83f738c473541ef81961c2c38a84fd02c2037c29880790dca0d8c5de8e3103b221fc7bf41d993aa26e44a989691a5e24345578188831b12d40fd40db840607842e985dd0b8e063457f884b0e161c5425a81ef095a129c06580d901b613f40ec82391e763f1c436886f0f622ebc122825304820962129ce6f1636253a120c241167909165d9893e84832ecc2c0423993aa26e44e1897d0472272a0ecc4e700ba18c446c853108be187c0ec42398aa211e44e888bf0c221a5c41f884510362db440888c707ca16720f7c0610e161c5425a83b31be2336405b86e103de08e45f7822713aa26e44e1897d1396274423c88bf0b3a184457a42399ec23da41c588d0844f2fbc79d8481155221b44378b6d175e16744e389b112ea271423c86110d2d089615884ce83df1b8425a84e71be20ecc38589ad03b23cec0f7801907ba118c51980cb17de07fc43687b116da16741a48b1b129507fe4f2806e83df2eec46841d994463d84468418d8b8e080c36785dd0ba61c5438581e1096a012c0f781a309ce212c37286e10f4a06340d68f770d7a076451984ad09fa118c29583b31be214c4302807517de0894126827b03fe089c4ea89b9138625f44e8817108f2184442042279e7608e20ffc9211232245c48e890b0f162eda0ecc1ef1096171c25a85dd0346080c36786e51eee0a6c35e81ad009606343d284e71142174c38581e10196120c03a816103b2347c0ff83b305162fbc1138f3b00de27944368b6d0b3a269211cc8a310da21c45b688110b3a292c4e3422793aa272c4e88d2f1cd107be2e385dd0ba607bc0f8420d92ba25545ba8964840f31c463340f593aa26e44be892108f205c407a41f1896a07c2101c4b50c460e6c36c899d0ba6171c17681fb834607bc0f8c75f146507be0f4807702c221e468f41e981be005c27b83ac83c31764389839a8347123c013809d002e28cc7cb84ac832f36dc5298bd301ba139c298845908ce07c450a40b7898e02da074c6191be902ce319832281132db43fe87b10769010e1ce86bf0d52254c14d8969074e270c1c883e3098602242ee85c51276272c0cd81c70aa2296c5f680e903c2207c02187af0f561cf470182b9057a1d74047832501650226261839d0d7e1aa44a9829b12d20e9c4e183910daa1a2436d8713137234bc4ea831d03121f243e3881b0f4e1ee415c8885032224ec358808910961b9427c86e105fa082c12681ef1482272c1458daf0c2227420c4c31d18ce0c2c3588920806b0acc01a40e9853a205c40f89f10f2a1eac70181e501d20af20bbc6e906660c8a0afc29d05762b043e38cff17c226d20abc24b1d1505562e386d682a31b9469c414796c2051643389e4826b263c3c18a82822720ec212410d8d7a0e3a084c52d001614ca082c44509f5030606082ef098e04cc082410789e634d207bc0d91d223a6c2da40f581d6319429e40ed89ce026a045c1cd0f0e1e24390806d090e13fc1df849a811322b449087b10f922f8203dc5630c561ca403d84650b4e1a2c6f88f8280f7158c3028607071237c421a85bd0b223abc43240738ac618b42c881b30356088421b806280df139c4ad4047828233ba01ec55f0dcd)) (q (ReplayFast.packedGroup 6 0x16c2ec892d06771ecc5088a950f5e20642a881c7165a066c75c83e714b50b764b9893f124e25d44be829d0336071c1a48d4f069a1ebc3078ac116be1ba215ac24b00b6175c4b7824b0062268c141820700b616fc2ec82b512b2250c4958407132d0ad602d85bf04962694018805b0bb2092c1418207056a0ef42a88b2d12590ad64118ac1128a028c4ad42839302092e02d85bf048f139c0ba42078e2607ce6ef8b068317057c4ac89931222250c10388a282b30d0c4ad40a9815234ea09cc10905160052064c70302c61c0202dc05b0c72212c501898080b7032438986e902721b540f980631a6a0cd412186b30d5a30f42a386410b0612ec26684c307ee0f0c005805b18fa19bc2d881590d7e062c15a4159837a002c350815f09fa232437b886d0f620562064c7130dd204e436a81f300c634d419a82430d661ab461e85470b06130c06483f70786002c02d8c7d05ba19bc2c38ce50d4107ce389813900c213dc21e843b05160b1c19d40318e26172c31a80310dae1ba409c824300c6110421e8bff03e610ea018c6350b961c4c35986d50dd2151c01881390b06018c1ff824717fd04ae25d85c507a2278c233824a813f0aac1988b41062e027c0958282879f0e842c84239847216b2110c2ad044107ae0f588c2872b250c4a285010016254a106c39504190f3602582098ac20822139c273094d040e25d85d116f20f4446b845b020502f65b2883b0eb500a62b081b100522a4437180bc878b174c5aa43c398ee1ba20dac56703690f0615682af1a7506ae005870f09f500260d5862b148e002409c8072806f18f401b43bf8ac2321436b82f31946090449983d51e290eee382870318460ed6233810884430aac1578221070a34ea106c5630c56291c09c8063048e083468143ab8ac60a2c5b24145828a2c121d1c5c709c10e5621b844102950ace1598d3a871b00642b68c628717139c2b1858b0b1a2d9443283818eb611843034363905616c46318f150c010d86333866904d50d7632683c50d2d0d4639083950e8d0a3e2ed828e869b0a745c08a45140d0a56155831684cf281c4964101898e0bbc05f8100841300a417681b10c7a08241338294820f041c05c415b862e0c440ad8362867310dc725432595a60c541ad835904d50c5656987051cfe14a4135430d819a0ca4680430b82ea2692183c9cb12763db44b442f99cda2d8a17bc65f06a21bc2125c4ad0496129a013c5611b9a2eb401382ad1d3612b2175c4af09560f4426a400d8ad209ac288800c85cf1af415682af1f710b76337866d04d50b1600589a8851f2e345b74249854a256211fc6411875089e294852704d5085e2df85c70325060e0bb84f51521046e54a87e316c630cc1f640ed8ac618ac2c584411561031625c8688817313d461440a39a3624b203bc60914021abc1c6847d08450056778870308ce1c12009c331055608fc38a870b0e26004c00a801700ee16540c180c5023602ec05182cf1b2e370436786d100c2123c56583ad02222a8c03c836280ef03b415586bf00ee15844d2407780ee0aac00986bf01da005411f8715051e0cc405182170eda02e411384030ad22692113c06109f5085e0768013002a08fc38a82ab0662365c030805d09f5028e062801301da08fc385871505560cc448f84b5001e0d840db8363062e01e40518dd880ef03b44c880770307046c0098331123e06cc425411b81da260203bc23f0e2a1c2c07680130e260a3c19880c5067a01dc4d640ed847e1c2c07640c58026005415583311532027c56c8d9680ef260400b8015055602ec48f82cf1b2e0bb4030824904762ad40c4811106c601e42118609149a269c4d48b4510e61cdc49688d51a22245a009c23f0e261c2c38a828f05560cc437080ed1b36004c42584f90f4a13dc10d823b042e012416682251a761b3c368811b0b261afc03b8c2b071615ac14c8d1f081a27646068ed1109a0be406289d5133e25f43088e0e818b27641138fb3077a104a009c013030608ec69d80c5058a159435f40c59a76031403182cf1b2e11043678898847f0b7411f800b01d90b7619886e9088a06ac1558015058a30a40318b15013e2c7a162c05d067108fe19886e9088a06ac1558d9b047e212c0318013026e060c6cb428f86620bbc6de828b851a260208dc2ab0236179c1b18a9c85070aac1988e7d178909e625a83d10b8a2f4c139c459020506ae15583310dd2291c548863d025e3d3c0d5840283831ae435a8b3f0dda23a20a5c62b0ac633ca067c85313e2071c42d8a110b3e1adc17282e10296156c2d181c10ff22a5458980cf01a623c438f873b14a902ce059817684e3071c3788b2510da1adc6e9426b84d61ea2137c1c7053a033c4b388011c0509ae2738c0084d3017410d8e64807b121c01e4259877a305c56f42558882123a129c33d1a21092e25281611015041631f8104804f0ab42418e9b004d091625a82ef018202fc6a442418ac2317c11cce530b61089622082d31e9e123427d420d849604e42b7859108820e141fa806284070e84125859083ff23d4005890483d731fc438418198be0f5c46b85610b721a140c081eb126507ee3d881e883eb0c8418341ef9c9618120f4c915166225720f0c50114d221b43d887fd182a379a0ecc097188106be58c8980832f263c005898083130c5c188815b1ad5) (ReplayFast.packedGroup 6 0x30c25584ad0a2e0f742a080fd026e13c400b40c389721b64078814b09fa030c2a684571c69052e0cc84b9034e16e40658183070a12e4037815f09e2052c5718f3b0b121bda0fcc64f03f10e2e2788980870b1bac0cbc4f1032d0836004820c86c71c6426086de86bb002c4d3434d950e16ca192c5210a3a09aa183cb71156d07de08e806e82e7193434781f702e5041e38a810680df01bc4ab41a983520c1a191c09b063323fc05b4309917202ea183c4c318a10bd6283887485330f0435f411b807e158454a811b18f61f7a0dac3a7087e0a6455e859300c206d2173c5650175055e0ab823e85cb131c36d42c58d6e166417240778016189433284f5064613cc03b80b88587114c12b874e84e712ec550804919562de42e283d104e6151471a41438a0e050c29c42c1997a15ec2bc819506a101ae1438b17024a01ac3a780e917b90ace2b5856d1f090ac60b08e96829700c40a5423d801608f20c5c6eb031507f624381fc855f15441ae400d80320032156c1e113590a0e08883b084eb17f401541a58cea2daa08bc00b189102ee05d8d3a8223044469d40b5816a34ea063c1171a7502860508d3a811b023469d4017802e031a0c9c9450326256a0a9c92d034a269206fc0df1295038650580e0818319e406041018962038e15882b2818309ac33b8aee816f02fc17784c7009a03045c4810102a602dc09a80e3112a0abc1d48d370f6e0b4209ac13516fd02de08082ef098e2e240a980b71d4e038a122c2c513a909066ef823f89f230a20d4c6e119a106664c584e71351036652783df0b72158465284c7151e0efc63a8362810b1714659808501b23a4209ac2ef097e09142a48b8882570b042d280d90959046600c83d70481044e2e283d1047e2b3a081c1630611029e0b7853c8137131c1788d64810b04ac567402b89ce280c042802b03320cdc04d81ad05da3b6c16a82af1d29016e156805a813700c4273802b0016026c09a402b810a13ac27184ed140600c427381750016026c2dc85610c7a162c0d4881d00921afc0538451050609d408183830055029e00580a70706046413a40a7822634ec05384de850722ec28a8d5e8333002c273809b12ae0a0c2718085001600c4273809b09d6057c50c81991746243c4c180711a0e2f020ccc1750b8e06644f183d10976121428e89ce8507138c1414085869a280c273817505860cdc04286bd0eae0b02042ca0305860cdc01884e702ea0d3404282f500161afc5d682e7064a0c6418384bf1d36129c26b810c864b16e401b430789ce002c04d803109c60bd44c7897f1746255c19289828587138c17a803109ce05d4005809b060e171c40e800b0586262a1a6c4e305ea002c273809b00620bc4177830782be04741838f1a8587218c1618956867726e462e893a864b14040f5430792c625744b2892512aa1914641890685eb00c427381750016026c47f86b11e310b764838d668587262c4c78ba3106a28ba160c56b0ada34ea141c03109ce002c04d89f284e30f5c454426f85e20552012c70515a200941ad826a84a714f45ca8b56847b24b40098945047a268c458881f0e6e0634385826f1226348c32082530e0508f60c6870b002608f2137c92d00262514651896f0496268c11ec1f10479092e143861105ea22c211ec5b91d8a0efa0f8c84b0c7a36ea0c7cca51225060e38a818282971b5410685e2820b192c59340df8b2a248c4a98cc3069209c2052c64b053a0d2459281c7125901ee33d867d04d501ce08282b4806b08e401885630c5600d42dc807302ea01ec106870b0d9a1c54052862b0ac637c40a587510c09029625384ad02c214ac298845f0c0901ee03980350062004c004870b0d9a01ec25884a7095a0abc6da4073806a16e43158031096a236c258870b014a068c450801300e502962dc8563074207c40528da1031e037c305860700ea2d3a01ac62b0472195411e8243096a1b6c25882c3006a0e2a121c5630c56162c32a8729086a004c678423d8ac618ac2c5865507420e141d541998032005c25d83c9094e12b40b081988473003c0c3820982ea2602103c73503cb1c2c4644187830e003c145418d8e160c920c3c5610ba613840078031030e16c462f87f7145204ac0258729041206342578bf1141634ea0c3c00f0ba6031427083d10ac20f5c3d68191036225044ab831d030e2b0c5f3418d9932145202dc2af1d3608e2018c28300b6176401885d7009a08f40c682830e2618da0c6c24b031a081c4c0418d8496016c2df89a50496260402d824b0bb224b402d85d7049625bc02d85d70b7e00c40c6826f0aa238c40f28909129a250a0f2c26f0aa238c4121824b0336244c0e3803f03ca1e5435d426f80b6175c2df85d90062252449889731376261448b818d04de265215ac6e9104e0f0a121c24b1302016c2eb85d9009a00c4121823d856a225411e42b58e262dfc11e42438e26016c2eb85bf00621764103824b04860ad431b818c81bb129c25680dd02c2396424742b5932a25b4495899712b23db419d86371285090e35c86b512de24b4489894d134908f61258031056a268a03bc23d048601da15ac05b0b7e092c4d282dd069a016c2ec85bf056a0b041e98307040e263a1e9c29d0496016c2ec834904cd0d36125894485bb092c4a287130062016c2ec85bf0bae0ad416082dd0496)))) (q (q (ReplayFast.packedGroup 6 0xe448085750ad2076c040808311ce0b5c3c6878f158220fc442869f19ba23ac307864104d216b43028a03067107b601c8901036615a4040807d0d8a216c5d78a9503ab337453b81e6807306cc0ed8031120600e43868905010201fc362885f0e6e0d241b740398ad2198c31286070d5a00e41328292836707b448185bf12020144029806500ce01a402781d50522076c040807f0366239c16b878d0f262a543c78ac110221f2c41f88ef110a23ac12080b30e16081a0d9c1ed120616fc480808100fa06cc0de81e70f262a543c788110f9620fc477808100fe055c3858715040f0dbc66e8c4f0dda23220d9c1ed1206171447685bf120215a403e808303661e4c3c787e5107e0fbc1d985b50c8233720d9c1ed12060144029806500ce01a402781d5052232c41038a050b8a16fc48083c1044a1f8c40780b911f2089c38586cd189e23240f781b2844f055c47740b98e2a02e2112c2ab11d623b42b4807d010614241f78577076616d470e88c90c8228ba103c5c511da15a403e8083140a0aac1e082c911d6081c28483ef07220ecc47785b5071e123c2fd86cd1d15081e18d87e70e6e34120f6c6c510b62a540ea86c103b6020403e82d703ce32c40de819103da1b2442d88530fc629944f882250bd2089c169831b040d089e2b482ab078223ac1e58e1d15d22412112c56900fa020c33185c119aa16d2103c6c515561962101c39d091d07be2b481ee83db07540ed81ed05ad07be1eb85b5094e0ac425641ed815601f403f86c910ba2ae407788e3017e23ba0eac5b90b7623b42db8901120615a4040807d01061b2442d8baf152a1f8c65883f103220e44538859083a71c5436b41c583222f9a081c451020506ce28088f2834f0de41bd419788e206363238acc83031af414d8a0c82ef15a45eb4163838a197c1a58a24803721b44378b6d175e297c00d89fc82c3158c32a862b10ca162c1c0860a814302844c041398ba22a12079c5d10991028607984e3014103ce2e88981127a00aa03cc5630caa18ac5b2858b0eb60e941cf80791b3a03ca095c657078104262dc824281f302fc09540f1896a347c256816101e103ce303860b08c2108a064c641032e07bc2d640a38ba20e9c54580f91ad901360cb804d070a06ca042c07900ea042413f404d8c82028c0268085034e27bc70089ed0e16130c0b18138818727bc08189ec810b19040518225018601340d3800b0d8227bc70089ed0e1613f419e8163021201e4223846308a200542d98c5f0a9e15b400981bd03aa09bc26889a1010a1ae417087b5102203165f48b51122502164d084d1010a26644ca88f3111623044b689111286184423c829d02e214f4406880f102a206c3d88baf0e6e231c16f869f17c20e5c1864085810a2fa423c817104a50216484829d1a6636c2039c46313dd0136051804d0dae1c2c0d3404d810a05dc0618225032e028c32080c501e601cc17680c9124222ac0c081ed009a263a064ce010e1627bc4f680c915a6128c1a640738146030c062802b0c82069c700870b13de27b40c684b5056a2b4c08180730b0a1a120d3c197036503ce0628207159e080c07941818472158446b8c5f127616bc4be83b3037a00fc23c83ef14a22d8a042c1770186028c3208271044a065c04282f105de12fc01580c51c0222ac4a9897d1276092c4e1856118be16bc1ec8181034e01d470241a78a6209ac51981d304bd05de0cb8176818708940cb81a70016030a112c1970489080e024827883b32aec5b141b58ad615b405d41978056065c4d440a38056269c051802b17f5065e32289a6814700ac05180c3934a00ac0cb89a8814700ac2e2896f0c8206cc4f781b50e1616e42e384fd070a00ac0518b7f135224b44d089a31926244a051c641036606d438580c30b8e16e40158199128a01bc32089ed067a00ac0518a171259028e037802b0f921e9c05140738e160e140158072836b00ac4d481b30c821c2c06489ef0b8e0e14084802b1342269c11e8014836700ac4d6404d92fa184449d804d0496254a026c4b512fa11e449d804d026a248406e803f07660fbc3f0883f0675069e45f89ca832f190c4d3417786ba2742059c715016504662dc8118821b15a435f83c100b610841eb8387021904ae09581b314de123c16783a1078104ae168812b05a9052e1d385d1098610542088457036904de0718dcc82571af410183c081fb212c19b84f910962a440d980fd05a61af41e783c081fb212c0d984f91522123407e40ff83e20aac42584e70dc206cc11282d301fb164407f82e681bf018431d8e1881871c043818359044d028608e828d00dd027608d886e80bf1bac06f40178e2a005c02f84ef01f9017e1cd805f0972336a02fc39b0186005c095838319b2027402f85a5014104ae25c839b0186005c0d188a10b4a0f5c050ce0d01421afa061c01709721c541cd86d905da13bc2f180fd0b4a030a07ec4b91c6a12b428d80f19cb220b41d6848e81870f5c14c40178972005c38a8aa6802f066407284b909220e1400b80c50e2a132c6a3812b09e2065c061806f1c62057c0788949124622d44738287150223543dc8f9101720c6c44082ff0f921f143d88a651cd60d5c4f28a9f03b103c610b806e81871c5425c817704ea21ec0598f6307ae129c616838f0a2e109a00bc0c50e2a16e425c81a7009a) (q (ReplayFast.packedGroup 6 0x4c0ac87151342017c4c88ad710e61cdc03786c1007224b4688891312f202dc4b780a30289017e012801300de005438a80310d8200e43758239125a017c4b780a5009a028c07c8034814b05144d040a380621b0401c804d0c9604244d2405f847203f405040258d8200e43758945004a08e449680a300be1bd44d240a38472028c050405f8ac2009411c805f125a251400a871513421b0401c896f160a1afc4238737173201bc08c80e280bf00c43608039009a192c4d285b902c100960188025134a15842dc805f0c8201345bb862b0191017e01289a51322017c052809b1301029600a871513420784489405f804a269437580150e2a30344d086c1007224b4377886f175e2c144b781a9014100964a286c10072029400a8715132226840f08913144e260200ac6c1002a23241a480250162269401c805f0c9608e41e286f101ea3c2c4a240b1804a244c00a88c9016226440f089a10b720d24360803901da060c4d3806f05a2241a058c5b9004a244c00a88c906921b0409c896f0072061c05e892d134e046c4378906804b02c401289a481630f7c00a88c900bf165449686c1007200c416a86f500de004c02f401580620052012c0c5149d005601280b10e021c1413b820d0d0e00540f88980804b293c01280c5897e0362012c0b10e0a00940378a4f067a0e144d089a9122603144c884b5130103160b882a51412220c3d8892d0f920f1458789448163063c2b085b902062a34106804d1352063c5278deb0ac216e408184fd134e0e144d086c1111e1c0c18a83b51322036409d815d114a244c12f83c5128a26045f480c5101a203c3b587fd175e02c446e83b90375097e48985b90ac224b4179888300de2a74165832f15e6110c2c6418f89fa00c410689a7134a15641c289a11352013416b83bb067a0b7c496825f1baa1f144b78d11031d0b7e16b8991135208344d386c10ba60f7c36a80f50ffe2fa44c042d7841a01344d489a70ab20e144d0813912de375411c892c841b0e1410642d5854a0d3c0a9420d91b60832168c86d0f62322a167c8c3153627d2166c44119b203c207cc4c705de03e20a8c7e90185052e0ad88330c4101f64de80311d1e01f40a840f39a9614c2051c00f006203cc0a580a3009104d625984a6804f04d425a8026849b093442542c992222d444b641d9936a25c43358915125e00fc0ec42c38742038a04bc0971285028e051814a858301b43d08288856b073c1c640df8b7a037a158c945178a256a149c09901ad0406762810105050a4632786d2851b05bc0b58a49018509d60f089ae84df269441c896e84cb0ca455f420d91be174c106425f947227c45d040758bb20bb41b140438086251201bc86d0d6e209200dc075006e006a0b9c03700ea05ca0fcc075006e07e2129c03700ea0b02125c03700ea0b0a035c03700ea01aa0fac03703e903a601b80e8848f00dc03a8350819f01d401b80ce811701d401b808a811300dc0444231806e01d411841fd806e07f2122c075078d06ee03a80370375090e03a8b32847b01d43b0422b80ea00dc6804227806e01d4330422580ea2162110c03711e1081e03a88e0840701d401b8c40800f01d400341ff80ea1c9a0f6c0750e41079e03a872483ab01d438f41d380ea00dc4ee41b980ea00dc3a941b3806e01d43a7418580ea00dc396417580ea00dc3a4406d80ea00dc036416d806e1caa0adc0370e99048601b8746818700dc3a240c180ea1c7204bc1e11211020e2e485690181020601b80750f720a944f288c3069e27d41aa835708a631040368099012e1e6c3738a6b060608ac2f7407f85fa0c0c0908ccc80fb0f0426280bf040501d645e84e7118901ce1ad831317ee22bc0884069936a0be44974067872a251a032c07502b500e64d48031135500b62e385690cea16b403980c2803b00dc00e802d13f900de032803703da00e44814037806e23940f689030b8e019c0e988ef11f207fc01b88e503da240c04d800f11c60784479406783fe00dc47281ed1206020403f82ed05e2239c4718349053a0dbc3e487b11bce23cc00788ee80a717540d882cd0d7a2bb41e04037806e07b44814037806e014a032c4e711e9014e12388f4807305d447a4037806e00e4103890280a30e0c09b404f830a06e201cc1d502da239c110890300a201a40298067009e019401b847f03b6020403e8083036600e448082250ac216ec47686c510b62ebc54a87e303ce06f41f7850907660e442c8860f0d36190475241b38366240401cc05100d2014c033804f00ca33b4148819b007106ce028806900a6019c0278065006e11fc0d9822580d2019c0328053009e01441488c5915aa22c20d9c5610365088601b8207805623d20b6c1ed120600dc0188013120223ac10388470e6e05b2103c68d009a33720f6c6c710be1cdc434834903fd07560c880388367020404180390d8a064442d858d175e29c201cc6c514b232c201bc03911fa15a40d9862b0b16075401b82211b9901e632a83af006e18ac2c58b6500f2212c21a41d583b606cc01c88fd017a03b42b4862b0caa0584432800b0c0e198c18040bd81da1c2c05e816109ce028408440bd8ad218ac2c58655002624f405e403983da240c01c8901010201fc103801311d607541b7834303fd07560d98569010201f43e487cb0f1e2ebc0ea42078366) (ReplayFast.packedGroup 6 0xe2c4d0888f00b204840e9814d02d62c5c34a853a80b30d6c03d860f0c32268c2b18f2e8083183c00989ab071626844d6888f0d8e216c429885d175e1f8c4f8881100820c6c1938b4b135211e429f836706d233dc0b98db108622d1a020c01313560e2c4d086c710be1cdc42e881110b61f8c54a8baf134e26b40a2811900b211cc2188dfb178214dc1f883e902d60ef4227850d1006201c3e98743030a01046bb827d06d6078c131819b17b218720a2c01313560e2c4d086c710be1cdc42e881104ca05bc19e81451aaa26a20a2c6651b1904fe4d481318cca1c3409887028233004c4d5838b13421b1c42a8ac1134e00f44ad89ad111e2604120870d13520ddc23c86c710be1cdc42e881110b628445d7815b024220cc08c862104622884563411197ee038c189831102220874600413d88f21b0c421885d06d2204a091cec512b5047e08f88b91289047e2b8803d1c26256a085c70d1519039e25889a2819b05a406680ea81af054420c40c1832a2d22059c557054e0b82048c0c10b3e16740bc8b1d044100f619f831d002626ac00a885f0e6e0db414f885515820aec091803d142e0dac1168b0d0f72223c17e8b2902f604f404882510f32042c3ba87770efe05b40ba81a108da063203bc31d053e1f243e387a70f720aec17e8b2904ba0524048811f016500f64d4831d053e0bec03b833f002a2154429885f007a011c56089f10e6e2c3415d866b1bc608b41b58d7703ba023c07380d680ef004c4d586c512f6217a01ec95b10aa217c39b885313e22b0418e801313560a7c346803d09fa04fc5df8077134a268419f8047023623a427f822d05820daa09fc95b053e0c7442a8ac10576217c39b885314ca1ee44d681590a160dac1b68b2902460894048872280ef256c38b84fd10a627c45df8077134a269c6f18559092a1f4201ec95b10aa0a7c18e8ac105762c3442f873710a627c4532888f028a230c4d089ad0e2e01dc4d3803d0cd6378c5878b3102f2034c091813f03fe1de20a2c95b028a004c4d584910d8a256c18e829f0d1a2154429885f158227c439b8b0d0576307c19f866b1bc608b41b58c6703ba35dc04780d781ae0a243cf8766828b004c4d5831d056e0cfc152868d111e2644363834110aa214c42f8ac113e21fe439b8b0d057619ac116836b032211bc0de817903ba35dc13d892d0512022c147879d0b2a090c137414396ce20ec2134141874e17c4425413985860602081c5b7020504c61ad835904d619c43128a1d08be182418286e88237072c1a282e0808f217c39b885313e20d1c023836c82331a440fc836b02820dc2084c85314ca0d2454f88a310b628446f4810911d207040dc86b705521d9416d849901ad04260e38a78820f11cc29a81f506d903d642e881110a629940a140d990a627c453288551c2a06fc04040c9846e08cc3f540c583ce1fb2008c83b002102e60b7822a8167042c3b981d2816304c404340ad8b72046a014c38509c600a2052c64114f60132051c65303862c92044c27917a62de42e2854280eb0c1c4fa405f9d323d8a00cc01907aa3ab2027c79703a500e628088c90016004a00bc9710b4226c200acc890027260401c89a7006226a400a89a3002e24b40148385134201346918945002601bc30882870d32211c39b883f16da3c3419f89a51a220c644894039806226a400b892d050e00a43858015134626040ab8241047e2514037831b1a1100a63608039009e017c01489a1002a268c30880b9134d013e027801711921a340c9806f005226844968147020e013202fc31b009e01bc01489a11192005c496801513461b040ac80391a1a23543e489a70f4e041c4428944809f00a44d088c90d8200e4059804e80531b04014803880ab19440e9404f802e24b400a89a30fea269a014c017119224b4014801513460d2446a89a70ad20a1c3468981109618cc02a8d1106d6244c18d8319032609a410d8d9103120a5c027824c80ab0d243e487c50f62299453486f113221904167826900dd014e6108c71162d005e00a89a31302014c4a280550c4626744b78913006226a402f85c7134a01d44d08385002e23244c8864b17520d245094075930201544ce89130c4625bc02f85c7134a00c44d48053002a268c044899104b201d446440898b8e267431184b5059a068a03ac9a91786205439b880d16da00544d18ba90c8201344f6823f067a35ca02fc98100aa188c4b78015134600c44d4899d1226014c4a281db111e0e6c36a89910982268407a81e117860a74464880d10361dac3d887fd011227246fe8b1d152e380c4d280ad067a363c04589a70c22155a02ac031130200544d189a90e2a003c38589a1132223240f0891305e2026c02a825913490156360896f17d22b22029c981001e014c4c082ed132201542ec80750e220b944d082ad1225015602987151352014c4c089bd12de268423c80130e1601bc4648c0d03d5014e4c089bd12de0bb400a89a31512055436c82c71322269426089a90aa226840ab89a7009a18444f3402598ae202200ac015004a079201bc1bd0c820152014c9a50c9624b41a481c702a600dc3784025802a1c544d080250026056402f899115ae21b45b680a30ba60bb40d880290802014a014c5d3036219544d382ed132200c43608039002a25bc58189a500520f32051c015004a))) (q (q (ReplayFast.packedGroup 6 0x26b400189450d8a217455c800705360a9c15282a912b6006419e82d9003a2b64425401d8716268405580bf1b06244a00cc9450662004c4d586c510be1cdc42e8ab910aa20641c589a1111e00645a48579032208cc5a08b85015602fc0ed8913033e05c4077877b0f0207543a0839300890066198801313563a7c4d486c510be1cdc42d8a11175e0e2c4d0888f0c36184402889a7134a212c039802f0436122c04f8c01035a111c035892c800f004c4d589ad0006251474f89a90d8a214c4f8838b1342223c00c8611134e047c003895b055601444d2884b0436309c04f833d035a099a003c6c510aa1b9c42f873710ba204442989f10f72206419f866b1bc60264003857d034e00741b786950a7d007630c861b02de0a34074830302fa0752003c6c510a627c46f18099019619ac19f885f0e6e217440888550f7206440bc804106e6075400380e9003a05bc3ee4041878202ec1698caf0151001e003874a803b0264243824301aa12540f680e903a611c40534019802626ac4d68003128a3a7c4d486c510aa1b9c42f873710ba204442989f110b62ebc40c838b1342223c6ab8b490af206440d3801912b60cfc6f18233016602640ea80070ef61f543a5819f092a3aac21683988033004c4d58e9f13521b1442e8ab910b628445d7838b13420aac5a080ab017e244c0b880cd139203ac04c86bf0eaa06d40e982af1349000e4d68013135600f44ad8003134a0a7400c807b13521b144c08853003a21240208051018100764d6803d12b6153c2a98117003a269a020c01313560e2c4d0803d12b60a7403d89a90d8a214c4f8885b175e215440c888f13021ad40288d570af2069c02089a7008e15b42b5808d000e079c3a58b1d032e06e2023c9a7002626ac4d486c510aa206435a857907220e2c4d08d4d125a2174408888f053a260401e895b0d7e038c27b805912de210c23c8397027a065c29f8047017101662e48142808300f4020895a80a318444d380418ad219d400ec2691095006600c89a30c7a046200cc01d000626944d189ad008200644c080611095006600989ab0716268401e895b00b226a400a885b175e0adc047805110aa2b0419a86e9003206ac0a0896f1b9a04f409c40198dd2369c09783590df60c5c00c80e2808300f409189a2803b000c4d289a3135a00f44ad805913520adc307808f134e18543098123056e0e2c4d0803d12b6023c4d380591352005442e881110b62a545d7885515821584028804100ba0064127808504fe1ccc46b8e9909fa24b44b781bd0f222c145b1816b02de191c00e401980323ab202ec03d026e256a00cc019070609ac6e6818106b60c6c6a587088083005442d8baf007a256c320867f0d0209ac1ad828300822602028c059135215841c5809104460144030805d0666190433f86e904d61bec0d5804102010246042827f11a609b2028c5611d5a088c11d80510b21023e2b08675034a3644303821f1d5a1174725875b01be2dda02cc561177e040c08540418ac20e2c4d08141074225bc2c58b050b7a24b2001c01313560e2c4d089ad111e0104001805913521b1432186150c22184c42d8853175e28444f88b5d053a3a0c1bf81d71e1a2ff40478099012a2c6c51e834706520d94103869c811f07543bd80c303420ca453a4059807a01ec4ad4003853a004c4d5838b134200f44ad888f00f626a43628e830c86384402c885510b611dc2388003012a20bc5d78a3d119604a419480d680f7260438681f280b3156436286431c22215442d847708e220bc50888cb0be62d744fd837d083205f40624041802626ac1c589a1007a256c4d6888f134e010409889a90d8a215442d885310ba217c5608baf13e2204439b829100b20cf41ac835b04ca3004223829d163636c411680cb039201ec04886e703fa26442a580e301ce1b9c40c8579034e023a048c55b0b2e075434b8477018501ee36288530132034442482070b2e34aa02cc9ad134e010402c807a811f15442bd81950af2094c0ea800703a61d2c0618503085901ee03d8981007a256c12086e10ed2086c425407b8716004c4d589a1007a256c09889a90d8a216c5d782911422223c320867b00f61a5c34c8111027601cc23b847104560dcc0e9829b065228f40578bfd03d901661c589ad002626ac4d0803d12b6269c09889a900821b1442d8baf0522284442a881906360cd421480590c8201ec5b08b3d0d2e1a6409d8471050a074c3be87d714ea0a745fe81a10aa215e40d3839880b326b437287028083269c01e895b135a01044b7813f002626ac1c589a1007a256c362885310be27c439b805901220cf41ac835b17c209941b5836d18020a040b58447053a2c6c0e98a3d011e316a048c059134e024401e895b06660462048c01313561b14307803d12b604843078013135600f44ad86e910a61fe44f8885b14222154560888f0c821be433d807b022201cc14d8a3d057208d408d81351322033c0488489011e2d4c162849e826b0f2409a898080b3004c4d5838b13421b1442e881110a627c442d8baf0c1e269c01e895b111e0c6c193832900b20514320807b027601cc14d811b040e1a741b4853e828b0c6c01e895b02431da410d81199096260202cc329064e004c4d586c510be1cdc42e881110a627c44d3803d12b60cf414e8b1b02360d641ad8c01088e) (ReplayFast.packedGroup 6 0x6f432081d30b5e1dcc3cb85c500fe25b410887de8037002c4bf80230e162324018800b002e0c8c4de801b09ce302200dc0171336007c03780250591002e00080170072002c464801f00de00a446188711022004c00d88ff035e3bb200dc00b1192005c01c801f00de230c43687b10922004c00f830f00dd005e00c8029003e01bc00b80e50036264c0f487b110da23244618cbb1819006e00d8047002e0394179803d003e01bc1528029025a011c4978031136a005c0228027009206f402c89e510da21bc3d882e3019628ec4b880ad00a101664da8641009a15a45d88050809300a40238017006226d400f806f054a011409680e5164a01342b4811303b101164d88e6d0209009e014801f025a00c44da801701ca011c024892f00de02240ec81bd007e26cc46a8027135d00fe25a856903de0a6200dc02900be00a400d89af0032232401f8993003e01bc1a18047125e224c346828711aa26cc0228c35153e290c5dc81d3036615a402c87c9107e2e640928245128e03a45ee847512e2171409586be80b300fc014801f1326005c07281fa808b00a400f803f1326005c0728058803700644648029007e264c00f806f0686005c023892f112615d402289b1006226d45c18bb9050e21b4437887316da2ebc39b8b610d3a0dbc0928237085e05a40a585590cba006a022c029008a2cac4da404599c216e400c88c9005200fc00f806f0686011c4978017008a02f44b8809d05b900fe014805d007e33e44c1403f8052011c497801700ba2be44b8803f0032232400f806f00622e0c4f2886d0f1e01a202ec01f00de00a400c88c90686005c023892f112626bc02e89b102c600c44da8b83050e2794436886f10e62db45d7873715be2d8434e836f024a03a422481690365017601489af003e01bc00c88c90686011c497805d0a1e251c18e819b1d1a0a1c02fc0311369017601489af003e01bc00c88c90686011c497801701ca2cac13989b503b223540de89b300a212d400381ef0611014649789af003e01bc1a18050808f00a4023800f1305011e01880470052264c00b80e5003e04b40f487b110da00645dc88c8808f0064023405983f621b2023c021006200a44c988c9003e01bc2e3801701ca15a4023808306be07a407087b110da279446180010c82029427e85af0796073c7bc81650266021a023c17f0ad200a44c988c90b8e005c072801f00de0ad40f487b110da279435f85690062007c32080a5002221da00bc029122a011c00b809b1305005e01480591326245402386b112e200c400f806f136200641de88c906862e0c5dc883110da26cc5b680170ba6289c3944059808e00a448a83a3001e082202bc01f03ed014646a89b3009f043400040478052260c0148915008e02dc07c88ff00f9011e014892f0062066400f806f128e011c62689b0808f007c0148915098e04b4014892f0062066400f806f008e26bc2dc8e010239011e0148947003e01bc18e850f050e24da022c4c301410106027820e807b00644644007896a001c24783ad070603c2010c02b0001007e009828a8033002c0004015818e0002009c4e70001001e25a8254800b007c01082be800715c47044001800600644a2801510a627c47058003002a214c53288a3000e269401e838b1342000c00c8945002a214c5328c211bd22b940e988550a02004c00080050eaa0a82009c38b1342000c28080131356001c4d2803d0aa200644a2801510a629946108de915ca074c0d9885f0e6e27c442d8a1110aa2b0440c888f0082011413286f10186166c414829d16360b6c04c8202808b0d2400140418aa239dc064819d05461bb453081ed06ea2b7201ec003002a214c5328aa907162684001803d0a0200644a2801510a629946108007134a37a457281b90eca06cc3ce877b10be1cdc4f8885515821bb4325829d1c162c6c503822d03920a240d0836f057a05c40ef403d802a214c53288a30005001e00183490026000c1c589a10032251400a885314ca1bcc27e8ad713222a7c42f873704ca308442e881113e22154560888f053a354c58d822d0366032c0618007122605c4175838b13422f4c68a896e800f000c00c8945002a214c4f88e0b037a21541c589a1053a2c6c5328ad713221bc43208a9f1842001c4ad80e50406026437389810a9e12dc02f4019802626ac4f4800314ca0d241c589a10006308400c8913000e1bcc3788a9f071626840b8801313560adc363885d10be2ae4408873706de0db412b824b045e1e743df87f10656015c093853f0d262bc423d4019800e256c15582b700061bac00989ab071626840728331130203fc00c8b85036e24b436282b1031201944298ec91d7629940798c211146042460689a5096e3dd407b84aa805f024c65f4007800e260200eca9f054a02040008202800f004c4d5838b134200f44a2800306861bac363885301ea29944618ad7153e303400389a3003a244c57f80d912590076375838b1342214c53288c3181a13f44f2885f0e6e21744088343111e05c4687836f0a7e0c7c19082570496074c06181071052337a003c03d01fa2512001c0071346000c4a280fd1301001e0038980803302fc7894007802626ac4d68003128a001c2a785510aa626944d386bf02ae05dc36383c112b6214c19f89f1171e06f470e83890dc20692003c0131356)) (q (ReplayFast.packedGroup 6 0x263c004868d0046004c0008007000a0024363885314ca0d2431286f10c82000c016802500c600d419a821b0075000601180010d8e214c4f88a6510aa1ee400480050c4a17ac34685950cc615a4303820b001a057c7188aa9001e30841308226801f25745398946801b001400486250cc615a401680348003008c00980090d1a0004002800d000f260c4c3801706922154429885f14ca27c439b89570d46230c7b68ab705ee0d4c229801d0366001a006c625002a0cc414a802d004a00ca000c009000a189401186630ad2008469f801f0c0e006c1e08d35005a00040158031006a086411d821506be0b4c13580b51f0a02c40b24005800a002a003c1710f3a00fa002c00500262622002c0070012004c4c7800506921adc77386c7006e214a002c013131e008c4c1800700120d24363885314ca3d444518c2114d21bc454f85b709fa25fc320865b02ea3734138876707820012003c00b0026263c5b480070026157442b40078026261442b800d0022141c282850109fa008c00986ed000e26242a9865b02ea1d9c362800590a627c442a89410452032c14e80050dce039414940078046004c00380130046255c362885510a629944f889f5003a032c0728004801b0044280801312fd002600588c910ae004c4648ccf001e008c00680130ad20044013800901da16ec2de86c5023a216c5d780290c8201141028964805318ac303860510ca10d4669402794ae23245548013130a066400980231192004401386530ca21904443859506921b1c42a885b10a6217442f8819175e2a544f888110e6e00e44b58ba305ea06cc0178691016600a201cc00f0ad2232400983d100822ba44fc81bd12ae05dc01e40298ca6194423c8eab16760bd4142803900da1df43c4857f039a353a013ca6912fd004601180131305003e00588c90d4a004c00788c9106a00a2007c023001a003c02182fb004600344648013004e011c0084027802618fc0248331055611140318b7d1eea1afc013856b0169012617d88c9002300444c5404786621ba2022c00f008700b4548403794ca27c4554803705c101061e88cc4807f0dbc6fc836c807b24a47e58d42802300444c440318c6200c2014ca570d45004643189851282154c3628b4910aa216c429819d032a20bc5d78a6516b2241c322844b029e0042013c3b70eda2c5200ac015004e0d82008c01114550056014801f0c4e005200fc01f0ade181201dc6bd0ade005418b40398ca60152010c5690cee0082018c0310c0900d630284e50063006c031402180421812008c25b0081003e37480250669001e1558f750d7e00b4012856b00c600540088007016a0acc00780048017004c005402f824a03a459d400189ae0002016c4ed000100ae26d80008053043c0004027822a0002012c4eb0001008e27180008043107c000401f8842000200dc41b0001005e363800a8023018455a400f864a0002002c00505d50036002871a801700144c64007865a084c14a4005807a008400f806f063a0cfc005800f000e38c40188017005200143dd87c910da0bf46748bb915ae27941058911042e190402680a505e215a444680110c1900160078029000a1bac606800d03a100160078031001a266c0108007003e38c43d88d4f00de27d4065801b063a1e9c5f38195033a0cfc15d802f015600143f08017001600a4461818b10e628c41788737183e09945878d7703be081c0b386b10ec603ec4b6824700750036010801b003e01bc18e87a7067e1ec40038e31057600bc0028017001a2adc43588730e6e099411e84870aaa311a00dc01b002e00c4010801f00de0c7419f800b03b6003c0038e31005226544df8ec7112e09d455b807516e6245c436886b10e6035406987fd0f721cdc17e8d7702fa1ac44b9808b0c962e9a00dc01f00de006c01288c3004621b2012c00f0dd600a40e88c0c80470084003801f1c621ec46a781bd0f4e006c037831d067e002c00780291186062c43980230e6e361a00dc0170042007c037831d067e002c00780071c6200e455b886d10e62dcc3d38737037a0dac13d80230026006a011c5d3003e01bc17881c50401008601e8007001e00a40338031129e007c0058017012e233c3588871089a24fa007c00f004216541044021801e0c2c005801f00de00a400b80070042003c00c88c902be0e8c4a0896b00e2243c18e87cd02e21ce4518881107d601dc4f2400f801e002a010c019000e00a400f806f023a003c1048007003e23240af84bb1c62044c1e88569095a129c06584fd0056010a00dc9d712fd00361a18c72801700a400c8057000f001c0098208800f002c00680210b8e001c1918022800f002c00680210c8200c4026856919f600d400385c7003500863208031009a15a41388298801b007c00685b90ac201e40104007896a00c41398f75000e03741eb80ba8037008c005400d8016006c00683a30047013c010400d8042002c01882730096007c037856900460bb42e3802d02fe1afc4648e93078227940de83d7001a21b43d882e9019629f400040238016013c00dc00b0062003c25a832304e6008401f85690d7e03742d4805a801700f4005801b1256008c488832312fd008e00b80311336007c03783430492028c14380530dd634443e487c70f8a00043c787b10f72299401580db13ea27944838a9f0ad2) (ReplayFast.packedGroup 0 0xc800b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115874 : (runProg 6 (evenMask 217) (s2115874,get4 s2115874 0) p2115874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h42 h44 h45 h52 h58 h59 h61 h62 h64 h91 h105 h110 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115874 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,Z1837,Z2742⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3912,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1172 32),Z2060,Z2850⟩,⟨⟨Z577,Z4007,Z577,Z577⟩,(R Z1453 u61 61),Z2388,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),(R (R Z4114 u42 42) u45 45),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1661,Z2570,Z3495⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3784,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1051 u69 69),Z1895,(R Z2778 u62 62)⟩,⟨⟨(R u65 Z402 65),Z3930,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1225 57),(R (R Z2195 u44 44) u59 59),Z2886⟩,⟨⟨(R u6 Z641 6),Z4031,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1484 32),Z2421,Z3319⟩,⟨⟨Z868,(R Z4132 u45 45),Z868,Z868⟩,Z1727,(R (R Z2618 u52 52) u59 59),Z3550⟩⟩,⟨⟨⟨Z162,Z3829,Z162,Z162⟩,(R u70 Z1095 70),(R u110 (R u70 Z1949 70) 110),Z2806⟩,⟨⟨Z466,Z3959,Z466,Z466⟩,Z1296,Z2261,Z3052⟩,⟨⟨(R u7 Z694 7),(R Z4052 u42 42),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1537 32),(R u110 Z2465 110),Z3357⟩,⟨⟨Z902,Z4150,Z902,Z902⟩,Z1760,Z2679,Z3602⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3866,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),(R u71 Z2000 71),Z2829⟩,⟨⟨(R Z524 u91 91),Z3978,(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u110 Z2356 110),(R u126 (R u110 Z3198 110) 126)⟩,⟨⟨(R u71 Z730 71),Z4084,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1583 u91 91) u96 96),(R u121 Z2516 121),Z3417⟩,⟨Z963,Z1798,Z2695,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,Z1845,(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3918 u42 42),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1186,(R u57 Z2080 57),Z2856⟩,⟨⟨Z583,Z4016,Z583,Z583⟩,Z1465,Z2399,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),(R Z4118 u42 42),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1679 65),Z2583,Z3505⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3791,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1063 6),Z1905,Z2783⟩,⟨⟨(R Z417 u105 105),Z3934,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 (R u27 Z1232 27) 57),(R Z2218 u105 105),Z2903⟩,⟨⟨(R u70 Z661 70),(R Z4037 u42 42),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1493 32),Z2427,Z3325⟩,⟨⟨Z878,(R Z4136 u45 45),Z878,Z878⟩,Z1736,Z2630,Z3568⟩⟩,⟨⟨⟨Z188,Z3833,Z188,Z188⟩,(R u70 Z1102 70),(R u7 Z1965 7),Z2810⟩,⟨⟨Z473,Z3963,Z473,Z473⟩,Z1301,Z2266,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z701 7),Z4056,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 (R u27 Z1541 27) 32),(R u110 Z2477 110),Z3375⟩,⟨⟨(R u27 Z913 27),Z4155,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1774,Z2683,Z3616⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3881,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1144 71),Z2005,Z2836⟩,⟨⟨Z529,Z3984,Z529,Z529⟩,(R (R u27 Z1348 27) u59 59),(R u110 Z2362 110),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u32 Z745 32),Z4089,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1601 32),(R u121 Z2525 121),Z3432⟩,⟨(R (R Z977 u28 28) u52 52),(R (R Z1820 u44 44) u52 52),Z2699,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1027 u5 5),Z1849,Z2754⟩,⟨⟨(R u1 Z373 1),(R Z3922 u45 45),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1202,Z2170,Z2863⟩,⟨⟨Z618,Z4022,Z618,Z618⟩,(R Z1476 u125 125),Z2410,Z3295⟩,⟨⟨Z845,(R Z4123 u45 45),Z845,Z845⟩,Z1693,(R Z2592 u122 122),Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3811,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1073 6),(R u6 Z1924 6),(R u126 Z2787 126)⟩,⟨⟨Z433,Z3945,Z433,Z433⟩,(R u121 Z1260 121),Z2250,Z2910⟩,⟨⟨(R u70 Z670 70),Z4041,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u126 Z1514 126),Z2432,Z3333⟩,⟨⟨Z886,Z4141,Z886,Z886⟩,Z1745,(R Z2644 u123 123),Z3575⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3854,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1113 7),(R u7 Z1977 7),Z2814⟩,⟨⟨(R u27 Z486 27),Z3968,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1319 u122 122),Z2271,Z3097⟩,⟨⟨(R u71 Z714 71),Z4060,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1549,(R u57 Z2490 57),Z3384⟩,⟨⟨Z931,Z4161,Z931,Z931⟩,Z1780,Z2687,Z3620⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3885,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1152 71),Z2019,Z2840⟩,⟨⟨Z559,(R Z3994 u42 42),Z559,Z559⟩,Z1421,(R u126 (R u110 Z2367 110) 126),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u32 Z758 32),Z4105,(R u32 Z758 32),(R u32 Z758 32)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u121 Z2532 121),Z3441⟩,⟨Z985,(R (R Z1825 u44 44) u52 52),(R Z2721 u61 61),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1037,(R (R Z1874 u5 5) u45 45),Z2765⟩,⟨⟨(R u1 Z383 1),Z3926,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1215 u96 96),Z2188,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4026,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1480 u125 125),Z2414,Z3307⟩,⟨⟨Z858,Z4127,Z858,Z858⟩,(R Z1715 u42 42),Z2610,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),(R u70 Z1941 70),(R u126 Z2794 126)⟩,⟨⟨Z453,Z3952,Z453,Z453⟩,(R (R Z1291 u28 28) u58 58),Z2255,(R u57 Z2928 57)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4045,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u126 Z1526 126),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3341⟩,⟨⟨Z895,Z4146,Z895,Z895⟩,Z1751,Z2675,Z3591⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3861,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1122 7),(R u71 Z1993 71),Z2819⟩,⟨⟨Z504,Z3972,Z504,Z504⟩,(R u27 Z1334 27),(R u110 Z2306 110),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4080,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1575,(R u57 Z2499 57),Z3390⟩,⟨(R Z950 u91 91),Z1789,Z2691,Z3641⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3905,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,Z2028,Z2845⟩,⟨⟨Z567,Z3999,Z567,Z567⟩,(R (R Z1426 u91 91) u96 96),(R u126 (R u110 Z2374 110) 126),Z3245⟩,⟨⟨(R u1 Z795 1),Z4109,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1649 1),(R (R Z2562 u52 52) u58 58),Z3472⟩,⟨Z994,Z1833,(R Z2726 u61 61),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1000,Z1839,Z2745⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3915,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1176,Z2061,Z2853⟩,⟨⟨Z578,Z4009,Z578,Z578⟩,(R Z1454 u61 61),Z2389,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),(R Z4115 u42 42),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1670 65),Z2571,Z3496⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3786,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1053 u69 69),(R Z1900 u69 69),Z2780⟩,⟨⟨(R u65 Z405 65),Z3931,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1226 57),Z2201,Z2890⟩,⟨⟨(R u6 Z644 6),Z4032,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,Z2422,Z3320⟩,⟨⟨Z872,(R Z4133 u45 45),Z872,Z872⟩,Z1730,(R (R Z2619 u52 52) u59 59),Z3563⟩⟩,⟨⟨⟨Z163,Z3830,Z163,Z163⟩,(R u70 Z1097 70),(R u70 Z1950 70),Z2807⟩,⟨⟨Z468,Z3960,Z468,Z468⟩,Z1297,Z2263,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4053,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1538 32),Z2466,Z3359⟩,⟨⟨(R u27 Z903 27),Z4152,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1763,Z2680,Z3613⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3868,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1130 7),(R u71 Z2002 71),Z2833⟩,⟨⟨(R Z526 u91 91),Z3979,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u126 (R u110 Z2358 110) 126),(R u126 Z3199 126)⟩,⟨⟨(R u71 Z732 71),Z4085,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1585 u91 91) u96 96),(R u121 Z2519 121),Z3424⟩,⟨(R (R Z973 u28 28) u52 52),Z1799,Z2696,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,Z1846,(R Z2751 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3919,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1190,(R (R Z2086 u42 42) u45 45),Z2857⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4018,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1466,Z2401,(R u126 Z3291 126)⟩,⟨⟨(R u65 Z832 65),(R Z4119 u42 42),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1682 65),(R Z2588 u122 122),Z3508⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3792,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1065 6),(R u6 Z1915 6),(R u126 Z2784 126)⟩,⟨⟨Z421,Z3937,Z421,Z421⟩,(R u121 Z1249 121),(R (R Z2219 u105 105) u123 123),Z2906⟩,⟨⟨(R u70 Z664 70),Z4038,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1506 u62 62),Z2429,Z3327⟩,⟨⟨Z880,(R Z4137 u45 45),Z880,Z880⟩,Z1741,Z2632,Z3570⟩⟩,⟨⟨⟨Z189,Z3835,Z189,Z189⟩,(R u70 Z1103 70),(R u7 Z1967 7),Z2811⟩,⟨⟨Z474,Z3964,Z474,Z474⟩,Z1306,Z2268,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4057,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1543 32),Z2480,Z3376⟩,⟨⟨(R u27 Z916 27),Z4157,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1775,Z2684,Z3617⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3882,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1146 71),Z2011,Z2837⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3987,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1415,(R u126 (R u110 Z2363 110) 126),Z3211⟩,⟨⟨(R u32 Z749 32),(R Z4102 u42 42),(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u121 Z2528 121),Z3434⟩,⟨Z979,(R Z1821 u44 44),Z2700,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,Z1850,Z2756⟩,⟨⟨(R u1 Z376 1),Z3923,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1210 u96 96),Z2181,Z2869⟩,⟨⟨Z619,(R Z4023 u45 45),Z619,Z619⟩,(R Z1477 u125 125),Z2411,(R u126 Z3301 126)⟩,⟨⟨Z847,Z4124,Z847,Z847⟩,Z1696,(R Z2593 u122 122),Z3514⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3816,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),(R u70 Z1935 70),(R u126 Z2788 126)⟩,⟨⟨(R Z443 u42 42),Z3946,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u121 Z1261 121),Z2251,Z2911⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4042,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u126 Z1516 126),Z2433,Z3335⟩,⟨⟨Z889,Z4142,Z889,Z889⟩,Z1746,(R Z2645 u123 123),Z3577⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3858,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1116 7),(R u7 Z1978 7),Z2815⟩,⟨⟨(R u27 Z490 27),Z3969,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1320 u122 122),Z2272,Z3098⟩,⟨⟨(R u71 Z717 71),Z4062,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1550,(R u57 Z2493 57),Z3385⟩,⟨⟨Z937,Z4162,Z937,Z937⟩,Z1783,Z2688,Z3623⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3886,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),Z2022,Z2841⟩,⟨⟨Z561,Z3995,Z561,Z561⟩,(R (R Z1422 u91 91) u96 96),(R u126 (R u110 Z2369 110) 126),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z761,Z4106,Z761,Z761⟩,Z1640,Z2537,Z3443⟩,⟨Z988,Z1827,(R Z2722 u61 61),Z3699⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1039,Z1886,Z2766⟩,⟨⟨(R u1 Z386 1),Z3927,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1216,(R (R Z2191 u44 44) u59 59),(R Z2882 u52 52)⟩,⟨⟨(R Z628 u69 69),Z4027,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1481,Z2415,(R Z3315 u96 96)⟩,⟨⟨Z860,Z4128,Z860,Z860⟩,(R Z1718 u42 42),Z2613,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),(R u70 Z1944 70),(R u126 Z2796 126)⟩,⟨⟨Z457,Z3956,Z457,Z457⟩,(R (R Z1292 u28 28) u58 58),Z2257,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z686,Z4047,Z686,Z686⟩,(R Z1528 u96 96),(R (R Z2459 u46 46) u64 64),Z3351⟩,⟨⟨Z896,Z4147,Z896,Z896⟩,Z1752,Z2676,Z3593⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3862,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1124 7),(R u71 Z1994 71),Z2821⟩,⟨⟨Z507,Z3973,Z507,Z507⟩,(R u27 Z1336 27),(R u110 Z2311 110),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),(R Z4081 u45 45),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1576,(R u57 Z2502 57),Z3412⟩,⟨Z951,Z1794,Z2692,Z3642⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3906,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1163,Z2034,Z2846⟩,⟨⟨Z574,Z4000,Z574,Z574⟩,Z1428,(R u110 Z2377 110),Z3246⟩,⟨⟨(R u1 Z798 1),Z4110,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1650 1),(R (R Z2563 u52 52) u58 58),Z3488⟩,⟨Z995,Z1834,Z2729,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1001,Z1841,(R Z2747 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3916,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1178 32),Z2063,Z2854⟩,⟨⟨Z579,Z4013,Z579,Z579⟩,Z1456,Z2390,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z826 65),(R Z4116 u42 42),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1673 65),Z2574,Z3498⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3787,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1056 u69 69),(R Z1901 u69 69),(R u126 Z2781 126)⟩,⟨⟨(R u65 Z408 65),Z3932,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 (R u27 Z1229 27) 57),Z2214,Z2896⟩,⟨⟨(R u6 Z647 6),Z4034,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,Z2424,Z3321⟩,⟨⟨Z875,(R Z4134 u45 45),Z875,Z875⟩,Z1731,Z2623,Z3564⟩⟩,⟨⟨⟨Z164,Z3831,Z164,Z164⟩,(R u70 Z1099 70),(R u110 (R u70 Z1951 70) 110),Z2808⟩,⟨⟨Z469,(R Z3961 u45 45),Z469,Z469⟩,Z1298,Z2264,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z697 7),(R Z4054 u45 45),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 (R u27 Z1539 27) 32),Z2469,Z3372⟩,⟨⟨Z905,Z4153,Z905,Z905⟩,Z1768,Z2681,Z3614⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3875,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1139 71),(R u71 Z2003 71),Z2834⟩,⟨⟨Z527,Z3981,Z527,Z527⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u110 Z2360 110),(R u126 (R u110 Z3200 110) 126)⟩,⟨⟨Z735,Z4086,Z735,Z735⟩,(R u32 Z1589 32),(R u121 Z2522 121),Z3425⟩,⟨(R (R Z975 u28 28) u52 52),Z1800,Z2697,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,Z1847,(R Z2752 u125 125)⟩,⟨⟨Z368,Z3920,Z368,Z368⟩,Z1193,(R u110 Z2161 110),Z2859⟩,⟨⟨Z610,Z4020,Z610,Z610⟩,Z1468,(R Z2408 u45 45),(R u126 Z3292 126)⟩,⟨⟨(R u65 Z834 65),(R Z4120 u42 42),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1685 65),(R Z2589 u122 122),Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),(R u6 Z1918 6),Z2785⟩,⟨⟨Z424,Z3938,Z424,Z424⟩,(R u121 Z1251 121),(R (R Z2220 u105 105) u123 123),Z2907⟩,⟨⟨(R u70 Z667 70),(R Z4039 u45 45),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1512,Z2430,Z3328⟩,⟨⟨Z882,(R Z4139 u45 45),Z882,Z882⟩,Z1742,(R Z2641 u123 123),Z3572⟩⟩,⟨⟨⟨Z190,Z3837,Z190,Z190⟩,Z1105,(R u7 Z1971 7),Z2812⟩,⟨⟨(R u27 Z480 27),Z3965,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1317 u122 122),Z2269,Z3095⟩,⟨⟨(R u7 Z704 7),Z4058,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u27 Z1546 27),Z2486,Z3378⟩,⟨⟨Z921,Z4158,Z921,Z921⟩,Z1777,Z2685,Z3618⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3883,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1148 71),Z2014,Z2838⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3991,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1416,(R u126 (R u110 Z2365 110) 126),Z3231⟩,⟨⟨(R u32 Z751 32),Z4103,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u121 Z2529 121),Z3436⟩,⟨Z981,(R (R Z1823 u44 44) u52 52),Z2704,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,Z1851,Z2757⟩,⟨⟨(R u1 Z377 1),Z3924,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1213 u96 96),Z2183,Z2875⟩,⟨⟨Z622,Z4024,Z622,Z622⟩,(R Z1478 u125 125),Z2412,(R u126 Z3302 126)⟩,⟨⟨Z854,Z4125,Z854,Z854⟩,Z1699,Z2594,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3817,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1076 6),(R u70 Z1938 70),(R u126 Z2790 126)⟩,⟨⟨Z450,Z3947,Z450,Z450⟩,(R Z1263 u91 91),Z2252,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z676 70),Z4043,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u126 Z1517 126),Z2444,Z3337⟩,⟨⟨Z892,Z4143,Z892,Z892⟩,Z1748,(R Z2646 u123 123),Z3578⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3859,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1118 7),(R u71 Z1988 71),Z2817⟩,⟨⟨(R u27 Z493 27),Z3970,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1321 u122 122),Z2275,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z720 71),Z4078,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1552 27),(R u57 Z2496 57),Z3386⟩,⟨⟨(R Z945 u91 91),Z4164,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1784,Z2689,Z3632⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3903,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),Z2023,Z2843⟩,⟨⟨Z562,(R Z3997 u45 45),Z562,Z562⟩,(R (R Z1423 u91 91) u96 96),(R u126 (R u110 Z2371 110) 126),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z789 u96 96),Z4107,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u1 Z1644 1),Z2541,Z3445⟩,⟨Z991,Z1828,(R Z2724 u61 61),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3780,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1045,Z1889,(R Z2775 u62 62)⟩,⟨⟨(R u65 Z396 65),Z3928,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2193 u44 44) u59 59),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4028,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1482 32),Z2419,Z3317⟩,⟨⟨Z863,Z4129,Z863,Z863⟩,Z1721,(R (R Z2615 u52 52) u59 59),Z3545⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,(R u70 Z1091 70),(R u110 (R u70 Z1946 70) 110),(R u126 Z2797 126)⟩,⟨⟨Z459,(R Z3957 u42 42),Z459,Z459⟩,(R (R Z1293 u28 28) u58 58),Z2258,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z688 7),Z4049,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1534,(R (R Z2460 u44 44) u64 64),Z3352⟩,⟨⟨Z898,Z4148,Z898,Z898⟩,Z1754,Z2677,Z3596⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3863,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1126 7),(R u71 Z1997 71),Z2823⟩,⟨⟨Z513,Z3974,Z513,Z513⟩,(R u27 Z1339 27),Z2317,(R Z3103 u123 123)⟩,⟨⟨(R u71 Z727 71),Z4082,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1581 u91 91) u96 96),(R u57 Z2503 57),Z3413⟩,⟨Z952,Z1795,Z2693,Z3651⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3907,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1168 32),Z2045,Z2847⟩,⟨⟨Z575,Z4001,Z575,Z575⟩,(R Z1450 u61 61),Z2382,Z3247⟩,⟨⟨(R u1 Z804 1),Z4112,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1653 1),(R (R Z2565 u52 52) u58 58),Z3489⟩,⟨Z997,Z1835,Z2732,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,Z1843,(R Z2748 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3917 u42 42),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1181 32),(R u57 Z2078 57),Z2855⟩,⟨⟨Z580,Z4014,Z580,Z580⟩,Z1459,Z2392,(R Z3261 u125 125)⟩,⟨⟨(R u65 Z828 65),(R Z4117 u42 42),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1676 65),Z2579,Z3500⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3789,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1057,(R Z1902 u69 69),Z2782⟩,⟨⟨(R u65 Z411 65),Z3933,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2217 u105 105) u123 123),Z2902⟩,⟨⟨(R u6 Z650 6),Z4036,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1492 32),Z2425,Z3323⟩,⟨⟨Z876,(R Z4135 u45 45),Z876,Z876⟩,Z1733,Z2626,Z3566⟩⟩,⟨⟨⟨Z187,Z3832,Z187,Z187⟩,(R u70 Z1100 70),Z1958,Z2809⟩,⟨⟨Z472,(R Z3962 u45 45),Z472,Z472⟩,Z1300,Z2265,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4055,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 (R u27 Z1540 27) 32),(R u110 Z2472 110),Z3373⟩,⟨⟨(R u27 Z907 27),Z4154,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1769,Z2682,Z3615⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3880,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1142 71),(R u71 Z2004 71),Z2835⟩,⟨⟨Z528,Z3983,Z528,Z528⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u126 (R u110 Z2361 110) 126),(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨Z739,Z4087,Z739,Z739⟩,(R u32 Z1590 32),(R u121 Z2523 121),Z3427⟩,⟨(R (R Z976 u28 28) u52 52),Z1803,Z2698,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1025 u5 5),Z1848,Z2753⟩,⟨⟨(R u1 Z370 1),(R Z3921 u45 45),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1196,(R (R Z2167 u105 105) u122 122),Z2862⟩,⟨⟨Z616,(R Z4021 u42 42),Z616,Z616⟩,Z1471,Z2409,(R u126 Z3293 126)⟩,⟨⟨(R u65 Z835 65),(R Z4122 u42 42),(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1687 u105 105),(R Z2591 u122 122),Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1071 6),(R u6 Z1921 6),Z2786⟩,⟨⟨Z427,Z3944,Z427,Z427⟩,(R u121 Z1252 121),(R (R Z2222 u105 105) u123 123),Z2909⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4040,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1513,Z2431,Z3331⟩,⟨⟨Z884,Z4140,Z884,Z884⟩,Z1744,(R Z2642 u123 123),Z3574⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3841,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1110,(R u7 Z1976 7),Z2813⟩,⟨⟨(R u27 Z484 27),Z3966,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1318 u122 122),Z2270,Z3096⟩,⟨⟨(R u7 Z706 7),Z4059,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1547 27),Z2488,Z3382⟩,⟨⟨Z928,Z4159,Z928,Z928⟩,Z1778,Z2686,Z3619⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3884,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),Z2016,Z2839⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R Z3993 u42 42),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1417,(R u110 Z2366 110),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u32 Z755 32),(R Z4104 u45 45),(R u32 Z755 32),(R u32 Z755 32)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u121 Z2531 121),Z3437⟩,⟨Z982,(R (R Z1824 u44 44) u52 52),Z2713,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1035,Z1852,Z2760⟩,⟨⟨(R u1 Z379 1),Z3925,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1214 u96 96),Z2185,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z625,Z4025,Z625,Z625⟩,(R Z1479 u125 125),Z2413,(R u126 Z3304 126)⟩,⟨⟨Z856,Z4126,Z856,Z856⟩,Z1705,Z2607,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1077 6),(R u110 (R u70 Z1940 70) 110),(R u126 Z2793 126)⟩,⟨⟨Z451,Z3948,Z451,Z451⟩,Z1269,Z2253,(R u57 Z2927 57)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4044,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u126 Z1525 126),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3339⟩,⟨⟨Z894,Z4144,Z894,Z894⟩,Z1749,Z2674,Z3579⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3860,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1120 7),(R u71 Z1991 71),Z2818⟩,⟨⟨Z496,Z3971,Z496,Z496⟩,(R u27 Z1333 27),(R u110 Z2304 110),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),(R Z4079 u42 42),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u27 Z1553 27),(R u57 Z2497 57),Z3388⟩,⟨⟨(R Z948 u91 91),Z4166,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1786,Z2690,Z3633⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3904,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),Z2025,Z2844⟩,⟨⟨Z563,(R Z3998 u45 45),Z563,Z563⟩,(R (R Z1424 u91 91) u96 96),(R u126 (R u110 Z2372 110) 126),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z791 u96 96),Z4108,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u1 Z1647 1),Z2560,Z3446⟩,⟨Z992,Z1830,(R Z2725 u61 61),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3783,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1048,Z1892,(R Z2777 u62 62)⟩,⟨⟨(R u65 Z399 65),Z3929,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1223 57),(R (R Z2194 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4029,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1483 32),Z2420,Z3318⟩,⟨⟨Z866,Z4131,Z866,Z866⟩,Z1722,(R (R Z2616 u52 52) u59 59),Z3548⟩⟩,⟨⟨⟨Z161,Z3828,Z161,Z161⟩,(R u70 Z1093 70),(R u70 Z1947 70),Z2802⟩,⟨⟨Z463,(R Z3958 u42 42),Z463,Z463⟩,(R (R Z1295 u28 28) u58 58),Z2259,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4051,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 (R u27 Z1535 27) 32),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3353⟩,⟨⟨(R u27 Z900 27),Z4149,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1757,Z2678,Z3598⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3864,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),(R u71 Z1999 71),Z2824⟩,⟨⟨(R Z521 u91 91),Z3977,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R u27 Z1343 27) u28 28),(R (R Z2328 u105 105) u125 125),(R Z3104 u122 122)⟩,⟨⟨(R u71 Z729 71),Z4083,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1582 u91 91) u96 96),(R u57 Z2505 57),Z3415⟩,⟨Z957,Z1797,Z2694,Z3652⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3908,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1170,Z2059,Z2849⟩,⟨⟨Z576,Z4005,Z576,Z576⟩,(R Z1451 u61 61),Z2387,Z3257⟩,⟨⟨(R u1 Z806 1),(R Z4113 u42 42),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1655 1),(R (R Z2567 u52 52) u58 58),Z3491⟩,⟨Z998,Z1836,Z2738,Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115874 ok2115874)
