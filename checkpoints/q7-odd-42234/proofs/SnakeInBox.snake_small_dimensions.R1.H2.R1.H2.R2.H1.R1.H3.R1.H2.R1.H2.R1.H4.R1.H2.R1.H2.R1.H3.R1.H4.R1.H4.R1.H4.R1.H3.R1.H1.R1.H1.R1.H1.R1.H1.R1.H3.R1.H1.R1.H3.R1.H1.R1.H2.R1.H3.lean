import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2470376 : Store4 := (node (node (node (node (node (lf 286739) (lf 846777897163571348) (lf 1826911) (lf 3408249)) (node (lf 1220629) (lf 139100905971885) (lf 8121016393) (lf 11275477032)) (node (lf 6241394717) (lf 129207314800843) (lf 140754468700348) (lf 123157785346106)) (node (lf 127004935774371) (lf 123709622509721) (lf 3309863) (lf 127004935774371))) (node (node (lf 1122439) (lf 66524279119897) (lf 123710025195727) (lf 3473791)) (node (lf 954862087519248530) (lf 140200551866543) (lf 876621) (lf 15704342545)) (node (lf 2080595991) (lf 16040714439) (lf 140203706269886) (lf 119860995244116)) (node (lf 102816082665643) (lf 122610379350219) (lf 3359035) (lf 102816082665643))) (node (node (lf 112161730035856) (lf 103916399648923) (lf 9371954918371161129118) (lf 16912449541)) (node (lf 18143619768341) (lf 6644392003) (lf 1007715) (lf 126454038577176)) (node (lf 1318945) (lf 14430134467) (lf 3350935) (lf 128657491050586)) (node (lf 11879702695) (lf 68725718605901) (lf 3473749) (lf 11879702695))) (node (node (lf 270353) (lf 68723570860061) (lf 9445746397715736690848) (lf 14630469639)) (node (lf 10404224882845128286226) (lf 127007486173379) (lf 8389615723) (lf 139649252048936)) (node (lf 12013854883) (lf 1540282755446358038) (lf 3260687) (lf 138555109113976)) (node (lf 417827) (lf 121510733455517) (lf 3490145) (lf 417827)))) (node (node (node (lf 1335431) (lf 1396149973103820822) (lf 53332690034719) (lf 3187075)) (node (lf 46731190542357) (lf 4228341807) (lf 598057) (lf 12483436602)) (node (lf 12684861595) (lf 1679437) (lf 210015244730462) (lf 138550948364346)) (node (lf 1035923583015338118) (lf 136903762026649) (lf 3375413) (lf 1035923583015338118))) (node (node (lf 40134926082057) (lf 136901614280873) (lf 140202833862871) (lf 10200743941)) (node (lf 47830836387863) (lf 17248542905) (lf 1024077) (lf 16912449553)) (node (lf 6375596055) (lf 5839167571) (lf 141304358969569) (lf 136353669906516)) (node (lf 129205167055019) (lf 122610245066907) (lf 3277117) (lf 129205167055019))) (node (node (lf 9961593105864873607174) (lf 105015911211163) (lf 193520556818524) (lf 11274616839)) (node (lf 10330428900450345598984) (lf 13624729795) (lf 1666398938913718322) (lf 139648178307096)) (node (lf 10805829785) (lf 1744981) (lf 3547567) (lf 126458870415456)) (node (lf 16040452267) (lf 53332555767837) (lf 3408215) (lf 16040452267))) (node (node (lf 1712273) (lf 12685107381) (lf 7181459523) (lf 15436144742)) (node (lf 120407060603027) (lf 1035941177349128326) (lf 8523833435) (lf 117659824472116)) (node (lf 1417385) (lf 122610110881991) (lf 3277077) (lf 1417385)) (node (lf 12148170899) (lf 139103322218709) (lf 3309923) (lf 12148170899)))) (node (node (node (lf 1597603) (lf 3825639465) (lf 69825498701855) (lf 3416479)) (node (lf 86321931657363) (lf 69823216705567) (lf 13355992207350703931434) (lf 14228267092)) (node (lf 14832378013) (lf 14832738507) (lf 1720444884831944766) (lf 14630469704)) (node (lf 97318121824393) (lf 1117015867454554264) (lf 3506485) (lf 97318121824393))) (node (node (lf 92368641532038) (lf 16711622809) (lf 122610245099727) (lf 589829)) (node (lf 84023517438318590189256710) (lf 17248526497) (lf 131407411994799) (lf 92369177608216)) (node (lf 14966595743) (lf 6107619411) (lf 17249050873) (lf 123159664394326)) (node (lf 368683) (lf 990912328639266970) (lf 3375433) (lf 368683))) (node (node (lf 1302663) (lf 855787295844155546) (lf 193520556802080) (lf 12482723847)) (node (lf 6789122479188201341064) (lf 1745101) (lf 25233924152) (lf 116559507521576)) (node (lf 1335331) (lf 186922681647124) (lf 3195149) (lf 139653010145376)) (node (lf 8781505959783715651750) (lf 68725718556701) (lf 3539287) (lf 8781505959783715651750))) (node (node (lf 10134659219) (lf 103916399665325) (lf 131407143297191) (lf 16644104312)) (node (lf 120409073901723) (lf 58829979639883) (lf 8255135803) (lf 128654940913716)) (node (lf 1368103) (lf 999917878962176150) (lf 3424537) (lf 1368103)) (node (lf 1482805) (lf 139103053717709) (lf 3482023) (lf 1482805)))) (node (node (node (lf 73735) (lf 8120639529) (lf 69825364451359) (lf 3359103)) (node (lf 99516339658901) (lf 12819325087) (lf 130857655943338) (lf 14630920282)) (node (lf 1302559) (lf 13893198023) (lf 140754603065566) (lf 16643981384)) (node (lf 32438747488291) (lf 104576584825608357357961290) (lf 3424567) (lf 32438747488291))) (node (node (lf 1679505) (lf 94905178124558541550665754) (lf 140202699612319) (lf 15033171973)) (node (lf 711652314142883974) (lf 1153025970829394080) (lf 140203773452463) (lf 116558433779736)) (node (lf 12819095703) (lf 14698586323) (lf 3187075) (lf 138552827412566)) (node (lf 1433647) (lf 53332555817037) (lf 3342667) (lf 1433647))) (node (node (lf 1695903) (lf 33539064504365) (lf 141302345474265) (lf 14227767303)) (node (lf 1269787) (lf 47834058006599) (lf 140754200232120) (lf 126455112319016)) (node (lf 1368227) (lf 14832836821) (lf 3326221) (lf 139653412798566)) (node (lf 1466419) (lf 139103322218715) (lf 3318163) (lf 1466419))) (node (node (lf 14161207443) (lf 139100906021021) (lf 130857387475110) (lf 17046757502)) (node (lf 2214830107) (lf 129206375243971) (lf 141304224522429) (lf 12482838586)) (node (lf 3154436131) (lf 123709622509781) (lf 3277083) (lf 3154436131)) (node (lf 1387141674136125460) (lf 9298167940976811344028) (lf 3506547) (lf 1387141674136125460))))) (node (node (node (node (lf 548883) (lf 4228325399) (lf 53332690034775) (lf 3424633)) (node (lf 46730922074131) (lf 139100905971869) (lf 6912811049) (lf 12080021521)) (node (lf 6241361941) (lf 129207314768067) (lf 16980345020) (lf 126456320278586)) (node (lf 127005338443943) (lf 136903762043033) (lf 3162411) (lf 127005338443943))) (node (node (lf 1237127) (lf 12416622745) (lf 140202833862875) (lf 3506559)) (node (lf 954862087519273109) (lf 140200551866527) (lf 876589) (lf 15704662122)) (node (lf 4228112411) (lf 16040845519) (lf 141304359002361) (lf 123159530176596)) (node (lf 129204361732267) (lf 122610379350171) (lf 3391803) (lf 129204361732267))) (node (node (lf 385055) (lf 103916399583387) (lf 9371954918370892693662) (lf 17046683653)) (node (lf 31337759301653) (lf 1630403) (lf 1007699) (lf 128653061865496)) (node (lf 53328528793625) (lf 14430134419) (lf 3416479) (lf 136354072559706)) (node (lf 16040468655) (lf 68725718605853) (lf 3490133) (lf 16040468655))) (node (node (lf 1187977) (lf 68723570810925) (lf 7181492323) (lf 15033171975)) (node (lf 10404368998033204142098) (lf 127008023044291) (lf 8389615707) (lf 102266661453876)) (node (lf 12013887651) (lf 1540278906820018198) (lf 3293455) (lf 139654620758136)) (node (lf 417811) (lf 139103053766861) (lf 3514795) (lf 417811)))) (node (node (node (lf 1597575) (lf 1396146674166186006) (lf 69825498701911) (lf 3219847)) (node (lf 46732801155093) (lf 4228341791) (lf 8120770601) (lf 589841)) (node (lf 14832345243) (lf 630859) (lf 210015244730430) (lf 139650460008506)) (node (lf 1384489) (lf 136904298930329) (lf 3391797) (lf 1384489))) (node (node (lf 79790579942186610048679940) (lf 136901614280857) (lf 123710025162911) (lf 11274616837)) (node (lf 5838675991) (lf 17248542897) (lf 1024045) (lf 16912621692)) (node (lf 6375858207) (lf 6107603027) (lf 17249067257) (lf 138552693194836)) (node (lf 129205167022243) (lf 999920078253867210) (lf 3350935) (lf 129205167022243))) (node (node (lf 1302673) (lf 102816351084699) (lf 1585320401457348640) (lf 11275395112)) (node (lf 10330428900450345582600) (lf 14161600707) (lf 1728691) (lf 98967321215016)) (node (lf 10805813401) (lf 51132995624981) (lf 3383707) (lf 128657893703776)) (node (lf 12819226791) (lf 68725987057741) (lf 3424599) (lf 12819226791))) (node (node (lf 1204243) (lf 12685107373) (lf 7181459491) (lf 15704342535)) (node (lf 120409073885339) (lf 180324806475784) (lf 8523833403) (lf 119858847760436)) (node (lf 1482921) (lf 122610110881943) (lf 3211543) (lf 1482921)) (node (lf 12550824099) (lf 123709890928797) (lf 3342691) (lf 12550824099)))) (node (node (node (lf 106663500726406) (lf 3825639449) (lf 69825364451415) (lf 3441021)) (node (lf 99516071190675) (lf 8523341871) (lf 131407411765419) (lf 14362001425)) (node (lf 14832345237) (lf 1712333) (lf 141304358887647) (lf 15033172040)) (node (lf 828759099802173576) (lf 1794139) (lf 3522869) (lf 828759099802173576))) (node (node (lf 9887797121271134814212) (lf 136901614182553) (lf 140202699612375) (lf 14227767301)) (node (lf 118207768879251) (lf 855787295642878112) (lf 140203773485263) (lf 98966247473176)) (node (lf 10671579287) (lf 5839151171) (lf 17249050849) (lf 126458199326806)) (node (lf 499757) (lf 999919527894007962) (lf 3408201) (lf 499757))) (node (node (lf 1433735) (lf 846779546229620890) (lf 123710025212121) (lf 12483354682)) (node (lf 7969714099905612644488) (lf 14228750530) (lf 141303956054201) (lf 117659019165736)) (node (lf 2886000675) (lf 186923151433748) (lf 3244301) (lf 128658296356966)) (node (lf 11879702697) (lf 105180088500219139439820828) (lf 3391835) (lf 11879702697))) (node (node (lf 14161191059) (lf 103916399665309) (lf 15973802182) (lf 16912449543)) (node (lf 120409073868947) (lf 12175256455500821782594) (lf 2072701) (lf 136351522422836)) (node (lf 2751782947) (lf 972895731106496662) (lf 3490073) (lf 2751782947)) (node (lf 1387141674337476658) (lf 139103053717661) (lf 3359091) (lf 1387141674337476658)))) (node (node (node (lf 188423) (lf 8120639513) (lf 69825364418639) (lf 3383707)) (node (lf 117108525703317) (lf 17114325179) (lf 15772237994) (lf 15033171985)) (node (lf 2214846487) (lf 14966972619) (lf 140754603065534) (lf 16912449608)) (node (lf 58827831894059) (lf 104576584825608357357961242) (lf 3473719) (lf 58827831894059))) (node (node (lf 1417373) (lf 94905178115550791936065562) (lf 140202699579599) (lf 15435874309)) (node (lf 963857191877664902) (lf 1153025970560958624) (lf 1076488969238724782) (lf 117657945423896)) (node (lf 14966579351) (lf 14295916739) (lf 3195139) (lf 139652339056726)) (node (lf 4228243499) (lf 68725987057755) (lf 3375445) (lf 4228243499))) (node (node (lf 1695919) (lf 33539064504349) (lf 8302034753247350751392) (lf 14228185172)) (node (lf 32437673631771) (lf 56630687899719) (lf 16711876792) (lf 128654135607336)) (node (lf 1400995) (lf 990910679573217428) (lf 3162383) (lf 136355146301546)) (node (lf 434227) (lf 123709890977949) (lf 3375457) (lf 434227))) (node (node (lf 12013756563) (lf 16980091061) (lf 991335) (lf 10200743953)) (node (lf 1946378261) (lf 129207314784459) (lf 17181941980) (lf 116560715481146)) (node (lf 6912532515) (lf 136903762043093) (lf 3178785) (lf 6912532515)) (node (lf 103915996995733) (lf 9298167940976811278492) (lf 3539315) (lf 103915996995733))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228276247) (lf 53332690034767) (lf 3449251)) (node (lf 46732801122323) (lf 9298010295745849426076) (lf 991305) (lf 12080783412)) (node (lf 10805813403) (lf 981897982156300482) (lf 140754468700348) (lf 128655343566906)) (node (lf 127005338427555) (lf 136904298930389) (lf 3309867) (lf 127005338427555))) (node (node (lf 1368199) (lf 16711622837) (lf 123710025195679) (lf 3539327)) (node (lf 1237015) (lf 1144019321196232862) (lf 8389484621) (lf 16643981329)) (node (lf 6375596059) (lf 114912791199888) (lf 141304359002337) (lf 126458065109076)) (node (lf 102815948431523) (lf 121510733439131) (lf 3440955) (lf 102815948431523))) (node (node (lf 647199) (lf 105015911276715) (lf 9371950412022486253726) (lf 1187975)) (node (lf 31338296188951) (lf 1663171) (lf 811091) (lf 136349643374616)) (node (lf 10625473221738958618640) (lf 14698569923) (lf 3449251) (lf 138553095848026)) (node (lf 11745452199) (lf 53332555767885) (lf 3539285) (lf 11745452199))) (node (node (lf 1319057) (lf 68723570810909) (lf 6913024067) (lf 15033491552)) (node (lf 102815008792731) (lf 127008023109831) (lf 8389615675) (lf 12080185396)) (node (lf 1384611) (lf 1540282755446259734) (lf 3326223) (lf 139654889193596)) (node (lf 12550840499) (lf 139103053766813) (lf 3162467) (lf 12550840499)))) (node (node (node (lf 1335443) (lf 1396149972701069334) (lf 53332690001951) (lf 3375485)) (node (lf 46732801187861) (lf 8523341883) (lf 1925227) (lf 1187912)) (node (lf 10805813397) (lf 761933) (lf 1720444884831944766) (lf 14227767368)) (node (lf 11879653543) (lf 1008925627905638552) (lf 3424565) (lf 11879653543))) (node (node (lf 79791760605864921497911300) (lf 12416524441) (lf 140202833862863) (lf 12080021509)) (node (lf 5838659603) (lf 17248526521) (lf 140203773485287) (lf 17046683665)) (node (lf 10805829787) (lf 5704933443) (lf 17249067233) (lf 139652204838996)) (node (lf 837765199746654370) (lf 999920078253867162) (lf 3547567) (lf 837765199746654370))) (node (node (lf 1433745) (lf 855787295844221098) (lf 1585320401457348640) (lf 12080021511)) (node (lf 119307280507017) (lf 1679555) (lf 1720498) (lf 102265856147496)) (node (lf 15100813465) (lf 186923151433810) (lf 3227913) (lf 136354475212896)) (node (lf 16040452263) (lf 68725987057693) (lf 3473751) (lf 16040452263))) (node (node (lf 1812111379) (lf 12685107357) (lf 13060772241828601151522) (lf 15704580202)) (node (lf 102815008776339) (lf 1663051) (lf 8255266907) (lf 123157382692916)) (node (lf 1482925) (lf 122609976533143) (lf 3375385) (lf 1482925)) (node (lf 12550824083) (lf 139103322218701) (lf 3391851) (lf 12550824083)))) (node (node (node (lf 73733) (lf 8120639541) (lf 52232909938719) (lf 3506557)) (node (lf 117108257235091) (lf 8523341855) (lf 15973834954) (lf 14362484822)) (node (lf 14832607389) (lf 1810637) (lf 141304358887615) (lf 15435874376)) (node (lf 1400875) (lf 52233044189211) (lf 3359031) (lf 1400875))) (node (node (lf 1286289) (lf 1531963) (lf 122610245099679) (lf 14362001413)) (node (lf 118208171548823) (lf 1153025970829459632) (lf 140203773485231) (lf 102264782405656)) (node (lf 12819095707) (lf 5839151123) (lf 17249018081) (lf 128657222615126)) (node (lf 1417387) (lf 1810525) (lf 3424585) (lf 1417387))) (node (node (lf 1695879) (lf 855786745484361882) (lf 141302345490653) (lf 589831)) (node (lf 7969822190145161576584) (lf 1630279) (lf 17181909208) (lf 119858042454056)) (node (lf 6644097059) (lf 14564368595) (lf 3260685) (lf 136354877866086)) (node (lf 11879686313) (lf 123709890978005) (lf 3490139) (lf 11879686313))) (node (node (lf 10403111059) (lf 139100906021045) (lf 15973802150) (lf 16912539772)) (node (lf 837756402579759250) (lf 12175328513094859710530) (lf 8389369917) (lf 138550545711156)) (node (lf 3154452519) (lf 999917878962077846) (lf 3162395) (lf 3154452519)) (node (lf 11363464596172608782356) (lf 9298167940976811344076) (lf 3391859) (lf 11363464596172608782356)))) (node (node (node (lf 319495) (lf 31339638497305) (lf 69825364418591) (lf 3408255)) (node (lf 117110136316053) (lf 17114325167) (lf 130857655943338) (lf 15033573472)) (node (lf 4228128799) (lf 16040714443) (lf 140754602934462) (lf 17046683720)) (node (lf 58827831861283) (lf 104576584825607806998102042) (lf 3506487) (lf 58827831861283))) (node (node (lf 1679517) (lf 94905178124557991190806554) (lf 140202699579551) (lf 15704342533)) (node (lf 963857191810515078) (lf 1153024871049330848) (lf 1144045712696787118) (lf 119856968712216)) (node (lf 14966841503) (lf 14295916691) (lf 3219847) (lf 123159932829786)) (node (lf 4228243495) (lf 53332555816989) (lf 3391829) (lf 4228243495))) (node (node (lf 927837191354318982) (lf 68723570860085) (lf 9445746397716005191840) (lf 14362001415)) (node (lf 50031738724379) (lf 98531217785703672605851654) (lf 140754200232120) (lf 136350717116456)) (node (lf 1466531) (lf 1761367) (lf 3211535) (lf 138554169589866)) (node (lf 3959857203) (lf 121510733455565) (lf 3408225) (lf 3959857203))) (node (node (lf 14161240211) (lf 16980091053) (lf 843849) (lf 10201735192)) (node (lf 6241361947) (lf 120410416439491) (lf 17181941948) (lf 117660227125306)) (node (lf 6912598055) (lf 119311441764505) (lf 3211553) (lf 6912598055)) (node (lf 12685090997) (lf 9298154428528259072156) (lf 3252619) (lf 12685090997))))) (node (node (node (node (lf 1204359) (lf 1396149973103820838) (lf 69825498701915) (lf 3506553)) (node (lf 29139004497941) (lf 1564735) (lf 991273) (lf 12482723857)) (node (lf 10537361557) (lf 1053955576194228418) (lf 2089087) (lf 136351925076026)) (node (lf 783718705347707014) (lf 123709622493337) (lf 3457327) (lf 783718705347707014))) (node (node (lf 1630343) (lf 101716973658265) (lf 123710025162959) (lf 1105925)) (node (lf 1677910035) (lf 12819341497) (lf 8389484589) (lf 16644186232)) (node (lf 4228112407) (lf 1728595) (lf 17249067261) (lf 128657088397396)) (node (lf 129205167038635) (lf 121510733373595) (lf 3522875) (lf 129205167038635))) (node (node (lf 647215) (lf 105015911276699) (lf 1843297) (lf 10200743943)) (node (lf 10330428896601853558792) (lf 1728707) (lf 679987) (lf 138548666662936)) (node (lf 10625756950164884652048) (lf 14698569875) (lf 3514795) (lf 139652607492186)) (node (lf 12819226795) (lf 68725987057749) (lf 3359063) (lf 12819226795))) (node (node (lf 1450129) (lf 11658617006051033448476) (lf 6913024035) (lf 15435874311)) (node (lf 120407194837147) (lf 963883583311200390) (lf 8523833451) (lf 116560312827956)) (node (lf 1482915) (lf 12617996332616565440534) (lf 3227925) (lf 1482915)) (node (lf 12148170915) (lf 123709890928845) (lf 3228003) (lf 12148170915)))) (node (node (node (lf 1597587) (lf 1515577) (lf 69825498701903) (lf 3391869)) (node (lf 83418980732527781374738436) (lf 69823216705583) (lf 7181459499) (lf 14227767313)) (node (lf 12684894365) (lf 1679563) (lf 210015244501054) (lf 14362001480)) (node (lf 12416524455) (lf 9150593986187843240088) (lf 3473717) (lf 12416524455))) (node (node (lf 83572548509830) (lf 16711622825) (lf 140202833862815) (lf 12482723845)) (node (lf 5838725143) (lf 17248526513) (lf 131407411994831) (lf 17046839422)) (node (lf 10805829783) (lf 5704933395) (lf 141304224751841) (lf 119861129461846)) (node (lf 1053937981860438178) (lf 999920078253801626) (lf 3162439) (lf 1053937981860438178))) (node (node (lf 1695889) (lf 855787295844221082) (lf 193520556818464) (lf 12080701492)) (node (lf 119307817394325) (lf 1745091) (lf 2039929) (lf 11274879016)) (node (lf 8264866511433774596240) (lf 1531274456545771540) (lf 3178765) (lf 138553498501216)) (node (lf 16040583343) (lf 68725718556749) (lf 3490135) (lf 16040583343))) (node (node (lf 1812127763) (lf 16980091067) (lf 1892455) (lf 16643981319)) (node (lf 120407194820755) (lf 58829979623499) (lf 8255266875) (lf 126455917625396)) (node (lf 98967590600866) (lf 999917878962176198) (lf 3408153) (lf 98967590600866)) (node (lf 837768498751226002) (lf 139103322218653) (lf 3285391) (lf 837768498751226002)))) (node (node (node (lf 172037) (lf 3825541145) (lf 69825364451407) (lf 3539325)) (node (lf 117108525670547) (lf 12819325103) (lf 15973834922) (lf 14630469649)) (node (lf 8117414157133615939732) (lf 1695823) (lf 141304358756543) (lf 15704342600)) (node (lf 32438747504683) (lf 51133398278171) (lf 3408183) (lf 32438747504683))) (node (node (lf 1417361) (lf 94905178124558541550665770) (lf 140202699612367) (lf 14630469637)) (node (lf 118208171532435) (lf 1153025970829459616) (lf 140203773452495) (lf 10201137176)) (node (lf 14966579355) (lf 14430150867) (lf 3162371) (lf 136353804124246)) (node (lf 12684992683) (lf 53332555817045) (lf 3457353) (lf 12684992683))) (node (node (lf 1433759) (lf 1548349) (lf 123710025179297) (lf 1105992)) (node (lf 7969822190145161560200) (lf 47833655337027) (lf 17181909176) (lf 123156577386536)) (node (lf 6644129827) (lf 14832804051) (lf 3293453) (lf 138553901154406)) (node (lf 797232803100295312) (lf 123709890977997) (lf 3277149) (lf 797232803100295312))) (node (node (lf 12013723795) (lf 139100906021037) (lf 15503769766) (lf 17046683655)) (node (lf 981871590655615122) (lf 120410416455883) (lf 1711436586065559612) (lf 139650057355316)) (node (lf 6912548903) (lf 999917328870719638) (lf 3195163) (lf 6912548903)) (node (lf 1387139475112869908) (lf 8265136760400524181660) (lf 3424627) (lf 1387139475112869908)))) (node (node (node (lf 581639) (lf 66524279119913) (lf 123710025195735) (lf 3441023)) (node (lf 810733705035423890) (lf 17114325151) (lf 1024107) (lf 15436226662)) (node (lf 6375612447) (lf 14966972615) (lf 1153061708313116862) (lf 117661971955796)) (node (lf 10994736874783114616866) (lf 122610379350227) (lf 3522871) (lf 10994736874783114616866))) (node (node (lf 1679533) (lf 103916399648939) (lf 8265145767599913156766) (lf 16643981317)) (node (lf 1253401) (lf 6644359235) (lf 1144045712428351662) (lf 123155503644696)) (node (lf 8191210140627843104918) (lf 14698602707) (lf 3227907) (lf 126458467762266)) (node (lf 1360121175480811558) (lf 68725718605909) (lf 3424597) (lf 1360121175480811558))) (node (node (lf 139273) (lf 68723570860077) (lf 9445746397716005126304) (lf 14362402902)) (node (lf 50031738707987) (lf 98531217821735768159698950) (lf 8523849851) (lf 138549740404776)) (node (lf 11476983971) (lf 1540282755446358086) (lf 3244303) (lf 139653681234026)) (node (lf 483379) (lf 139103053766869) (lf 3440993) (lf 483379))) (node (node (lf 7748434236364146507923) (lf 16980091037) (lf 843817) (lf 11274616849)) (node (lf 2214830101) (lf 129206509461699) (lf 140754468700348) (lf 119859250413626)) (node (lf 88859811084653856798556166) (lf 136904298930391) (lf 3277089) (lf 88859811084653856798556166)) (node (lf 103916265447573) (lf 9298167940976408625308) (lf 3375481) (lf 103916265447573))))))
set_option maxRecDepth 524288 in
private def p2470376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eb60f284cc8c4f005c0ed87d2818b031431f84850c61159600b87f88a8301242a08564818b02ac06245b184ba08e2102c33108060e6a062c635018a207c3db82050c720dfc26a4547867e202a102c7b7040a0dec2a342058f6e1352062c635040a03142d885b3841e135a2d8c5b106fe0dec31c8633002e14c432083c7102116c610784da840b18d410285b106fe0dec31c85478c66151c00b8353076a0f1c27d86408a8f170c2a3859109ae1eb411281db0c5916c610284d486eb0b0c17442058c6a029400b8015040a0dfc1bd86390c6618c4298852b0c8216c4321420586ea18d405280170a6a14c431c86410b6618cc1e383530b86151c2c884db002e0894316820503ed16ce2958643066e0dcc1618627051a18bc3c284cc86eb18d40528017002a14d4298852b0c721904321837506f618cc31885b1878e0d4c2de85430b661774175844905aa1004203881d06ed0dd600b80150c6216c431983c706a616f42a185b30bba0bac22482d508020dd22d8c015066e1e841b9840105aa0bac40385b09047076c0fb427584ea140a410c0f304a9207e10787b709ad207619f86368ee31dc42c6481b8816143240cc43b102f12dc28c48158a12204e3de85da8adf162c2b741cb83960172408c3530b7e1144407c5450bbd1e363c68618901b089426c458b8c22162a3d6c0170f59202e20f83708ae7178c2b948098a8a180a2bac6090ae915de3058576900f152c30c850c900b005c401c32906a1200626485890c3617ca3ffc4310ffb0c041d947fb84de13f23fcc3c706a51fde29587f5845e135a2b5c5770c1615aa3f9c3f109f51fc630087ef8c22183a3f6c37f0fd714d426a47e986f613623f3c37b09a91f961bd84da8fc714ac3f0c22509ad1f7e3bd85888fbb10041b847db886a0dda3ecc7d103e51f5e29884fc8a9315242c947cf8f9e16f23eac54b0c32142a3e9c1f70fa3162c3e7c5430c0213423e6c27d00811f2e2a385c28f6f14ac29887b68f9307dc3e3c5c30f8b178c2c847c38c2216f23e0c22909b51efe28585ff0f7b186c30c47bb88660dda3dcc3bb09ed1ede32184df0c811ed62a587b38bfe13423d6c7ad09ad1ec611b85a18a9616823d7c01703ed1eb611281f70c591eae1f484fa8f53172c302861e8f4f09ec15e47a58a4e09ec27e47a383ba09740f947a1866e0dec1b842f986420be23cfc4b9064201723cec1ab09390be60e7805c834b0be43a584e10e9e139c3a881a50f33149c27d479386c202ac35f4493899609041d641a585f21d2c273875109c21d3c276873d0d3a19941f183e5008209dc0d287990f26124c28e47938f260e8c3cdc1a104a11e6615182a100b9124e17c874b09c21d3c27385270ea106960d281ed0cca07ac00984cb05f21d2c276873d09c21d3c2738751086e0bf41d98247074b149c28e41a585f21d2c270874f09da1cf41f1869d07ca010413b81a5074a093a0d2c49305f21d2c270874f09da1cf41f1869d07ca010413b84e70ea219941508793034a094c1d2c3a509991dd605780ad0ee91e2635f808b0dd906960d282490aba0eca249c2f90e9613843a784ed0e7a0f8c34e83e5008209dc2738751074e0a6c12742f985f2124c3a84781854610f429042f98f321d3c3c482f9035206ac0d3869d0cca13a43c0873d06060c0417d855d0026017402080f303da0f943cd449385360be43c487990e9e124c293851a8f331e2417c81a90356069c34e866509be138c3a8873d06060c0417d855d00260174020879901e607b41518115049d1e6e127813d07591e663c482f9035206ac34e866509be138c3a8873d06061e4c009879781e60eb23cac0ab04111e2e1b0834f0f1a171a3c4c66505f206ac3c4855d0e7a138c3a784e90ea21e2c3ca478985f21e2412584cc8f131e2c3c483b30e7a13a43a884e30e9e1e5629384fc8f131e2c17c81a90356069c3c4873d09d2138c3a8874f092a144c27e47898d3a19941d887930ea2137c3a7878907ca01023c5c2f9035206ac34e866504861e2c3a8826f0e9e138c39e855d07661e4e21c843700b91e462a1858b03e91e3e042834e8f1b152c2dd478b85f2090c0d581a70d3a199426f84e90e9e1cf413c80410f130f8c1d8855d868e0d1400944ff87c6010217cc6650d3a1e243a882f90aba125a17cc7890ea213fc33282a304a209540f581ed0026126c34e830305f21cf4271874f04f209dc020478989fe1994274873d09360c0c3c082530f0b07ac0f680128f03137c3a782790f0113fe34e866509fe04243c280f1092e15743a8878109351e163c284ff89fe03cc0f6873d049a13a414d875089ff199427f877f002607ac3c444ff8e7a13a43a884ff0e9a125c256878388f61d2227fc6650f1207ac12380130efe1cf427f84e909c604dc3a887830e9d1e261268789092d13fe39e80f709d2138c08587510e9e148c27f4789826a1a7433281cf00ba1e1e18e849a8f0b1cf4271826f0e9d1e0e291851c8f031a7426f84e90e9e1cf413b82fb0081157625a84b300b915462ae853d806614f42a845378a6e00123bfc30309351df600280330a6e18242a7477b8c3616523bcc301086e0eaa3bbc28d0a151dd60bd817d000a012429d860b0ab91dce2ae80488ee31514309476f858a12523b6c3410686004a3b5c18108ed1da60b381e9059e004a3b3c47b0e49) (ReplayFast.packedGroup 6 0x1e9c34282130ee91e9e0338065044a1e9a3bac0ab0116076c42d82090ef616ea1cfc39f09a117861048775040d157e2af804886170b6c185459590f2134205dc21501761a1205ec699006a00e41fb80bd071221c205ec69d076a19f443586a706f61a5420183310179158602485610bde15fc0a2454b87de13322a2c4850d4d150e2f185e08a2f003c079885888530c1424a424b89960c0c1d9824b0efd0af62618360817b217404ec7d30b9501ce05e886b0d4e14ac21486ab013a1a540398401076a145c143829b0d1213940ef854308aa13dc3428257044a0af22a1c60d0c1e152c2a185950bba151426c838508921a722a2c20f046221541044517817a21ac353852b0852019c0328037006a0aec15c820f044a095c142868503b6145c30985450b1a07ca28bc25700e610a435583b509ee138427186a30d320e84222823f09350af603380650566145c15e445589ca097427b444586721332220c8050bb510a604e8073009e012c1ef83e9087d02f604e8073009e012c22183d50889027604e80730fce21c204ec0bd085201cc20083b5009e012c22a844107460274353837b0d5e1aac26f84db045e089415482ad0d0a142430c854b0c1a13dc12e8689044e093a43dc4bf0929027605e84290d561abc0398401013a134426f88798bfe07ee2a581fa813b0194031820f042a086c342867d06fa027406b48778c6a13da43ac6350a11214e3f785dc885301cc027804b07be0fa422040bd806a00e4214843307f601cc43885230fcd02860ed81f280e700e401a8073014210a421983f6814302f434e80a1076a214a439c4e70a11214e35786910802214c26182a788920a9c2ee485390a621c6353886b890a1a32429c06700ca11242ed854b0c321434143828d0a62214a434c50910cf18642a588518bb61122403c08b03ed02f62298455017a135435347cf840e1ed630f838f8c0a166205ec6af017a1a1410a8073083e0e3c34c47b3842a13423c5c08b0a4b1f3c1a7438f880208b63da84e903f7186428440bd80e6107c34c845501421abc27480bb0802019c03287b30a961864286828704f60ae205dc06700ca083c3d340a180e600e401a83ff083e0ff2039c04f009601cc05d844280e700e401a807307fe108c1fe4073809602ec348869501420ed43228073045a1a9c1c7878b03d202f429284d100ce0194031820f01a207ec29382bc8f171a9c3428215076a1344292c329073f1804153c5430b7a0d32116c523045a148c26b422d871a201c1198227806e05740b741ff8b9e178c2ce407380e6133206ac5c90c2217d205dc45301431a4434a80bb0d4e0284194840101aa19f410d84d110d617fa06ac06500c6035411681fe8177013c0258039006a02ec22a84430a460ffa05dc4d90d2a1a4420083b5017608c433e40bb844a02ec34241fd903a07d205dc32910dd028605286910d2a0ca420083b500ca018c05d868503fa1a9c1b080a10b8e0204045854b0cfa17fc42880d683fb1a441da840101761a140528695065207f433e808b0f1507f603280630096191405e80710462035a05dc06500c6012c32281fd044e1a9c05d822b01ad089e03280630096191405d80d7044e07fe340848b0d1907f6052869501020286194878a80e7013c0258039006a0e7c1fe844507ee149427e839f007200d41fb845307fa012c02784450a4a1a4434a8401076a019c03280a100e619f415d80790b8e152c2dd81fd10821a1203cc32910b901ce348806500c6012c32281ff00e601e20ffc69500ca018c025864500f20ca40328063010207fa050c6910d2a0ca4200806500c60a9c33e80a1010201cc0ffc85b03fe16ec06a854b014a21a2050c06500c6012c322807981a601e405e4073806a01cc05042a790ce0a9c353486f8116216c436c5bb10d702ac2a588698b8e0d82433c25704f61a1410d80ab03b6022c1b0885f90be07d2153c2a709b12196194834c90c7100c22448618fbe082242fc8050b1121760558360845308a426b485b86520d3a42cc3070765215e205850890ab02ac33e4853857209bc3444851841e1342427c3330a6d213624f86aa9097079c0f480129093165430d856c908f13bc0ef84c88c17148c27d455187be13ea29dc60b0a7512462a88048861702ac1b142f389220c2c1794845810e07d2401c08b1005153e2a780328fe31fc4268484385360ae2420c3290a73022c1a745378a7214da41fc28704ae0ae241ec2db06bd20ee04581f48fff0cfc3ff483986720eb23f9c4fd0fe609fa41bc4df09ee1f36306854b0c321dda1f7c077017109fe13f87cc87db0fbc1f684fa87df13ec27e83ef0f9920d618a82d290671c4c1bf870e9063019403486950d3a0dfc230482f905e192c367805d08fa12dc36c482f8912195c02e847f096e1c52416c4fb09fa09f427f482b843a00a406548298e760dec39644ff87ca13fa411c017104516de2f885b6904f100c2254825851a206a40fc23109b118d63de860c818b18fc31a80c4903b095c27e40c5818a18a43fcc23109ad18d631f8635103e207406286290a6214ac3fc46358c7e031431486350706207426d481f8a6a18e240ec0c5046218a2408c40b1036203e3d4835e901718142e548078456135a402c61b0b8d1fe632086430816136c1c48633100a0f1c2df87d3901e11223dbc38309b5)) (q (ReplayFast.packedGroup 6 0x1840a3408f802e023a2ccc4eb0eed05fe00e817e85bf007c16f42dd803e0b72015c015005500b600a802c88e3137c28543ef8a621fea1bac02706e90ba601183ee85cf009c1734031804e0ba2010c02100610c96034832483af019c0eb402f804200ba0a7c065029d0be601382f88173008c05c4187804a061a0c4c02503110abe1878694820b0abc082829b0e5a196c348829705320174238820f045e1ca426886030c0a187c2cc447188e2225a2ccc2870a1620c4274859888e311c426b45cb86021252157c2af0fea11c623888968b331c843938593860212bc24a44719136041414d872d0cb61a4414b829900ba0a1c29885350e561c8c23886050b96164c16a82e505c21c7c3c2840b099a0c9c1af459388e612bc435447189be0ac630f850a855f1d9c394412f84261e52082c65b0e1a11f43928105090a1ca411784d7055e05940c6812f058611da082c70d112a1fd438688950e1a11f439282b10cb61a4411785310a6a14ac0b5872b0e461cb437384df020a095c136826b008211c438f83e90c3a184430784f707761c8416681650b3111c60ed84db0cb61a441c186b9005e084c0c987df0eda11c405281f306ee164c20085ad0c4a1422082c5310e5614ac396870d045e14d439184db08fa1c9432d869105660504082871f08160fa4409844e820b14d41178383005e041244ec80909a10ac6158870d0fea2256242872885630ac444a889b8e4a226623e870c85630ac444bc729090a1c322c6c6050b1917b630885ec85631a4429885350e561c3423e8725056209b4135804110f221aa44ac18d08e921e618784948563196c348822f056611d423988790306136c09782e305c20ac2449c1a70499156e2ad80489123108c28e488f879a223613284f691170a54208850c810f021c13281f49113056c1264557806617642ab488587761c82158c05d02920e32097c7850026093c03e84cc820b064c08282b30306132c3c2812f05c611cc1bb813105612206393887f893e1caa29dc53b000921f60d4824c90f305840af824c8fbf076c0c9817103e61f7c10543fd83560932158c32300b904161278105056504be09782b107f921c62198520820b04b4082814e90d7127c39345c786621c8215ec5ff0c36171c30186050c3e0af4284484b838a125a2d7c6090b5d211e0ef828d04710fce14a841d0a190fc61f983f100811db60b2876c8beb17d426441cb804a072a41fc33706f60d6a407c43d0a391f66338805c81ab211c06a885c8ab718242ad4695858a0c1a2e1c4c901aa0d7a2dfc29b0a4116f60ee81f28abb148c28c43e989be215a039c07307d102ee0d5849a814319144254073814216fc34e80bb0a96013401b8645076a01cc35583df0d220ca41a685bd0c2217742ae84ad0d2916663c285c28abb11d42ae87d880e702842df869d0a9601cc1da85990d5e1866256852b0a31166626f85988b7f152c03980a10176203c35783d90d560f543488329076a14d426f806700ca0d342dd85bf0c36181430c8613107d213630285be901f14a434f46958d5e1a26205844881431a8c0508689109915760ac855c8d13152c05d83b507b21a7426a85230d5e139c2ccc40b10d1028605080bd909a1a8a050c54b01760f7c348832907b21a74351804d009e028429186af097a102c27380bd08e5028626b80a1045616622e1c55d099916662a5835d01760f641ef838c8143135c34284fd041e152c05d83df0d220ca41da8257069a170c2f185910141152e05d80730096191434a833f10d61a9c34483830b32152c1bb459981761a5419f80730c8a13342cc83b310fa203a2ccc0bb0b320f7c01c82c905a515c630285708d1301cc05d869510d61a9c2cc833f06e2012c322853109b208c42a545998b3221ac3538695006a00e41bd837f07fd1666355869510d61a9c05d833f00e600dc01a83b506e20294438868510f221fc344828508aa184c302859911021abc4428287110f14ac28e488583b6082410788838a561362440c68908aa184c302859903b6019c032804d0096141c14682a50412083c159487f817601cc34a833f06de191443ec2c30f0921e605d84610d2921c643586a7044a136a2dac6050b6921561c782088b3f16b42cf47d9899a125424b830302c61f6241fc4f7107e142a418c4e70a15203e02580350ed301ec07a469f895a1462230c33f09990ff605c83ef00ea093a1abc1d9099902f628482d5101d02ee0398069017a019401a803901760fec230853510e102ee05d8870831f0bb424a40bb817602f401b80350c8a00e426d84d50a5e0fdc1ab83e908ea13340c781610ed205ba1f4c69f08fa1a3205dc0bd009a00dc01a8645009e00e405d86a707d213541fe852f07ee0b3c1ab8305099a126c3ecc78503590fa6026804f097a148c26a40bb817a1a64039806900ca00d401c80bb0d5e0fa41fb853308c10fa627483b507d21a743e9c40710d102ee29384fd04ae09ec13780bb0d0a1a240ee87d88f8b0cc4201845985b61124220835e87fb013c01c801102b60c1424d40bd80e602f4223845907fa20c443847a78b861f140fa477585b619f6407850887fb21ac3538039006a02f41c283fd071619f43488699066211641da87750d5e104c43787a70d091dd605e886b0d4e0e2c33e8039006a0e141fe869108b201cc1da851d050e) (q (ReplayFast.packedGroup 6 0x1efc02188d1043a1afc465873106521074460850c91a3077412e88d10a1a187c30e858d10161fbc2d181f508aa08e4045834b02421afc1b088cb0e6123460ee825d024a107411c87310b4a16340fa808b11961afa3dfc6d707261efa460c61f0c3a178c3f785a308aa08dc1e783d1091e055c0d885570b0a067a3dfc6390d36084429cc1dd04ba142c30f861d0b1a1fbc2d1853903e6115411c83cf118215d42a747b183e606c43d885888d2b1b5c3a6821f0f7e1a52467c3c708aa23263ea860c918b02340fc48c183ba14e40fa88b5810a038a3c7c32f0f1d1fe61c684d88b2b106c284439f8c02162c2de432d881e11220fec32d0ee507de0fe81f7073e1bd2196c32d0a750e7e342882c84fb102c2bd41f783fa07dc3a7869d105907de1cf827d0dbe1d942ca86c7043a022c0ee81f7118a16222cac6df042216543fc8760912f165c30e82090a1a02943ee427d84fa07f2282c3290e7509f628288b504fa087c44b48b584fa225c26886010b1622d244bc6a710590cb6196834c84fb13f427d827d00e613fa412c07309f51f2e451857f08951e7e19684690bc515ee19483608a73077412d808d03e91416340882c873f07f41cf84eb0a721d921cfc1fd0af60e7c28246918016001c01240fb83ea03ec11c4595918e13422bdc1fd073e1cac3b2857b08161f9c39c457b8dbe084432b872b03ba187c1c787e70e720a3410488a501561b1a29cc5510e590e7e2a886911059096618d82ae83fb225c12c81fd0dee1b9c37686eb076e101c43386ed0dd6101c32b41fd84b214e43a781fd0e9a209439e87230dae087c195839e83fb096429c87230e7a0cac36b874f0b2a15ec46586bf011607f42c887cb104a0d3a0fec1dd03f915ee107821d09b20e0c35f453984b2165429c86e10e5a1d1c19583b70af61d8c10f839e8af71cb41db832b0dc2077446588c90d9114e612c8595112e1e7c29c821f119e101c208840f0e4218dc330869709a218042ff86070f86162c3de8543119a1dcc2ad857b118223441a683c9078a14f2468c21f03e707740f948c18e42087c0ee81f7011a022c1a588c0919f22543cf4539912e22f439587450ec2101c32b83b70656187c426853911961b1a466c28f0a15232e1c184d491930874461c08b0f9214e245fc32d065e14da45ac81d0b791e7e36a8407116a1b743cf8508916b1b5420386d1076e0cac45a81fb0b7522d645f84d9046222d245fc383116b0d3c04586b08f0b100405287a084b322fc3c28259117e22d420386d511861d0a463c5ff118b1ef42cc48c389161c4245ac8bf116923060a2845084b322fc12c88b58ec61b84245871c84b322fc12c87858dae1d34245871284b322fc12c85058dbe121c3b043b98772112212cc8b50c3e188c40485430f0a1a9c22483b50a0a0b4413f41f384b207ca45fc7e70b2b225c3b68595117a1cac3a2874f0eca0edc4338656917b13ec27e8315022a0fda45dc159030d22e63d485088eeb1dd438946af81160edc1a745958eda225c2ca86af0e8a1ce43b283310cae187c405885d09aa0e2436348b78eea1c6a454c28d04111abe35788a8915f118c2e988ab8c3a14223efc32105cd1abe244868d0fe516563b688970d5e1bd43b086df0eca087c2ca46af91561abc3b68897115e1f7c36e48af8eda22d430f8809116222ba45ac8970cad225610f84d1112a17fa459c291051e1242458c21f09a122be35387f2915b187c0ef85e291571a143f948a98d021fca453c20f03e922961c4881e8d5f1abc3f948a380c2113a450c27f09f9227e0ee85d28237046c03780f901c1225e27584f10e8d22563de8656904b0ed427d457f828a14fc2bf48138e461c84201871e8fbf195c3cfc61f10121e16268876f84320854365476d8eda1dbc39e84130e611dbe203840b0e5d1db63a8873b08061d1a33cc1df040d19d63a683bb0e8519c605583648cdb1d441dd8746829f04c40a74669830a11e2332c1ab092d197e013802306e5196e27184e10e81195e146850c8ca70c8c25f864f80ae110a325c05500a2110a322c4e509be1c2a088c33b0999018e0f384cc8043018c01040d786b60c541fd81110042035a30dc0ab0d7918460088163060a1272304c4e309ca1bfa302c027004a11e22fec15b036a05ba214c76f05a210a202ec53307d900ae02f802a805b017c016402b803200aa016c0190059002e005805c8013002402e4007800e0172009c65f002517ee32d80128bf319d400945f78cca004a2fac671002517ce33c80128be319b400945ef8cae004a2f5c64f002517a633480128bcb192c00945d98ca6004a2d5c6450025014e029801280a301440094027804e004a012c0250025015602a80128047008c00940338b5600ca024c5d9009114fe2f7853e8ab317f42ac40058bfa00122b3c5fd0acd15362fe854c88db182423645838c12160a2f1c6050bc9174e30885f48b5b18442e945a38c22168a2c3c61b0b0d169e2d685a68bab178c2ea45cf8bc6173a0dfc5f1037d13262fd84c88bcf17e426445e58bee13222c3c5f3099111b62f2846c8ac717ac23645598bce11b22aac5e908d906fe2c381be8093158c02440338ab200ca2a9c553006514fe2aa8032800b14fc002469589a21d3228bc3470a2d189e27588248c1f08543134603804e1e7a058c01b016105160308144828f) (ReplayFast.packedGroup 6 0x1d7a12fc25f0dc1123e30a845484bf122438e421f8a9a154a0f9c32b0699035e16b80d681630df41ad40a7890a1c72023c0b1014e087c298874f0dae13ac14680470a161c8c12e869b0c7206560ee861f0c3a16343f785a308aa08e411b825f077e0f3c1e8853f0aae15e42c281f9010a0d2c07185e3008603ee0ab848e808f084402380fb0692097427581dd11aa0e4c3b6837b032a238422a419583ba0ed41ca883f047202042eb40478692097434d863909d60774286861f0c3a16343f785a308aa097c11c82370952127c07e83d30aa6155c01983970ace16142dc85e302ae067c02387a3043a1a12058c4eb110a02c40ca86d1078e1f3422a41958162221410f828d09d6049c28586d5067218ac33f825d03ba187c30e858d0fde168c22a888f047208dc12f83b50796127c06c81950a7e1b6c2bc849710720ec418e81f311da038a0f9c1190886235c41f40b1910a02c414684eb119e13ac09388d10e41051610e883a82431dc40fa40fb866e0ce43b640d786660d7a058c21f110a097427984eb03ba051420380b10eda1a6419b837b01f6239c35e80d701020a34108863503e903ee20386970cc218dc20784eb03ba087446f88dd11d61a54309858d09520482058c40b0822101c12e84eb03ba0ce40f9828d0422218407d86130c1a16341c785a103ea082411c806d016215ac03748e18fde225a0f9c339080e13ac10e828d0f7e21820a2c88504ba13ac0ee88e111c607dc30f861d0c460e3c3f785a30a86115444783cb077612ac31b86970a9e15d40a2823900de07ca0a2c3cb07761a5c31b853d0afa0a440a248eb89d6115444783cb077612ac31b86971165239e2758231051a049c35e48e384ba087447181f691cb1154429844891c3087c44281f70c3a1fbc275833907260a3410888e6910b087c05388850a621b7a46dc32906bd07ce10882088243087409081f30a7922c60a18490910b221444e48a9871208c426d489d89121c6a442c21f0a62029a32bc65707550a261e382888fe30ef43f8484591621d8210fc599043e211436e410188920404227484589121c6210fc48b0c3e087c44e47f181ba0e6a342c1dd0b1616b40fc808f0006037c17a839c8caf04dc1d846358b16225a245c4850d9d05160a2844e83ef13ac32b412183ba096c42240a7824207dc11a86450dee029c37386cb091618d430f838f0d09097e12f81b1046d1a56148828f0ee51a1634287e70dd20a340ef82170f291a1645286b28c6b04842cc86f68bd7077c454448b82421bcc1cfc6cb09161b92053c6cb014e085c1cf86f30dda0f1c35985eb0c3e213446588650dd117ae376839f051a1acc379881b11961ba21cfc76f014f1bb414683c7014e07f6433850c82e71a14003800b001217aa053c6ed0d960e7c3798635078e0a34341864d0c5a104420781df0a16187c426838f041219e4053817302ea07f231ac6b3078e0a3446586e91036163e30f884d10c90e7e37683c709a218042ff86070fde1ef42a184f7065a097c130850b0d0619343168291051e1dcc254853c824307dc090839f0dc2084412e866d11c211521cfc121046a07dc322858f04220e7a30bc7ef08a916461e388848b1f1b5c36a828d024d0e7e09081dd03ee097411a8645073e1cf414687a30b1215242d087bd0c2e08e4286839508a90e7e090823503ee191414680fb024e18dc34b87a30b1215243de861711b61432093c3bb080e115431a850c82430e7c3708211073e1ab43218751072607740fb825d046a191409380fb0f4616242a4877b0b42185c11c823708aa06c41e5853f0af20824037c12100de038a144c7f108a9049e34a839f0ea207dc12e88e10dc21f443b1825d046a191422a888f079616f42c785910b6e15cc255872d0d5a19dc321853d114a1b2426a88290e3a00a4093828911ca1dca093c127023a0322472c2d905d51f463e887a2873f1a541c9823503ee19141cf86d7051a084446ac69b0c7223243d8c1dd04ba115418687b107a603f408182390baf07d42c685a487a70f4c29f85d6873f1a540ee81f704ba08d4322828d11aa1b4433f862b073e083c472850d0c3e18742c687ef0b4611544478239046e0f2c0d885530ace23ac36e88ef04261ac2477c38909b123ae11088ea8bcb00242f248ed80da07e2472c20f08161b4c3b787e90db90e7e12e88e508161b4c12e839f09a21f9c36e48d5846a191410888d491d707e4036808e91d300242fa48d591a20ce41c9825d01f6235447088e784ba2394430c455076a133c0ee825d08162184473869306f620fc44b80810f21218606288610f5d239e46d80fb83ba097407d48d584ba2354470c8e10c2523561c9825d11aa239446d860f0c7d239628688e38c3e23862c685bc91a308440ee825d11a203ee44786130c1a16342d080fa91a31a3c319839303ba0974470850d0c3e18742c6838f0fde168c1048455047204841e588d091c31a3c319839311b9237e4478771010d237646488db8822077412e84550796142c30f861d0b1a168c46882388f6307743d846158c2a150c22548d98796112246bc08103f1123e247819e91ab1a94245868a91a716442b980c691a307740f981f50a7e01b42bc80e28d2b07dc34a87510dc208441e388c188aa1efe309858d0f451a560ee81f704ba08d4322828d119e18e434d86d70d2a)))) (q (q (ReplayFast.packedGroup 6 0x72e27480fc836f13ac42340fb836203ea05ec319120902860ad88d0813f01d41b14073893e1d4a033c0350012001c00585e880cb00d4003800b00121812027c035039501360048690809709bc2804035806a1a3201cc08106a500de0f584cc806b151403980350d46127c31586aa806b06dc05e804d006e013c01a84bf0072125c0b185ab03da06b201cc0bd036e00e4169804f009a00d425f804f085100d601c81b705a602f42a28035067a1334039862b009500d603980350b56059c490837b107e136c118809e8097019c032804d009600dc01a80a102ba05bc2d5822f03da0a1415241b78a8a019c032804d006e00441628227089614c4355849f0d46126c0d681b703ca09140b7822f0565089e0088545006e135c11287f502dd02f62a2822700220b1c16284cd0a56210c0398799093602f2421c04d006e06b40db8842844f151429587f50fc6089c01c82d30a8a14ac26a8355099910a626683390851249619b84cc9247101c1dd84489243013c48fc01102b20b9c23b491d881621ca48dc3650f52206a48cc8f707d1245e045821303e92456173876a82c305840c349138a5622923ddc33f0f75244614d851a921f076c105490d8b5a0e62485c26f0a0524262078508854b0a94159412f83b604ba483c1590325241616480309207102c3ca81ff0ce124061988413107923fe25f849691fb0f4427b48fb879e0d320c7c18f073111c6149847091f31ef42ca4797868e1e5a47bc61f109a0d3247ac3030755112e16384cc8287050c22548f384f6140a478c0f304a5210e0338065108523be2cb8794906720143de883309861422139c17108ed09c613882730081098627b84a904c2153a2eac5d50c4523b613b84fc91d7060c23a48e7853e1472471c52711c312e414e851a8c4b0ce4312883891bf11f437248dd8cf2081c104817701561b0233cc7330cf21bf246bc1150216094246ac4e90826142211fc30f060906de0db823e91a7101c22448d1836a06b2467c4ad08f1233625887ae919312b428d435f85b60cc4201835e882b00c41bb40a9815210542bd484b839a212a463c33108260d82462c3850a52136245ac4e908261432458c33108060d8244ec3c710c9225629884d6910f0eac436c3230929047e25984370a41047608e811f0a190cbe0f1832f0ba5217e1df84e309ed215619583bf069d21261e38454908b06a41508254907714bc442483388360b641af45e789da118c2f3482b86562104209886c904b031c424820a852b061c23c4129852a0824094850c8513085414443d386560f4a2d4c0af06c1099e29f85a904cd1f5614f852d085e14723e6c4e50f990f4e04583d28f8f161c2ff47bf853614720ebc1c303ad08fe11f81ac883b106c20e41d183a607423d8c2930a151ebe0d484968f4f0a1c104479186fe1abe29a880c8d3b0ca4045885f10b9116619484588d030a6c443467d8b0e1832315c53109f5189618d83b085070de444a428185020a0c020456f86561aba1a8c32901161e9c1a845598f22165a2a5c24f036e095229cc4e5034b0694380448b8d3a002400385f687a709741df839783ea1f1c1a74395887612dc29043758a56232a1b1c133017106f610481bd04150afe19982d706c50656004800b0045055e1b9831f06e903f620b850881bb0cac1cd407180e2027a034c5d700d2031414684eb01ba142c315867f04ba065206fc4eb05610376324862b0cfe13ac223848b0dba03741ca861d0a15037636886490c5619fc12e84eb03ba143430f861d0b1a202c3f785a308aa12ac11b8239076a03f425483d30a7e154c1cb80df0ad2178c0ab80050f4607e415f808101ba20fc06183650da5107616c867c833307e445a823a818b01a40ee85d7088e1564267854b051a1fac1c5838506fe0664314821d018906660ee825d0ade13ac29c821d0c8e1ae435d86b70d02107420981988a73077412e856f09d61894464825d03ba11543ea83bf0b12051435d841d0a710e5612e84eb03ba1fbc2d1845509560e5411c84a901fa0f4a340c41b091220ca312c4890e19169629a88a48adf018433d868f0ade1a2a062c017002a03143d788d30c51156603485d70b4a1a020ccc8c90652097427581dd08aa12ac1e883cf093e14fc2a9853d0af21dcc34c861f0c3a202c2f185a3046e08e40cc80e300de000c1b182db0ab115be04581450ade20aa2d2c211051a121c352866f0c7e16943df83958832105c12e84eb03ba1154255839507820f0c11c853d0b4e1dcc31286988b4b16943ea860c8b4b121c352863f04ba13ac0ee84470f6214e40928129047221542d2453989d614e23eac4eb0fa91a9e24f875a8d0301a42a5c4eb051a143430f858d04221e8a1f6c3c1078622ca06ec0df01ba023a034c5d700d2152c36f852f07d9152e03485d7113a14d4412805c87b30e1426c406980d21b7c1ec85d687db1a041f643d98d020172034c8451076175c35383d90802017403280690a96117a34cc4eb11990f66209840100ba0194034869907b2117a44ac33706b522161ec84fa90c3007c00d83628d4f175c43086a700b9096e0ee825b118921862758894908b175c299883b918e21123e6c4ab0ee212a42a74771879a098427b45d78bae1b2c24486e48d0b112446c844f079a22c233cc1770cf1185624286e48baf011c12f456b893e) (ReplayFast.packedGroup 6 0x8543734a2384ba077411b4a2184ba20da41cc9351071287e12382fd076523b647684fa943b07b41a384cc91e307b44784a1b81e61e5c2a5824f076624d44df811506220ffa474c00711d128661a2834700a1285e46b83fe90fb17a443e49bf87ae26fa50ac0b50721284e05e83769423002c0ca8414941f098c27b4691807e1a42506c345001603c41d94a0b88fe1b5a504c93b04a1281e38b874b0ea611643934a058df21c0437d84590e051e6e13b879a83af14ac15c81d70a35280e2188435001528062108425001527c64f8874a93ff0ca441e4887868a195c44389d1001509061d8824109990b1e39a82c70d850ff60f583fc8487090c24d49f383d627ca4fec0f104a927ee0f684cc93f313344fac1eb13e927de23f86e093eb014c02a8051134d27ce0d5825493e30f1c39343a9875209524f7c0bb00aa27b624a89d1097d193e02d864e93d701a437786cb0d6605dc10b828d0f9e16624f4c61f071e17aa43dc9d1110e21ea4f3c007001207ba4f2c9d30e4927564ea873893a7274c3ab48918a5222424f1c2d104fd278605585ea93bf07dc439870480eb01d401149dd8bae1c023edc33f0fb5276e3848701078e1bea4b8c9710ec51416282872c910f0c04443486d860221b20ddc73310ba1b020cfc23b047206ec0cf49d98dfa275422a49d78e4a1c7c41e870c9147228c34d49d58e620f1c38f466980ca19a430249d3878e1d224e8c4950392126a4e7c1f70e05200e39c872b0dea200c36341a3896a068c24b40ef81de014215ac1d30569273618e82ae8d57076c35549cb851a1c2207ac00701e927260d3849a938f13340f681eb0cbd271624d8249076523b647684fe87430e8424a8323097d2036295880c93871c1c22a86f2828b1b8437b81450d9127062248722937f0f6c02049bb9376257a4dec72b06521ce24ddc455108d26e6382849f0e1126de37e80ab0d6926d637d872d00d21b9a4d9c5271059232e29888ca9363091c26649af801626b64a8842893371e5c4cd83aa935713dc1e3886a813f0ddc1b78383013d26a62b58764934f12f403249a5861e0b1416949a38e0e1d8c03486f28cf319e436949a18e0e1bcc0ee8238933f1c243b280690de926762eb870a93370abc16280549333085437b499785860b9a4cac4370756264e1a2834700a913be27784eb09ce1c12277c70b09de1d7a4c8c71b08fa1d5a4bfc2a105460022270c4e112fd263e32284eb0e1117a60e785e892ff25fc3b245b183ba16c24c6c8df0ddd262e3ad849f0ec1262639384630e49261e24f874a930b127c194873492f325e439d498384fe140a4c0c6fd06521bea4bfc4df09ce1d721a6c3c7069925f63b2873908161d3a4bdc74908161cca4bcc7510e3a1cb43ac83c708b125de24f86c292eb1c7423e875892e725cc39d44e189be13843af49738ea2227439649718e6e102c3a644818e3612043ab496f908e1bd213cc279008125b617d849492d704e4099825491eb0d1447a49538012254a4b4c3390c4a0abc1d8496790ca0d34195872e92cb12b42904963899a079c0f48026816f0d0c05b837692c30dbc1b882e5016a06524afc49f0e09257624f86f492b70b8c013495987f211da4abc49f0ec9255622984fa92a7001c00585f2835b0c0c0d64951893e17c24a7c2e305ca001c013494d8016001c0048012929701cc3ab445b896a01ca192c2d10081043601e810d064a116a4a4c49f0e2d251e49e8738889b20542264945875a0eac07582fb008117861c785e308ca1782449c27711251f7e27784ed0dfd1eae29787aa8d3314c43f943ed88ea1f7c23b40fd89e218042ff87ef0f7a1a644a280fd052212ac27883ed0ab609824a2c5ff0f7a13c4285494388f61cca4a0c5270fe524fe25c851a927b127c39a493b84da09ac020493984f209dc02042ef85de124249bc05d0e711ee62d181b685030e4c30487b8806b00d414048a1806a22823f9c0350fe5002601a8008800f00d4003400b806a002a1f8c03507e120be01a882e905b00d4416405d806a017213fc03504fd13fe01a84fe8c0700d4301402f806a00ba17cc03505f1010601a804084cf06cc13347c786521f1c26847fb8a4e1fea49ac03507c20f7402040db8aa6036c2af48e9806a002c47447d9806a10dc21c87d884e300d413849338b2601922f2c03500161792498c31d125f0cfc1d987bb07561a36085868c925b11dc23981cd030d0f9e01a83e707d60102495c929068e0d142fc84df0be524a6494876509c61d1a494c4df09d21d120d6c49b092a07240d645d9806a0024003800b0bb1249e0e381ac924300d4298882c920b08bc26d48d186320b2418248af89721482346c1330d19211e24f86f090870a7c14e8172907f02dc02847f18c3a16623ccc28d03be08323b8c5d70dc51aae0ef86e28d470c44183469d87660eac08580f48d2300ec1ff468d80ea03d20cac035000e06522c8c5910e460efc39e45e9838e125a2d5c43b0ac312cc28c4559896a146a2a2c1cf0975112e2ac8794885300d4004800b000e17e21fcc1cd009b00d402640c583160312034c50700d1011e0f88046858f076c1634107806a041c02043f587ea00f41fc40c58a0e0312034c1f100d1049e2728126808f141c02343d389ce22ba1b1c1dd07a50b1e109869c854b01842b0428589ca1dc2113c4f10fe1)) (q (ReplayFast.packedGroup 6 0x275a163c75d04ba0b1a050c0a1092d05762318401086e10e42958559124205722acc735028225320aec52b02ba118c2ac829d0a3612d442c874b08b21c5a2acc0070016122c0048429146e1164264415d9312050412c40d581aa1ccc39287030e920574490875681ab037c20081f101aa156437e873b09d6142430e87ef14a6248439c455988021564490858793b628122acc89901aa10044908329110a057444f875081ab10e421b80d50bb214ac14e851b096a24844dc40d5886e10e42c380d5091f08c45244141853a156206ac439086e100449081dd0a560354398873913aa253435d825d053a022c22a848f0a36184c0a081c30b1a229c15d40d58a560ca42d38429149e1b1c28d84b501aa1d722d3c32903ba13942e985c902ba1e4a2c3c52b04b20a7428d84b5124222022bbc8410d910576194815c8a6721743644259800e002c12c44c9800e002c00485ee84b300242fd41b1801e00440f7419984b20ec206fc06f0eaa22f406f87070726118c02e87610eb6130439b872906521a9431f819902fa1d8a06fc8bd0a6601bc45e870703ba1cdc39483290ec213942c384c90bc618342c485a71316066406f8762833314b45288a5f0a39037e30f870704ba13940ee866f0d4a18fc0f88393138623f42ca80df079e22cc34a8291036215dc0cc48bd80de1d5445e846314fa1d6a497c74d0ec20f1c12e84c109ee184c426889c917b01bc450c7290e0e1d3439b832902ba1d844d9876312e2227a130c4ab04c1112e0ed844a906707b44fa45e9895a14a428c842d0a3604f42f4806484c31394130441b883620ca086c113021903160f880c48fe70044496467d876e218a2d8c433125d151e3f988bc8a8b12d452342c589ca16c211fc507131d067e162823e82bb07741e384e50cfa1152036c06d033d01be0ae853100dd057603784fb00de0f8c450406f80de151c0ae806f0a8a08bc1128a730bae1be424186cc8a8b14ac28c85450a3a16ac25a8a1082bb2644540815d00e52a060378a59106a027a0aec15d02d6257e23e847f0d9d05760ae89908f7311f438d415d949205743dc8987082b2a044af415d80de0cfc52c84cd02ba07bc19f807b00ee1ffc20a4a81878e26a453aca21108d1ee6524806f0df61b9c12e809f076a29d2037c06f0f7229fe29a87e08f7301bc1128a490f721d5c39587390eca25f41948a8a8f7301bc3dc8733100705ac54047b990061ee4401889b14fe24643a44a7f9136200c2cc86230a8627c423e8712909f0cd442749f1878e1a22401c06f044a29244ba4351893e27c2037c06f103e0d4438487570e721bd4363821301562a243b285eb0b2e1f0c4014351903e1aac1a8871f0dfa1ba435d825d0116084c0fa85890f7a1dec53f853511221fd4143867886a320bc1a88a6b8e0611f437c4351903e296c19483510dde1bdc35985990c3e1b94405830a86a3207c52d86450d560e4c1a8825d06520a3422586c10cf618a40be4351903e0d4252dc6450e5a1b9c53586b9025e1ed4285482f8a6a224452d85190fea0a74417444b8116084c225406f80de1d5c395873906522a243b2897d1517263c45b4a898a5628ee3fa883788fe1b7a037ca8700de1bec38086fd12321c2a037ca8700de27543748a210e7501be543806f0e4a1d2448c875880df2a1c322839312e601bc19489190c721a6c376817d851a142c30e85a30c3e097441b83d1079e05f248cc329078e2462037c645072618cc34787230dce29ac12e862714ea187c30e83b5079a1fbc2d187cd036e15d42c180d9147601ba4b9c7510e5a1bdc1e384550c2621344b94a878a562a1626a84d704620e32541c733150311fc36943518e5a1bdc1a886c882fb12ac0be4a7f8b321cea53ec9a514f72744050849a94f30574266481f8a6a0e2c40f435183be0974109835082fb14fc2ab85790b0a01be1c781df036e178c11b806f01f605f43cc4a498a56135a508c33f14922842442c7650e7225f44424a77915a142253ac72b0df620dc3964a738bae1c0a538c4eb065220423dcc70113b6102c50240bd81b21ee204fc33f075a0eac05e809e94df042c3b44a6d82b20092408c2db102129a619f8a6906e129ae14686fa8a8f0dfc19f854714d30dbc05e868c94cf12cc52f45458a32151428e4a6584221bca2a2c9310a891a361d5868d0765298e05582170415298610888c094bf0a7414f88e894bb016402b84ba94b714b4473477d89521df2498c3211261296647a8a578d2206b252ac1b50efd294e4ec86e894a312cc2e54a4f853a0a7c21441d583aa0aca526c2a300a2224e1a3889294970c441d94a2389ca288a42cc9f10eb903d607a800b10b1292609c813514260eca523c66500a5221e1818886915702cc01148858652227a299c5331109227e27588ab09d6227a522c1eb04a5071e0e3824e8917002c2454a438e0207743764a4180c2114251fc2db0ce128f649d8a30860f015418341ad802206b251dc327075928e617d80ba946f17ec1e385f6946b076c2f14a1b867e03cc0f68a1b0ffe095421a81a9000d28ce05d83fd05f624ea449c1ed1435179600385e484f328c44498278806b00d42814a31849e09340758a30834b13ac0d24a31834e0102517c4ff128923f613288fc945b0bec4c1421b84361aca515c3d1079e153a514c4870d99289e10a86e4944b) (q (ReplayFast.packedGroup 6 0xbc2628297055606240c944c580260cfc01b86911126131405c846706ed131602c805701e2014450681af06222822245c013067e00dc49084cd03da027c13883ff01d60ecc50983030045071e0e3825288cf0b0c013423384661eda232c23309b5116e18189ec8743257c36c84890e2909661d986a30759075e014808b104905f618c83b282430db406940cf8ab22722009c4cf0142033c009829b07de1ce42c3893c8027033c26780130141047e3e7850a820f048427b401392421ce449e8013020e2a0a009c1eb03da1764009410784e228f40b28299052e2534180899310da2712067c11f044a133c05081e504d208040b6816b020e14ac406829b03ae033c3fc4107823e089426780a103ca09a4100816d02ce248408388811242133c050811f02d6059c0b6822503ca09a4100810702fa13840408987078e216c2dd87bd10ae15aa0bec8370ead041e040826903ca09c45188041020e0a1c14c8297022605f421489530916096426f83c7081614343c6885a82fb0c044c983b0823f248408f8881023e24844a5817d0a561fd45058921023e05f429584cf01420a6c28e8401074228ea0bec11f1242133c050894b040e248408f817d124211664c3874e82fb13844d4840b0a1205f4108c3c710cd05f620583290dea1d740ed83d2823f248426780a102fa14ac14d81730a96131408f851d08b60964214800b000e122c2008a3708b217ba0bec4cf014205f43928207820a07f623f86d082fb24840be87490eb21d5c4f2897b10ce0fa20bec4cf014209c449d817d14620ff40f685f3099e0284138893b02fa28c40f683fd03fa17da0bec17d0bf6170c19484cf01420a1c14c82970bf21bdc3a886430cee1ab43708953078e076c1088177062e081c2f085970c261f0c2e988fd09561e3c23284670ef917e626780a1052e0a64143817d0bf60ca40fe850b0dda18e4331869b0dae122c30f81db04220c5c2f04271947209c20fec5fb0b86133c05081fd050e28cc2e185fb03fa0a1c0be84cf014209c449d8a3103da176402a80530bfa23fa0fec40b078e07f20bec4cf014205f40f581ed0be6133c050817d03da07ac2e189190bef17642fb417d8b86133c050892102ca09c449d8a3105320a5c0be897912a610042fc417d82ca17ec2e189191242133c050817d080209c449d8a3105320a5c24585f98602264c2fc427185f609c44c989ec82fb05f428445fb8b86137c4fb84cf0142137c2fd81eb03da17ce2ec85f28bf7059426780a109be24844958271127628c414c829712a60c044bc84010bf30eac1d980eb07fd170e19489210eca25f445b8921099e028423f86df0b8607ac0f685f90bb30c0c12586530929170e49084cf014205940b4892b04e224ec0208a3110fa03ac14c8429060221b41d945a788fe1cca0f1c1e30009116e0b9800912fe116a1d0c3c7093e281a138c2fb13a221ec1d082cd076603cc4f7409983ca09c4100816d013201022c3c173023e116c4a64559874e09422a5c1730a8a0a8c52880668a8b05cc08f845b00cd14462a581ae89bb127c3a5817314a2130424544c588720a8c28e44c18546116a0b9c17303da03cc422445b81e227cc02b8439149a0b1e1818a0c82e712d40d485450606127206ac4e509d61d92050c0a101aa1bcc3aa816b08fe1b720a2c5970415037e28e8a670a3102860378401124202843a487250e661d5c06f8759028a05763e1889c828b18744e740df924205743ab40a181aa051406f892100de10043f180a10bb21ce2050c0d501be05143f180a10dfa1bec0b9870081431f8c03786530c9e118c16380a10e690b1e44c806f080205cc3a881f702fb187c40589ff0e2505ce0378401123225e206fc06f0802037c39287330e060ca4490875709ca05743ac8703115a273a0aec437087214ac033829d08b6146a06fc06f0802051449080df0b0e1bf206fc9210fc6057439c872b0e9e1d944e580de82bb200c3f1806f0802226419484e514ee25e20a2c06f08021b8c37486ed028a1bdc27585090c46150c49086e713e21bd20a2c06f086e10e4295884302e6146c25a86f11242257206fca710e3503561c980df01aa1ca439b863f0d4a1d543838329028a108c3b184eb00ba05f43b0414581aa1c1c3aa87370e52037c0a284630eb60574327892f10da27b41d08a2c82bb1d34383840113661d841e388e4828b228406ac0df0802035421181450982057437e87030df61c2c284861f101627fc37c415d88461084200892102ba1d5c24f84c50ea5057649081f108c6057440f82c7098b26944f6414581be03542118401028a1c9439983290e06227c3ac414581be03542118401028a1c2c490823f1302142451a861e828b035441d81dd01be0354211840103e205740a287390eca0ca427585d30c3a272c28842db81561ada0a2c1f1084a1084211815d09ca14d4200881f028a08bc26e8457005e0b6c4a681d30576013c0c942db83ba0ca42e182db113e1c720a2c4e504ba07740f880690a0a20040a2415d8e561c7c40f8a5a81ab037c06a892102ba1c943a487030802274c472875682bb1304200815d12421314380870b13b621a2262c15d09821004262873b0e7221d44ec44c5898213140ae81f10ab210042ec89730b4e1dd22ecc4c5098222dc3b245a783e224644b9455988021cb4284861f1016) (ReplayFast.packedGroup 6 0x252a07ac4850e2901960b08065086608aa032c16108660ce403280f503820a54346835906e1070619c89cd075503d619c84cd086600dc0f682cf013d019619c84cd02c210cc43881c100ca0f841ee80f5056611d40c0829f055f253c239406590e20ce421983ab075a0ad409a855900c9070621985be82c305840e0822b895a25942e582b302fb0a7c0324161867213340e0822b05660a541d583b307c201ec3b48059059e265c0be816108ed0a562ac82ae82fb245402840f585660ce4290829502c203d43b4817d08f10ad619c83ab00b60aba14ac059026a09641d9801105920a52159c29d115d0a8625c88ea83830b3c0e04241890a1c6a115c339004907be49d824c838310dc21c80d0804b133401b81ed059e00920c8c4370872002a0c4c38908c9061622086708263003c00881ef022104561c4822b09b5043e2958115021e23840a7800b000e01340048131004e233a0a7c437102d04c6295810f11c204c408a8007001226ba098c52b0aa1043e087833914f1043e19c852b022a043c266807b026213541ac89688263050400384370ff9043e08a8339021e10dc02a82fd0d021a72087c115122604c411788c5082a08bc295829d056a074c28e82bb021e053a098c11502620b3c02941318bca11fc03341158a5610e44734113896223aa068c2e70b0d02e637c84890d99013e03f804f08721a02027c07f009e10dc163811301a2001c15080b908b5044e0f5800912fe12e40c240d180fe013c21b82c7004a0b0c2c3406f854224fa027c06f00fe0b1c068804f058e01fc068800d068e03cc3cb8007076612dc18082f70aba0452068c2a1115d013e163804f0bf60022027c07f058e0094068804f115e002a068c4b705c211ca037c07f058e17a429484231122205c03782a112fe10a4005849080ff01fc0e080f1027a06244f98a1900fe070409e80f1031227cc098813b086a109416384cd03da192c181865705860fbc23b87f3045e0b3426d893b07fe0e341598113032203420e1c4df10ee14220c4c07f038204f4078843500ae0b1c0c484670996070a0c4c05900220b9c0c441c380fe07041638057027a03c4233883303da01640e682c90bee195a0e0c07f058e07041208345068e0cfc0e1864b0bf2110a120c2c700fe070449081c3063e013c2c3844305c60da450d85c30cbd070e1638421009e161c2e1842105f2070a0e0c07f058e0c7c4d3804f0172070426583a8838300dc163807f063e013c4d380b908b607042c38027097a0b2429a82410572115c26a424192760f5c120431f863e0c8c23944bd8886256c2c344678a22095217cc4b10352127422d8303004d070e2128a01000e00920e0c1c3038211d205cc1c5039211d203fc0b9058e17ec03f40b981720b1c03f899300b614bc2ac83ab137e05a40c342798e5a15dc39d418983d600440068057053212f413c407f85f20b1c19f8189002201fc2f942f9806e062603f82c705f2073428b846680ff01fc2f7803700ff02e403782c703120b1c17c807f13f601420c4c04f0311145e07985170f2d045634883ff035e045447840b98a9602e416385fb82b214ba2fcc301095e1e7205cc0b90a96264c50e84cd143e015228bca4b0a2d17ce17381cc8bdf0b1c19f891e8a9702e41638299009d0be61a283470049013e2c3804f05f211d205cc2c707de224c2a5833f0bde0164172836f06ee0e0c05c45ef858e152c19f83ef112600dc4ad85ef0399152e16383ef1126152c2f9805b0d2214bc2fc8159062a06bc50b45f9895e199423982e10c0917ce2f982c707de224c2a585f7839a0b0c18a8833004e24ec44445f3858e17be1f781888bc314c43fa454b8bc20b1c29785590a95178616385e1068a1e5c25f45e18f2e0b1c1d585e113f20b240e645e18f2e0b1c47a894504d60ff4012c025004e11da025c531009517660058009013d06264498189119a124e0058009004e124a0e6c47708e6073425e45c38cca12c4004449392b219a20c2c475030a057c4fe806484f311e4334815f13f9033e1f1893909fe069c06742438926132c13c82fb0a06090c1d74493899a124c281458788ee0fe423944bf85ce12fa2acc31d063211ca2a5c79707560d14536452f88ea0c8423b44bf94da11da248c00712a1116e0f68820856b08bc15a441589920dae23e8066858f004c29a82718fea0e8211fc1db122d062603f80f1112627cc028407f80ae0164163406f8a5e23b2009c01300fe10cc340806e80ff01fc0c4801300de100449089a90742277c11784db0c3e0e0c2c6816b11021aac2628847082a1c0435f825d122d0626009807f00de1004490833f099a09c411f81e900c610c40c4845b00a506262188188847f26744da899f047e2774108850884e301fc0378013045e136c1c1802f02d609c40e9884b032509c621a843113cd062625f8879031101fe03f83a0814718f433586a10921027e013802306ed01fe0b58013124208bc082833f013e1004218843504e213844d4850909b600dc30f838306d6163401781690a9613144a881ed01e6001c0e3807f04da028a262c6f503b613122a5ca03052e280c0e982cd032624ec02081c501d60942262c6f50d8e122e109880684e3004c138893b02d201040758189052e06a4128418994060b4a04fc48b002608bc04f8921067e1fd426d80370706))))) (q (q (q (ReplayFast.packedGroup 6 0xdbc213837303820dba1a2c31f0b0d0c66203872285330a641264313895e12c400340558532001a029c347068a0146028805500a6001a183c729077e1d0a17ec76103861d8a17cc52d11c10516052814485ef22d43d488c6807f002424b8495124e00fc46842e7887a10ec00342e18036007448742cb8faa14a40a08007085a1582164c52909a901fe1ef807e85770fb41658476856714ac0a085ab000e0a7c40742ab8a4e0a2627d84fd062a09fa13dc3b70656230a13bc8c7082622e2130c3bf10c9001e264836b000e124a12cc33308d2174a10cc313062a117a0e9c72d078e1d920e0c36d0276161a0d6c31f0b0e04ec1b941a38d2e0024356419584ae070a0bec765080e1d120b0c66d0ec9055e16a8902829f1cc419487228273102c40d87a911b5043e28280090167043c059871e8267186c397410f8166171a07ac4490e01039e1bd833702ae1e8206fc5910e8a1d3c1db872a819f11ac2e940cd887e002422140b386560ca439740a18306074c0c9406784f61f5a032c371016a05f2026c5130a2a04fa011c36f06e610ec21e80770046065425a8610804f29540d6400b82d605ca004c009004e108c417400980160134013842301be0022005c009004e108c02685610012013401384230d3e05043ea806680130acc0268009029e0be2004c065004e002c3ea80088017127c1ac40098016001c00485f080cb019418c86a680cb009c211804d00b226cc031c4810ec1016625c8518809b14b4013c059004e01941638619004e016403282c7009e0a54026833f099a0eac1d9806314dd013602c80b300ca0164163804d0142018c1a28347097d018e0328059058e018c14a802707560ecc34880e7016f0c5402040b380ca0b1c295814e8143002c068409f85920b9a031c0590a4620b202cc04d004e0194050833f00b21d34394809f0e0e26cc3b084e5078e02cc52888e9019a1eec2d880b7016a0c0c2fa86c503be018c06740cd80b2027c02688e9019a02cc4d980a1004e03d2067c6f304ba084c0458106819b02cc02c80a1004e25941728a5e81670164159409f80b2013401387fb013e0f74099409f8ff6262c02cc027013e0284067893113660cfc03280b30ffe1de402c80e9075102ce01380a1013e033c498851902c2043c2d882fd05ee0cfc1b787bb10e20aac1548139019a02cc1838907074105860508027021e033c04f893108e5043e4d980a1013e0b940b040cf813e009c1ee80a1013e26cc14d839502c1027e01380a1019e013419f817d013e130408780f581ea04e6032839114d103d6260833f00ca02d43dd80f514ae00c2087c0cf004e0134050833f02fa12b4087409f804e013405080cf013e019453e40cf8142009c026833f02fa04e443884bb01420cfc0138065009a05f40e080cf004e0284026833f02fa04e410c81a305c6258c4b789b908b20964144875c84b3127c1204139867e04e409a82590f75086601383a483831f6c50a836e82fb001c2ec409f867e28bc0d3827711e21dfc0be83fd013d033e050833f009a009c28b80cf02fb0a8c4bf800b013d033e013804d014221c425d80cf01e20cfc4e683b2819f065430187ba814301940e080cf043202842c981c1019e009c0328219014201340be4219838229440e0804d004e05f44a181c1019e26cc10c4243895628ac1304219804e01340be80650ece11ec3a487570e060a24377815d0c02134410c82ba82fb2594256817c830f057c0c340cf83820134013806505c2033c1f08132819f090c47482a3019d0f8625983010f3a264c4ca83b30d2203ac4b6804087bb12cc2df42e185360b821d4c96d07fd0b863fd802703820134170847b0a89090e25983a8819f033c12143a986021e744c98a2f034e1262170c965095a0a8c49941c183820ace4d9898a838326cc0b089b3128e0b841ac82b30382261c1d48219093e05ac36d41c1930e0f1c0e042b9890a289a159c35905c2009c4d9804d0b7e12dc1ee826903ca0acc15c43dd927a137424f86f1042a0ea6268815d0c010ae600582b886b326cc120423b81c608ea159c0f10546093a0d7c1b5035d05ce24284870d9d0136026802700ca0acc163404d804e01340b9829d0a4212d44c54173804e0a741d2404d80ca26cc02681730ece11ec3a487030eae0a243778487057705ac36c4173936605cc0268160834701944404191881a16a2026c2b3004f10e421b81a3001206440038027009a01942c382c6809b10e421b81a30fb2019c0d18437087200240c88007004e013446789b313590ae6003800912a1068e15c8173086601940d180a112860aec15c8173086601940d180a1136610041ac8481078e0e8e0ae83698bba11221acc2b902e610cc03281a30f06028215dc2b902e610cc03281a30ece02820d1c2b902e610cc25a8437092e068c0e281ad05ce233a15cc06505720b1c29588e0857310cc03282bb0632028415c898a86330aec17cc9b302c10ae6293829d04de0ae428042e180ca1c9c4d9887e8577238c4c58485090e0a8436742b989fe0e8c3cd425984b20eca15ac4b5092d016602c83010d39086e10a821a84b30c64164825882671304474410f853e21c207ac8f5075a00c409987ba80cf11ec0334065821e03d438c806508fa1d5207ac47b00ca03d2115c47b01e9070642389bb0c2620243d9416188f6) (ReplayFast.packedGroup 6 0x1ce05c81df0b662372014c37f00de02e402c82870a0e0e14087838b0a5200240ef80730e2a1cfc39286c109e2174c165875304b211ac01487f50db100a605580090e7e18ec33381df088e00a410b87950b3a15cc2e780c9018e02a407f80830a7615f40a3407380de02e402c82870a0e0dfc1c2810f071614a416581df00fe174c23184430d861744055859f0412085c3fa86da80df0a6c02cc37f070a0e2c2948009097a0d1403780590a36147452e842d08a6072403981e504aa0934084800f001a01f426640738a3a100403984fb132101ce283810f037617243e185cf1136002403988df074a21041df82da80df0e141c5852905b2131c03780b9001216cc27f847d0dde1cfc39283630d8110f6280805b00ae10f2280c8bb0865087624f821c89ff1c44372870d06c61ada10ec7410e4e1b0c37886db043a0d8a263c5290fc1110e38b830b0d850b6603789910a520b6221ec9970b0d0ef635e808b0e410d161bf84bd127a0dfc294873905b3255428e406f8a5224fc216851c80b314a402c806f08590a8e1e1888c84fb10d42188006841b1ed431340cf83c2033a0bcc17906e60dbc05a834482f31dac1a14143885a147a094c37905ca0dba08ec11d028d035e10a81db025102e605c81430fc102e60bc86fb041a1ad405c86fd01ae1b8c420827b8b8a15241b54143841a02e44db86fd02f21bec298852b0a6a1c24385870104fa05742e440b9817208343f687010d6a05e437d816b0dc61aac109827b02861bfa106c20d08861c22106c1790df6035c40f82310e0229243db870b0dfa05742ee868882f31a6445481790e12061405c822f0fee1f9438582a30df106161c287ea82f3045411284d702f21c0406b81850d9a1f041bd86fd0fee1c2c34485db0a621ef41f48708830b05e435a852b031629ac38080d70e161f940b3892d0dfa0b54344840b030905e61c284da81af035c29a843d0df6035c1c284d481af1c040bc870b041a0c3406b420d879a0ef427f870882f31c041da80090dfe0eec305870881af02e421e86fb045e062444a87090df207a437e86b50e0218bc3438651136e102c1f4861f0c460e3c405854301ae0d941b082d9098e0cd425585530d0a0014149817904190a8e4db86fd0e02102c35a862f0d0e194437186ab04260fa430f8623071e202c2a181bd06ca12ac151443d869210f422383b709fe276a21ec7010a6a1f84380843d0fda1bf221ec7eb071614d437186b501160d7435580ab0dc6084c37c8a6b0fea1b34014843d104913fe49086fe89fb173c2bd44ef8e120354004860889db0f7c4c144dd93c6140a261c8050f7a0644261888a82872484384849f14fa1c12044c3d101121492095c41102850496092812b134113261c3835b059e02521f5c0ed0999008e004802283770d740dd43418816246a04bc0ed012d0cf607683ea8677014c4cd41c186820702125c24b03d903de256849481db0cec07b405181da0142048c09100a1025604a80508127024c02840f381e6014203dc07b00a101f603e805080ef01dc02840f7867a0142035c06b00a1003e00780f6801b003407b44c183da133225fc73f05b711f4388429f8a56050428c851d09660a7a0ddc1bb06c220f416d43eb87d6025a25ec5290a3a146c25a842c83a7074c3a84353909a0d4a074c0e900a1035606a86450e1107b60f581ec89770ed4485445b80220b8c49642a385b21a120f4c37b1209079e0f381e880ff0a8c00484e109de01fc02542a388b6121a02cc51d102e016415180068973148c14444878cb6121c3ae445b87de116a248c49f0e8106960d283a984621eda0d2c34302ca1fb424883a90ea20cdc39186ed0d7e022c0d2833f06860c9c2eb870107de037c3a7834f0b7621343de86130a1613dc24f828704ae0ff43a544938d921fd425d449187520cdc2488327067e124c36487ed09721d7c24f87650bc212ee370821d08f512e619b83a909221cb41938343067e124c3a386c90ade1f0c2ee83ff0892213430982f102fa115420a870a89230cfc19b87ed092212e20c7c5ad031d12e639084e9063212e440a89c08923124424c44b9876a18ac06f4499867e1c441a1848902ca1b52248c32709210a9e1db82a689271bac37386f709230edc20382a688f71d44396874708f61b22093c28d024d122e429885e890f13b43a24481896612d400343a98a560ea4138447b83b609ea138c52b04e10ffe1ff872c85e314c414441e983d2256c49642ef85e20bba23cc571019111a636a84130dc10c6618c872088cf1c44195870c88bf1cec198874688b71f7c38284f10e81116629589108753238440c83a9053f0a7c00344578156085c42e81ff0bd5110e1188894888302ac13b443f82d624b2217c1e703d20142216c42d085d10f60b8843288770e2c26d40cd8a3a146c52e8323019910be217800683db07b4028443980220fb220ac1ab082a067c05d4437806e13340f682cf00a110ce297899708ed10a6214805d0ea110a6223835d069214c4542442386861332129c1e504a510563c3849686870d0c1a08050881b22a439643ff876e1d1a1f0c6ed0e6221bc35f43dd85360ea640c851d127e10f400343a58d7a1b0436181db0bcd0db602783ef07e9025e1c2832506b60b3c04b805086d7076c24543598e5a1c8c4918720868f06ac52241c185c6)) (q (ReplayFast.packedGroup 6 0x48c33389210ce60574107864d05c2165c0b080b9021e013c0f681e901f500760ae820f003a006400d837b0706134c32c8647104a022c3f0864c82bb007400d87e50caa05743308009009e19dc328879902da166a0aec4db06fe198c3f286590caa05742e0816d8b6e006400f82ea82bb0edc0f94141844a1f92091c47d0ca9040e0f081e280c318242788744805b0b9c4b0401580be005410f802c80bf040c33f805f02d61a0a02fc18d0d2605b4354815d0a0e040c33f81410d4a017c030822f032606240c284db0cf6048c055821308f2177a0c9c18d0d2605b4354815d02821a9434781930d2e013c343816104ba0a3430e844b0c4e19ec40f869a83270634349816d0d52057426f81410d4a01841df8413105619ec40f844d0d3506360a086a5031a1fb434d418d82ba05b43548507020619fc0a086a5088e08bc3f2868f031a048c1c185df0cf616340b5836b0d0506360a086a50206241433f416d82821a9444a81030cfe050411786a482bb1ab40a086a502061fdc33f4159802e225a0a0c4850d15048e34d86ad1146290420580130d25040e244868a806b05b453d830f134a0fc401a40fb85861fca061c35100db0f84036409785a205940b4833d0081021612f806d07aa05940b4809680db01b4482825e80db02144ba806d04be0dec167818d07d902164ba806d04be08bc44a8765071200bc36483491052064c0ac8171015603b419d86f703b6084c1058597002e0094385406d84be178412f876500da05ac37b406d82ba076c27981d30e5a08cc364808b04260ffc23d4017828205840d185a30b161fbc272825d03ba13dc24f84ab061a02141a480fb07260f0c2de81f9002e020429e853f0aae15a42c2806d0442030c33787630cea0e2c38c87370662107434a82f681f708ec3f7816109ca097427b808506920c34255849f0346168c2c581dd0c7e16f40fc81030a7e155c2b48585088902163f781a302c20a3c31f81410e52090c2c1857509ca23f43b1830704ba13dc2d1858b03ba07e41a580850246174c07d8238851f0c1c11d41238fde139447e825d09ee168c0ee834b010a174c0718123058908ee3f784e504ba050427b830d0956127c0d185a30b1607740f885bd03f2088400b81030a7e155c2bc85690b0a01b41a580850ba60b144cc80fb851e0a4407d823a858b288c162845301f50c1e3f784e504ba058427b830d0956127c0d185a30b1607741c9885f07860c1c319853f0aae15a42c285bd03f20884036438b876a0a0c1834141893e050212ac52d095a09e20a0c161081a1d6c12a852d0282095429682790faa12cc00342798a360a74216851884ab00240b087ef09ca097427b840d0ce905860b0800904aa10a430b858b09e60e2c1c482790d910e2e12f82c903a505863f784550716097412a842902c200a42c584f301be0e2421d86bc8717097412a842902c200a42c584f30c2e037c1dd83890d7e09e610987a282c31fbc3e184f30e8e05841c2837f07161cb41df82788853162c12a890504be10a4441425584aa0614221445f842627a40fb44538086038a221c2550886095412e858b0fde16f40ee81f9002e139427b83cd061a0d240d185a3093e12ac3e6853f0b0615a4222c21300d9110e2c5825d11521afc21dc2130b7909563f7823504aa10ec424849f14fa1d2a21dc25503ea141c39187ef09ca097427b83b5111e0f2c31981a30b1607740f882350b7a07e44d584ab110e26d429f81650ad201ac109808e83eb1fbc0fa82558b160954214c20f0f4508a611486bc83eb13cc06f84548347068c347840d0d4a162c3d1820f042619ec1c484da83471fbc22a858b078e0efc34d81a3081a1a940fa808b0cf60e2c232806883eb09740ee81f5041e08a421d867a881b162c12e82150b790ffe004876506a2013c16d43e18592097a1d2c8cd000d0d8e37b825f1332084c3b186c9103e08cc206834902b90cee0b5825e8333014c0cc833a86a3029c3b141619252058427b8764868b1b5437580c50dfd004600882d881d305940b4804101d220e206ac929009e035219fc0b9063b1aac4f5427387c21c8a0aec72d0e761d4413984290eca074c0ae85dd08920c2e3b68305809e29f216dc0b901aa09740834135826a003216cc49709360c7418242cb94161d22164c5350fe909ce164872d04e61eac4d4427385921d7c4ab89750e5a248429888a90fea1f843f386c90dc21bdc39d845f0eda076c29985d10b3e10cc0b8827285931d7c16582c912ae0d2416c88cb0a621f8424986f685b31d441a483ff0e8e1cec43185df109a259a165c56b0eca1fb4214873a859324844d4427394c61cea12cc1ed021d095629a84d681a70254069423f870a1aba114c25d047d07262cc875083631224368401386fe0dec03d8591009e02e400981470bad01ee0b583510b22013c009833f076a044c230827d075a06c40b2807a828f079c230406d811e0004036410f888a013a064c0ab05aa09cc3cc40a981060b4401a408382da0fc203ec3bb141d01ce0f2806f899a01660b3834280530b24014805906fe14a414e87f50a0100a603780b906fe0e141c5800900521cbc38f86bb00e61ba41098363126d01ce1bf80290e1e14a4399822909061b4a014c06f00b20a1c1bf8385071614a401485970b921fd4283810f00e61b3c358830b0db1) (q (ReplayFast.packedGroup 6 0xd2406ac3751509028e1e3848b089100e6372808b0d6d004e1a48013028e01cc182804f017201b41e38a75002601b401c80e908020d240a38073060a0b1c2798295009e02e406a816b02ce116c49682d3106a0b9418483af01de001c0dc85990822103c0c683c70c3e187442687ef0aca13dc142825f0366028a01cc3490026051c0398305058e013c05c806d078e053c4ef81c30c3e095c12e884d108e05ac0f38225007208020a7c3c703ee261447b4147828e187c426814f0025051e0a38012829f0cac1a6414780da101c279834901aa1422050c92d08e611dc0f5815f095e0fe40ca8298805f03a40fb4013930e004c1a4848f00da0644182807280270d24279802f02fa1bb40cb80730026053c4c3804f058e08940a38461014210bc13e8a5880270d240cb8073009e02e4004817d0dda089426d838d002623dc0e4419782fa1bb40c887e30ea105f60f8817d0a720d24036819100e6013c05c81610c3a1dda0c8c191032e0efc19583a90e6223dc46a41978dda0efc19586bf0f1209ec1a7419182d6099a0bec0090e7a0cac1a4859102fa03a4139417d8566261a0bac05d00d1055e164843c82730144127411f82ea047a095c20d0bd50346068850080d31c6c17082ef00d224a40398765038a1ce4164812b02fa22a422086c68257176c3de88d480d301a40c282ef0f721d5c45486c7038a25f419c87390eca02ac095816b0dea117c012870882571ee43ab8069030a22a4363874f0672071439c82ef0eca1b7c10b812b0f5a059c05c89cb125a077c0ab412b85de267c167825880d3071439c871b0e560b1c0278069059214d453f881f0dbe135c37a84330d8e083c35581710156075a034c2c7009e0bbc06a872b0eca071439c874f00d21bd40b389cb02720b5421f4069838a0b1c177897d0e9e013c05c80d5137a1cac3b28069120a0e3405f80b90e36071439c82ef0eca107432089cb0c4e04e4095861f0c42219c16a85db10160f141e48477089e06440b881e100be065c0df41c5838a0bdc1778765060e013c4e5823301aa1cac0b582b10b1a1312183c1c50fda0bdc11986c705de1d3c395807302fa177c0b5884d0ade1bd217bc2e10e3505f63a780df02fa11220e2c71b06f624141704187838a061a177c71b0fee0b8624486de849710cc16780d1117507d63fa85d681d3092c013c401053e1db4170833903ea009c53d84cd01720bec21780e90bad0b86200829f06150b66255810e855b0634154c4ab01f5092e24f874b0e6a08a6205840300da002403941f5809e0ce412584cc836b12ec434403191a200c41908494834b121437c413385a20b3c13f84ed05b2140c0da83f082571ef4287407380e605ac37583070a6214d409980df0e421cf43a2852b125201b431b8229034a08cc35e83bd099a0764109810704ca098c1a985df0c3e04ac254832d01f61ec40c6407383ea08a403982a90452116c0fa81ed034a1332154c2ef0e7d07d60fa816b05c108a6183852b0a6a1db439785310266037c390873d07461d120fac0b9060e14c429a81330e7a1d14295806d0dd607d430e82290c4e1cba114c6eb017208a4183852b05ed08a618385310e8a14d409980df08aa184c2c68721046608a2099c3070a6214ac29a873d125201b445482a906f61cbc25f82ad02d6059c07687ad017204cc496828d05aa0d02156c2a906f61cbc375830d055a02e2186c3070a5601b429a873d0a621d140b0861d0c4d0ab6154837b097e0ab40868436855b0c1c29582a900da0d141aa843685530c1c298852b0e8a01b448284db044a0aa41568345092210dc1fe80ec860f1fd417042f7868a01b2177c71109061b52174c45b09810b8636a84890e210b162d685c8854b14c4452429183ee1e142f540b1866e02c2068c05b00ae0342147c37d005904360c080ec80e30dc4086807084cf1c4c24486d68303060421c413b82760ba20ccc0f3033108563ad82150de1097e14284a7094a03ea121c74d0e6e25c420180090e8508ee3b78a650db901f61c486bf0c520eec03e880b0bbe234a03ec3bb06620644284861d0c461fbc2a1888f00fa0ee43e541ff8dd20cc4375412f831a03ea081c6d308d21b2c35886cf025e07fc51f40198032040a02fc05f0afd08e602f801905dd08c600c884e81fb017c00c80fc81b7017c00c80da8443017c133421f80be1f320f1c019117d078600c82a4800b006400241d3803214da0d1c01900be1dca0c9c01900be157a0c6c05f0032156a0c4c01900be1502024c01900be01220b6c05f0a7d057602f85568067017c019412380be154a087c05f0a7903ee02f854e802302ec1888010818f0f9c141409783be1c1a049c03d05b1018603084ee803b10bc00e401f91560dc200ec0930401006e213842b000d006632a8019090a19ba00cc655018e19dc00e865d0036102c33180190912025c324401b803a197400d801f06ca05b42e640c789121fdc32440198032191c118881f0cc6196400e865d112a292433989190ced006600e80bf0032083c26d84d70a6a0e3200cc0bf0cb2007432e80190c9a089453f838d09b5006619480190036022c063856d100a218200ec01d0ce6178432484890ca9007607d866102ba083c087864d03b6048c33b82e10b3a150c00e84d50a6a248c33141238566127c335410f844a057207dc15d044a) (ReplayFast.packedGroup 6 0xc6013800900da0b1c00888a903d20cfa013c08500fe111c01386e7006201f403485e10741024e00889b480fb1b9c00880b900fa0acc1ba87f7043901f600880b9002e177422383588063004405c872500ce02cc38f8813107a172400b80690a62151a013c4cf006206cc4a084cf006206cc013807d004e01cc03f80690776111c07484cf006206cc48983310376202c2ef88628063009c03f807300ce013c00880b9051a1a6403481270dd21bbc0ff8810804f004403f8447004e01b4039837b0172241434c8069024e1dc2013c35d056600c44a080270ea501fe04284cf01260d7406887230e9201fc01881b280ff22a400880b9051a290c37686bf0426039c052820900fe165a068c08501a200a429a801101ab1fd44da40d1805201b429a801101721fa4452822f0639024e0398093002202e429885350a5601a4376873100da033600b861d11a9024e0428073002202e4049802900da033437486e70dde07fc40f8413070a1acc482828d08ae040a066c02900da05d40428073002202e400b85c9019a0cc420980d10e4a22940dd40d180e600a40368085019a004405c8175002e17244808066819b004405c8175002e165c014806d0e3e22941c286bb09b20a34109822f0cf1024e042807300ce004405c87230dda1d243988699066201a407480170b9220f2042c271002601a42988175002207d405c4067802202e4042870d002601a40ba809300ce02862f085d680cf0214386801300cd024e042870d002601a43d280850e1a004c0ba80930d6e004405c81df00d224840398713076e119c29886e50072084c0ab4093810a1c3400980690a6205d406a4085810a1c3c04982b30e2e25040134093810a1c3c0368141010a1c3c3f2801101721b94049853100d2005c30e8597010a1c3c10782908127004405c86e50126021438787e9045e011a049c0850e1e0cdc1bd804f002202e40ba87910b4a1aac37286b7051a084c0ac4085802202e40428713005205d429a85a5047e0e1403684d90d6e1aac372828d041e005c47740858452013c00880b9010a244c152806d00d20a34286861d002e04543724085810a004405c81df0452013c26786cf0d6e18c40558217012601cc19888b108ae17242e881b30b5a167c29582270f2a082c0de8287051605dc38a88c90e2e250403483bb0732129c11c40938022024c05c4085802202e40ef8229009e1adc31880ab014201cc0048921010a01a4146850d0682187c30e838f10161fbc2d1879906c20cd4199821f050a15d42d7823102f6054c16e823d008a038a050c011017222c4405861f0fee189c036406780ce01a2049c0090256021203fc0170d3201a203ec0310e65013e00880b9099e13c42758073001206ca025c00900e500de1b7813b06e500c601b804f0062012a027c037009e0dec441822f1282009c36d404f806e012e3fb86d280630dec0184037806e0acc2d34037806e2504034403782ee24f40258217090600da025c91312ed00de1bd80110172077c40686e501ce005c0a24011809e042401b80d115060b2c1f78069019a02840f88011076a012c1dd815f00e5012e00883b507de01a40508055009601cc19c89b10c49004608483ef00d2004403f804f012601b40748868809704241f78069002201fc027809300da03a428486230a860eec4314037821200dc1b681050096063201bc109019a07c40278011120a0e241f7809300da01f419c8169006e24d40a7410982ea004c29a8109020a08bc1ec40cd819a05ac08440a180260282084c0d1074103660ad81ae819b03444c64093809e0344008852b05360332027c0930222013a068c10901b20b3c06881ed124901f6008806901d201cc49e801100fe01f2084c0d9025a0cdc084412d81b20434084c02501b3013c049c01301250286008886a81270fbc034404f80221c9c1f78027893e01a2008c011004e05d4009804f119a04143f68500809f009c0ba801300221c940278175002607f2027c02702ea004c0088104804f009c1f7806900260044103402787de01a40098011020a013c06f8725004e01b418c80a1012612bc0e1805504ae0ff4161899706861302049c47510f2061c468849c804f12b422c40118d320044049843701da27cc19c80d9026e01cc193811100d20a7c05d806d004e138c176813507390046049843701da27cc19c83fd021200340968011026e0e1429a845c826b1754284407d80fa09da088c337086d01f62718385015601f43594093827a091c1f5813d048e044412480370672024c09a413d827a10540e24011835600420e2c0ed0982015408882ff048a126a09ec33900aa0c041d9813d0b9506fe203886711a906e605c8706836701b43b14199853625920cbc4a101f504de1fe89f3026e04240064195802e1fc209ec1cf027a0c8c0034055852e0152097c4a9025d064629682f90faa09e425b800680e701cc3a184850e210636009806882fb06a4003415f82be0b44167893b03da17f4126415f85a20b3c49d81ed146205940cc4157903a0e5a0a7c2cf0331051e25a82e680630b441678337001213340188022813f156404f401380260b2400983a101df1fb40ab401381de09c400940ef81de0d24543801281df03bc3fb801281df004c004852b07ba02e4159834901de1f8c10e40ef81de14ac00940ef8026)))) (q (q (ReplayFast.packedGroup 6 0xae4033807f06c6027c06a8059004e01ac03d8095080e100403e847d00c228840dc80050063233401884af00aa001c0a480b501e204fa018c8cd0cca1254093811f022a0154003893b006103ae1e683cb05b1037e03d809f00fe076c06f8265021203fc309858d03f1037e04f807f012602fc04a8411095212ac02f409580fe009c28486230a86027c491844909320ed41e3806906fa023e167835b02ca0252035c07d03b6024c05f840b01d603cc224844f11b20f1c06f80690b120b3c255816500d6048c2b3808f09ea07e2079c5db0f7a0fa2075c10110a6042206fc7bd0836130c3d881e0816f12bc05b406580360192023c10d059e059402340db8f7a23e41f981a2812303ac1a3811700a6024408f807281b3166448581b8819f059402940ad8652076c05682030a16187c30e879f019e074c15440c785ca05e205bc1270929026e2818157022a09fa04cc03d00a6049c09b8156812f0c9404d80c6810709ac136832480df0e040e0405b8282242a02cc21b00ce084c031404781e6053a01ec12b025a0102015c0f10272093c265814e800b0014017805d00fd007603e847d00c10026025809f00f60024162835e800b00140d9802f055601fa002c02b00ce00140b38046800b02140418069000a00ac033803d0372016400e828d1062188c2a1805b03ce034202dc449013d011e042808300d200ac0338059012e027c023885080b3027c1da83c711e601fa01ec02b00ce07940418085005e01fc13a83b500de027c034807b0b1e2472015c01d000a020c0428507005606e4017807f1216016401e849905d101660f885fd05120c5427c815b0076042c522816e808f139c0fd402b808e0076002802f02d201fc0418069010a016c418861f109a00740dc890b076a0c5402081f3028900760428083000a00bc03f805b1062187c2c681650942128c0b5806700d20074049825b00b2048c2d7854d010a20c430f858d00d2062c04f836b005601a404288310c3e141c273879f0b6a11bc03e89a505d60b540e68317063e188c2a1861f0b6a0bac16f840b10ce19f41da805302ad016e0b482870132016c06c80db1216235c05b409981320b0c41a890b01b70a340dc40998a0e0732002c01d0106037c04c800501660276137813a800b007404180df013201840348085037202cc27384630b32187419785a30c3e178c3cf828d013e024c25184a102b206dc11b819b033a078c002805901b60f2407c809c82b3095c09dc503018b051409e816900810276207844c81330214030813b00d1020e059808509ce020c1378503076a05043e9809e810713740dc83f10106019c0b480c50141025e21180d080f305140c740598946065a01ec0d1013e06cc4858873076a219a00ec09700b207640ed806704d2088c0b38099003a00f40598503030e06140c6405983b6019c02c8079010602ca03cc09703b601e4033405983b6019c04b805900f309d4059405980c6076c033809f076a0d5c03c87a5036602740df805900f502760b3805280f30ed403481590932027c03d80d1013a01e20c7c13d0081063612981c701b1061e02b80d905310616007813c8277027c203832b07a5049609d8125000d05ee1df832b031d05de02f845082eb1b94242806682c3127c00840e9884e03a20afc39307f5056e1c983f6801b0e4c006400f8726003a0acc39307e901ce1d8807282af0eac039414f875a01ca079c0f300e505161f2807282870e9c03940eb81d601ca078c0f100e505061ef8072827b0f8c039413b886a01ca09cc42500e504de2108072826b107c039412d87b601ca095c3d700e504a61ea8072824f0c040394125886201ca08fc30300e5045617d807280a7014c039410d867201ca084c4f3004e223a081c293023d008e265802281df0cdc08640e9866e04a2073ca2500d1038e307809281bf018423f80a08023004410a40d5802208ea068c0110485025e00880968193004409240b980220bf2059c0111315029600889a28143004436e409f80221d32049c0110c7d0216008875a80ff00443b0407d80221c6203dc0110e6d01b6008839080d30044394406780221bca031c0110d8901860088754809f027c23940098022002403987370662090c01387610cea0e62017c0110d4d009e013848700121382013c011004e01cc2718929005e12b4031403183da04e2017c02f004e24a42df8060805f009c24a831b033d00a62968142804f002401384df0185009e00882410ec1004e008885d0e6d00460088013004e05ac0b3892d01da258c1678012804f00440b583a08027009c00982f100d1009e033801102d606c2008c011005e05d40138013005214d406a402f802202e401880a1006201b40138011017201a400986e7002e18740178011017201a401380130dce005c2ee859703ba1c8c018806d009e08cc03d86b908a2084c2f580c105b5013e01380690026024c018c027002202e400487f7097201a406f80130dce29843684027804e004405c80ef006214ac02781e90bad013e018852b00da14c40348027115203bc0748027002202e40fb861f0c3a0e3c40580170dd21acc06486708063009c3fa87e70495009e0138031009d009e03f8026809f009c490806900ce03a4027847d0ddd013e004892100d201b40278011017201f4284407f830a0b1a03ec1610c39) (q (ReplayFast.packedGroup 6 0x31c0378195034a0154082848500a218343de8165068622ac3ee80a280a3217c24f82570e2e0ff4013801e807718042ff87ef0f7a1dec062805b00be072c0d14035807e025c0b48172801f00fc1c0822b00b200d417188ab02ca05ca006c381029a03a419b80970106008402a80650076068402b8251001a003c03a80d2808f0cac023885e809f04d40948071050500fe01f8043890a026201fc22b017205d40048061007e0244027403f817205d4004805109a2180400b804b007e1c0435f808902221c8a01fc00900a208ac05c817509a2181c2a18601002e1fbc3e1804b007e02f414d83950086127c2b78727095a023201fc04b07760cdc08889bb01ea12b40988497099a10040b1807712ca00fc1bb409189a218043f784ab0096037430385430bfe201400b85ad0776127c25480c301f615d406f404f893e013c3a54051817e02e404880438012134430087ef02ea12ac02580dd0c0e150c03083bb0952043c028804302ed01461dd80510891030e39a804d0df902e600486150186134430085ff0fde162c3de877b104611c402f80910956042405c812e8167076c00b828d016500c6092803081130cac04440c5895612a4062810e81bf037c458811b104d02f605e86fb0d6a0cac3c54089877e1e2a023c089044100f6023803c804f060c258829703520742008c0270021036e01380da81bf009c10240dd804e0a8a06cc02702f5002e005815e81af009c08140d5804e1652067c027020d032601382f2818b009c47e40bd8016276a05cc027121102de01387c6816b009c06e40b3804e225a056c0270bc502a601383f28147009c284409d804e0e6204dc027073901fe005807e8133002c38d408d8f0205f424b404182520264020811f022a06a40464099821a04a40ab408d83da07ba02fc02701ad006e094810d00bd001e0e0811303da006c0038371107e06ac4b5405f80be01e605b83a480d7009c08e405d804e09941e8808d020d016e01387b0806b04d424c8370804f002c01340298156231a005c05d005202a4014809b001602d401a400b80521e9400581b300d2011404f40298132250404c800b013e00a40d9809b015a01e4203807b0662029402d84e904de140c28483b507e2187403589c881330aac0058069013e06cc04d80450131026e00580048133002c01480b5014900a60058029055606ca014c00b000a002c014806900ba027c53e8045013900a60058028802301a40ed806300da004417189c70372201c146863480f3002c03c81b3013e026403480a5008a02d204cc00b00f2029400581b3013e02b420384e9036901e6005801d0266002c0d9809f02d2044c0b28343013201e4092809a81330114034400b8556002a039c36b0e59002e053800b02e601cc00480b3014613442ff87bd0172277c20080c5013102e6051809c80e7028c05a80b300ba01cc2eb8a28816b242c03c813d008d02ce05180ad82821372051c0a3080e002411640a380ba02462428712808f011c09389c880e7027453e40418082053c0788006806f271c26682e3006d01c60748379066e01c2028c40500a101ae176890c80c3038c316405f81e204e40a74059893204d41b7404d809a12b402787810cca0aba012c0ef0049013e07b84ad009d014620481a28083049c0ab4011835a0dba004c2b90012004402e809e80230ae40048011005201a2008c01106c6002406a8045018a0102023c1a7139201540a18a08808b101c19582a6808300241a4801106c60ae406a80d91216140c06789a50c3a06e412b80bd00e500a6099800480230aac004c011008a0ae403f805901aa083c023816102d20184025807f00fa010403d800909020524014809f07761f12014c04d053614b421682b7043224ea004c04d053612541768029001101360d482b48083010417381470f5d010614d87bf0a4212040a480b5009a0394020830f01760b3402840478022011414d82b901aa0a8400284ad01ee2594173804e808b004415c807f004e011402f84ab008d017e03f80670372097402580b30502095404f40478572035415080470322027a023c2b900ce06e400b85dd0096016405f80d50776218c03d805f01ce0cac023405f81de0a3a023c3bb0c1a1684309858d109a019c0dc80170bba0974049825b11f6028c22880c900bd011615c801c806705a41f3401180d60d8c15c807f004e01f402c80d5041e00cc1da847d00c2023c07383d1077e0f3c00880450a15004606a8059011e039c15c807f004e019c049820f0c3a188c00b81b90122011c0088401026a01ec05684fc808b01fc1df828d008a06e2047c38701de023a023c0470133033c4d28156808b024400240338572019c1b1805900d601f406a820f08fa0014030807f144206e401381db0126123404888cd02ca026428480b90c3e18741318265095216b40b680330af216e40308099003e01ec19883990736178c16082f50ac60114000c00101c1007e1c0801b003d0266200841300f60e0400fc34300de007a048c14d012a0154048826b03a902460a6803d00a6045449d80910081014e4e880bb000e014c09c8156812b049c4e480bb013101ae1b182b900fe009c033805901aa027c035807b01be025420084070822103c07581a30f62187431180170a8606e422883b5078e011c03440eb857201fc04f809301d6) (ReplayFast.packedGroup 5 0x1ec209800300d2127c04281db00ba0002001c005000e06cc0068015001e004403f802f000e01fc033807b11aa18743f780dd095616b430f880b00fa104c198823508de12340ed8013015a018c001809d05da272405d83e70035000e198809300fe0ed41e0801b01f605442ba846d00060b5c1608367013602bc070401b81da1322006c00700360054002800f0022019c03f800d00d200bc03f81b3014212a411a809303b6035c02e8001082e10641564001891a0efc195846f014612a4255861f0c3a05740b680ad0b5a03642bc80b5013a0c4c160811900021552006c379066e003200dc005001e004400381b3003601ec198841311aa187c405801300c600740198068803b235430f884d04c201fa00dc00700ce003c00a8005002201fc01781db00fe009c0b28343003e10dc031806901161f2442a4005800e00140078011002a006c49d809500f2015401e802a803704ac08a809500a5005600381b300ce005403f4011800e027c0d9801b00d2004406880a3042201fa008c0070022029404f801b00d2003c0d9801d013e01a40368045093200da00ec00700fe06cc022802f119a00c2008c007013e01fc00d8069078e06cc00880d110ce028a008c00f000e027c00d80690366019c00e80450932004200ec00700fe019c0d981950372011401780270061006e003807d00361224050401b800e003c03381b300fe065401281b88033077412e80ce802b06540dc400f803a001e1158007032200fa006c00d006d001e021800902e6001c00780150dee1ba435984d10bfe201401486e90d6613442ff87bd01aa20143bd86010bda18b4115818b007e11bc02d80a901562784024819303121b8c2c085b90dca0afc00c879504160a1c0b8817f057605540a982bd016e032420086e700821bc200ac0a7001e001c00a84d10bfe201424286b700521c3a00ac22b007e00d401c801b002900e62428948806b1f440d2400f8c2a029c003800f006a00e408280610076134201cc22b007e00ce019808e806b121438780cd0df1003e115803f001e1f4403084d10c0217fc3f787bd034a041406284850e1e016c06d400f81de04a40c084c8800f0024007803500721bdc1cf86b30c5a134430080fd09521fbc3718007008e0412003c22b007e0de40748337000e211a01cc035001e029c0b9822b007e121435b80890e1a0de4074833701661be40038948806b1854115803f001e013c26886010b1600d403986c8806b05cc00ac4d10c021fbc25586070ae617fc3de858b00c200fc223818b090a1adc386803903b6021c06284a90afa005403580ca801f185400780a7045600fc01a81730702))) (q (ReplayFast.packedGroup 2 0x134003809f001e0004025807f0776019c0dc81dd002e00642cb85dd0102218c03d8131000a018c2248451080203043d38964800b249419b804b06fa02c401682d105420a74457800b004600840a5812080070004025800700fe027c1dd8067118206e2000c0070366019c049807f001e001400a8235001a) (q (ReplayFast.packedGroup 1 0x60b58009000e01fc000800f000609540174003800e01fc0178001001e12b4025800700fe027c1dd800500d2000c0cc840101b20da2002c001001e) (ReplayFast.packedGroup 0 0x180010142122403e400382e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470376 : (runProg 6 (evenMask 217) (s2470376,get4 s2470376 0) p2470376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h52 h54 h56 h58 h59 h64 h91 h96 h100 h113 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u118 := (R u54 Z2753 54)
  have u55 := (R u56 (R u54 (R u52 Z2860 52) 54) 56)
  have u40 := (R u56 (R u54 (R u52 Z2871 52) 54) 56)
  have u24 := (R u56 (R u54 (R u52 Z2872 52) 54) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u98 := (R (R (R (R u114 (R Z2588 u113 113) 114) u116 116) u118 118) u122 122)
  have u82 := (R (R (R (R u114 (R Z2589 u113 113) 114) u116 116) u118 118) u122 122)
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u18 := (R u82 Z845 82)
  have u34 := (R u98 Z1693 98)
  have good : Claims4 f s2470376 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1318 u122 122),Z2382,Z3859⟩,⟨Z421,Z1525,(R u52 Z2655 52),Z3982⟩,⟨(R u6 Z648 6),Z1892,(R (R Z3208 u118 118) u125 125),Z4082⟩,⟨Z928,Z2256,Z3505,Z928⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1391,Z2410,Z3884⟩,⟨(R Z472 u66 66),Z1575,(R u56 (R u54 Z2756 54) 56),Z4005⟩,⟨(R u7 Z697 7),(R u71 Z2003 71),(R (R Z3263 u123 123) u125 125),Z4114⟩,⟨Z1032,Z2304,Z3589,Z1032⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z1460,Z2432,Z3935⟩,⟨Z528,(R u1 Z1659 1),(R u57 Z2923 57),Z4026⟩,⟨Z739,(R u121 Z2104 121),Z3328,Z4135⟩,⟨(R u71 Z1142 71),Z2337,Z3712,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1491,Z2486,Z3961⟩,⟨(R Z601 u5 5),Z1784,(R u57 Z3110 57),Z4047⟩,⟨(R u65 Z832 65),(R (R Z2193 u44 44) u59 59),Z3386,Z4165⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2362,Z3762,(R u57 (R u27 Z1231 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u27 Z1345 27) u59 59),Z2386,Z3866⟩,⟨Z434,(R u27 Z1545 27),(R u56 (R u52 Z2666 52) 56),Z3988⟩,⟨(R u70 Z667 70),Z1905,(R (R (R Z3232 u55 55) u59 59) u64 64),Z4088⟩,⟨(R Z950 u91 91),Z2265,Z3563,(R Z950 u91 91)⟩⟩,⟨⟨Z161,Z1416,Z2414,Z3903⟩,⟨Z481,(R u96 Z1620 96),(R u56 (R u54 Z2767 54) 56),Z4011⟩,⟨(R u7 Z704 7),(R u57 Z2067 57),Z3296,Z4120⟩,⟨Z1045,Z2315,Z3602,Z1045⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1468,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3945⟩,⟨(R Z552 u44 44),(R u65 Z1679 65),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4031⟩,⟨(R u96 Z771 96),Z2117,Z3339,Z4141⟩,⟨(R u71 Z1152 71),Z2342,Z3718,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1508 96),(R u57 Z2505 57),Z3968⟩,⟨Z613,(R Z1795 u100 100),(R u57 Z3117 57),Z4053⟩,⟨(R u114 (R u82 Z884 82) 114),Z2201,Z3417,(R u114 (R u82 Z884 82) 114)⟩,⟨(R u121 Z1252 121),Z2367,Z3773,(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u27 Z1377 27),Z2392,Z3875⟩,⟨Z448,Z1550,(R Z2726 u55 55),Z3994⟩,⟨(R u70 Z674 70),(R u70 Z1940 70),(R (R Z3237 u55 55) u59 59),(R Z4104 u100 100)⟩,⟨Z983,(R Z2275 u100 100),Z3569,Z983⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u96 Z1420 96),Z2419,(R Z3915 u100 100)⟩,⟨Z496,(R u96 Z1629 96),Z2845,Z4015⟩,⟨(R u71 Z721 71),(R u57 Z2076 57),(R u96 Z3303 96),Z4124⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z2327 u125 125),Z3652,(R u54 (R u6 Z1067 6) 54)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1478 u125 125),(R (R (R Z2461 u40 40) u44 44) u64 64),Z3951⟩,⟨Z574,(R u114 (R u98 Z1736 98) 114),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4037⟩,⟨Z792,(R (R (R Z2141 u34 34) u44 44) u58 58),Z3373,Z4146⟩,⟨Z1158,Z2348,Z3724,Z1158⟩⟩,⟨⟨(R u65 Z396 65),Z1512,Z2639,Z3974⟩,⟨Z622,Z1866,(R u57 Z3124 57),Z4058⟩,⟨Z898,(R Z2219 u123 123),Z3434,Z898⟩,⟨Z1269,Z2372,Z3830,Z1269⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u27 Z1384 27),Z2398,Z3880⟩,⟨Z459,(R u96 Z1563 96),(R (R Z2750 u118 118) u125 125),Z3998⟩,⟨Z686,(R u71 Z1997 71),(R (R Z3258 u123 123) u125 125),(R Z4110 u100 100)⟩,⟨Z1015,Z2297,Z3575,Z1015⟩⟩,⟨⟨(R u70 Z273 70),Z1451,Z2424,Z3923⟩,⟨(R Z521 u91 91),(R u96 Z1637 96),Z2850,Z4021⟩,⟨(R u71 Z729 71),(R u121 Z2096 121),Z3318,Z4130⟩,⟨Z1110,Z2331,Z3670,Z1110⟩⟩,⟨⟨(R u71 Z312 71),Z1486,Z2473,Z3957⟩,⟨Z580,Z1751,(R (R Z3101 u122 122) u123 123),Z4042⟩,⟨(R u82 (R u65 Z821 65) 82),(R u98 Z2154 98),Z3380,Z4157⟩,⟨Z1216,Z2358,Z3756,Z1216⟩⟩,⟨⟨(R u65 Z409 65),Z1517,(R (R Z2646 u113 113) u123 123),Z3978⟩,⟨(R u6 Z635 6),Z1884,Z3200,(R Z4078 u100 100)⟩,⟨(R u27 Z909 27),Z2250,Z3446,(R u27 Z909 27)⟩,⟨(R (R Z1294 u18 18) u58 58),Z2378,Z3840,(R (R Z1294 u18 18) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u27 Z1328 27),Z2383,Z3860⟩,⟨Z425,Z1526,(R u52 Z2657 52),Z3983⟩,⟨(R u6 Z651 6),Z1895,(R (R (R Z3209 u118 118) u122 122) u125 125),Z4084⟩,⟨Z931,Z2259,Z3517,Z931⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1413 96),Z2411,Z3885⟩,⟨(R Z473 u66 66),Z1576,(R u56 (R u54 Z2757 54) 56),Z4006⟩,⟨(R u7 Z700 7),(R u71 Z2004 71),Z3291,Z4115⟩,⟨Z1034,Z2306,Z3591,Z1034⟩⟩,⟨⟨(R u7 Z295 7),Z1462,Z2433,Z3937⟩,⟨Z530,(R u98 (R u65 Z1670 65) 98),(R u57 Z2924 57),Z4027⟩,⟨Z746,(R u121 Z2106 121),Z3331,Z4137⟩,⟨(R u71 Z1146 71),Z2339,Z3713,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1499,(R u57 Z2499 57),Z3963⟩,⟨(R Z602 u5 5),Z1786,(R u57 Z3111 57),Z4049⟩,⟨(R u65 Z835 65),(R (R Z2194 u44 44) u59 59),Z3388,Z4166⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2363,Z3763,(R u57 (R u27 Z1232 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u27 Z1346 27) u59 59),Z2388,Z3868⟩,⟨Z437,(R u27 Z1546 27),(R u52 Z2667 52),(R Z3991 u100 100)⟩,⟨(R u70 Z668 70),(R u54 (R u6 Z1915 6) 54),(R (R (R Z3233 u55 55) u59 59) u64 64),Z4089⟩,⟨Z951,Z2268,Z3564,Z951⟩⟩,⟨⟨Z162,Z1417,Z2415,Z3905⟩,⟨(R u27 Z484 27),(R u96 Z1622 96),(R u56 (R u54 Z2768 54) 56),Z4012⟩,⟨(R u7 Z706 7),(R u57 Z2070 57),(R u96 Z3297 96),Z4121⟩,⟨Z1048,(R Z2323 u125 125),Z3613,Z1048⟩⟩,⟨⟨(R u71 Z301 71),Z1471,(R (R Z2458 u44 44) u64 64),Z3946⟩,⟨(R Z553 u44 44),(R u65 Z1681 65),(R u121 Z2944 121),Z4032⟩,⟨(R u96 Z777 96),Z2124,Z3341,Z4142⟩,⟨(R u71 Z1153 71),Z2343,Z3719,(R u71 Z1153 71)⟩⟩,⟨⟨Z368,(R u96 Z1509 96),(R u57 Z2506 57),Z3969⟩,⟨Z616,(R (R (R Z1821 u34 34) u40 40) u44 44),(R u57 Z3118 57),Z4054⟩,⟨(R u114 (R u82 Z886 82) 114),Z2203,Z3424,(R u114 (R u82 Z886 82) 114)⟩,⟨(R u121 Z1260 121),Z2368,Z3774,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u27 Z1378 27),Z2394,Z3876⟩,⟨Z450,(R u27 Z1552 27),Z2742,Z3995⟩,⟨(R u70 Z677 70),(R u98 (R u70 Z1944 70) 98),Z3245,(R Z4105 u100 100)⟩,⟨(R Z1002 u116 116),Z2276,Z3570,(R Z1002 u116 116)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1421,Z2420,Z3917⟩,⟨Z504,(R u96 Z1634 96),Z2846,Z4016⟩,⟨(R u71 Z723 71),(R u57 Z2078 57),(R u96 Z3306 96),Z4126⟩,⟨(R u54 (R u6 Z1077 6) 54),(R Z2328 u125 125),Z3653,(R u54 (R u6 Z1077 6) 54)⟩⟩,⟨⟨(R u71 Z309 71),(R Z1479 u125 125),Z2462,Z3952⟩,⟨Z575,(R (R u98 (R Z1741 u66 66) 98) u100 100),Z3097,Z4038⟩,⟨(R u1 Z804 1),(R (R (R Z2143 u34 34) u44 44) u58 58),Z3375,Z4153⟩,⟨(R u96 Z1194 96),Z2351,Z3735,(R u96 Z1194 96)⟩⟩,⟨⟨(R u65 Z403 65),Z1513,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3975⟩,⟨Z625,(R Z1874 u5 5),Z3158,Z4060⟩,⟨(R u27 Z900 27),(R Z2220 u123 123),Z3437,(R u27 Z900 27)⟩,⟨(R (R Z1291 u18 18) u58 58),Z2374,Z3833,(R (R Z1291 u18 18) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u27 Z1385 27),Z2399,Z3881⟩,⟨Z460,(R u96 Z1564 96),(R (R (R Z2751 u113 113) u118 118) u125 125),Z3999⟩,⟨(R u7 Z691 7),(R u71 Z1999 71),(R (R Z3259 u123 123) u125 125),(R Z4111 u100 100)⟩,⟨Z1019,Z2299,Z3577,Z1019⟩⟩,⟨⟨(R u70 Z277 70),Z1453,Z2425,Z3927⟩,⟨(R Z525 u91 91),(R u96 Z1638 96),(R Z2855 u120 120),Z4022⟩,⟨(R u71 Z730 71),(R u121 Z2098 121),Z3319,Z4131⟩,⟨(R u7 Z1124 7),Z2332,Z3707,(R u7 Z1124 7)⟩⟩,⟨⟨(R u71 Z313 71),Z1487,Z2483,Z3958⟩,⟨Z583,Z1754,(R (R (R Z3102 u116 116) u122 122) u123 123),Z4043⟩,⟨(R u82 (R u65 Z824 65) 82),(R Z2166 u122 122),Z3382,Z4159⟩,⟨(R u57 (R u27 Z1220 27) 57),Z2359,Z3758,(R u57 (R u27 Z1220 27) 57)⟩⟩,⟨⟨(R u65 Z411 65),(R u96 Z1520 96),(R u56 (R u52 Z2652 52) 56),Z3979⟩,⟨(R u6 Z638 6),Z1886,(R (R (R Z3205 u118 118) u122 122) u125 125),Z4079⟩,⟨(R u27 Z913 27),Z2252,Z3469,(R u27 Z913 27)⟩,⟨Z1301,Z2379,Z3841,Z1301⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u27 Z1334 27),Z2384,Z3861⟩,⟨Z431,Z1532,(R u56 (R u52 Z2664 52) 56),Z3984⟩,⟨(R u70 Z661 70),(R Z1900 u69 69),(R (R Z3210 u118 118) u122 122),Z4085⟩,⟨Z937,Z2261,Z3524,Z937⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1414 96),Z2412,Z3886⟩,⟨Z474,(R Z1586 u91 91),(R u54 Z2761 54),Z4009⟩,⟨(R u7 Z701 7),(R (R Z2060 u100 100) u120 120),Z3293,Z4117⟩,⟨Z1035,Z2309,Z3593,Z1035⟩⟩,⟨⟨(R u7 Z296 7),Z1465,Z2434,Z3942⟩,⟨Z533,(R u98 (R u65 Z1673 65) 98),(R u57 Z2926 57),Z4029⟩,⟨(R Z760 u32 32),(R u121 Z2107 121),Z3333,Z4138⟩,⟨(R u71 Z1148 71),Z2340,Z3715,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1500,(R u57 Z2502 57),Z3964⟩,⟨Z609,Z1789,(R u57 Z3112 57),(R Z4051 u100 100)⟩,⟨(R u114 (R u82 Z875 82) 114),(R (R Z2195 u44 44) u59 59),Z3390,Z4167⟩,⟨(R u121 Z1249 121),Z2365,Z3765,(R u121 Z1249 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u27 Z1348 27) u59 59),Z2389,Z3873⟩,⟨Z440,(R u27 Z1547 27),Z2700,(R Z3992 u100 100)⟩,⟨(R u70 Z670 70),(R u54 (R u6 Z1925 6) 54),(R (R Z3234 u59 59) u64 64),(R Z4102 u100 100)⟩,⟨(R u82 Z978 82),(R Z2271 u100 100),Z3566,(R u82 Z978 82)⟩⟩,⟨⟨Z164,(R u96 Z1418 96),Z2416,Z3907⟩,⟨(R u27 Z490 27),(R u96 Z1626 96),Z2843,Z4013⟩,⟨(R u71 Z714 71),(R u57 Z2072 57),(R u96 Z3300 96),Z4122⟩,⟨(R Z1051 u69 69),(R Z2325 u125 125),Z3620,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1476 u125 125),(R (R Z2459 u40 40) u64 64),Z3947⟩,⟨Z562,(R u114 (R u98 Z1725 98) 114),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z4034⟩,⟨(R u96 Z784 96),(R (R (R Z2138 u34 34) u44 44) u58 58),Z3353,Z4144⟩,⟨(R u71 Z1155 71),Z2345,Z3721,(R u71 Z1155 71)⟩⟩,⟨⟨(R u1 Z373 1),(R u96 Z1510 96),(R Z2511 u50 50),Z3970⟩,⟨Z618,Z1852,(R u57 Z3122 57),Z4055⟩,⟨(R u114 (R u82 Z889 82) 114),Z2214,Z3432,(R u114 (R u82 Z889 82) 114)⟩,⟨(R u121 Z1261 121),Z2369,Z3803,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u27 Z1379 27),Z2395,Z3878⟩,⟨Z451,(R u27 Z1553 27),(R (R (R Z2747 u113 113) u118 118) u125 125),Z3996⟩,⟨(R u70 Z679 70),(R u98 (R u70 Z1949 70) 98),Z3246,(R Z4107 u100 100)⟩,⟨Z1004,Z2280,Z3572,Z1004⟩⟩,⟨⟨(R u70 Z271 70),Z1428,Z2421,Z3919⟩,⟨Z507,(R u96 Z1635 96),Z2847,Z4018⟩,⟨(R u71 Z726 71),(R u57 Z2080 57),(R u96 Z3309 96),Z4127⟩,⟨(R u82 (R u70 Z1089 70) 82),Z2329,Z3654,(R u82 (R u70 Z1089 70) 82)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1480 u125 125),Z2464,(R Z3955 u100 100)⟩,⟨Z578,Z1746,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4039⟩,⟨(R u1 Z808 1),(R u98 Z2145 98),Z3376,Z4155⟩,⟨(R u96 Z1200 96),Z2356,Z3739,(R u96 Z1200 96)⟩⟩,⟨⟨(R u65 Z405 65),Z1514,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3976⟩,⟨(R Z627 u69 69),(R Z1875 u5 5),(R u54 Z3178 54),Z4061⟩,⟨(R u27 Z903 27),(R Z2221 u123 123),Z3441,(R u27 Z903 27)⟩,⟨(R Z1292 u58 58),Z2376,Z3835,(R Z1292 u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1389,Z2401,Z3882⟩,⟨Z463,(R u96 Z1569 96),(R (R Z2752 u113 113) u125 125),Z4000⟩,⟨(R u7 Z694 7),(R u71 Z2000 71),(R (R Z3260 u123 123) u125 125),(R Z4112 u100 100)⟩,⟨Z1022,Z2302,Z3578,Z1022⟩⟩,⟨⟨(R u70 Z278 70),Z1454,Z2427,Z3929⟩,⟨(R Z526 u91 91),(R u96 Z1639 96),(R Z2856 u120 120),Z4023⟩,⟨(R u71 Z732 71),(R u121 Z2100 121),Z3320,Z4132⟩,⟨(R u7 Z1127 7),Z2333,Z3708,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1488,Z2484,Z3959⟩,⟨Z590,Z1769,(R (R Z3104 u116 116) u122 122),Z4045⟩,⟨(R u82 (R u65 Z826 65) 82),Z2170,Z3384,Z4160⟩,⟨(R u57 Z1223 57),Z2360,Z3759,(R u57 Z1223 57)⟩⟩,⟨⟨(R u65 Z412 65),(R u96 Z1522 96),(R u56 (R u52 Z2653 52) 56),Z3980⟩,⟨(R u6 Z642 6),Z1889,(R (R (R Z3206 u118 118) u122 122) u125 125),Z4080⟩,⟨(R u27 Z916 27),Z2253,Z3470,(R u27 Z916 27)⟩,⟨(R u82 Z1306 82),Z2380,Z3854,(R u82 Z1306 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u27 Z1344 27) u59 59),Z2385,Z3863⟩,⟨Z433,Z1534,(R u56 (R u52 Z2665 52) 56),Z3987⟩,⟨(R u70 Z664 70),(R Z1901 u69 69),Z3211,Z4087⟩,⟨(R Z945 u91 91),Z2262,Z3540,(R Z945 u91 91)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1415,Z2413,Z3896⟩,⟨(R u27 Z477 27),(R u96 Z1614 96),(R u54 Z2762 54),Z4010⟩,⟨(R u7 Z703 7),Z2064,(R u96 Z3294 96),Z4118⟩,⟨Z1039,Z2311,Z3596,Z1039⟩⟩,⟨⟨(R u7 Z297 7),Z1466,Z2435,Z3943⟩,⟨(R Z551 u44 44),(R u98 (R u65 Z1675 65) 98),(R u57 Z2928 57),Z4030⟩,⟨(R Z763 u32 32),(R u121 Z2109 121),Z3337,Z4139⟩,⟨(R u71 Z1150 71),Z2341,Z3716,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1502 u32 32),(R u57 Z2503 57),Z3967⟩,⟨Z610,(R Z1794 u100 100),(R u57 Z3116 57),Z4052⟩,⟨(R u114 (R u82 Z880 82) 114),(R Z2196 u59 59),Z3415,(R u114 (R u82 Z880 82) 114)⟩,⟨(R u121 Z1251 121),Z2366,Z3769,(R u121 Z1251 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1375,Z2390,Z3874⟩,⟨Z443,Z1549,(R u54 Z2707 54),Z3993⟩,⟨(R u70 Z673 70),(R u98 (R u70 Z1938 70) 98),(R (R (R Z3236 u55 55) u59 59) u64 64),(R Z4103 u100 100)⟩,⟨(R u82 Z979 82),Z2272,Z3568,(R u82 Z979 82)⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),(R u96 Z1419 96),Z2418,Z3911⟩,⟨(R u27 Z493 27),(R u96 Z1628 96),Z2844,Z4014⟩,⟨(R u71 Z717 71),(R u57 Z2074 57),Z3302,Z4123⟩,⟨(R Z1053 u69 69),(R Z2326 u125 125),Z3642,(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1477 u125 125),(R (R (R Z2460 u40 40) u44 44) u64 64),Z3948⟩,⟨Z566,(R u114 (R u98 Z1727 98) 114),Z3052,(R Z4036 u100 100)⟩,⟨Z787,(R (R Z2140 u44 44) u58 58),Z3372,Z4145⟩,⟨(R u71 Z1156 71),Z2346,Z3722,(R u71 Z1156 71)⟩⟩,⟨⟨(R u1 Z379 1),(R u96 Z1511 96),Z2594,Z3973⟩,⟨Z619,Z1860,(R u57 Z3123 57),Z4057⟩,⟨(R u82 (R Z892 u66 66) 82),(R Z2217 u123 123),Z3433,(R u82 (R Z892 u66 66) 82)⟩,⟨(R Z1263 u91 91),Z2371,Z3823,(R Z1263 u91 91)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u27 Z1383 27),Z2396,Z3879⟩,⟨Z454,(R u96 Z1562 96),(R (R (R Z2748 u113 113) u118 118) u125 125),Z3997⟩,⟨Z682,Z1958,Z3247,(R Z4108 u100 100)⟩,⟨Z1006,Z2283,Z3574,Z1006⟩⟩,⟨⟨(R u70 Z272 70),Z1450,Z2422,Z3921⟩,⟨Z513,(R u96 Z1636 96),Z2849,(R Z4020 u100 100)⟩,⟨(R u71 Z727 71),(R u121 Z2093 121),Z3317,Z4129⟩,⟨(R u70 Z1091 70),Z2330,Z3656,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1481,Z2468,(R Z3956 u100 100)⟩,⟨Z579,Z1748,(R (R (R Z3100 u116 116) u122 122) u123 123),Z4040⟩,⟨(R u1 Z811 1),(R u98 Z2148 98),Z3378,Z4156⟩,⟨(R Z1212 u120 120),Z2357,Z3746,(R Z1212 u120 120)⟩⟩,⟨⟨(R u65 Z408 65),Z1516,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3977⟩,⟨(R Z628 u69 69),Z1880,(R (R Z3181 u58 58) u64 64),Z4062⟩,⟨(R u27 Z907 27),(R Z2222 u123 123),Z3443,(R u27 Z907 27)⟩,⟨(R (R Z1293 u18 18) u58 58),Z2377,Z3837,(R (R Z1293 u18 18) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1390,Z2409,Z3883⟩,⟨(R Z468 u66 66),(R u96 Z1570 96),(R u56 (R u54 Z2755 54) 56),Z4004⟩,⟨(R u7 Z695 7),(R u71 Z2002 71),(R Z3261 u125 125),Z4113⟩,⟨(R Z1027 u5 5),Z2303,Z3579,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 Z279 70),Z1459,Z2430,Z3933⟩,⟨Z527,(R u1 Z1656 1),(R Z2857 u120 120),Z4024⟩,⟨Z735,(R u121 Z2102 121),Z3321,Z4134⟩,⟨(R (R Z1132 u24 24) u55 55),Z2335,Z3710,(R (R Z1132 u24 24) u55 55)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1490,Z2485,Z3960⟩,⟨Z599,Z1772,(R u57 Z3106 57),Z4046⟩,⟨(R u65 Z830 65),(R (R Z2191 u44 44) u59 59),Z3385,Z4161⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2361,Z3760,(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨Z417,(R u96 Z1523 96),(R u56 (R u52 Z2654 52) 56),Z3981⟩,⟨(R u6 Z644 6),Z1890,(R (R Z3207 u122 122) u125 125),Z4081⟩,⟨Z921,Z2255,Z3472,Z921⟩,⟨Z1307,Z2381,Z3858,Z1307⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470376 ok2470376)
