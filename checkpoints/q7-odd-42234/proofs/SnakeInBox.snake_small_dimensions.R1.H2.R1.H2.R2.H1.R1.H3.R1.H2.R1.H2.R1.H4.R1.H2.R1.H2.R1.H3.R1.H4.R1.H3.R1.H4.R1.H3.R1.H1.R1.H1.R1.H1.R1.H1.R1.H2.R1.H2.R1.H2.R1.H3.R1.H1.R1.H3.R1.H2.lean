import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2466245 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3244363) (lf 548883) (lf 548883)) (lf 92370185240710) (lf 8338874188302428700867) (lf 68726792478765)) (node (node (lf 270353) (lf 3539321) (lf 270353) (lf 270353)) (lf 11879686309) (lf 15906480325) (lf 132507192074417)) (node (node (lf 18143619768341) (lf 15704342535) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136125460) (lf 990910679573217428) (lf 210015244632126)) (node (node (lf 10805829783) (lf 12482838586) (lf 10805829783) (lf 10805829783)) (lf 8389107765) (lf 811043) (lf 3408153))) (node (node (node (lf 303109) (lf 3490135) (lf 303109) (lf 303109)) (lf 128105521160357) (lf 598087) (lf 16175177933)) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 14966972615) (lf 2023635)) (node (node (lf 7969822186296669536392) (lf 12482723857) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3422871575) (lf 190221619183690) (lf 1153061708313116862)) (node (node (lf 88521290481808) (lf 128657088397396) (lf 88521290481808) (lf 88521290481808)) (lf 1135011022429847708) (lf 15637979301) (lf 3408169))) (node (node (node (lf 40134926082057) (lf 3424615) (lf 40134926082057) (lf 40134926082057)) (lf 10994520702001000833058) (lf 58829979623499) (lf 69826572574767)) (node (node (lf 46732801155093) (lf 1089608) (lf 46732801155093) (lf 46732801155093)) (lf 3288703017) (lf 131955422757008) (lf 141303956299961)) (node (node (lf 102815008776339) (lf 17046683665) (lf 102815008776339) (lf 102815008776339)) (lf 94902964506261946789871642) (lf 999920078253867210) (lf 3260675)) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (lf 8523341855) (lf 16712081641) (lf 3506485))) (node (node (node (lf 1679533) (lf 3482023) (lf 1679533) (lf 1679533)) (lf 1053944579064422562) (lf 1053955576194228418) (lf 1080995317913600174)) (node (node (lf 7822122132367603810436) (lf 1105937) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187603) (lf 981901281160872082) (lf 25502392380)) (node (node (lf 14832345243) (lf 116559507521576) (lf 14832345243) (lf 14832345243)) (lf 855787295844221082) (lf 1135028616360984732) (lf 3244301)) (node (lf 11611218085) (lf 1597507) (lf 131407546245291) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 46734412161093) (lf 13429788191944845393964)) (node (node (lf 1319057) (lf 3391869) (lf 1319057) (lf 1319057)) (lf 15906218149) (lf 5436465227) (lf 132506789224625)) (node (node (lf 1261025489527685140) (lf 16643981319) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101716973740197) (lf 5570617367) (lf 141304358953183)) (node (node (lf 12819095707) (lf 131953878499386) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 1859779) (lf 3162395))) (node (node (node (lf 1351813) (lf 3440987) (lf 1351813) (lf 1351813)) (lf 128105521160329) (lf 13356253318) (lf 16980484301)) (node (node (lf 10403111059) (lf 1187845) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 1712209) (lf 1728691)) (node (node (lf 32437673631771) (lf 14227767313) (lf 32437673631771) (lf 32437673631771)) (lf 170427658059798) (lf 1558295504352788506) (lf 141304358969585)) (node (node (lf 2885984291) (lf 139652204838996) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 127558517031076) (lf 3522857))) (node (node (node (lf 756683911430455428) (lf 3359083) (lf 756683911430455428) (lf 756683911430455428)) (lf 129204361732267) (lf 12175328513094859710530) (lf 8523735119)) (node (node (lf 83418980840616371454885892) (lf 14630821978) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97318524526761) (lf 5704933443) (lf 141303956185305)) (node (node (lf 837756402579759250) (lf 102264782405656) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834533905444192282) (lf 999919527894007962) (lf 3449251)) (node (lf 1351717) (lf 139650796044462) (lf 136355549880488) (lf 3424567))) (node (node (node (lf 1302673) (lf 3391859) (lf 1302673) (lf 1302673)) (lf 7315234859) (lf 7315497035) (lf 62129856946257)) (node (node (lf 1677910035) (lf 11274616839) (lf 1677910035) (lf 1677910035)) (lf 3959840803) (lf 186922681647124) (lf 141304224653533)) (node (node (lf 12684861589) (lf 136350717116456) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 122610177917086) (lf 3162383)) (node (lf 1368103) (lf 6644342851) (lf 131407411765419) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (lf 1333091880732508196) (lf 14295802051) (lf 132507057873101)) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 119307280507017) (lf 17046683655) (lf 119307280507017) (lf 119307280507017)) (lf 103916265447589) (lf 22951804950) (lf 141304358756543)) (node (node (lf 14966841503) (lf 14227767368) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 15906709731) (lf 3359011))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (lf 8560118005452542083208) (lf 44535120437257) (lf 7584211051)) (node (node (lf 14161240211) (lf 10201636888) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 5436448841) (lf 2039929)) (node (node (lf 10404224882845128286226) (lf 15704342545) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280873) (lf 122610379350171) (lf 141304291852528)) (node (node (lf 6644097059) (lf 138553095848026) (lf 6644097059) (lf 6644097059)) (lf 516127) (lf 7449894951) (lf 3440941))) (node (node (node (lf 1286289) (lf 3309933) (lf 1286289) (lf 1286289)) (lf 102816082649251) (lf 120410282221763) (lf 132507192090831)) (node (node (lf 99516339626131) (lf 16107217008) (lf 99516339626131) (lf 99516339626131)) (lf 797232803100295312) (lf 679955) (lf 1153058410315186392)) (node (node (lf 1946378261) (lf 128653061865496) (lf 1946378261) (lf 1946378261)) (lf 103916399648939) (lf 139103053766861) (lf 3383707)) (node (lf 10773096719422698307588) (lf 4228358193) (lf 59930564976683) (lf 3359035))) (node (node (node (lf 1433735) (lf 3539315) (lf 1433735) (lf 1433735)) (lf 4094009381) (lf 14027432139) (lf 1657386792662171696)) (node (node (lf 2080563219) (lf 12482723847) (lf 2080563219) (lf 2080563219)) (lf 12148170899) (lf 119311307530437) (lf 140754468831452)) (node (node (lf 1302559) (lf 12080185396) (lf 1302559) (lf 1302559)) (lf 8389107771) (lf 2883664) (lf 3293455)) (node (lf 3154452519) (lf 6644392003) (lf 1071986469458493610) (lf 3375433)))) (node (node (node (node (lf 873787397950718084) (lf 3359063) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289447) (lf 4899528771) (lf 15906726061)) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 14966989007) (lf 811059)) (node (node (lf 119307817394313) (lf 11274616849) (lf 119307817394313) (lf 119307817394313)) (lf 846777897163571348) (lf 14564360344) (lf 140203773386943)) (node (node (lf 270367) (lf 16643981384) (lf 270367) (lf 270367)) (lf 139100905971869) (lf 15906660517) (lf 3195173))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (lf 58827026571307) (lf 1477224663142154248) (lf 8523751535)) (node (node (lf 46730922074131) (lf 12080685108) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 101553901283135817486237712) (lf 3080313)) (node (node (lf 120407194837147) (lf 16643981329) (lf 120407194837147) (lf 120407194837147)) (lf 136351858458792) (lf 122610245066955) (lf 3195139)) (node (node (lf 11476967587) (lf 138554169589866) (lf 11476967587) (lf 11476967587)) (lf 4228341807) (lf 196819964149798) (lf 3375413))) (node (node (node (lf 1417349) (lf 3375473) (lf 1417349) (lf 1417349)) (lf 837765199746654370) (lf 129206509461699) (lf 140203773485263)) (node (node (lf 117108525703317) (lf 16912523388) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 14295916739) (lf 1153058409375531192)) (node (node (lf 4093878293) (lf 139648178307096) (lf 4093878293) (lf 4093878293)) (lf 105015911276699) (lf 1135028616763703500) (lf 3260681)) (node (lf 11342749859) (lf 175926021685296) (lf 13355938164705535279146) (lf 3277117))) (node (node (node (lf 1695919) (lf 3424633) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 14027432133) (lf 132507192107241)) (node (node (lf 83573018345606) (lf 14227767303) (lf 83573018345606) (lf 83573018345606)) (lf 1482805) (lf 121510599237829) (lf 2089087)) (node (node (lf 2080595991) (lf 131953475846196) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 23622975520) (lf 3227925)) (node (lf 319523) (lf 15235326147) (lf 68727060930667) (lf 3490121))))) (node (node (node (node (node (lf 548899) (lf 3260747) (lf 548899) (lf 548899)) (lf 95668787273862) (lf 1613893) (lf 68727060930637)) (node (node (lf 401425) (lf 3187075) (lf 401425) (lf 401425)) (lf 12685025453) (lf 15906611405) (lf 141303419347177)) (node (node (lf 13745439023113) (lf 15704580202) (lf 13745439023113) (lf 13745439023113)) (lf 1387137825643986964) (lf 972894631594852500) (lf 210015244632126)) (node (node (lf 12819112095) (lf 116560715481146) (lf 12819112095) (lf 12819112095)) (lf 8389107757) (lf 7181459523) (lf 3424537))) (node (node (node (lf 565253) (lf 3539287) (lf 565253) (lf 565253)) (lf 128104447385737) (lf 5302181955) (lf 16175177901)) (node (node (lf 10403094675) (lf 1105925) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 16040714439) (lf 2023603)) (node (node (lf 7969822190145161576584) (lf 12483436602) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228177943) (lf 1558295504352788506) (lf 1148553160883421374)) (node (node (lf 88521156264080) (lf 131955623329876) (lf 88521156264080) (lf 88521156264080)) (lf 1135011022027194524) (lf 15906414757) (lf 3424553))) (node (node (node (lf 79790579942186610048679940) (lf 3457383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10994736874783114616866) (lf 58829979639883) (lf 8523735147)) (node (node (lf 46732801187861) (lf 14227767301) (lf 46732801187861) (lf 46732801187861)) (lf 7583703085) (lf 1728595) (lf 136905775456473)) (node (node (lf 120407194820755) (lf 17046839422) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051498) (lf 999920078253867162) (lf 3326211)) (node (node (lf 12013887651) (lf 138555109113976) (lf 12013887651) (lf 12013887651)) (lf 140200551866543) (lf 16175145129) (lf 3522869))) (node (node (node (lf 918828892453732484) (lf 3506545) (lf 918828892453732484) (lf 918828892453732484)) (lf 1417261) (lf 1679437) (lf 1144046262788145326)) (node (node (lf 7822230218758660702340) (lf 1187975) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 483379) (lf 1744981) (lf 208915598770236)) (node (node (lf 10805813397) (lf 119858042454056) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 140202699612367) (lf 3260685)) (node (lf 12148088997) (lf 4765294659) (lf 130307900137643) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 11953832472922519257092) (lf 13429788193594314162220)) (node (node (lf 1450129) (lf 3416479) (lf 1450129) (lf 1450129)) (lf 15906349229) (lf 5436465223) (lf 9445818464107210014928)) (node (node (lf 1261021641035644936) (lf 16644104312) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103915996995749) (lf 22951903302) (lf 141304358953151)) (node (node (lf 14966579355) (lf 136351925076026) (lf 14966579355) (lf 14966579355)) (lf 95509714816837451367415836) (lf 1859747) (lf 3195163))) (node (node (node (lf 1613957) (lf 3490139) (lf 1613957) (lf 1613957)) (lf 6789194545579406164104) (lf 13826056326) (lf 16980484269)) (node (node (lf 12013723795) (lf 1089553) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 5436465225) (lf 135255098540210)) (node (node (lf 50031738724379) (lf 14228267092) (lf 50031738724379) (lf 50031738724379)) (lf 170428463366166) (lf 1558295504352788506) (lf 141304224751857)) (node (node (lf 6644080675) (lf 128657491050586) (lf 6644080675) (lf 6644080675)) (lf 4228341791) (lf 129757540286628) (lf 3162411))) (node (node (node (lf 368669) (lf 3391851) (lf 368669) (lf 368669)) (lf 102815948431523) (lf 113813212455107) (lf 8523735087)) (node (node (lf 86321931657363) (lf 15704342533) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849709) (lf 5704933395) (lf 141303956185273)) (node (node (lf 981871590655615122) (lf 10201137176) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559987) (lf 121510733455565) (lf 3482023)) (node (lf 29139809902627) (lf 139650796044446) (lf 1925227) (lf 3473719))) (node (node (node (lf 1433745) (lf 3424627) (lf 1433745) (lf 1433745)) (lf 3288703013) (lf 5436448837) (lf 62129856946225)) (node (node (lf 2080579607) (lf 11275395112) (lf 2080579607) (lf 2080579607)) (lf 3959840787) (lf 1531270608053633044) (lf 141304224653501)) (node (node (lf 14832345237) (lf 138549740404776) (lf 14832345237) (lf 14832345237)) (lf 4094124085) (lf 139652943790238) (lf 3211535)) (node (lf 2751782947) (lf 5033746499) (lf 129207851638955) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (lf 1333088032240467976) (lf 14295867589) (lf 132507057873069)) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 12322920481182758551622) (lf 9445818464106941382832)) (node (node (lf 119309428007063) (lf 17046757502) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447573) (lf 188021991850006) (lf 140204310388959)) (node (node (lf 8191210140627843104918) (lf 14630469704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 15638225093) (lf 3391779))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (lf 8560118009301034123400) (lf 1477224663142154308) (lf 69826572574827)) (node (node (lf 7748434236364146507923) (lf 11274616837) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 62127843418185) (lf 3080313)) (node (node (lf 10404368998033204142098) (lf 15704662122) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280857) (lf 121510733439179) (lf 141304157634800)) (node (node (lf 6644129827) (lf 139652607492186) (lf 6644129827) (lf 6644129827)) (lf 1040447) (lf 6644359207) (lf 3178801))) (node (node (node (lf 1417361) (lf 3342701) (lf 1417361) (lf 1417361)) (lf 129204361715875) (lf 129206375243971) (lf 132507192090799)) (node (node (lf 117108525670547) (lf 16643981317) (lf 117108525670547) (lf 117108525670547)) (lf 1080961229026328720) (lf 6107586627) (lf 1153058410315186360)) (node (node (lf 4093878299) (lf 131951596797976) (lf 4093878299) (lf 4093878299)) (lf 103916399648923) (lf 139103053766813) (lf 3178761)) (node (lf 10773132750418941878276) (lf 4228358177) (lf 61030076801067) (lf 3391803))) (node (node (node (lf 1695879) (lf 3252619) (lf 1695879) (lf 1695879)) (lf 7315234853) (lf 13758980293) (lf 13577312605488510795824)) (node (node (lf 188435) (lf 12483354682) (lf 188435) (lf 188435)) (lf 12550824099) (lf 121510330785989) (lf 140754468831420)) (node (node (lf 2214846491) (lf 116560312827956) (lf 2214846491) (lf 2214846491)) (lf 33539064504365) (lf 2883616) (lf 3326223)) (node (lf 335911) (lf 13356277955) (lf 1062978719843958954) (lf 3408201)))) (node (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (lf 128105521160359) (lf 4899528771) (lf 139104127639757)) (node (node (lf 3422740499) (lf 3441023) (lf 3422740499) (lf 3422740499)) (lf 4228243499) (lf 16040730831) (lf 679987)) (node (node (lf 6789122479188201341064) (lf 11275477032) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828761849185206420) (lf 136354006204568) (lf 1153061708850118878)) (node (node (lf 270365) (lf 16912449608) (lf 270365) (lf 270365)) (lf 851282596235411612) (lf 15235326117) (lf 3227941))) (node (node (node (lf 1368199) (lf 3539297) (lf 1368199) (lf 1368199)) (lf 58827831877675) (lf 1477224663142137864) (lf 7584211023)) (node (node (lf 29139004465171) (lf 12482723845) (lf 29139004465171) (lf 29139004465171)) (lf 3288719405) (lf 132505178595533) (lf 3080313)) (node (node (lf 102814874558611) (lf 16644186232) (lf 102814874558611) (lf 102814874558611)) (lf 136351858458776) (lf 122610245066907) (lf 3219847)) (node (node (lf 12013838499) (lf 139653681234026) (lf 12013838499) (lf 12013838499)) (lf 4228341791) (lf 196819158614054) (lf 3391797))) (node (node (node (lf 1679493) (lf 3408241) (lf 1679493) (lf 1679493)) (lf 1053937981860438178) (lf 129207314800843) (lf 140203773485231)) (node (node (lf 117110136316053) (lf 17046683653) (lf 117110136316053) (lf 117110136316053)) (lf 434227) (lf 14295916691) (lf 2072701)) (node (node (lf 10805813403) (lf 98967321215016) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 995415378645057692) (lf 3293449)) (node (lf 11611185315) (lf 175926021685280) (lf 13355929156955920744490) (lf 3350935))) (node (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (lf 11611234469) (lf 14832771277) (lf 141303419363565)) (node (node (lf 86871620378758) (lf 14228185172) (lf 86871620378758) (lf 86871620378758)) (lf 33538661834773) (lf 119311307415701) (lf 25636626542)) (node (node (lf 4228112411) (lf 136351522422836) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 1859683) (lf 3277077)) (node (lf 385063) (lf 14161600707) (lf 62129722712141) (lf 3539273))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95668720124038) (lf 46734143692867) (lf 68727060930605)) (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (lf 15906250925) (lf 8707854109071898132676) (lf 141303419314385)) (node (node (lf 18143619768329) (lf 16107044871) (lf 18143619768329) (lf 18143619768329)) (lf 1387141674136010772) (lf 990909030104334484) (lf 210015244632126)) (node (node (lf 14966595743) (lf 119859250413626) (lf 14966595743) (lf 14966595743)) (lf 8389107741) (lf 7181459491) (lf 3490073))) (node (node (node (lf 1122437) (lf 3359067) (lf 1122437) (lf 1122437)) (lf 128105521225897) (lf 581699) (lf 139104396091597)) (node (node (lf 12013707411) (lf 1089543) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 16040845519) (lf 1859795)) (node (node (lf 7969822190145161560200) (lf 589841) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 170428463464486) (lf 190221619183642) (lf 141304359002361)) (node (node (lf 1335331) (lf 136353669906516) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 129757943185604) (lf 3457321))) (node (node (node (lf 79791760533807327459983364) (lf 3506535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736881380318609451) (lf 58829979607107) (lf 7449960527)) (node (node (lf 83417800140907063963435012) (lf 14228168788) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7583703081) (lf 696403) (lf 136905775456441)) (node (node (lf 120409073901723) (lf 92369177608216) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051482) (lf 999920078253801626) (lf 3350935)) (node (node (lf 15235113123) (lf 139654620758136) (lf 15235113123) (lf 15235113123)) (lf 140200551866527) (lf 16712016041) (lf 3359031))) (node (node (node (lf 385055) (lf 3539313) (lf 385055) (lf 385055)) (lf 3288703019) (lf 5436448843) (lf 1144045712696787118)) (node (node (lf 7822230220957683957892) (lf 10200743943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 417827) (lf 186922681647172) (lf 208915598770236)) (node (node (lf 12684894365) (lf 128654135607336) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 140202699612319) (lf 3293453)) (node (lf 12148121765) (lf 5033730115) (lf 131407411962059) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 117111747289283) (lf 16175177963)) (node (node (lf 1712273) (lf 3441021) (lf 1712273) (lf 1712273)) (lf 8707709976289488486564) (lf 7449747535) (lf 9445818464107210014896)) (node (node (lf 1261025489527685128) (lf 16912449543) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103915996995733) (lf 22951903254) (lf 141304358887647)) (node (node (lf 12819095703) (lf 138550948364346) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 15772442819) (lf 3244315))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 8560118009301034123428) (lf 44535120453701) (lf 9298240007368015970476)) (node (node (lf 14161207443) (lf 1187973) (lf 14161207443) (lf 14161207443)) (lf 12819226795) (lf 62127843434569) (lf 17114800375)) (node (node (lf 50031738740763) (lf 14630469649) (lf 50031738740763) (lf 50031738740763)) (lf 1396149972701069334) (lf 122610379350227) (lf 141304291885304)) (node (node (lf 2886000675) (lf 131956025983066) (lf 2886000675) (lf 2886000675)) (lf 8523341883) (lf 129757942939812) (lf 3260715))) (node (node (node (lf 630829) (lf 3441003) (lf 630829) (lf 630829)) (lf 129204227498147) (lf 120410416455883) (lf 110621361578709332567638062)) (node (node (lf 99516071190675) (lf 15704563818) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849705) (lf 745555) (lf 141303956054201)) (node (node (lf 1286173) (lf 116558433779736) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 139103053766869) (lf 3514795)) (node (lf 29140078338083) (lf 1144019321196232862) (lf 61030211084331) (lf 3506487))) (node (node (node (lf 1695889) (lf 3473779) (lf 1695889) (lf 1695889)) (lf 4094042157) (lf 7315529805) (lf 62129856716849)) (node (node (lf 2080579607) (lf 12080021511) (lf 2080579607) (lf 2080579607)) (lf 12550840499) (lf 1531270608053633044) (lf 141304224522429)) (node (node (lf 14832607389) (lf 139649252048936) (lf 14832607389) (lf 14832607389)) (lf 4094124077) (lf 1144036915530023070) (lf 3244303)) (node (lf 2751782947) (lf 5570617411) (lf 1071986469458690250) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (lf 1333091880732508168) (lf 954875284410613892) (lf 16980484331)) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 14027448523) (lf 9445818463007429755056)) (node (node (lf 119307280490633) (lf 10200743953) (lf 119307280490633) (lf 119307280490633)) (lf 103915996881045) (lf 136903762026649) (lf 140204310388927)) (node (node (lf 1318945) (lf 15704342600) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 15638225061) (lf 3457315))) (node (node (node (lf 581639) (lf 3473761) (lf 581639) (lf 581639)) (lf 8560118009301034107016) (lf 12101424440460528091144) (lf 62129856929871)) (node (node (lf 1220629) (lf 11275378728) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 7583965261) (lf 3080313)) (node (node (lf 87421711769747) (lf 16107044881) (lf 87421711769747) (lf 87421711769747)) (lf 136901614182553) (lf 121510733439131) (lf 3162371)) (node (node (lf 87650737709102135901454371) (lf 131957099724906) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341871) (lf 7449665575) (lf 3211569))) (node (node (node (lf 1679505) (lf 3244399) (lf 1679505) (lf 1679505)) (lf 129205167055019) (lf 129207314784459) (lf 140203907735759)) (node (node (lf 117110136283283) (lf 16644087928) (lf 117110136283283) (lf 117110136283283)) (lf 1080961229026295952) (lf 6107586579) (lf 1153058410315055288)) (node (node (lf 2214830101) (lf 136349643374616) (lf 2214830101) (lf 2214830101)) (lf 103916399583387) (lf 139103053717709) (lf 3211529)) (node (lf 95119098552483) (lf 4228259873) (lf 13355938164705535475786) (lf 3440955))) (node (node (node (lf 1433759) (lf 3375481) (lf 1433759) (lf 1433759)) (lf 7315365933) (lf 14832738507) (lf 1657386792661942320)) (node (node (lf 253975) (lf 589831) (lf 253975) (lf 253975)) (lf 12550824083) (lf 121510330785941) (lf 140754468700348)) (node (node (lf 2214846487) (lf 119858847760436) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 23622975520) (lf 3178773)) (node (lf 3154436131) (lf 13624713411) (lf 1071985919098699946) (lf 3424585)))) (node (node (node (node (lf 73733) (lf 3424599) (lf 73733) (lf 73733)) (lf 128104447402121) (lf 5302198343) (lf 139104127639725)) (node (node (lf 5570224147) (lf 3473791) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 14966972619) (lf 203416228479026)) (node (node (lf 7969714099905612644488) (lf 12080021521) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846776247694688404) (lf 16644776088) (lf 1153061708850118846)) (node (node (lf 270361) (lf 17046683720) (lf 270361) (lf 270361)) (lf 1135011022429913260) (lf 15906709701) (lf 3309861))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (lf 32438747488291) (lf 1663051) (lf 7584210991)) (node (node (lf 46732801122323) (lf 12483338298) (lf 46732801122323) (lf 46732801122323)) (lf 3288719401) (lf 114912791199888) (lf 141303956300009)) (node (node (lf 120407060603027) (lf 16912449553) (lf 120407060603027) (lf 120407060603027)) (lf 136351858360472) (lf 122610245001371) (lf 3227907)) (node (node (lf 15235063971) (lf 136355548954736) (lf 15235063971) (lf 15235063971)) (lf 8523341883) (lf 196819963920422) (lf 3424565))) (node (node (node (lf 1417373) (lf 3441009) (lf 1417373) (lf 1417373)) (lf 1053944579064430763) (lf 129207314768067) (lf 1144046262788374734)) (node (node (lf 117110136348821) (lf 17046741118) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 14698569923) (lf 25502392428)) (node (node (lf 10537361557) (lf 102265856147496) (lf 10537361557) (lf 10537361557)) (lf 102816351084699) (lf 1135028616763703452) (lf 3178765)) (node (lf 12148056227) (lf 175926021586976) (lf 13355938164155175485482) (lf 3375425))) (node (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (lf 12684992683) (lf 15906513101) (lf 141303419363561)) (node (node (lf 86871553228934) (lf 14630469639) (lf 86871553228934) (lf 86871553228934)) (lf 33538661720085) (lf 121510330671253) (lf 210015244632126)) (node (node (lf 4228112407) (lf 138550545711156) (lf 4228112407) (lf 4228112407)) (lf 4094074925) (lf 876643) (lf 3326229)) (node (lf 96218610196643) (lf 14161633475) (lf 62129722712109) (lf 3162443))))) (node (node (node (node (node (lf 1204357) (lf 3490127) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 46734412128323) (lf 13429734148749316948012)) (node (node (lf 1187977) (lf 3375485) (lf 1187977) (lf 1187977)) (lf 12684992677) (lf 1695823) (lf 141303419314353)) (node (node (lf 18143619751945) (lf 16107233392) (lf 18143619751945) (lf 18143619751945)) (lf 103916265447603) (lf 990910679573102740) (lf 141304358953199)) (node (node (lf 10671579287) (lf 128655343566906) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 1925347) (lf 3522841))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (lf 128104984289417) (lf 647239) (lf 139104396091565)) (node (node (lf 14161191059) (lf 1106053) (lf 14161191059) (lf 14161191059)) (lf 12819243183) (lf 8781650092566125297862) (lf 1859763)) (node (node (lf 1269787) (lf 1187912) (lf 1269787) (lf 1269787)) (lf 170428463464470) (lf 190221619118106) (lf 141304359002353)) (node (node (lf 2617548835) (lf 138552693194836) (lf 2617548835) (lf 2617548835)) (lf 516155) (lf 129757943185572) (lf 3506473))) (node (node (node (lf 684626317392527492) (lf 3539303) (lf 684626317392527492) (lf 684626317392527492)) (lf 102816082665643) (lf 12175256455500821782594) (lf 7449960495)) (node (node (lf 83418980732527781374738436) (lf 14630469637) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91882494582086001678942224) (lf 6107603027) (lf 136905775325369)) (node (node (lf 120409073868947) (lf 98966247473176) (lf 120409073868947) (lf 120409073868947)) (lf 11584825526706189451290) (lf 990912328639266970) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 139654889193596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015844126878) (lf 136905372803241) (lf 3408183))) (node (node (node (lf 9961593105864873607174) (lf 3359091) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3020251173) (lf 5167996997) (lf 1974385)) (node (node (lf 1237015) (lf 10201653272) (lf 1237015) (lf 1237015)) (lf 417811) (lf 1531270608053633044) (lf 208915598770236)) (node (node (lf 14832378013) (lf 131952670539816) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 139652943790286) (lf 3326221)) (node (lf 6641602578041397330052) (lf 5570601027) (lf 131407411962027) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (lf 10920688686960707141640) (lf 13758931139) (lf 139104396091627)) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 5302214727) (lf 8892402629997261095088)) (node (node (lf 1261025489527668744) (lf 16912539772) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 99517816152213) (lf 188021991850006) (lf 141304358887615)) (node (node (lf 14966579351) (lf 139650460008506) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 15772442787) (lf 3277083))) (node (node (node (lf 73735) (lf 3375457) (lf 73735) (lf 73735)) (lf 8560081976655523119240) (lf 40136939708425) (lf 1957999)) (node (node (lf 12013756563) (lf 10200743941) (lf 12013756563) (lf 12013756563)) (lf 16040452267) (lf 7583965263) (lf 17047683319)) (node (node (lf 50031738707987) (lf 14630920282) (lf 50031738707987) (lf 50031738707987)) (lf 101716973658265) (lf 122610379350219) (lf 141304291885296)) (node (node (lf 3422871587) (lf 136354072559706) (lf 3422871587) (lf 3422871587)) (lf 516143) (lf 7449894983) (lf 3309867))) (node (node (node (lf 9887797121271134814212) (lf 3457387) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167038635) (lf 129206509478091) (lf 140203907735787)) (node (node (lf 117108257235091) (lf 16107044869) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833321) (lf 680003) (lf 136904835801273)) (node (node (lf 2214830107) (lf 119856968712216) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 121510733455517) (lf 3547567)) (node (lf 29140078370853) (lf 139650795946142) (lf 59930565173323) (lf 3522871))) (node (node (node (lf 1302663) (lf 3506547) (lf 1302663) (lf 1302663)) (lf 7315267629) (lf 7315497029) (lf 1657386792662171728)) (node (node (lf 204823) (lf 12080701492) (lf 204823) (lf 204823)) (lf 12148170915) (lf 186922681532436) (lf 139104127525053)) (node (node (lf 8117414157133615939732) (lf 102266661453876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124061) (lf 139652943691934) (lf 3260687)) (node (lf 3154452519) (lf 6644359235) (lf 1071986469458690218) (lf 3342661)))) (node (node (node (node (lf 1597603) (lf 3539285) (lf 1597603) (lf 1597603)) (lf 1333091880732491784) (lf 1630279) (lf 15906726093)) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 14027448519) (lf 811091)) (node (node (lf 119309428007061) (lf 10201735192) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571364) (lf 16644776148) (lf 140204310257855)) (node (node (lf 2214846489) (lf 16107044936) (lf 2214846489) (lf 2214846489)) (lf 139100905971885) (lf 15906660549) (lf 3178789))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 1477220814650114056) (lf 62129856929839)) (node (node (lf 29138736029715) (lf 12080021509) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 7583965257) (lf 3080313)) (node (node (lf 102815008792731) (lf 16107315312) (lf 102815008792731) (lf 102815008792731)) (lf 101716906541208) (lf 121510733373595) (lf 3187075)) (node (node (lf 11208532131) (lf 136355146301546) (lf 11208532131) (lf 11208532131)) (lf 8523341855) (lf 196819964149830) (lf 3309873))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (lf 129205167022243) (lf 120410416439491) (lf 140203907735727)) (node (node (lf 99516339658901) (lf 16912449541) (lf 99516339658901) (lf 99516339658901)) (lf 1080961228892078224) (lf 14698586323) (lf 1121531562716496056)) (node (node (lf 4093911069) (lf 138548666662936) (lf 4093911069) (lf 4093911069)) (lf 105015911276715) (lf 139103053717661) (lf 3227913)) (node (lf 99517145063587) (lf 4094042145) (lf 13355938164705535475754) (lf 3522875))) (node (node (node (lf 1695903) (lf 3408249) (lf 1695903) (lf 1695903)) (lf 90673421238059478307651620) (lf 15906480331) (lf 1657386792527724592)) (node (node (lf 87421443301523) (lf 1105992) (lf 87421443301523) (lf 87421443301523)) (lf 837768498751226002) (lf 117112149942421) (lf 139104060407996)) (node (node (lf 4228128799) (lf 128654940913716) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 23622975520) (lf 3195157)) (node (lf 3154436131) (lf 14161584323) (lf 1941613) (lf 3457353)))) (node (node (node (node (lf 172037) (lf 3473751) (lf 172037) (lf 172037)) (lf 101716705222821) (lf 5302198343) (lf 16980517101)) (node (node (lf 3422773267) (lf 3506559) (lf 3422773267) (lf 3422773267)) (lf 7449468967) (lf 16040714443) (lf 2023651)) (node (node (lf 7969822190145161576596) (lf 12080783412) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 1794139) (lf 1153061708849987774)) (node (node (lf 88521290514576) (lf 119860995244116) (lf 88521290514576) (lf 88521290514576)) (lf 1135011022429913244) (lf 15906709669) (lf 3375401))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (lf 58827831861283) (lf 50032947060803) (lf 69826572574799)) (node (node (lf 46731190542357) (lf 589829) (lf 46731190542357) (lf 46731190542357)) (lf 7583703087) (lf 131955422773392) (lf 141303956299993)) (node (node (lf 120409073885339) (lf 16912621692) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 120410684874907) (lf 3252619)) (node (node (lf 11476983971) (lf 138554572243056) (lf 11476983971) (lf 11476983971)) (lf 8523341871) (lf 1612349146315407398) (lf 3473717))) (node (node (node (lf 1679517) (lf 3457393) (lf 1679517) (lf 1679517)) (lf 1053944578930204834) (lf 981897982156300482) (lf 1144046262788374702)) (node (node (lf 6641530511650192507012) (lf 1187847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187619) (lf 14698569875) (lf 208915598770236)) (node (node (lf 12684861595) (lf 11274879016) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 1135028616763637916) (lf 3195149)) (node (lf 99517413531813) (lf 175925887369248) (lf 131407546245323) (lf 3408193))) (node (node (node (lf 139273) (lf 3506553) (lf 139273) (lf 139273)) (lf 15906218155) (lf 14832738501) (lf 132507192074449)) (node (node (lf 1253401) (lf 14630838362) (lf 1253401) (lf 1253401)) (lf 1387141674136125476) (lf 990910679573217476) (lf 25636626494)) (node (node (lf 10805829787) (lf 139650057355316) (lf 10805829787) (lf 10805829787)) (lf 4094074909) (lf 811075) (lf 3375385)) (node (lf 783718705347707014) (lf 15235375299) (lf 68726792478797) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p2466245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xccc3694b398ea220642854b058dba28465438886842718e4552420f91a6083c50888b701de22bc010801f160a0b6c18187bb0f821d1c3a687a1102a2ce436c85c5042622ca59cc51515f92cce3278a48960b008400f833511660b6c18187bb0e8e1e84109420f841e234a56ec88d0db9083e50888b701de22bc010801f041e145446188bf157e2b7458288150e8e235c3a688310e561c943e088cf11b60c1425b8b3315570f4c2bb420f9556284445b8021003e0b6c18187b90f761d443a388950f421f7c59a88db0d5a083c36b85c511652c8e44587a09557284445b80ef115e008400f833511660b6c18187bb0e8e1e843ef820f11b60ecc0f98aaa841f008400e8729119e0b1410783230e4a2c8c1ec4add8046008400f8adc960b0e04010801f16092cde1c086e0966b0ecc37f4213804200741094b1994de142a569c87b1039286e50d850a94bb225c40c4a1181de22bc1998a11166a297446d86ad0daa145446188bf157e203c3a38ad294bb03bc45783b306661bfc59988950daa1d4452e8b18966b1b4c36c86ad11b60ecc5994a1194221b2459b88db0e52233c07788af0666039c45488a30042007400d85c511660b1410b87a10e8e203c55f88c301b62cd259bca1107661b2407788af0666039c45488a300361bfc44a8751101a2afc46180db0b8a2cd60248120942303bc45783331422236c39486ad119e1b5c28a88c3117e2afc25b880f0e8e20c42b84a1181de22bc19983b316661b5c52e8a1096671454508c8c3157e284437f421383e6084a52ec6a31152006c06d8a5d06320a1c18d4b318b8e1cba597c1e30b86169a596c57d165710842db4b298b0e17ba593c5870d552c9606a814701652c8e1c088d69643078c2e185870c1a169a58fc37106891dce2d584fd06391d1603387450ee519b63368576963b0ddc1a24b1b896e15da58cc80d15f92c5e41e88970fe12c56266852496271a9c2f74af395e613ba588c80f111620c256ec7bb101e0c0c34d84ea95a71fcc3d080230042007456e8213087622cc25b8ad2961f12dc21d4b0d833a043a585c14706cd2c2631080628f531d3c3d447a390f61e8a583c6490df52c161828b0393ae1b82580c5f70dbd2b9e3128ae693af275c3de4aff93ae204257ecabf11852bee2b98af98df62bde543882e95eb0ac403d4af3902215e4578c74910652846508889495df2bac3ef4aed891a1bea575c88b0f752ba654d86fa95bb008c00e8add087612dc4674ae78c4e018a572c87f0f0b20e43c24ae394be20ba2dfc6430b7d2b863e288970fb92b7e3a488788f13220c3c44add8b8e07cc4594adb8fc22b663a488790d692b5e0c883ce95ab0bb41b0478b910a1e2a569c5c7119d2b463a88895159f18e437d4acd8d6e2b2e54486fe95931d4444a86fe958f0e441b04ac5862a16aa561c8950ea221643384abf8046007c55f4ac18826018a55fc4c509d52af61b886e08f4b1d2c3d24abb88b6152255cc62b00c52ade44a86fa956b1ae43708ab390ee2ac64458888955f1d1c44486e0955b1eec3a387a10425298e011801f14c52aae010801f05b60c0c19289ef0f712aa63a3883e94ef29dc1094aa7946e0bfa552c751112a1bf2551c45d0a911f0e3a787c29543203c54fc747153b21dc35b4a9b95121ada54cc74d10292a5e40a8a9590721f02549c7f31523222c4074a8f86621b5a546c63915171aec37e8a8990ea2a1e44b8894950b297c43a4a8390f221ec42e4a81883e16da53fc7f710c221f253ec7510fa129ee16e8a798042007c1814a778f4a1d2c43e86b894eb21fc21b8a738e9a1fe2538c6150de529be40e8a6d90f6226a535c57d0d3929a6210843694cf1334532c4270a15298e26384ea946f1ae451b87ba89cf139c46147ad8f1e215c3d64a6185ba0ddc17f4a5f912e20f252ec6a30d421404281831902da296e23f806294b305b42af8475090617ca521c4751485295e16d889511361d443a487b90fba1f2418083db02020c9a52ac3e508ce111c20587fd11061fa2529c5a90b4e1204311806294a316a42d384810829292e2518a4a949f095c2fa4a4d910e212644b884894970ad403d4a498d5a1ca438d4a4788ee09fc0314a4584a20d9a521c4770de1290635483530a8528fe1238362947b139420b8403080128ee2c586aa94731954393871a946f222c43b4a3581ea03cc4ef4a33864a16e4518c7cb145f21844214a2d816a13a2515c2ff039216aa514c3af00cd289e1b081910a8528960a38542944703bc1934a2183e60c9250fc0c1143b14342748a1b9422206250cc6f30e0e1aaa50bc3610d461c7250ac7470f760c02509c69f0bd928463a8880c941f16ac2d285c503cd28362a8806294170e544f34a0985e60bd400c4a078bde17d4145847700c5281635687250e3d280e3b58a01809e1cec3af49ff8c6216e24fec735000927ee2c6845d0be527e62c6858f003127de002804f0e6a220c3ae49f58d7227ce19289f190ea27be44b87c493db20644f5c75113d321d435949e78c3a186c03149e588b6158c2a049e3877a1bf24f0c3810dbd277e0fc81fb13bb00140338739110a1daa4edc76b00cd276636e89d78e9222324eac69d0d6a219c44b887493a70fe41fa85ec93a30774178830f0032273e2088502939b075c18d49cb81b6140a4e4c027014605740a4806900c5) (q (ReplayFast.packedGroup 6 0x1bea61ec8410e9230ee44d86fa95a32fbc568882e9873198c2f64af195e21aca61ac6fb112a1d444178bf0980f03041814b6383e61a742dc8aa9955221a251ec1f314530ecc59a8a1d864a21e644d87c990f61f22433c89b101f21ec42047d1913e1d3654c84e48e972d8c35c473f80aa01442b0451b80da01a428d856e8e771adc39cc8750e6f1d4444a8b348a3701540288561180e24ac262806d00d2238c4568569143a14bc298873f0d3e1a8c356893b0a361ce435b887510ee219c3a887471032203c2868bdb01ce02d439b80b3034a006239bc2f901fe131446f88a910ea21dc43c87510e8e1d2440c880f1066143428584e517b602441f180050e6a1cdc3ba80c502aa15ca39cc93b098a237c454807d11c622b448f82db0d6e21d443b88670ea21d1c3e28819101e143428584e517b6039c04880f507c6109c05a89df01660c9400c81a5000a1ce439d876b14511cfe034806d0ad214bc28f892b143a301c47188ad0e961a9c3a6893b0fa21cfc178801910ce1ada39fc93b0d4e0b6447188ad0d6e219c504873e90cf131443a88770ea21d1c40c880f147a142a39fc93b098a01ac029892304b21adc43a873f0ea2219c61a8933186f18542f94c358b0a2e723e8c92b12760b64034806d0ad2147c0d282f305de248c35b873f923e131446f88a910ea21dc3a887470fa22064407850d0a1613945ed809101ea0f8c06180050e7a1cfc3c68133123e0e9c619c36b06891d3649587250e9a1c9436984c50b82249c618c937185f1084616c4b71857142c614c8190ea220bc2b8474d8d4e24ac26286cf0a322cec19a89271236309c2d485a70c3e100c2fb893709ca0b1440a8bbd0e9a218a613c053115a06ec0f34c25904220e43e6474b980e01a403685690a621d2c50e4113822e044c0594c238ea2219c34e4c0b9036222c434474b8d56302c49d87250af624ac26288e3115a16242c58019124e1464210850b1032207c3a8874b101a210c5ed80b50166044c36985c517a216ea605c92b0d66131447188ad10ea21dc3a887471032203c2868bdb01ce02d4059858b0b12006250ec92b181624ec50e8089010e307c48b811d016a300a60fc19d0d6e15cc578caf110f1302e036806900aa0144605856f0e4a1582605cc0b183e1b52610c3a50dfd307e03680690d5a15ba60ec3690dc1286e50d8bda9837170449b8c1983e6305e162821498172874603892b098a01b4034805500a215bc2b086ad0e4a302c48f8333182b245c609c0ef033a30462868c0f90321d44606c82f0ae5302e368892b0112021c02888ad05f22ffc48b811d016a03940528bdb0d560b6c40a874d0f820c041b485910de52ffe0608bdb101e1d1c4188a1f833a15ca50ec0e71256131450e8bff127528764958a1d123e039c2628c0b143e245a605c91f01ce24ac2628089010e01a447180fd05b60284092833512362e843e6874d1042143250ec089010e01a44718a1d181624ec07d83330249302e0738c09898a2ffa50ec0e7016a131450e4c0780aa0144296855a980b297443a4c0395422f6a600c06900a202c40a54bff93da14323fec06d00d6014c356871d0e361bcc3788bff069a09640e181c50ffa17b25ffc06d00aa17c42f7852f07fe117a5fec5b717f710844934bf9858a19c25fbc4c509c92fd63a38bf390622fc64938bef896e15c25f6c0ef0a192fae421874b103e142a5f4c3690ded2f9e19886d297cb12dc318866e97c713144ea4be18d6e2adc43a4bdf88c215225eec7270de52f6e26284e897b30eb45ebc19d07b52f5639386f0860b28dc1824bd391420f6c3a7c74f0fc92f460f9891a979f07cc2dc4bcd8c8616da5e5c633167d2f2626284e915fe1b925e3c75110ce2e725e2c3a717870b8c5104bc18cde12dc4934bbf896e19ba5dec4b70ced2eee32185b8977313345b34bb7864a08241ec4bb381de2eca5dac4cf13f92ece0ce8108976303bc5d7c3a7064d2eb60f985ba9757132426589f6956f1d443218ab697530bbc1788018974f1f1444b877e974b108428740b991be22a403e80b9017e27da5d1c04101de0674086877f0ea21f1440c8ba10d3614325d0c1f306512e7e35686aa973b0b8c34e4b9b8e4a1bc25ccc8850e712e5e0ce83de9407280c0334b9581de143a5c9c27104d60f7a5c8c0ef06512e3e2a68568971b2c5c2194b8b876203d45c4c2db064d2e1e3218b3e970b06641d883dc97070cc411a4b8190ea1d4441e8b2a93d727ac41e4b7f884216ea5bec36b07b52dee16e836b05fd2de626384e48ebb1d740274b7787022ad25bac36915692dce4ec887896e31acc49d4b6f898a2db606084e893fb1cdc4fe4b6b8d662da643a875110322d9e210850a96cb27644084b6390fe2a642744b6196b624ea5afc0c106012d762fc8b5b8dba2a7e54f88888ffb1aac1fe8b4f0a661bc211dc23b047e1494290812b025e111422089f6873f220c3fe439d873e01741ce4b5989ae150a5abc6f50de6155c5734b558dc22d4e4438751112a278a5a8c47d08f216925a7ca4308bd2c8e23f8414941b154c50647bb96461eea5a6c80f0e8e20c42b94b4b954213aa3fbc8610fed2d262fb85a494d3083c35b887d0e961fdc53488be968f0ef437f4a69804600745344b45852e0f725a1c6b7157e2a4443b4b41850e018a59fc3b30df92cf619986d49677) (ReplayFast.packedGroup 6 0x32de1ed83d9033a0b1448b833512351f963f287e7107615ca61acc35126d32d641b8839113e2cd2659c11d122d2da6028805516d2157a658c2ed164d084e1098886995f248c656ca9f157930c643d881d0a152da6618893b16d224ba655c63318da2f2a61ac63918692da626686bb16d2249a654c2c50ce9329e430885e986324bc54a8c31124d329620189271947108425b84329413282412c4ca1899a30ba64fc2f10d5532760368055002e06e422f85f2952b187c046808b0e5620562e086948ed7205454a83008ebf019c3b5888505861d7c0274c9b9542139264cc63908422c6437d4c9781de2fb41d98c25064d1386009801709c1325619185bc99271a641924c91864e28d4192476d8eda019a646c62f18ea2caa644c4211729320e2668b6a986313346184c8190f620745b34c7188423056285881f17eb218442185b69783187c5ee4b8f896e2bde0ce857895c7170c48d49f995ee15ca3a4c5790e8f20e441b41c580aa01440e2855e8adb17e436e41c5927e15b438583a50a36238c02a8051115a158426b81c50d560b6450482ed06b2247c2a4838107ea1b84444888d0e8e1d243ef88770f7a0f6c180819d016a245c281851516e107162b6870f0a362b8c524893b0d6a24fc353805100aa158447188ad10ee1d1c44489f90dc20da40e2858b0b120d940a3801893f321dc3a388890d4e135c49f851b11c622b44fc81470a9217ac60e836495c724fc49b87738b0e1dca3e2c015028e2f7a3b9c9330c6217e436e88890e8e216c5e0456d8a3601b4035805500a21f142b687250e521ab4391855f0ac2198426b893f0a36238c456877306be0b643538a0905da2fd448f85f707021044373888d0e921ef418082ff016a072428186c90b511dce47188ad0bce17843558bf5141115b63e2851b00aa014449d856d0e4e24fc2af85610ee6193c391869f0d460d8429b860d0bd91dce0e2835f05da2ddc48f41c580d6014c12d81c5038606e435b88770e8e222436e8b370bee1dcc48f456d927624dc2b68751926618c435988750ea220f45968926949b29342eb456d8ada1f14351836112761a7c383835f171e14dc5714c0183c60cf25c7c06d00d601a402a805300a2052c009801504b6117c571c5ed0bee1ba45ad893e8adb1f1428d806b00d2014c0288723171e0d7c1b08ae302963004009856d0d552b8e29a814715c61aaa559cab30dcd2e3e49d82f505e6238c4568a090d521a9c28d87230f8a01b4035806900aa014c0288b8f0dd230542ad814b06c6096c2f484110856100260ac8e3115a282428d806d00d619845fac6a908ba27ec1ae8548971f238c4568a090d52146c02a8051127e157c5c7845d0a921ad41ae887713f62fc63a385f718e12e3e036806b0cc11f1602980510dda1f1417683a28f8b1bb428d806d00aa01442b0855f09ae1f1439486ad0e461aac5718015028e15241b385e908c12b8e036806b11c622b44fc86608f8b1bb449f8369156a24ea2b6c5e704b5146e5718937171e15b403680690a361c442b48531127e1f145f888310e8e222464048198112021c199851518c91f1649f891f07022fd4370451b8ada320c49d86ad0a362e3c49f806d00d220643688515182a245c2b4869b01de06742988573105e20c43a887470f8a22241938abd0dc20e94491836907022b5448f48198a362e3c49f8c83127615b43568ae3126e01ac0298819123e32341b4837112460bb4644892f09ae14c43558365038a161c12d4c89899a32225facbf51111323e2668bec991b1ab440c891f0b8a246c16286e111121d1c3ef885b07b20e941d3892305da1c7431786710bf224cc64485871917130c35548198702171448d892703e61084645850b10321d4444386e099171a5c3708c670b75322660a86d1167a171448b892712362fb402088230f52306a60ac5151829321e2fb85a6990b0ddc3704c83953e2e3c49f8ae3126e15b428d806d00d201540288abd12461b7459b86e10bee17e448f836912660bb42c38c83190a17b422f801509b2052c355871715a9321617687130e321aac6008ad49907135c29786ab18f31c4c2f64ae3971e24fc2b6806d00d22b8c38887290ad224ec29886b710ee1d1c4448c7919032af44918c1d15a931e663c893e98ff1d1c4448b3698f32cdc48f4ae38a3615b45c7893f011a022c571893b18f21a445b9c6b30bee2dca63cc62f18ea1acc43a8751107a2ff2571c6ad18f231d4571891b0b8e1b4428a8917124e31f6077819d084215cc2888c7b94ba20ba571c1f30b821b4428a8917124e0674210857315c616ea63cc08d011617043494c77907a1d4444386dc98eb193c2be893298e71d1c638c8890db92e3e28d806d00d22e3a637c38118c5319e52f888698ab1a642dc456d98aa01b4034856d0a62319a636c66f18d72254634c89710b1319e49f894300d601a41e78b35112a1d4444386e106d20e041b8891f15aa248a632c0db0249318e50886e098c31b7462fca110df5317631c8ae898b715cc62cc6e118af2ac44184c558a3601b4034854d0ad9314e318857d0b6d31465788bee8cd319a42b84a4f8b1e293a627c2db05fd31361d2871c98930e9462486708ffb1c9433b86750bee18bc31887fd1265312e1d28c498c5e1c72623c0d50639311619c80db0679310e2f38366988319943474c3f8c5e))) (q (ReplayFast.packedGroup 6 0xbb456342c781060b1a063c01f018d032600f80c883a700840e941d180420742205c023081529560118a54808b00740224043803a010a25cc0850971031600f80c499fb022c6ba4b23811a33f225fc02b164510a604684be807b00f4214442b807a10aa024c0370091130604684c0897b023425e40df804e037a071c02701c5038601380e081cb009c07242d181160b4216ac08b05a90b5e04582d6834302240d041a38112068a023c037008d292e01e8a4a81f700e407d40f9807203e2101c03b040503f601c80fc882b00ac20a42d381160b4a0cfc089033d080601d8200840b00ec10241ff807607fa0f3c02903cd32962398ca49aef171436b41d783ae077c12d47358afe160400281d10e6a220c3cb4d7584f20b4a6b9c5870c2e169a6b8c16d0ac235be03083a29adb116c2a04a6b88b617ca434c88b10d229aa6b5c45b0bd9126e346849b0d2935a622d84a6909f21844274ab395661ada6b3c5e30a8d1ef643d87bc9097222c4254d658d5a1c726b1c6170bda11cc2d24d6183160d826afc6110c26018a6aec9e70de5356e127835e8ed31da40334d598c7219d26abc27f04b534862108d209aab11fc2d5438987121b82150c2a1053e0c926a9cd290b591d96027882d0ec93546266850a9a9f17e436f4d4d880610ca6a5c03f057208d242fc85f10c220d26a4c2db01de0ca461285108feb21ec3fa84389a8f34743374d4581ce0ca25cccb9900092c4e589835e8fdb21cc3f64d43852a0a4c1924d418d362fb269fc8090fd722143f54d3d838206fc1af4d3b8d4e161c2c5825b06bd34e65378bec9a6f284436f48899116222436f4d3584f60d7a699c1f90b0216e2698c4770c5934be12783629a5b095c1af4d2b85da0d7a694c1c905fd349e0ca85769a4334842db4c698b8a1b4a41ecc691079210e430862f108616f2692c57d1341348e266899e9a431a5c2874d1f8ce2347636f8d1b9562216a68cc36706be057c5034d1780ce1da43a94b098c462c2268ac0670ed21eca689c4d70a9a1bd45ac83cb8a820a2c0af8a4300c50f261e580750791344621086b3180a1442669c88d1066334c37043c187821bfa636cc6d13c5343e157825a9a1b155c2aa80629a1715dc684c48b0a15341e02f80610735341625b86310bf219ba681c6b5150a16ea680c371130d29465288cff805616a267ec47d097933ee1718cf9874e0c925f3c5c717cd33de434869c99eb10b42b84a3383e615f45194cf383b2169a676c1f30e7e16da57ac03b15e933a632b83c30e393396013802b0a05337e2e085ac996f242c03d4c0b8a8615141fe8460973b2e746058bec9553108434e8aa90b6d1da64418768994b0fd42304c35804e05a45734bfb8d3a302c2854895804e00ac282481d8e661c6a3fec2dd05fd1cfe5188324820b1cfc49b8b69020a30d439286ad0a361c7c1d2854d1256225426287fd10f620745fd850a8ffb21743f086ad0e4a18543798369196e1b4c2e28927123612dc16287fc986b1cfc61a89429413039c08d8916912b24dc035806d12661984318884112861bec44a8897105e337c49348418e4a282239fca95020b041449b873f0a36329428a8917124e1704420894313b3067465a8572908324fc046808b0e52292434a85f713b221046464ca5820a24dc2e08ca5128632ce35687290da1329608289370e7e17044938421127e02340458089010e01ac03686f9194a1a3c3178665167e161c44d88950b4a21ec44b84fd103a20bc288857301ce06746594ca58bee1834499864318c12fce2fb86dc93a31b740e2c737110d041628d806b00d20414317863919ca250c35681c4906f07a42dd47f9858a19da082c92719da249c210893f0e7e2da408284d7115a238c2db857b17e6222c44488370dba1fe467486bd0bee171435585ab13a2309a41bc93f0a36339441b87f98dc2329449387f90fea12dc41c887b10c620cc33a83d70af120de41b85c5124e246c678c42119da33be0f985bc99db20f444b8ce7905e2fba66ec5c5124e246c666c4b7084216dc41e889715ef21646544105927e1cfc28d84f90a2a245c49384b70842041434b8ccd19ca16dc41e8897105e2bda666c08b010e1b343648837111a21ec3fa8841087216ec02081e919b920de36e856d0bee333449941058e7e249c2108b69096e145448b84f9127e135c28d806b00d2339c4458889020a20dc36486bf19d216dc3178639128607160e28ceb878e1c8a674c57b16921b7241bc42119ca20dc2db4105907a210c44b8861105e1fc440f8104906f01ac0348053115a238c2bd857d12661b742fb85ab0b4a1b0c2e288370d56309c4a182ed078e1c7a673c7f3103620c4082c4390a1e04142bc4ce58c5e18e44a18a098d5a1c6a41bcbef106220dc44588391112227c36e86fb0bee18bc5044ce38dba338657f84e4902321ec4084cdf97de24da66ec23312351e0e43d878297eb2fd444e4cdb87b62b841934cd985b6333c59b4cd7911a335643d87f499a7055c2b94cd18afa190c5e74ccf911a1f2419347cf8fce1f3a666c5870b49282635585ed0bde11740e18a088bd717ac1b34ccb815e0522664c6310b6d331e3598a7f94fe10ca662c3810601330e31785ee975322b44718ba90d5533061d286fc997f28bc40f4cbd95121bea65dc2f70d5532e644d8b3494db1a7437d8a6d10d5) (q (ReplayFast.packedGroup 6 0x131416e8e011c1e3812708c7d51052370611d83428efb37047078e1112ee25cc4ba84c5168e226c44c889f10222b4c403874709d21394285850d0a4214942b8857301220f8c220812b085a040420580c50efa1fba708ce0f1c220b744cf89ab1c2713145364e1185ba383c2668a6d1bbe2592707c5870c2a1bc437985a508fe38360b6855a9b8317046e08dfb92e630b66fd897912e213146164dc18b8237044cf8993135a131464c4dff94de1bea6e0c4cd05ba17043588dc10a16143410784cd006a10844c889970c721bec44d889f10221e443a38dd09b7b36f46ff897d1c1725ac6ef89c694af295c37f4e098e9e2282703c9bf1932266a6ffcdff136625fc16e84cd128623747008e031c0b26ec2be8de917f5380e2c386150b4e1bc437982871a1938062e089c1185e2672673ca5d19cd37fe1f78dfd92b60eb437f889b0f922f0a6fdc42112e137e62be8c709bef17042d34df5858a0f621f7c2dd09c60fbc6f9c3ad06d61bfc44d889911421ef43e9874f1be30c041a28bd707b6053c04981730266031c6f7c7790f1937761de832687df0b7427184cd1bba22cc47483ad06d61bfc44d889911421ef456987910fa61d3c2858343068a2f5c1f781b3025604bc4fe87751bdb031c1804a6d8afa190c5364ddd899a0b7427183ad06d61bfc44d889911421ef456987910fa61d3c3fe83010a1614341a28bd70042072c048803507de04ac6ee4deb8eea031a6decdbd12fe36dc4bd4dbd9b7a27144d984cd0d6e21d452e850b1bd310844ce4de1933a0b145de4dbd9b7a36dc4b44dbd9bc22d1c44d8adf1b7a379e35a89ae9b7b226c56f86b511421d3c6de87d315d60b7427188d312120eb41b58bd706020d141a187fd07b204ac09781a9039e0af406387750f5627f42c182429bcb136420884009bc717f45004de185ba36f441084cd1b6e26ba6efc2dd168e226c45087bd0f921d3c1d6836b176e1ff26eec0c70e821dea6edc7790ec1376604280810aed375e16d8820925f24bc008800d001e20aa6eac2dd098a1adc43b887510fe2a444108a5d1ba71d1c2858dd19b9a15c26e7c2c5112d001620580050fdd37361f784e909ca02f4216846b1b85372e16e88209b931ab438f4dc78e7a1e326e2c1750132053c0984dc388161fa42c089fc9b831e5444f8b469b7f15c46da882e9b7b22645a34dbb904222626dcc4cd0a1936de35b88751b6b2a1c5a34db385c60c926d8c2490be136be1d3837107b136b612b8d189b5712d42578a029b53261c6d3c3a70689369607785109b472c240318da1882616aa6cfc2af0566071a6cec2571abe17ba6cdcd5f0bd9366603c849d1b2f17d445382589b2b128424e84009b2701bc03985689b23254c682894a9b1f063c07d4d8d893210a26c5c9530ff225125ddc57d1775362631885d49b0f062c0a44cff805233fa4e4c00b0b0e239c4e44d85896e010421c4d8380ea198a6c0c4a50cc635fe03a856e9afb00a4013831a9af7163c2b5c2ef0d55159e2b580770acd35e6039806f0add358e33e86830bd933f626c858d0d5533de0c780fc808f021c02349c989ae161c208845d0a0a17b445385470c2e2722489c00700120bda487c0ef129d242e2c6858f0031241e481855f09fd240e281816b09fd23fe17888fb89b61aaa473c51b0a96239a47bc9d70dbd23ce0148027063d23be41085bb0a13142419448eb8b56228e0dc88a291cf14bc2a788a700c5238e0ba876891c30e9c1ec48d98b0e135c20888c988ba1002453c5ed04fe17d2451c27b03cd225e17183a703e60c94445cae107b122164e985870826117c2f6488383e608545f6802e90bf217c33b401991a2006243dc8c510f521ce46c887290e32354438486f91ba21ba436c8cd10d921ae460886a90c322e443048579162215a41cc8b5107120b645e882c90572324415407b915a01ea413c8ad104d20964558824806f009401b402d914a00b23edc01b0fb501261518cfc808f00940244045804a011a017c07f005d010e03f8042805f00bc0224043805e010a03dc8a700f50046008807a801f003c03d400d801a01ea00cc907003121ee47d801890e7243c00c487192160062437c913003121b6481801890d723dc00c486191de006242bc8e7003120e64758018905b23cc00c482b91fe0062413c8e300312096470801880e301c400c406f80de006201dc03b003100de01b8018805b00b400c47db91460062039c073003100e601c8018809f1f6c02740058fb600123bec7db0ef9019e41680668eb720b43ad476390ae1d8a3a1c8570e851d0642b87409007215c401475990ae1d6239ec8730e791e6e439879a8ef321cc3bc475790e61d5a3ffc8850ffd1e6644287988eef22143bb47ab91061eaa3c8c87b0f2120864458cf68edf222c3b748079116209a3e9c88b0fa51d9e44b87668fcf225c41247d78fce1f5a3c3c7e70f0d124e41c84928f6320e44154795907220820dac86103691a76438869c8f2721bc34e479190d61a723b8c86d0d39124e403849284ef1ec413b41b58f2a06d23b7c79303691d9e3c881b480cf1dc403347638ede019a027c767009d1d863b0804e8e871d8c02740058e8600123a0c74100091cf639e8004946b00c451a49df8066277a3e2c4df0f891cd60108734993b161c6b141bd837a32726bac631165916fe2be85be958f) (ReplayFast.packedGroup 6 0x2e5c3f08cd51be53c2616e8e449aab161c6aa8f089e1712d4237866e9e13161c2d585a70cfa3c1e4e984149e0b160c39e4bb786e625b44e282dd06d61ad443b8aeb16f60e9c5db4f0388323be26f9c4031be62672780c4d70a9a140277fc06308e6151a1b9ce8906e53bf620a85aa9df7275c1804ef9899e142a6efc0830ce936ae6428c3798ae15c2474c0851b550fbe52e87f086e7377c4b583ef12c20dac1d688e91166246416e86ff113622643e98807068608dc1b98963098e1e44290823b0af610f461b89649def13344104ef5898a142a779c4b70ce93bc61b58df49ddf361c2a34ed79dae1502776c60d0b493bae3bc80c69dd316ac773c8a30be53b9645185a69dc712d42b84df3896e37ca770c3ad1dbf0dac5eb44b3896617ec3374edd8b1e1aaa76dc12b0a4914ae403852a9db3190c4dc4437808210da76bc18b0a8d3b560ae80a301bd3b4e0ae85049da31f4c3ef4ecf83e60852766c6150ded3b2e35a887513de2f0a764c6150b5539de16e8e769d8f08342de4ec3808610e271bc2370bdd0a7e14f897f12b63b0c44d87c91c6d3b161bc86df04d20d0a761c29f168e25fa6eec2e31bb93b0617183bd13eb07cc4fa4ebf968e10fc44c4ebd88e212f2747c37117ad3a3648f800d0022003c4304e5390ee10fe5588abc853f0a7c7298e8d12da0ddc642888714fa0b741d389b3068a04ac0978e8f11221d1c3f3888d0f7a1ff470e83010396287c4a0891111b6031c3ba877b13fa1d0c266843f0a413a464ce8bef138136d66da88869ca73a4428f829f074e394c75dc7c31126321275cc7430f1e0c9c75bc179013204ca729ce5305ba0ddc1808c85111a221c44987c914fa1d3c1a28bd70126031c3ba8789064e05e40994eb5884210e214ac29d052a0852759c4ab083a10e2758ca3706013abe00788389d5b1efc3fb84329d57003c4384e5385ba0ddc1c4888d110e1ef453e8e529d532ac46424ea78e8e15ca752c09109a21432751c5870b553a8632189b69d3f12ac2bb4e9d8afa1e42586c01f003a2c3274dc455097910ee21d89249d331f043c2810a9d2f1ff470e8e95839627da749c4d101321432748c29f1d1a25b4747cc85111a1ef440889411222236c16e83770ffa0dd470e8301039602f42628bf70f220fa44fe875d08122672746c29f1d130eb47444e8b8f121d72744cc851d0f2b244434e85899602f42744e83945e1dc2740c5190da92c66248850a960f2c64583429f853e37f66fe897e9cff320444d4e7d8c7225e2705c6f50de618ac506429f853e382a73dc4c909962e62736c5870b4d37c63b4876d0e7a101c3ae477d837e096214fcdf10efa39b414f4e7786d639a214fc3a712da39dc4e289411222236c16e851f06d6131473d83751c3a1ff418081c9039602f414f857b1cfa169c30a857d137539f62e08dcf13810a7e1b582dd0f22308c3ea87e1101a0d14731829e9cf70dac16e87b90f822bac4f78a7d15321f7c1938325068a398c1ed83d901e607ac0a782c1053f0a7c0994e798ed62f6a73bc9411222236c16e851f0d6e21dc4408a9115d61f4c3a783751c3a0dac5bd8301039602f414f83a71cc604cc1a2429f8f1a1e3c39e84070e850a5e14b829f042139ce35b8877152239ca73ac3e9104139ce3b4876d0eba101c39e8e71899602f43a544078992101c2724e6f95be1f525dbc875110227bc3a78bb695db2bb42b84e6d9bbe0dca3d6c1330f5a090a735c6150c3e233431988d09cd303045eb8e6795de0c0272fc58f049a17ba1b9c3ad0dfe22843a788990fa6226c3de836b075a147c3fe8e6306e6397a732c4c50a19398e1b5819907b50dce1b982dd04ce0eb41a14e6181de251272fc89b0f7a0dd444c87d305ba0eb41b5834506861ff4180809303523976099878d1cb71e6c0e84e59898a1e421bac2dd06ea395e06183009cab0044006803a9ca70c040a883449ca316044104e4f8bae11a42ee4e4d8b0e18642d54df3808210ea6f8c77d0a3e37cc4e38df1168d392e31c89be9be322843a788990fa6226c3de82dd075a0dac6f84df39be6250c68989a89c93031c3bc876c87971bd437883cb0a8537ce16e851f1be5344e2a686f50de20a2c26b88951a261854314806302be05a42a385051c8f12746524e458afa308a721c7d71141387616e8e1c9757072c0e78baa995312dc6544e418992132c4fe4e3f97de264271ecbef12a538ee32186fc9c7317dc5de4e37877a2f0a71ac63117f138ce35b8875150e38c632189e29c5f160c716c4d3104138ae0f881ed13b938a625485709c4f066c2b94e25896215c2711c5a90b4a0a240f34e218c3e1a2a70fcb51097938761b98e1b839e0bfa70cc2c5172d385e517889d13c536f630a8dbd1a1a1bc270ac4d509a604b44ee4dd5936a12dc4ca4dbd8c56161c379828704fa16ac2f785f30822127c5a7477d9b7a1df44d3897d121a235c4e382dd1ba72d1c6e8c4c51136227c4088ad31ba61e423bec77d1ba2271446d8911135237544bf4dd18efa3742706cb1109c92ce659c88749c031d1c2b84dd19ba225ec5f08ae912ee18bc7004dd185ba37444cf89af098a1acc43b887510422974543850b1c0b16bc37d4dd185ba2d1c266889b113e20445698adf0f221d1c285850d0d6600d41078dd1134938062c386150bda1bc43798a431c191df63be89a912fe)))) (q (q (ReplayFast.packedGroup 6 0x3dc467b811b1edf06140cf4d7d86663dbc1cc854d0aa2041437780630052002c6be86a71df93dce0cf811a9ee3210438f82b5078e06340c1811a9edf23cc37a810514193db630c861700c53dae0f9857f065203cc39e4f6986663d9606d83189ec70da418e4f4d997e16ea701cb1708710f560f980ef084201045ca881f10461e943c387cf042a04341ea832a87df10840208b9507de10e252dc425084e277250ac3970732018a275c6f30de20e5c1cc8a5a81971b143608a15019613ac4ac833512da07cc7018f4d13392d0637986f10b4e05b45a04f4d9352100c2108f4d0b7616f42be862f1376327430a8f069e9b20fc79eca9117ed380e4b681f305b6250c46e8d131366133470189bb1a3326742be842110421dae41f85ba89d7032c50a86c50d821a8c077840305b6250c46e84eb1352380c4dd899d0afa10843b584cd1a2626ca3b5c50f1042206a275c0ef05b6250c46e84c501821dac275836906d6203437986f5131e27bc55c8161064e0e941b040cb942a1b1436386a10d3e271c06585f70b4e34644ac81c908060b6c17c894311ba0cdc1c081d903c21dac17f89a90f72104c2088a5d133a018c4378421172a034c26685010a9e26ca68cc69f0d8a032c2fb85a70392271c16d82f90d460cd44b688a303e60e0417f87b913de0c941d283a7131e0d9c1af82871e99032e4e382db0d8a1b1c351869f1286250448888dd11b63d944e08f690f421f1c3ef883f10b63d8c19a896d03e60e041628329064a3cf444b82110ce208541ef80e701e603d41d283af131e07240e5862f0c7600fc0ca8d190b4e35cc6d689db023a09fc5cc806307c2032c4374f63938e3d8c4ce4f69956227844e34f67827e151a7b2c9c705f21b1434f899d08423d8c19a896d03e63d947ae883e9ecb16f42dd862f0afa26ec30683749ec710844ac8f619eba3d7e40d8da49ebb0e044444f598f22223436f474d8e9a1f023b5c4c501821dac2754f51858e0f7a50ac2db05f21b14351869f142a271c7ac833512da07cc6f4838105fe1ee44f78325074a0e9c4c785a91c46076c451835f06ce3d360af83a2942b0b6c36286c10d3e28544b681f31bd23d344c785a51ea21bd44a188dd0c5629c4705861f1a1a26ec4d989c1135215f426388210c623d6e41f85b89ea307cc16d836905fe1ee44f78cf89e9b1a7c36285a5128623747a6839515713d3650a869f0d8a0be436086a3128623747a686f4942b1b0436386a30d420cd450a4f4d8b522ae4451816106c937a60e485a8942b0b6c17c894311ba25640778f4d142a263c7ad87810f8e0c9c1d28f51135237a408483d306013d6e4ac8f4d05f2250c46e8a9115d60c041b486f30dea3d6c5b789a89eb7140c6868ed504fe0d9250ac2db074e0dac1938a150f8d3d6635086c712b23d3407782db05f2271c7a987b91bd227bc4d483270a06240c1d28ed51eaa3d5e1d3898e9eab1a8c1b0836704fa0e8a7a9c2db198937a626287b914ba37a42874f518a0613fc76a8d0d1e9f0d8413e83669e9b02d4060850313512a0e1b88dce853319bc54186b484830a640d682409aaf2b541b282ad1aad3d2e0f185a69e931a6417f4f4783c6186430b8317063605a40314f45907a19c27a1c301152e13a27a0c327053a0ca279fc4cf0832143a170c0b705c20c02560c5010a0605b45604f3d937627fe2be89fe9e77167c2d084849b2f1a9c6cb4f39801e004401c4f37899e2e6279ac0270056141a21dc08500fe10ea54ec86915393cce26385249e6318bc5744f2f816a3ac2640cc8111192a9655288869e5b07246434e99803e00741078a791d3222ba795c10d0f0e208a794c8870fce1482793c6b51673131459c4f258fae224a791ca990f253c8615f83d89e3f203c5698f149e3b10844c84ddf810a377a320c6410df92ae63148ab89e3710242194f19806a00c42874f178ea600ba704c04f101537f670486fe853f0a7c6fe4f1588423c4e2db86970a153c461bd86e09e1f20cc6698e250eb93c361bc8ee58c0a1b7a722c40317ed37ce31c86fd1136203c6774bb7833a0f72470c58103da16e21bacee50bdd0af62a18ed50a090a7e1b9829f1d7625b44ce8e1d06ee25b44a0891111b632146d58891112612c425587470e9e389c2b988e11402066415e89da853f0dcc14f89c706ea2eda693c42108652eae16288e090bf1d5c3b0437592da1cac4e082c506d637cc1ba44d3898a2d9a1bac96d06d61ff40e482dd060202d426989a916be256439589c1058a0dd44dd86150b0e169c36486cb11c2011c4ce87e3024a12dc3a38d2686eb25b41ba836b05ba1ff442f82c51c8a3c3242fc96d058a0dac4a0891111b62eac25a857110be238274bc19d018d134e4b6872b13820b141b584d31be72bac3ef88e089a7138c4b6872b13820b141b589411222236c16e83010ffa02d40e48f0f1be615344d984d30336389c1ef885f8e9e20ea269ce1d058a0dac269885f105e1f742b8857307b212bc25a81990752280a42fc2dd0fce1484611852507e204bc74b84b508d2217c2b844d386d61ff40e582dd06020b1426a84d31d2e1d0425a877b0ae2031c41d874f172d37ce6f986a5098616ac201899d096e108428583ef08653c3e1b582dd12da0c0405a872b13820b143748615137637cc2618f091e1b1f744704df3858a1414280851512b2) (q (ReplayFast.packedGroup 6 0x3f4a7facb3710e53fce1b08ff18e4a0e8a7f7c57b0f21217e42f80429fdb0aac2f74feb856a0f3a7f4c2af00f53f9e12a83c306cd3f9619a8f969fc70e041d982db113622843de87c90e9e0bfc19282091fc5192e32587049fc70e041ec4fe1823a3f7e07e8cf7031a1c7a7eec3af03f60c927edc8ab114a006c74ac1cf1d29395e1bf8e569fb310742854fd7832a04725bec3a716f93f5616d88950016002400380e701fa061c193818d074e3f4e1b0882c9fa30484092818101f93f362be879298230e047e642e19fa20ec41d780070012002c60888730702230479a80ef05b622ac452801b0f7a1f2456982e105fe0ca479f81a71732276c20e8da49fa3001c004800b182221cc66dc381033a0b6c66d4c11833a002c004800701de2ffc43d8fc1105613346084fcf8daa1b442e283369f9b03047e5c3010f7a3cd64468b368057015c015802700b6140c79a84d70abd3d6e0f98f5a9f9307cc2108d489f8f0ca47e2c9ef105d301635b8c050a1d3f0e01580290b8616b27e0c02b004e3efe2a68fbd89ae141245ec6ff0a4a0e9409383608fb31d0c3ec48ad917a0ef417188ac9f773a747084fb98f9e0ca2728ce5114b53ede350871a9f6b03d42864fb38aca15027d8cc1d06393ebe5188db296c718c42be8b629cc70eac731463f8c7e1c0a7d6c46b17ed3eae7d283db02aa2f6a7d2c15917b522560058009000e225400c8fab1f4a380443f4fab896e21aa7d4c35104b13e6e0cc8572919b0dc436f489580160024003889510e21adc43a8a87119a3de659a88dc919b3e9443b8ab1119927c612a85ee919b2334003800900161c9c4398b371ef1233646686a31f36237438e83a50016002400382d90d4e00ac01485a90b8620e40f9832513e23e927d3c19d10ad3bde1d98324919b002c0048007112a21c435a88cd11ba18bc65e48cd8c5e002c0048007112a21c435182d91156229400d86570caa193c03d88cd0afa05c435a887710fa21d451789ef0b7216dc77b871f074a34cc0fd832701e6296a77bc00b0012001c2b28ef710553e960058009000e22547d1c6b310e13e860c8818b06c53dd67b78f75033d3e7e0738e649f3b039c0ca811a9f37002c0048007112a3e6639d88709efb06747bdcadb07b53dde32b865500f53dce19a86d49cd707cc1084ce591ee0c02489c125024206040cf489592262374003800900163dec439889519c938362628c2e99cb1a9c672489592262374003800900163dec43988950a9a20ac46084cd16ce206c56988071066226c290843d0d4e002c004800717de1bec468862f0c8621b46bec60f0bd933fe7068bee99cb2314262800b00b600a477e8e6b1181244e003800900163dec43986a700ae009c0128f7d12260bb44308cf71afa33944628bff11623dbc67f811c99cb35f435486a719fe33926bec913112a001c004800b1ef621cc7be8cf705da218439286a30daa35f428a88c110ae10846a481f318d222d26bec009000e002c176886100ae009c012805b118a156c5ff85651ee622c2489c0070012002c7bd8873112a3df416c86a900ae016c6be85651056156c2668ce50a2a230442b8b6710461f3c4898f7701de0cc41948f9783e620e26bec00b000e002444a8f7b10e63df439286a31f2e1c742528569117a1c9416c80590016002400389131afa215c1d388ac9f2f2254003800900163dec4398f7d0e4a0b6402c83a503223e5c2b489131afa22b442b4f9783223e4603c83c69efb3e4442082d9001600240038f7d10561334460842116ce2b4c4198bef11a2193c466857d17f53e4635187250e3e210415a83a50c5e0b64353802b001600240038029078a01ec32c88cd0afa16a42e288c1107210846764f7d8d461c9438f8841056a3e4435483c71efa01dc0c486f30cc2177c2a44f918e523e427cac19d070215e462b86e69ef7225402b805b0db61aa42b08ce50016001c004851510ae3dec4604f938b7603b47154f918d461aa4005805b14922ccc38f86570caa118403d8f7f831215227bdc6a70056002c0048007005216a42e285c11072006468ec421008212dc21c88f38fee20d45f748958d52225446280070012002c7bf88730d4e00ac0148f7b116223cc4308d1d11a217042d44d1d87021a9c005805b00523bf47c885f71a3923ce02c805705da0ccc1d088f29ef713140058009000e03bc0ce8f7b102e224c5b68f79957a3de27c8c6a70056002c004805b000e00a477e85a90bee17144608bbd058a20e27c7cb3710c13e2e61188869eff3dfc46e800b0012001c7c78f8b10c13e3e3548895118a131416c8c971162009c0128333166a226c44f8ad30e8e39940738f8702353e2e7bf88dd0d52225446282d91f153e36354819f02fe3dbc2a14f8b914a006c7c4cdd116693e1e0ca85729cd739ac30a8f859bf223327c1c57d18293e0624e85469eff1c9437a86a9112a231426286a300ae002c00480071efa0d2c38f8cf71ede3dfc42b80ef033a2fb47bd88229eff1a9c0138025023a046c67fc6cf19fd3df63518057001600240038913060e3dc47bb88569ef70b640058009000e1e1c3e78109064e03041d38f7991720bb441648ad915a002c004800701de0c9c3e6879517da3994266887b1a2620aa7bbc91311e622f41d3836905b2067466dc0ef19b53dd60c1871e9ee31c940138025000e) (ReplayFast.packedGroup 6 0x16c00d88b9112a009c0148fb08057006c45c8895004e002c0048007005200ac1d3882d063a0da41c888730dc2006c45c80070016002444a80270052016e18d888d11222b7c3a386b511aa0ccc50f88568057006c45c8895004e002c0048007005200ac3e487cf0fc2220435a88d506360c74199836917ae215a015c00b0012001c02d87e115be3e8c015832483df2abc3ef407b9bb6031202dc32701ce006c45c8895004e00940058009000e00a418e836907b6065408e8fa680af131c274402b803622e444a802700160024003802906360cc47cb401b805623741d9801b00ae07bc450874f1c35015e01588dd00971f2465c401b805623741d982e111620b6c45588a5004e009400d805b00f61adc46a8515118a2304262804b0f8e1f343e48a9115d61e543a387e111363eac7328fd91c4a1d5438180e701ea280408d89db032a2d12025c2db05c222c402d802b11ba012c1d98057004e009419380e7023606540cf817f03de22843a78fd283df00ac7bc407b80561ce446e405b805623740058009000e3e6401588dd07660b8445882db001600240038515066a23144608839098a28843e6879516cd012e03d818305c222c40128027031a047408d807500b2012c168833500b5012e03d818305c222c40128027031a047408d817100ee00ac46e83b305b622ac452800b0012006c00388c100b6145419a86cd118a20e402584c50c5e1c0c44d889f0f7a1f2456987471a2a395c1928fd91c4a07bc501407b80560b844588057004e0094003819f01fa0f3c7f5811d023601e4153805b0d9a012e02588c080b7230401588dd076601ea025c02b11ba0ecc17088b100b612f402588b5066a01ee0fa8516809700ac46e83b305f2002c0048007040e0ce43678693003210846f9402b80f61f343ca820b00960b8445885150055082e46284d3118101ee17c800700160024105882d0096394435682e11162225401380251eea047408d86cd066a20e403d8f851aca1c7c1b0835f094a062c7f44f8585b63e1203dc2f9000e002c004820b105a012c728802705c222c40128f750236047419a88391182145436682db00b2015c1d1807b1f0b0e94510407b918a13143568d650e3e18bc2528f9d00f6196c7c24f9d912a016402b800900b601d42b2818b0ab60d9c37885e104b53dd602586ad000e0be402c805701fa33dc0c68fd51fe21c7a728c6ad112a016402b819f030605fc7f98f749c370b8445882db00ae009c012832701ce3f0408e4ded81ce3f5a68ac37d1c35012e0058009000e21c435b887513de0b6c7ee804a97430f0c1af475586fa0bfc135c26b07b1012e02582db0016002400388710d6e21dc46284c510ea27bc5c58a5d1156229400d8c0901e63944285404b8016002400388710d6e21d44f78b8b14ba0b8416d88c103ea0ebc5d0804b09a203cc5d2404b8d6e22043a7887f0e8e21f43fb887715d622ac452804b0eaa3f6c4ed404b89c622ac45287771bda3a7c68a804a9bdb066c1e98dec80971ddc27188ab0036012c063830106fa280425885768097012c1bf83df16360b1a5d0c007001600240fa83af10e21adc43a89ef171621fc3a38a5d05c222c417c88ab114a009c012820706722e844ed841d1d3e3e742884ba185f2081c19c8007001600240fa83a509c621c435b887f0e8e1ddc5d08e271fc92e86003800b001221c435b887513de0b6c5d04fe58d6e21dc575800700160024105882d05c222c416d889500ae009c01280e701e6046c063819f02fe0c047f0c36906c107d60058009000e21c435b88810e9e21d44f782e111620b6c17c8057004e009419380e71c3a07d4103833902363f060ca819f030605fc7e94e1d86fe066c7bd41f585b61adc43a89ef064e03cc19284e3171621fc3a38a5d1156229400580090036001c70e838106fa21cc7e0882b099a38942858a010ec2107420c89db03ea1cf270ec2db0d6e21d44f7832701e62e2c440874f10fa1fdc43b8aeb05c222ac45283011fc20f62105c2e111620b6c45588a50016002400383a706d6082c43d8e1d0a2a21c446086b71ef621dc43e88751102066c0cc8aeb0fee27bc3a787fd060236cc19383d9012208247f0cd43018e1dd43bd87690eb23f6e0218eb29c3b001c0058009041621ec0158e1d10e100ae17088b100ae009c01280070d5a00ac3928f751fc13dc66e780189c3b0be402c8057067e0e6c1b583a705c222c401380250d6e3dec43a819513de3f5408e420b80ae0cfc1b582e111620b6c0058009000e082c35b88d50d5a230470e87c715222ac45758e570ffa0c0405e8c8510e63dc419a883917ee10242028fda9c3b0b84458820b0d6e235446086ad074e0cfc16d8057001600240038db3064e03cc70e88731fca3dc270ec4c506d622ac452801b190a2234443889310221ef43c88a7d0e9e3eac5fb87fd03620d0c204840504ce27da105c3a700160024003887710fa21d45488ab115d61fdc4f78b8b1b663fe4460820b190a21ca105c6ad06d61ff40d382db060202f472b8057067e0b8445888ab114a002c004801b000e3dc419a88391c3a07bc1058eb31be13fe61b5887715d61ff41d3887513de36cc0d38b8b05b6395c440874f14ba131445588a50016002400d800710e20f641358d4314ca39ca7fbc64f0e653f4e44a800b0012001c1ed8b7d06d2))) (q (q (ReplayFast.packedGroup 6 0xb1433a8859150e2f2a66ec587126618c42bd8cdca00f203c5e75005820a1a7c36885870b82164449989370de2400e4938fff127d4006558856c9fff3414431874717dd3ff634d84e89ff7223c4f04ff9815a02ac35546418112021c0348ff2877f0efc3204ff3824a048c05080fc9fe31acc43e8875145e249c571ca5d150e237c046808b00fa22a42108b670a223c4c34b84d1099e18bc31c86430c921bfc2dd8937126605f43068e2b15c61a3a7f6c0db0a013fa630b840f0bda128c2004fe5872234aa284c69b0a113f6e4c78cd1130d3b4676883429fab095c2f94fbb86360c5c0b48fba9fa70bb418b8fc3871a0e3c0314fc185de162c18d83170b4e16a40b484811f770a2c0314fb18786095432d87231f531a7c2f74fa784aa0d7c15a85ee9f471a8c1b0836702da09f40314f9394be2974789850b0a22192434b84cf09a23e4a789ca5f14ba3c4a7cec7b1113d3e662c585aa9f2f120c0b680629f0b0bb47b24f8187261bca7bcc6f50de20e545734f7793ce0e6437a4f758a0a168c18e41579c4a15c42b984ab02ae280a7b6c20b05ca1cf27a3c04f10a6181a79cc4d71f022d62588c0c31c4e2c445ed48038892200c3c74eff922e003c008800d10ad3be616d832481c7029c0714eef82d2037a764c63112ed3aee4ad89791b9e25ba72ac3e31df113ae261850a800f001c2754a15800e2852728c0071e712ae60038ab89c37001c7b64d5d800e3572705c0071e8d2d060038b409583001c56043cb800e0f2a6f9c0071c1536f60038e549b47001c6d14dad800e36f26cec0071b39366e0038dac80e3001c0384d5f800e366a473c00711cd01be003806e8073001c01c4073800e01ca01dc007007534360038d0c9613001c5844be5800e357a5abc00716ad2b9e0038ae6941b001c5064a47800e291a529c00714a5283e0038a0e80c7001c0314a07800e281a4f3c00713cd282e0038a0a91bb05b40b083628ddf27ac6ba430d800e1bbc18686a900e6187c30a8629003221b4230886b11ba2f942a0882b099a31b63188df891bb001c37786a911ba21c4435830d0c2a21b430f8019104e2ae4315803b00e200dc25b8c6d0a0a364e2018cc98afa10845c68cc898db1a9c27d80dd02d21bd436686c905a608cc7114be5800e01cc18686150c5211844138ab90dde1aa4280815d0a8e364a46ec86b061a187c00c861510da17dc359887d194e2f92380c0d90a391bbe4358007061a209c37486ef16ae00642a68ca110550c36435830d0a9a20ac26688dd185e0062186c8dd00321bc4636882b061a1c94437863907661c0444d84cd15a62d9c435430d800e01c437b8dc118da237400c86a90d4e01cc438830d0a0a1acc43e8a2f1be617cc4368d7510d537ce239845e9b8309f47d44d7985060b4a186ca37061931b6003806f0dee31b437886a9104e2bb439288710d6621dc575830d0a0a35e417b8a15073211cc7774d79800e1aa41c98353072a3bfa186c36905b202d4186830110c12bb60038d7891bb23743788bd50e562bb44384c6d8d52150c5208b4582be0522576c73b10dd23760038827005a20943ed8d0d0a9a098c41588dd16ae2f74395886f10e2133435b887710ea21fc4038a870e8e149429086ff15da15c42b9817b08ca0ed40a78a0291bb001c03985550a9a117c41588271a1a0b64353802d104a1f6c1b4839304fa20b42f9886d11ba21bc1d684cd0dfe22643e988071b81237600380730aaa153422f86a7104e343413e85f310da0e4c4168369000e20ac35182d9005a20943ed8d93099a1d241d28fba91ab09ec12c48d18c4e1bca462c1610295230616d8aa6917312dc63648b581de0422458cebb14c122b6393871c83ff07fc1598fec914b0ae41ec489598221a6c5b647e58ae6315c59b47e387023df23a4c7270e3d132e262850e85c3150414ec4a50bd90a4e32c85630e45016e391867d0e3d00ae41e8674805318c4013c2c50702347a012cab10fbd002e14e800a803706bc0d382fe80170a4c1ec40098b0e3b22003c895004e002c00480070052006c45c802b10e20094468831d06d2016c45a8fc30bee187c559887280b7006c45c8895004e00a418e836903e6016a0f5c1eb0e79082e17384cb1041016e0058009000e00ac43886b710ea27bc43b8ab100b6006c45c8db3105a1b841058872804b002c0048007005621c402d801b1172009c01280290d6e21d444089ef0e9e0b841b483d907b60ae41628195033a22d4458832f023608ac07381e90655016e003800b00120e9c416801b00b622e2015c01b11722254013800b0012001c014831b063a0cc419983691072215c0158019058a06743f283de80b31d243f1402b8016001c004801b11722254013802906360ccc42b802b0d9a0c7402c88dd114a21cc1c888ac914b0ecc00580070012006c45c8895004e00a418d833310ae0c741b488c080b300ac44a80270052006c45c831b0d9a1b1c02c800b0012001c45283a5074e20b46b28ce90e3e3ddc327825b03160d9a460c19d115707bc1ed48a58016001c004801b11722254013802906360cc441c81f30666215c077832b0f921f8418e836917ad00ae00380090016006c45c802b05c620b402dc20b00b621ca170c01b1172225401380290639082e44a8027005207d61c8831c80b7001c0058009003622e444a80270052) (ReplayFast.packedGroup 6 0xdc45d5500b8dba221c54386a32016245c59d87291a532cd44a149d793ae245c03e892b00da01ac0348e8d05b230424ebc06d00d601a474689e1111a204403e805101ca13ac613892b00f60224043864113ae04743678b9f9c8a16a24ebc06901f9190602880e520b913ae036806b00d23f8474685c505b201f4495838113c222343de84eb066a304448b44eb85b2022c0438d29046901f65ad893b00fa190448b84eb205e250a275cb5b127604145cf807d124e10842758505082201b403580691fc23a342e2807b0116021c35686ab20d6209c10282f5045e248c0e48a6113ae2782835c08b010e3ee60ec81c1045d13ae036806b00d23f8474684eb1b6b31fc40d4b9f96b624ec03e86411fc201ec02880df1b6a136c0528b9e9b6b250c036806b00d201f45ad893b1fc23a3402880df002a3ee46da502f80da01ac0348fe11d1a295e1c083b314ad3f862e2808b010e2e0a6dac917016a249c17c8ed505b636d4210902f19ca248c1d28fe0998b0b6c35b887715d63312834c0db20a30cbc18d4fb99b6a248c704c2f51c1136d66da8f929707078c5c14f9386ee1b7a63ac3b31df101f65b0807d12351fd62848bec80fb249c82889170082108403e8937096e1fd48344c0d9f72211a03ec5c1124e1084828891700820234045819d00fa250c39486930c5e31d42db88450f0a419203ec19d0842237c03e88a91f263032834c4b720cf21743fc506581de0432828c10500d601a403688190a2a414474650639eba216a828d05105b602d4830c38119c9417e1b888cd004a2eaa82ec089010e01a407e811a8fb30e4437b438b8fb20e2a828c089010e01a428090510239416e05a831ea0b3036c282505784ae17ba82ac0db0639414e1c08ab2a0a3136c07e504f884213aa826c6ad00f6402c355504b874e3a3a805c19d05da248c1b883a720161b7a824c371112d411e16d8328a08b201c2904837901e20da821c2db1445410600a80dea07f318c37e503d898a40ac285503b88da15e281cc26d058d40de36184fea06b137c26e8826a067183c378503195a632e2320c515066a1902817ca23205b30946d2502b98e6206a814c3850dc1409e20484e4a04b100c27650239fc62cd2050c089010e01440928123014203923afc2bf0ebd408630282c30ce1407e2628c9aa03b277c2dd501b8b4a16ac11085c8a03313743555017870618145594a2589be289280ac1dd0639192e1da864aa027100c2d25011966a403e44d889910222ac4272900d8dba2d262018b489f4b2cdc57f80569c130bcc4134d3b8766288a657c45d0a812a6e54d8bca989331241ec4bfd858a0f7a183c311060e16a45288aa187ee1aaa48fc6630bdd1dce2be85d68ea30b8c5d7467b84de0f622c8c3a517ad146e2a68b6880f701ec49f85870a36164449b867b0ea224ea2c8c08d011601ac036861f0d1e1a5439386648a3719ec49d8587126601ec49f857b011a022c2c886b310fa28bc28d8937124e10842db8bcd0c5e250c39386908a3715ec33d893b0d6621f45178587126618c45fe407b80f62da433d893b0a3601b402a85870b12162c41387c5195d1ce60a3836481732a8402b407b8e7219ec49d86a500d601a403680550b0e16242c58461104e150449780b9122e01ec49580cf0a0a27ac3b9407b899a16242c58827011e161c499867b127601f445486b70e9621dc5488ab110d22fdc37086dd08de3e9417d860100f502e6034806b00da1a9439c80550b0e16242308541125e133433d893b0b16209c029825b12661b6c35380510d6e02e443b887d125621a451787730a0a028c06a8e8d05ba248c1d183648ee7161c499857b124e10846ba85b7126e18bc70440b9898e161c499867b12761a9c2bd808d01161adc3a5887710fa02d40608a91156228bc48f84e50dc21b742b6846f06d209d42fb8937063a16540f1868f123618bc47085b707c602e239cc77312861ce469d4e09811a022c2c985970d1d34ee33d8b708ee719ec49d86b310ee2ac45f98773126e3824388867b12761acc43b8ab1157a248c370806b00a60da469d4e098cf624ec046808b00d6014c34887190d6621dc55886e106d234ec55e892299c7382425c4809901212e233dc67b124d2fa62fc8ce28cf72fa44a1867b126e12dc2c389330c6204147ff893f0e4a1bc42fb8bf58cde21744078d7497d319ec49b84b70b0e24cc31886fb1c02227a33dc5870b8224cc2bd808d0116108433d86930e52250c3218bf5167d19ee21085870b8240342cb85f7152a24fc2c58589104e2fa4082857b00d601a4036862f0cf6403c74689e1111a203c2db500f8d4a1a7c59d851901aa1412806c08d011601ac036868f0d2a1ca43325005898a31c2620c6cd04652fa662089370d4a04145f4892b09fe0fe4280857b00d601a403680550b0e162c4998461104e249c31880a30a8e24bc2668c7098831a940828be9125613fc802808d011601ac03687290b0e164c2cb8c40a01700941ed49f9833a27e25f4c58712664014046808b00d601b45f489370e561ca42e0893f128619943478643201317dc6305003828e151a5f4c58712662fa48014cdd840a08ba5f4c69f200a337436b872512862fa448d9009124d2fa62c581050116021c035806900da0cc419a82051d1a245c1d982db045e39a42cc8be8a01312dc2c389330c62)) (q (ReplayFast.packedGroup 6 0x28464f18a1111991c1641088990e092f36143835e975325fc5d3c64312ed2e6e55888cc96e30b8c4b74b6988ea11825b2c4c51f161b725b0c96f06e23aea5a6c18d078d2bde2a4854102c2052257ac05d0ac12b8e054814895bb251c825896e955b01440068e50952b3b244bc4a5b84a20d7a504ce8318a5250e0ce8b4d16d924fe0b483a2927713145fd869d084e10943e78c90926f0f141b5898c92670ad4330492b85b603bc060819d14462e9c084492780a2003c008800d10e5248e153823292370acc044c0510111197e34b8dcc88971634225465d80a20574031455d8cba01e432f45598ab2017c2ae49178d323db246fc03514b523563068d54904f00cc715444b88963fa240cc4a51b3120562be8bcc8efb163c7ea40cb8d5a032a339c5891bc9146e155877c89d7070c6e04307837223520dec0cf016502360288af48113003c6de407b9606313a036c88d0dc10146028892680d7130c2724069a0262fda028c30712760144275807b0b82169c0e481bd127e01ac034806d0a36226c3de80891d1a022e1c08c4e811319cc495830712763f8448d805109d6146c44d880f1022022c04685c10d1e18bc044840309ca1a5c5e74673860e24ec7f0891b0a36226c3c18819122e067402090648a370c1c49d805109d620543948943011602342e08c3f0d1d0c1e0de86b100a213ac046808b060e250c3968f310d210c1e359887d10ea28bc52e8421060e13ce18785ba860f1acc43e8a2f00a2022c275808d060e1a3c2e18bd0861f1a5c5b34307991a01420dec05109d602242018a95127606f44a18bd50a36407c49541bd80a22a547f8893a820b1bdc050c3691181014649b8051128618e404484b7080601f6210805588663c4c3f8405385e61aaa028c07d0112100c03d806b00d2014c0368055061e24cc279893b020a1ab4183893f00a224ac20a801707ee0fd435585f304b20d7417685471d1a24bc1c084c719c21b82028c07d09e624ec183830f126624dc25b808900f6014c028806d00aa104405084d709b6117c4138fd5074206f2050c089082201f4279893b060e24fc356893700da12dc201807b00d601a43558ba905b23a341c08d27020a01ec3f987fb15d61ea417f8301039202d42d385010b8a1454050891a89e724dc25b8089080613c20dec01700f601ac034806d00aa1aa426b84f309ee117c0de86f7063a3f5449f8e8d1b56248a278c421198d0c3e49b84b71b260222183c105173501f649b867300fa014c02a862d060e1c941874307820a014c02a807d0c5a02242ce893700f6014446f86ad0da21b4c37a8307082213c43558ba91c120e6a183c08900da01f4652859d080601ec035806900a6014402a892b082a0c1c1fb839b0d560d4c2a3892f098e33fa46fc07d061f24cc2fb8937096e0c3a40ac08d01162052454c4b7053121562ff8a028ce724ec25b807d126617dc326c6310531190659d8518861f24dc65589428113022403d85a50bee13ac03e89371266083625b863117e9022603d8089127604142e085c5126e246c210810712861ab410686410b56339c28584c3098a24ac282830f0d55190649b84b70bee01f44998d75101e419a106c0891276170449b85c51236041c4a186ad084212dc03d806b00a601b402a86410b5617dc03e89330c5a1984318857d1aea1c944228847101e1c7453987cf10ba0e9460a84390ce61a6c10683248c83170449b85c51236108403d859f1146190452f8d75126617bc3178cee8c8310842e089370b8a246c08389430d5a309c320859f11462fac21084b70fe210e442c807b1aea24cc2f7862f1d8e19d2320c07b1915041e21084b70c723c4c57b408980f6190449b808913d2297c6ba89330b5601f62fb861500f902262108641126e12dc35885c903c61acc43e87f708721bbc499859f039201b403580691d1a1acc43f874710ee2bac35888c105b60da41818089070224fa044cecd16d215342bc8089020e245a320c42100f6199c2e184eb123619042d581c90d7607cc46f88a910fa21d43d28a2f13de29742dd85bd0d2e1a642be858116320a5c3268f6b10a9190635d887d10ea28bc57144eb8bee187c03e422180822ab460340a1922e010460d407d80fa24fa044c07b0b4a16ac11085170141021e8078b3e80fb1b744468adf16e2190403e892b09d61b74446881115a6221c54388910e8e2d8456e81dd00d601a403684c509d202d459a8943010e0c64199891701de36e449790352099021e0ee807b0112021c035806900da0c443559035125e36e45f68a0896c31ab46944add80f61aac56e831b0666287c48b4add898628b4495464196ca2b745ad893b00da01ac0348e8d09d601f4495807b11be22a43de8ad3098a2dbc5ed8bf7122e02d42018b610c821aac356894305b640f43c88dd11c091906036806b00d23a3426f864100f60224043806901fa0e0416d811d05fe1b3c6f44b6180f60224043806b00d201b44978db901ce046c08e83350d9e1b1c71184e10d5513ae2758b6093af0ddc67244eb85b201f4495806b00d201b42758013002a029417a80ab05e2248c74683770dca22343de89d716be245a4ebc07b0112021c029811b023a0cd436781e714a113ae275891b13ae0bb449186dd11261d3c80585c1205d402e4eb82ed12461b74449874f09d6246c805902f926e) (ReplayFast.packedGroup 6 0x86c87b8f3906b6162c2d085c3221144a644d86fea24f108440a5125938a326c4d450f78436440c2b1865521ed448e2e29108a24307cc61e51179336445c4df511f86620c5a88ec2d50519446e44d880f177644662de84211329445e4e389b9222b364c6ba4f83938226d488686431f05444e4e08c3d13694446077910f9b222542886c421132d442e4ce89c118da26ea884c203038d441e4de89b717d22692882c77d0aba129a10dc21b220701e403b83cea2031cc43784da1862e0c7419780e084370bcc03c80170ac6368410d86ad0b1616842e286ab0406135c0e3841506b611cc2a24da1843a113483b421d8a8a0d3c37b421b85e6162c2d0821b1e72104c1ad834f027e17240e3806304320a3210dc56300ee16842c582f3002e004c1d284150b92017c239877d0a821514261835b069e03f40e381e90436087418b80e51b4143fe4df89c313361bbc4dc50fd85b610845044da18a2e048487d90f51b4241ec4db50fb92fa25ec4bc8b5d12ed43e616d89f4a1ef005c20a847308f200f425350f58f8e21dc359904312a943c61ca8062a1df11e420a4c8d827e05a41b243e380be004400681610d6e21dc55883e3157a3e8c41643e3878e0044006816d0d6e21dc5588a9102c201740a6805f005a20943ed86a31f460d941d2825b21de42ec878854f10f62fdc35b887715222f6c262887514ba27bc55886e10dba2cdc1c1846f0ec21d743bc8c8d00020f8c879cb95018943c622f8bf31c5543be0b0805f1f460e9456550ed93be0c92875c4830bd943a603184551abd439e17685ef0c222f94694cfc31a5143960c6818706cd02a60c380a901f9438e0928d77008d32be26e8cae87730ee41dd89da83e307c4870c6470b7142ee00790ba941315f450448d1872e23420fac2ed03e91fd640d87c70fe9437e26b8f39194a151a797cf2f0a094376348868b054609e42e182d0a1b701d403b8660a1b3170c7f850d785d6308a86ac6a70635434e0ec8a509693329c3fb866f169210ca42fc19b033a217a868c727212d433e2fc8026a19b0ddc7c990cb9e4a0d12864c75d0f1204c2456c6571159431e1bb8d4ea18b140c48180dea18711742f650bd87020f6a85cd0b9217943061538690a17f10f429050bd8322129415a90bb801a004443750b9894a064415a800ea16f1a4c345828505a142d622e8e82a1670dc42fc8d1f858a347a858c7330e3d2b6e56d8bb6a15f120c03141ef86e207bc7474ae5846608c414082d28217010435d8ae5021542b60208a76a157077418d50a983ca3eec2d550a7808e145c0904af98ca60b34347457595f215d2852c2f105de21ba78dcfad1e3537e63218df8a147131460250a181ae0c6284fc6870d060a3284dd09b0a85427626b8b592137150409f845500c542663e487910afe3242577c3d915de0bfa6adc3931ab5425e5ab908d212b1bcc37885551429424e13e825c987b190c61e8bbaa12338dc1a14bb7858a2eda847c6f50de242363128a14a117094c00750898ad21c8a51bca3716f5421e1cb831ca10b15f44ea507f8d6a39bc1a14da18d6a21d44f78ef889eb13d41cb83991b4113d6354831d20fe13d4841cab90ded42061b28189029541fe35480dd063941f63308722a0f70b6c434507986d2313a83bc6f720eb0e54839c39300c541c637a86f1072a2ae26d0c6a500c62ae46d04d8380ee360a837c72720ce2d5c836c3931a1941ae0e488c0a0cf1c9c7bc4c45862e311418e467b84ea19ea135c27104d54196125835e95132a244f1505d8e3a1c7c15784a500193e5e1ad8dc080a301447cb4fa380a23e8a7ddc0511f753f4e0288fd29ef301447bc4fc180a23f02003c051000d28560288a149573014455c4e1b80a2386a6aec0511ab9382e0288e0a968301445a04ac180a22b021e5c051079537ce0288df29a2701446894da380a2368a6d6c0511b5936760288d9c9b3701446cd4d5f80a2357a007c051001d0036028800c802301440084d0d80a23432584c05116112f960288be4986b014461a4b5780a22d5a573c05115cd28360288a0c948f01445234a5380a2294a022c0510089292e0288a4a80c701440314a0780a2281a4f3c05113cd282e0288a0a918b0d941af81891189413630785f0a06b01442a7854b00c540be06d816502ce3d94354850093ab0b744ea41298ec204a43b650138b12162c4384eab80a200447554cb780a2158c2b28cb6a0172e6450082df1a293fc602881e31e9616a42408fba9fd30ecc4e04fe194be27bc5d6869906513f566298a31064d3f0e0288fc29eef05b41d04f6d85160a2418f4025804a2332671c5711c4e338a764c05113ce17ba763c05109ba018c50684510a813af6028839507260d3c0318a0d08aa1512757c05100223aba6b0c1911ac13a0e2f985ed055e0962728c051001e0034008882c9b9b17b46e685f09c571a7c38a85ec9c131a7c38e4de9874e32426f2c0510c9e357c2f8871d1b9b163c6e0c2ad04b136f60288f770de136660b583189b2728bc44e8ace997f10846ba8cbf0a21355617a82f310c12b8e0c38ae299df06446774d29827e0d9267fc24f0bdd33be0c48542998f15f42ea4cab87060b0c1ec4c8d922e0c941938821012206c44fe4c8b8caa1c6a613c2cb0d21306e446881117ed301e0c680b297eb125475e40f781ee01ba5e8c5651d19))))) (q (q (q (ReplayFast.packedGroup 6 0x26fc6e7896aa3c31aac8f188ff015647828f1c07101fa0bbc8f0c11d066d477e1fa821ca3bb1acc43b8ab10dc23df44ab421d843a15228edc077031247666528548a3a7285465d519590fa20663598bf713490f364d3901f138508760b081890291086e10d821d079a164c2d09155103210448ae919523a64734039856ea3a746548aa8a25213a2d64039824f069e17bc14686810cc5465626b91950e321c5c2f783570d55465626b909d16b2093c1ac85ef0e2a2c9a40cc81903220f3410e859322aa476410d83a523664654252801123a635b28ecc593079a087440c87190e2e46542f7853906ae2c9a40cc3cd043a46cc40c51d79f860c728d7c80f165546562f685f10d4a0d6c2a348198a821514352835b0be50f368ca915d043a164c8aa8819079935b600691d0903346548ae821d0b26455410d8403082235b440c800d10d61c4438c85ef22fe096421082790d22006425b88f3086535b68aa8b591ada052402e8dc10bde46bc1e651d38b82198a8d7c62f1ada21ac327801900ab108425b8054a32b08742c99155043646540c8881900222c7a8cac21d0b26086c6578b1e9adb137c6b6800ca0f7062403784df0a852c7e8d9841500c23a0a10ec21b0b42465458f91af20f61bc437b8393072a018c239821d0e220f3a83dc21b163e164c1d2907b0822135c86f91cf028e0d64355871723a217042e291d6a0f7086c2d08b1f235e465483d85c10b8a46cc8e983cea3af21bc4368019107247568bb88671c75474e80191710022249c757886d00323d168bb82c50c6217e47a2507b8436168458f91af20f547464388acd10dd44f6359913d10e9473e51291850a8141ee2d0907b232a0f3a8d7c079055a0a9c8a58ca52006151c038834f027e103c8d751cd801a1274801c4df2005472e437887b10da46ec435507ba32a100c1e1907b0ac6472665b8011001a471e80f887aa0f70f0c8ca8403144a46148b885410a8a004475584c30d520d3c43d886d0d6621dc5a580b5063a41ec74650c7931626dc4e189bd218e25ea8e2c9bb133a1bbc4e051c385e2311a53ac9c5133a25b44ac84210d6e010453a51c19c7610de4ca8965086e25428dfc9b919a225aa8dec9bb138e26747ff89c0a29f453c16d8373130e44ac4ae8b631311453e4bc896f12ee25cc8a7895aa19b0b7486651ab936e46ac4e151b7a36e271a8ddc4c51bf146e618f91470a8d46de4dd89c516ba27028dac11104553f6e7ed895ca36711cc1fa8414963f2c7c1e451b1931625ec16e8344a35f0a3403151ad937626744e08421098a15f43188c14a35726647ff89bca35303440594437884210da8d3ccad131d46964e289b7133238ec210886710292c3658688aea347261c2fc8988a31726ec2fc89c0963f46542c9821b163e104426b90df23161c5c35580af231b01c41e34b1fa32a16842c9821b074a100c8c687110ac61c5c3788ca5163e17042e2919d0d56151c16c80af024e451c6c3815f05ee0c7c199916b233e44ac4c0895d07aa25228d0c9a1132225348af89a2a33f0dc41a287d711262af28cec4c309ba137c439886d10f62fa400c4b1fa31a1c5c2c98719232a158c8bf8ca50e221bc410d840323321aac2a380af024e451c6c3815f05ee164c35582d90b420e9420183c7054e1a4418f91070b920cbc35d916b10ee21d43e98a5d163e466e8958bed1291466626184dd09be465e43d8c9b10e1465603b8ca5229930ce16e8c32a32715f45f1513fa27e463c8c88373130e26047ff8988a32325e44b88fff12ed463e14f898e94f729ec45d518d8436462c26e84df229601bc1e3518b8a8615040c491899f2232928c3c6ab0a8615040579185994a0fd40395183a28e14028c0c32f063145fe23c84bca2fb003400c517b91321bfa8bcc2d10d2145de0f989fea2eb1f245c451738d7a1aaa8b8c5630a8245be26e84df00e545b65a286f6a28f028c8a3514f85c613145b15107934a270c2629106a297137426f8070a273017c03083a08437086c8a7915d001e44e48a4c58b0b42456a89cc21b229e457400782ad056a023426b83a50b16168420985ef038e452465282d905de437c2a0914b024e057c37b91390b82171428a916522d7266c4dc89bf22be255a8b2cb6122c245948b4c98722cf25946808dcea2cb18c42fc90cd22c7009c4ae516192ce265c7e48952a273023400782ad0b16071c15a82ef05b217bc89c83c8a2bf03bc65f5139854e0ad41d28711097a1a4487fd0ff227226244de89790d6639bc58e515d832206245ac514989ae004c8a490dea29f086c00b914f0b1616848ad800f028a06442a28ca508aa10528adc2f30562456612881c6a2af0f0c1e2800ea29f086c8a75155856a0ab42f7515392da27d44e2515186e2353a8a7c017082a162c2d0805f08e6452e8a5914d832206242a2514b8026003c0468149055a151c35481c6a29314048a3c15d0291451602e825ca22b17042e2829f1302263c4c391151311450e4bf914192f2364c89b513f853e263289eca871c752dfe5bf899ca2770b7458e4cc9896e332289cd1390d6626647ff89b6a27321dc43e87d3145e44dc58e89811aea261a89bc9771aea25c210dc21b226b01e403b83c6a2670484091816301c944c62be85b8a25f26244bc8e7712a544b626289a2a25713144c150f78ac6151210dc07905e6) (q (ReplayFast.packedGroup 6 0xa7c4c58ae9131d48fe031825901a601c2917c541245e151a91ece5f00dd48ee8a3831ca47320e44168871246f0e9c4fa523596ce266a919c3a706912dc616d8b709d973b2c37f5231a1be3c04917c18b228d48b6212850a8a1314242dd52238d6621d454392118dfe1bec3218ecaa3b7263471889b8a2930eb44c64ecb875a261a556c00d02911c5e4c683a71d950f263e48adf0d6a36cc4c5421b843611fc1e48717155a13741fa83f923e247042d084110b8217148a491db24220f3a90bc6390c8626d2908d22b1f860e4c6b851db874a2834031816b23ae46f437f889b1132203c5589217237d452626e92250d5a488a556c7170792086c23f85c12292164c2d085c51dfa135c81a8aad243d452610d847f0e2e17041e485930b42171477e84d7206a470455683cf07921c5c10d847f0b82164c2d085c51dfa135c81a9149155b0f0c35682d524221aaa38bc3c9043611fc38b84dd07ea0fcc8f891c10b422ab450683931be648ac00891db09821cc4912870f094d476e38b83c909ba47c48e085a104362ab4506839324562f741e74aad8e2e10441e484dd23e247041fa821b08fe2ab48ed522b855a0a9c14651db89ba0e942b0813f0a9248948ed4aad843611fc1e4871707ea0fcc26e91f12382104455684dd078629ac008849924531524913c1610ac147c61fc83f509ba17cc8aa89d306b615240c891f0a44b0f0c2b18010a44715241ac86aa955b1cb455683cea443093c2f951fb894e0042535c3c3078a00442b18655094d1c5e1e4821b074a47ec2a690350e2e29ac2e18593243e476e8d58acd236d29ae53585c8a3b30f3c8e0c19123b5452603c8075229215bc3e28070a2a743e44b250c192fe0b6c8a94a6b843647ec2a683c90b42164c38b903509ae1cb455683cf0d5e01dc0a2819114d647627bed1a50d6621f443a87f7150e4702556c07922fe4302535c24f0d5617bc34092108e2f086c8fd90350a9a13f42a787e3079211fc1d283c3078a067c2d091d70e2e170c260803d23ba29ac6b4800d155a3a344938871006e3df28eed1ab21eb1acc43b887d156228bc8ff8b37226d1c5e2e483c904361f8c8fd83c5008e153c0cf84fd08fe16848eb8339024a153481a84d7074a1c5c4bd89c318fe43d238bc3a50d6a21d44f7871712fa410c4ab471787921ad443b8ab10786080c2d08593074a47741b492230d56488438b917f0d12125490e828ca4472cdc6aa5221874a1aac385871521ba071c1b28147107243e44304d698ac619646b44f7d870204747be51d785da475a90fd155049e17bc2f9845b0cc548761ad8548a43728341c992198e6237ca8eac9c5136e25a48ea89bca42f2cdc9015215941a0e4c6f952138bf200a2908c35706960a32907c70b0d553f2614f8f9192ba25bc4c08f259f92252249bc52f0bda129433147e389f212fa1e4c3c91f22164c8aa85a1043611fc903821d0fc617042e28efd0d5a011c26b84fd09f2153481a86ab05b248141d283c7169a0e7416a8183051a047411b9209241a3c9449b91e2a41b26244ae89491442482e5708bb6a4132d844be52058d5a4812903c52f0e3217b28f3c98b190a25ea3f1c21b1f2208742c9915523f613f427c854d23ce481c1d283c7169a1f8c0c18229823a08a408f52079f22164c8aa83a5008e1f8c19c8b4d02413df67be8efea3cf086c7c8821d23f640d42a684fd09ae164c8aa9207078e1ccc8f0871523cd481e2c98f9122aa168432785ef04fa0c743519205a3c20f1a10ec4dd043947863558d7b05e201ba10ec01508ba08727c8c3c923c2104400b80151f22064410d852d0b42164c23f84030e221c5c2b186ab002245fc17b90c1000e15840b5816d063e48142e28333234245ac2628bf7101a204c4088a5d0fee223428584370dba17e48865205a20e172435d91f9065e21dc21f916aa3c30f2410d91fb0a9a13e427e854f1f2214b42c987110e2e158c355917f240a171436a804703223dbc8f083c6a40b1c5c3888191240e482486386b310ee21f45588a2f23fe468e90291a30db9482647f82ef2319481e0c890c1078d477e26289a6a39301c48e44f9184363e4400a84dd23bd4816642920392f215b44bb481990222b7c40c5189934a262c4db897b098a2fdc2be82dd1e453f560b5816d06393e461e4821b23f6153c26b859323b63e447ea86ad0d56332c8c44fd5843640d42a684fd09ae16847ea85c8a18f26dc4e18999137a431c68d8d04a40303bc4a45137a26e25e28ffc9b9133635d44df4fd5a3b60e941e391ff055a0a9c351828d06d20e7418d832f23ba262c4db8999137a255421082e301de3f528ffc733078e47f615a871a9f23086c2c991fb09ae476c2d091fd1f2245fa8f9d1f31d9547f681a854d0a9e135c8ed83c700f20ad415682a7194a1a4414685490e160e7447f8148a3f712fc10d51f9930644ac64d51f7838e01c28c4d1890a9147d61718b62a3e71b845e1888ca3e3129400851ef931a2d1c4e34a6b849a003c2c78a6aa3db26348f5c97d23d30dac8f14f2586ee321479283428fc71f8c4c689c312fa255c1b58f7c8fc747a44a4898b0fc625ba8f4c3710dc2477455890f512f5479e72f871b0d3e1a8c71591550a6e0f1c5a680b300dd3b2e4c689c31d9625aa5e1c7c915be1ad44c58bc312d1430615a90c0a3cb1b844dc51e3931a) (ReplayFast.packedGroup 6 0x1594384870d0d5649142f685ef05b211cc11b804904fa13ac50a80630a3601c40a6808f082a17242718207045603fc19d8989137a0e9c83f433b8676262c4cc84b708420e9c2198b0f06850cee35d887d0fee1d640638eb106751d6643e87f710ee1f4c3ba877b0f121d64021927702f70d1c1a1817b0265090e14d89e50b96086437b83690de22f542c984030a861504093815f08e6018c50a826324a609f45568ec902861c1c03786ab034a0b642e4820704861eae4c58999137a12dc21083a708661fcc3e991b084871aec43b87d3048626244bc83a71865090e35d887d0fee090c6518980848721dc43e8aeb0fa61fdc19d82ff03a21e5c3d582428677328c4b8422b808a0cec1154c6d9b9e25a214dc21917aa1bdc2d0840309861aa426b829b236a10542e48d07233626dc4cc8c6d1379466e359887710ea297493d8b4b016a41448cd82e310d22fb44a851c98e46492c2a251b589ae1a842c9821b0526472214dc21909ae137c35484c30dee0da45ea85a10b26086c20180750aca41f40378d79082a17248d98d070be6151411b81bf024e0a6c4c58999137a0b8c25b8421074e10cc1a08b0f94fa1fc214dc6b310fa21d43fb8a5d0536414419780b504562d2c01f8991161e268a644c953221a2e5214dcc9b132232244a6426f8cea09bc3374229929a38644b04219843608a42b28c7920fa086426186a10d52135c26f87230c5e46d2121c347068a0a6c12151b58b42164c20184150b9246cc02f9139040e17cc2a28da1046e049c5b891b511a6242449c898b133226f49198421074e1f5466a9099095a10ca8dacb710d6621dc3e991b5246626328dac87514ba21f45178ca710ee1f4c5758b7124fa2d2c78c91b5246626044b78b2b017a0e048108f498e6a3d228dacb7113120e9c1b883409f6712dc2108bf7152610ca10cc21b0452159463c907d00ea16842c984031f66150c2398139028648f4031806f0c5e17a48da86a3038e44240f48219051a0da492e92878d662ad443e89bf13361fdc651525d933226f425b8421171b2e342de51b58452159410d8c792161431e5fb8972a0fb159403a8077194a1504350907c98f3159403b821b00b61a847d9854308e63294327923c8793003409e925300c508a611484d70b42164c10d90c707924a1c3518c79236a172291fc01910e221ac53fc6b3096e108453f51b589ae2794399925d001a196c929923f0bde1c8428d8501009214f428e8113236a02ca92ed25d25173aac7288cad124d4a1e1e4822909ae431c4f2821b0e6649b293bcb0f130129e653c88b6a4db1c7c38e862f0cb6003465b800f247321ac87fc6b308423c4c43a43c98452135c86389e522fe16842c9864f0bde0f2487f8b590e12437287fc64f0bde491493a92771b450f2686385930c9e17bc11b822909ae279492285c3008e168420186ab05b248e404780a505e202ac006850106720a3c929851d0e2e046c6d18195029a43fc4c5896912f607cc1d38b7d07921f8287fc6b510ee21f443a887f15d61f4c3fb89ef14ba1d1c21d90ff117623c44c0895d12de3c0c7128e9f1716402c4ed50ff86e20e9c1a150c78452135c2d0821b21be049c8a3850124da43fc35185c90a3a41441ce831d16e2431a87fc1270b261aac92680af0ac60b64399871d0cc201c417790c7a1fe431c359887d194e28bc8ff83a7130e26046828988a4db08a42e1804709ae437c8a385010b42164c10d926d0ac614748bf92870d461c2438980a90d224a2c946529190fa4a3e5178baca51b368c1658aaca517057c0ad831d25130ce408d52878b86011c8a386ab199602bc0ad80a902364a1616c833905de48e2936c5c309ae437c09385a10b2615049268ca524de1a8c03c820324da368c0a4801304c2427c1b492830d762ad443b898d0fa60b8c6d35283931626dc4cc896905c615f421083a7175a0d143eb8846a50310845d64f7186e23dc293ece53130508a610d84030452130c35084df24fa0a4c93f865b248a452a93fceab001e326c43d527d8986100c93e898b136e2664210857d05c62fea93ec6b310ea297464d927b96ce264293cc6a91b3e452a114c593045227948e45277a4a62ab293ac05d027a01c412c5273931625a454189bca4e332b44c14c7998f215028e4d1b3163e498c00750498ac64722114c21b209208a2936cca500f2017409e825d038e4612114c73324de151c1148ccb00be1052114c5a124da08a2937cca52496158c39042298806441c359887d145e46cc20a851723fe17242a08547245e017c7b7812715c60c741148b1ca4db44e420a50498b42164c2e191b3082a145c02385410a8e48bc02f84790ac6049c5568ccb15c6195c35587090d220ae489c819f063a047438b8b1d131641244b44b1d96e21acc43b887511021f4c52e874f23362b741d38b1ca4d70b8c410526983f6499e07988dea4cb052484584a50a8948fe9318455248a17bc124923ea4c717b415785f2a4c318e45a38988a4bf092403881fd038d497632d924500e1496e399905ca4b307540e3525780ea198c91e5255931232144bc52538cb609242f75251828601ba927ce5f00c5493639185412497127c6525249a2720c7405a924913162d2c4c1524993c60eb45e1889aa48f390c1a152458b1e422c2f752438b1e09342f9523d8272050c91e8062a483))) (q (ReplayFast.packedGroup 6 0x48242b78185031e048c7c891e906e647aa1d0c29b09ae01542e0859301560e848c386cea29f373c4b246cf89ae168486f8ed7245e453c58785010d9e0c7a8c3d26305c230e21d0c0550156164c2d085c10536104c26b85c50742329403b849d230e453a8f5c98f13822a0c4b6514f89ae164c86f86ab228e1b0c28043a189ae116c89c86a30d861b14280831701ba41f41d08b5904fa36042f7513991fe35ec94b429b80aa17042d0859301563bf425f8da7236612fc2d0805f0b8a170489c829b1a33453c68c429b8536332c18e84df245d02ae05580550e4a344c37886f308fe283414385931df945969428966a2bf26048af8988a2c345844bc511d932a45dc4af47e38cb6003a055c05525261ab426b85930d5617142e085a10436100c94e839d22ca1f8c2a784fd206a44740558981131a26244b78421096e0e042198aaf0fe502ae8f580ab12ce49b492a40ab873a4824642888d11221f243a3804725420bdc05780ab0a9215942b18f6f001a0474929929ea543011c00981c324860a3416a807501fa067c08e929fa5422fbc821894aa23b14bc391924b0cb617a488e516580aa1ab494984d70b2617042e286ab04364a7416c8403253e1454952829b0a8e049c09e82f7038648248b085f322d64594950c3a71302457e4a4915f130d4a7e16c84d70a0202d49508981131a26244b78421096e0e0494f52a1a3d602d416c83712542259c4bc83010f724a9e4f78bc4a54b1ab4364871f0e3a49bc2b285630cb64a8e006800f05ed4a861b880b505b248246e7895f084212dc94fcead06014a7647f82ef252f20e44168019150621ca949c40300aa17043568593097e46cc2d08efd00be0a6c35585c509be4a4c94d84c3252d4a6e4c089831f66262294bd29709ca269c94cc9a31506258294bc81310221fdc446927d25214a4e02f913919970c7418b833301c10a6e35485471dae332a02ac0550536153425f4e17978a25823acc74f1de10a6e14d80550b421d642e184bf09fa385c949898aa52b26644e28e7f9cfe1bfa949c96913864a1655e926d911a1f245e251f390ee2ac493e4e178d6621dc558926d131a36dc4e3475985361d644e289bd0c72270c5a9c98b16a62af23acc29b08061acc43e88750fee2a1c3ac92908537015425f803d09fa135c23f85a10b26100c70b898b13860a6c2e18371074e47ca14dc9990842270c2e484c1137a12dc21987f30fe21fdc5588a5f106a479c6ba8579136e35a40ce829b20a2255270bc055097e13f42d08e170b861c5c3598877156249b660e927d063a0c7c17892849c2f086c02a84bf09fa11fc2d08593080617242608733007a40d4359887710fa21d455887f7145e27bc7658d691c2e4a44949856511ce1c4c93652938e3e1a8c18e927ca52326fc651899aa4fb1b84923c371070225ba70bc36904fa0e742f9852f1c2d3b2e3d591fe9c2f1c7c35190510dc226344ab8bb185c62ec260dcc1b15791eae37086dd1a0217e410ccabd1311015610c92470f5627144db86431316100c02a85c31c2e25a202ac643133201544de47ab8432491c3d586f10dee3b2c2098a150e62170c5424ecb880649f43598875150e297476592911c6244aa948ce3116ce260293ed01f135147de8fb86b511021d3c948927d12b94a461b9895b075a37d293ec3b31be9491e10c87ab0de2491c2e18730a48f1bc437b83690b42164c20185c90cfa358c2f7847308b646cc11b827d142a135c6d1815f0a8649f44c589c512f60eb416e9247168d49f635a887d10ea1fdc5178a5d08760a7c4c0895d131e22ec2b7817116ce3c5478184210d2e134432488270b75476e8df886723b52a1614f8a850d6946d68da8e338d6621f45178fdb1c6649f2924c42124914a364c589b712d2190c70bce1719a14a2e5f0927d930e3b044b25249a5221ae23d5c2190f56492268cc98f137625b46d482e303e63462924d24924ef46d44e25249a44649225c0c643170146ee93b86b3136e26648dd89a4a4ef21dc43a8a91150e1bec321926597ee2682930d2491389495e2fc8670a30f1a8c1779186a493263c65689c6a3ab262c1de91d4a48302d408451f793120dcc4bc51ef92da07cc8f74a85950a3f6a5ddc87d0fee28bc5dd8436a3df27144dd86b30afa21f45178b7ea24b36a489251c5930e26046ba8988830f063c0c351b593160ef48d2519ba38a27120c3c1870a8936a626289a8963f498437d47ab8b262c7c26b82e104321eac8bf872d211618bc6d4508ba1ba17ba6d4cda920ff2cfc44d8ad3101e2b7c3598f15133136a64e286b31b5221d258fc7ab0b8608642d08593080646cc20a8b1f0bda17cc31786512116070c76b84c3224a492492047ab8432100c3d5907e85c3116c170422ba11608aa14ec45b053941fe4cc89c5137a12dc31c807ca0fb495c8a34da995d226742108f129b4f46cc20a8b1f0bda17cc931805f0026499403b8662961f057c66547ab8d7621d454391ef0eb32cd48d3429b8d460bbc17891e10535146e35786aa853701c4945422b8bde246c8fb86628433164c10d82190de21bdc5ea829b045641f4121815f19961aac384854108e628545b8812706d2100c3d586b310ee1f4c6d48da713021bbc4c4433b932a375469342438a86151c2b18ca484570a6c10c86f706d21bc45ea85a10b26100c28f89e50486) (q (ReplayFast.packedGroup 6 0x5f43cb843b075e1da254dc9b7137a3aec4e141eb8b42164c03e80550216100c8e78e472006151c76b887110c221b409f8a9b0b8620e443592b310e215f441287db005a419c16d88730d6e1084824887d10fe2b7c5fd8da3145e1d1c66984d1099e098c2dd8e2503d61d8254dc05500fa473c723900310e221b48998019153621ba899c07d00aa090c0a392b110e1441661e80629e6f01f402a909b187b0e4c37b4b8da39a3a3485d892720463aba561c9db09a23cda319cbcb0c662b0a19dc24b038d01f626b833b09be1a9402a84030b8217148d9807d0efa17b44358019107218bc0c3c421096e07cc5c6407d8d4a0cec26b85a11dfa017c8d985c50b82137c35084c30216100c61e86f10e4a1b243658187132a26ec6ea921700f9061e0728047220a061c8998f7d1f0646b45e55105833e438c7be90fda42e3f8c61d4f7d92da26741ea89589a9f21ac00c8cc910d930f6352833b09ae168477e847900c2017c01e91b30b820154085821b1efa353c35484c3237a445c90b8d9f0afa30f40a2836106ce0da411b8a4d1f05367e4ca8c99136930f66cf83690986445c8de92170d521a942be8c3d0a763e0c1b38237149930f6882915903d230f26cfc6a90d4a0d8469e853b220a45626a7c4d709be03942e285c10b421aa435084c30d4a100c8ce8d9f0d921b2c1d1819f06be0d8487182370a761c8c3178b171526353c8c84a93886e2a4c9324d4f8b8a17042be8381149a265c4b383d512a529362fc8a4d1a9d2c5e9488b1723fd367e38f8d650ac6367c3304f7d89be130c430886b003243f44364dd79bae21da782cf050ed92d0e5a188c286770cec26b85169d670e046a7433b89be135c2618403232e135c19d91b300aa100c3be8df9255a135c8d986a9233137e68d58d358d6621dc5489265203e268c5fec6ef13212eee35486a523910cee26b810b09be105402f80e50986100c19d8871006e21ec430803900de2d2c060819f023a215a19dc4d700aa1bc408584df082a017c07284792366168426184030efa0cec5ea85c30cfa011c5dd8f6f14ea04740738bfd10ea1ad44cc89c51bf226da5feca5d0a1929d653a83b31ef92eee02384d709be039401e86a90d4a1514253814522b2067c0f480fd023a29d493f8bbb0d690cee26b91b300aa1df437b86a90d421a9410d840322024aac1b381c70a7607a4391862f24ba1acc43e87f7145e44c419d44fb936a2ff44b241bf84ae0d9a085c05504360bb40df810b08fe13f481a8fc31a6a475a085c1bf09ae015408582ed0b26168420986ab0d8a3f4a085c055037e042c27d85a111c7104c8eb410b80aa06fc26b821b0fb23fb428080dd01aa02d495a82ed0b26168420985c31b463f0c131835f0496093c438886b005a1f6c412887310ae20e443686bb0afa0104085887d10fe2b7c3fb8a2f0f0a3c3c75981f111c6043a95ac2ed08263f0c031835f049e092c438886b10e6006443684b70c6217e414c52b397c221ba0dfc4bf037d045e18e8117062d2e064e189c71372266c359857d17014ac6435928780321bbc43651c9801e07f48ac519d828a15948e44da7801e45646cf82a50d2106fe02a821b1b4e400c3ec82ed0b26168494385c10b8a3bf402f8ccb06d206fc9509117237a485c6318b3e837f1f6417684030d5a1aac958919d255606fc0e352ab86aa09448e490f7255506fe10181bf1b3e0d9c29d8722a563400c3be887b10d6383400c4c6798ce353a957c9c7138225b44dd918b0c62347a8acd159001d4aae2b2800ea50f164c02a821b1b4e0bb42019287082a017c030919925564ab68dd9124a557400c874877d255318bc4388ae910dd49fe1d991a4a33331e420a84790b42164c02a90030436100c8cc86ab0a821c4c2b1870920921a4486e800f054a071a8ccc4c30d42466402d85630a76291493f52a58c9e43a2943c0550fb2164c10d8da72006100c94392a1237646da950c77d00e64a7e2f692630cc54a1e02a821b1b4e400c3ec85c90b420bb420a805f1b420da423c8593080600f494f928723554a7e6b492630efa3f6e43d806f098a49fa75dcd4f111a203c4ff4da785da11cc7e185a106be2b548eb81470cba093c12591849aff01e46bf46cf89ae48bc280429ba3d6271a02ac0ab00aa164c2e085c5008e0a6c6d384d70a9a344c37b841322e61b243658369142a0b642808fc902d202940318f8d061a037c0918e5f01ce3aec367862f1fb625740f98b3f076621e477c4fdb93c6226c3e48bae9b4f0a6c02a85c50b82164c0558403097e369c37b83690d9e4a744c48d931fb54a7690b89e3235b226c7f1ccd5101e0cec40a910d101e108488e46cf931e27046e7896c874346b44d4429b80aa17142e085a10b2602ac14d83a109fa1b3c7f1529786e625e44ad81f30c720ef4949ca1d13c544e68c7829f1302257408389889fc717042e29209231e0dcc4ae898d131218e47f18b3e8d9f1b3c89c926da22e49568f59217167e226489fcab10f5544e626b91388d9f1a8c362831a87430e8414d841300aa17142e0859301561b3c89f51dba3b6271a7e4c4d7245e437c6528077228d1b3e36785151f911b3e26b8b710a021b3c05282f7038617bc317925512d628f44e35255a3d62cd444d87c924aa3c7c4c0525586e641f65e2895a8d9f135c170850120fa2d6402386ab0d8a) (ReplayFast.packedGroup 6 0x13741218015168a049c1fa86ad002e100c2d08f55162e0b6417b91b90666457c1d3919ea2a301f41fa84dd0a8e04fc76b910507f208ac091821b1ede2e342b18011082245428b6c2ed0d55454635684030b4217142078f55008e018c16c82ed06a60d7458b828d23220aa46b286c90d963fcc8d08a93034a17e426289e1224315f47c54b8d80fa0fd488283f904562e340915107a37a3f8e75d889b08063f8a882c5c1024701f41fa84dd02461502856cb45247534f64ca8965215a2542091c07d07ea137400a8d3d0246151c76b916c97232c7443a86b324ed2c765438a5d24222674343cda916cd048e69e807d07f20fd411581230806104488386b3232e21dc5488ab124ca4a6c8a88b1684bf2e444a64123a20a158c03e84dd07ea3b5c008801707f208ac69e80150a8e361c02e825f02b62d14917821b0cae005c2d084110b86048c38e86872241048e0238517024e1a8c18e80a90e2e0ce40918b1d13164a0c1bb897aa20b01f469e83f507f208ac88291bd244646aa882c5c324c24a2c4c58ebf138534f603e83f509ba151c09f91051a7907ae0f586b2a0e71bdc2069072a227444c4ca5105881e441269ec07d07ea0fe411584dd0a8e04fc76b8d3d0ac600448bf91aca377269c35984c5235f21d452e9234a35b100c208840f00c637e412385a10cae0b2c348828d0e120d4c7aa519d9f860d7a8cbd01f1345448e008912184020ada88dc99513da444e26989a09a7b01f41fa83f9045634f2832c499094a1a4269ec40308224ab252dc89b0afa46ba115c4dd1dae0b849318010834b25e44d18bff12a501f60d2807d00aa08ac52d8d3d0a82150c8e78a9b148232941aa828700f2164c8914d3d94b608ac0d2807d00aa391c2a383531a7a1bc435e8f549f1b26ec4ca89b5242e364e6c98b2a9a7b015452d807d0456391c2a38353034a34f43568f558b261aaa6aac6ad0e5233a269ec05500fa069452d822b1c8e151c1a9810b1aaa0d5469e83690b2616842e281c703d23cde88992af242e446c5674d559c8e400c79b4a5b8456069403e80550216086c37b8a5b239e2a6c179906494b7391c8018ed71aaa158c79b82f314b6003a79bc86110e6170443680190bf2171401488389aab17045c6c4030b8a43f48de4aed90da21bc89088388457069403e805504362e345768a250a82150c84d8a41028a0d54143822b0d5a1c7c39185e522e508ae2e0845b1aaa163c1154d558b82116c03886630b2617ba576cb8d034a015410d8d2d1aaa0e541c986f100c61c94239900315d9355610d80551a5a34f45c681a51aaa086c02a8d2d034a01f4085859305c23cdc8d991990a7a0d9c593824f0d863d540b48ac0971b069403e80550216086c1878d3d0dee2e34512854321362184038806f006e01cc439813f049e0d7c58982d90d46198c38f8f8d0d921b2c7f980df10ae1404608887a971b34f410d8055061e06945c68d5598f213ce00c84030b8a20e443584b7084207cc21987f114be29742794b8d9a7a086c02a830f034a01f408585930b8a0b848c3853d06c20d8c17a825500de2e3269ec5c1034934b63be853d037d17ae353853d0bd50cee95290e9187e42ea187c2f31a59069619d81a500fa015410d84030b261684170830f0b8634f479b84731e6e14f40df9197197b3cdc29e81bf05c246641b3824f04aa018c0b48d55197a47328ccc2f506a201c448f4d3d9a7a41248cbcc79247d412694f853d06c20bd46aac87100323174437430f8b42164c19d81a500fa015410d8d550b920c3c69ec2f304ae34f40e3430f85c20c3c824853d06c244ce17a8aeca093400c95485ec861f193c2b28c79248a21c441c886b08421acc43e8875145e29741878bac9aab164c19d81a500fa015410d85c91aaa3cdc239853d037e3cdc29e8f3106ce4124127818f00de018c0b480b29e630bd41a8887110de3cc42f7504985c215ba79bc5471b4f0d542f94d5580fa164c17080550c9e159463c85ef248a45fc03884eb164e1c2484541bf85e606fa65ec18f016531e62b282f5028e3f9c8e646818d020a3219dc10b034a3cdc02a807d2136093c512821b0b2616842f7862f067631e41af828d05e6355415c887110e621ac35a8381084221f443a8881145e29743a785bd1a420c8c1ec4c79840e150422d8543028a426c12785ef123618bc1318a2506d2290492f92591d563a34016886b0d6a21f443a8421118228bc52e8d210b6e03cc39a433b80aa069403e909b049e164c2f785a106760a3434082a905a90cee0d2805500fa150422d8543028a426c12785930bde246c2d08f37144a0da4520833b10e22ad443941eba42e32f20d2c5930b4207ac0d285c318f2015403e82f30a3531e602a807d05e61aac63c90490ac61c248bf8da6a0930bcc2a08a9b194a092c03c9108834b015403e81eb0216086c0d291010b261684201843b1536391c2a3813f00c6104c8dd919a953715042a18473027e018a21dc2f304960cec1af81e906d22a6c35a887515be2a1c21d8ebba42e2cfa21dc97f03fb3cd44e341a580aa01f42c981eb05e61684085821b048605140d285410ac6456400781fd0b910696121813f0b260bcc0d285a1080611cc652806300f2121c131824b067644241af81e9040e0da41c98a9b0d6a21f443a87f7145e27bc89b904705b62304018832503a2)))) (q (q (ReplayFast.packedGroup 6 0x542a984dd015615240a480750d5e41fc46a89fb04fa1bca83fc5a10b26098423f912523a6427c0034fdb875a3d5a5a9c987170e263a534c0472511045e50a81168bbb07cc89843f396a62712120c5a10b26042c055807d08fe086c7ed82411dfa37248d984dd0e4a48a2164c0710cc1090680f807d141a0e4c1318fdb0db642c42d08593021602ac23f821b0806147c8d984150b92130491083e109ba0fcc2a4814520fe0b64351835d0e460a3431782b90592004424382ed067e177453490fd048224e451a925ca1fb465c4de507f8726286483f835e8bbb0cfc87e824111a6242449c89a5133226dc4bd857d096e19d442e885b10221ef43e4880f22ea082c72b8f411a660ec46f842418d6621dc43e888115222bac4258ca7145e1d3c53c86710cea377c2369127193613bc34b85b9048205640aa83de84831d9402787af10a220141208609088e1772893c4b7132143f649a88cf120a26f44d189790d7221dc43e887511022bac51789ef0e9e395c6998f41170a39ca7edd0b10b42164c08580ab00fa11fc2018fdb0b8a3bf402391b309ba15240b0814500c648849138393033e37cc36486cb1fe643f488ccda91ef9441e7e182ed19953f6e858807d2436042c055807d08fe086c201910700c604fc0b688dd06c21aa417982f50a92461422e845b04aa3f6a883c07d021611fc57a50b18b42042c055807d08fe46cc20a84dd07e615240b0814500c6407c1c98df30d0a19f483f909ea03f042c03e847f236602ac20a84dd24513cde41f8a2f156221f435a8b3712f53cc60f989609a5b2cdc4bb455d8aba20fc5178a91232915762ae8b2d1332407c4c8455d936e407c4d04187a2624462085c0ab0aba086c08586ad0e4618bc02d84d7080617142088f5500aa0bcc17a801910d6061c41c455d821601f4696854d206a135c055847f0436164c2d085c50822130402a90c70aba3cc40a38537028a00f485884a700e2091c179915906be07a41b48f36a163157401e84a72176003c90b801910d621b42be8d929a5b1704085443ba3ae0bb413d919c886f193c4e9410b821601f42a6903509ae02ac23f821b0806164c2088055086e10ec58b8f312356051c3598877156234b4179824b183a0d7a696c01916ba21b221dc54d206a488429b8fa3216110de03e854d0822086c08584f900aa16842c9903509fa153c055847f0806016c2e186a31f46011c05481470a6e0514910819f023a10ec12581c706be07a41b484370d6a270c4cc896912aa108437080ef1fc2221a21bc87710fa2ac43fb8a2f086e1b844cd84210afa16ea21dc83910d621c442b81f30d6a10840778fe110e9042e696807d0a9a40d426b80ab0436100c2c985a10822015408590c708763cc40a3801910da46ac5ae8b16a18f4884127853708b645447a7919906c541fe12391fa9e6315248a88f4f05ea4612696c07d0a9a135c10d85930b86104402a907f1e622e0469686a306be0da4370888d101e2b7c35a89c51332449c4db4f31a06a17cc29b91511e9e3cc41b1507f8822170c81a84d708fe092c1278d2d1f46051c43892b310d934b669682f51ea93f8e13e85f29b0325b44dd898f09e745dc5188bc487f3226c44f81238f921d1c5f788188157048c03e852d08fe360435684f3141a1c9437983930156005400b83f923a53dbe4ca8df99c1a26825f4c981152738344c144f380fa11fc10d81231b0213cc2b0816d02d615942b186ad1bf214bc29684030b2616842e28f551dfa005400b801124c62fa458b82d905ee0c7c19991a10f562a4c262912097d32c5c023816702d6237417682af19ee3594364811d152646840d284c517d113ce6fc8d8100fa40d410d81230d5a14c42968f55082201548a882f509e5360603e8d810a9a37e40918a0d1ede0fe46bf8937074217147f14f6f80fa14c410d8f6e9b0337e4091807d0a5e164c2e28d810bda441a7b7c05522a244cc7a74df98b82048a40cc981178a257a091c12320fe20642018c279a6a26944de8b919c1a266253ac96d131e28fe35992a710e90f361c98a3e82472e4403e83cd0aa6283483f8819024614c410d8a74972301f41e68a0d0246158c2b2872722fe004432b8c2694eb005420185c30a2e3dbc5c8804707262b540728339024a29d21e6d07f1032100c6fc807d08fe41fc2b0816d02ce05ac40c8123002a100c2d085c30a2e011c1e690c7235a0c7c67b91b9823a0cf28d6d189233f2a7c93e50c7879a011c28b91d719ee0ce409090c712f626945ff8954a18f1acc43b8a9115622cdc86351258d5e32ea83fc4110245206609183f900fa14bc20189d3053a498c317801120fe159489286fb1032226a83fc12300fa14bc1fc9263053a00442b2854d13f640d412789d30c5e467c83f91a71389467e4e18ae9138d048e03e85310a5a11fc10d840300aa3e8c091919f141a15347aa915105ea21ec80f8870a33f11fc20a847f0a623e8c296903522a23d3c17a886d10e221cc5ae80190b8634b28a8c2f304960d9a696cf5505e621b44388839171b21ac5a2c57d2491048e03e821b00aa14bc2018d2d02461a9c17a85f310e2093c81a91c6824711fc2988fa30a5a3d5203ec07d002a13741fa83f902462d145c68540a20b14547f64b458dee1bc42a38ed722e60d4c5a24b8da20a01f41fa83f90456048c8a88b8d0aca) (q (ReplayFast.packedGroup 6 0x4402082c0a10b8604142bd86a70b12162c2ca8687138a072c3ec81f50a9a02d44d48da90e95072e4e2899d0d7621f4517887510de051c296897f12da26ec0f8886f011e244446d894106ce08dc0e590c103e62eb41d891310922106c4ee4687820a02842e186872026051c7518ac7074a4692343c1050b2a1a9c05085c30ece1f641c881f5062e1aec43a8a870d0e14c46108ac68d0f162c2c4868700e6033419e47678b862f843b346878aa215343e28d34820b028402a85ab03920cec687897f138a1a1c0ed8a0d02091a1e05089c50b8601542d5833b0d6a21d452e899d03ce0a1c37b854d0d0d343e05080550b560cec2e18d0f1d4726dc4b4897b197b07cc66882db14623bda39cc2f306ce0adc0a2800e87c70bd439c433b8fb2079450641ff83ce0a04451821b028a448a050c055067645642c383e303fe0284660886f09be44f414e8cbd22aa064485d4cc189ba46b20ffc1ff053a32f48aa819122650f8e2c382f30efa095c8d0845508b617bc0ed80630cc604fc8aa81be83ff07fc26e84df10e107fe8d6913d10e102868ac85870676015405082ed0b56078c0f281dd03fe33048d683e3053a4a7c22a852f0a7a3f0c7d38d6115aa47346b6c3a523a1330626e84df2542006435984550a7e18e443a8fc3150e330456a43e38b0e46b489e8b271d46426c950807300de01c481a845507c61582050d1590b0e0cec050829d253e117465e83a522aa06440078d6c997b0a7494f845d0a7a14e42978455037e32f482440a181421aca751c587235a44f4950887308aa116c1798257237e071a050d1590b0e0cec02a8875150e3a8c05091ad227a46dc43992a1137e095c0ed84550c72426c03186fd074a2372050c4dd09be4a8422d853f0142095c0df91c78bde455433140a189ba137c950853f0d52072443080190c721bf41d280a106c146de02a833b22b23a8c43b8ab10b0e46b489e92a1236e115422d8257237f076c2f7909b00c6198c8aa88dca27b0bd40a3904f144a152490f915508aa116c031913d001946de02a8f8f235b117420085ed09464a7a8d0c77d04ae071c22d85ef0566198a8acc33b22b246da8cecb050df9466681a8504a32f0bb40a38a05144946560f09034a2ff270c68289b6a2b30cec0f591aaa2a713742a18541027e114403150e59372314c4df504f828e28947a783610a9240d40b684750ac130fe09f82408b2701542d5433b80aa170c2c9833b0b0e42c44f890bb22a6161c85889f12176051429681bf187d14b61d290c08677164c2c389f12162170c02a904f067644cc0a28191037e43941768ad51e9e14b2872c191187f086c2d5467f898a3204370421b9146086c0f3433ba09e164c2c385c300aa30fc17685ab03ca077419d8d610a5b0e3c7e190e908aa19fc24286af0a5a1aaa19dc58713e242c4008800d23a20e943598875150e0cec09f838f15a9413e2c9858713e242c42e18055209e44cc872915385da16ac0ee9152a27b063489e50e58b0e42c44f891330b5605142c381c9114627ec2f9915908aa079c031917f05e606fc646909d21ca060c5348220a2ff228c8ac81e700c60bcc0b68364a2b30a1c0ed836505ea21c2899c00d1d55413e2c9858700aa44cc2d581e503ba0bb48279153a2a6137426f806ea2a71abc593504f8b0e27c417690b1124e0044006886b0d6621d45438a5d209e161c593909b07c60cea89ec16b01652e962628ba4a26743f42c951258d520d9a4f8c65313e143f62e18055187d2f365e681e6987f1acc43a8a87187d42c622d86510bd930fe2c385ab114630fc2f74387870e1b822c9c5c323de170c2c9507f89fe141406d851c8b27164c4cc89b70c86296e52d8b3ea03f0bb426b8013028e289406a8a050a9607948eb4f559e9e40d23b3c9770766454a0f6c2872069072e0e582df03da1d9a79bc45700e534f622b801095eb018457a4d358b12162c8e54d0f8b86164a613cd0f21b92b8e5bb897e943328644b489c3136e3cdc6684a198d6a21dc43e8875156228bc54391bf170e34b2502c54908ea3f0c46acad506ca0ab412d4221934a25a44cc897b12aa0b6c0f982208b4325940f98d3c8b270ecc89e899512ca108435c89f510fa1a6494742d592d6270c87c897c84830a1c1d1422790c221c487c883884370a1c1b1417f966e25fa085c815136d039626e8011028a1522055c99d1de6270203ec38112f50156055821b044e407c502807d203e042c120805501561374113855307ea1524571847f0b82171400a814900ea0b5400b817f00ee28342d0859308064a7c130828d142a03948c791d3008e1b0c08e929d1f2115760b08548844f090402a83f509ba005408580ab00fa086c201901f0aa61524093814900ee01d446a855d044e1c8c7aa866105b243f44fd823714322e465c889a4943347e435988770fa648ca113c8d500fa407c506824100aa13742c986a3044e274c4fd827d1431089e46a86a30482015410d807d0156042c80f855307ea13742a48ae3002a05240bf855d0b92145c03a8077141a005c2d0840304c2198439086ed1b420a340728227023a34d44d2898b12aa25ec495c3a71255157620184370e4e1c84317855c91ab090402a801500fa407c2a983f509ba02ac2a4814900ee164c085840311aa4a7c61348d5821601f480f824100aa168400b83f5141a) (ReplayFast.packedGroup 6 0x161c2d587670de237cc1438a0c8b432a1439f451b8a3616849304d1f8b0e11748d68caf192b15240b08e1a95130dc468f451b9512146c4de86390b42262c4e18aa513c622645588e4b1d46078c7558587192a16aa755c999131618e44f1889d194e45fa751d1e71385392e544851b0b4249cc4e14d3583c6161c70585aa998726fc31c91490df932562fb88cc991b167c30b8fba9737035c18f4aa78afe16da4e5c4d713952a2654485a10a362a942e481e303d6161c2d585f7154e2e6c610c9bf22922a325cdc1e30b0e16ac35985f7173621da553cb5b13192a2628d8a890b4230845534c5d8eae3b0a610cb710b0e1acc1d68875150e1bf473e8e4b10ee2ac456f83771f2617dc6614bc3884232546904aa78b42146c62e89889513168428d8aa70d66485c5444aa7a42e26344c08989130e17e4454451b8b422a9461085870c1a2f0c55385ab03ca0774741845d214a21bc26f851a954f271c4c7860d0b0e2a944bf82dd06ee16ac4e2897f03922a9a5e1cc210c1a161c2d08aa5178616ac0f281dd1d06117469a8c8d10e134d65528bc3184218342c385ab03ca16840ee85c31d06117469a86af1d8220e426f8c9e9adb135c06e91989a6b20b4646c4df05e2146a5e1c5a1184218342e18c8d138625ec4c582dd06ee161c1d68bc319871f5444d83430dfa08dc6614c8d9842183487e4c3f86ee0b741a14c278b023daa610c5a10b8630844c7896d147e2712610c5a10b8646d2552c59d00a91cfe5b889b712d2262c66881f3077a1cfa2d0c0a10b3e308430b8e1b0b4204fc1768fc31faa0d942f18c3e8b4302842d085f7184e26f44e289c312f618e44e28a19154a278261fd0030a8e1aa426e836506c2095c6b64c278bee1ad443b8ab1187e17dc6134c8b8dfe1bec31c8fe8987f271c4f0897e984f1ad443b8ab10dba266c4df8639115130862d091ab0e7646f25c6d2170df92e0613f835e8b43028430685c30c4216845844a19876627122d0c13f0bee16847e18ad5074a46945ad8b808d1340d45ac45a18bee28644e289c720a625fa0ffc69f00b608042c585890d4e1a942bd85c303fe051c7a7836106d21a2483f85a0955f2eb4557883e940b10845b385bb098a3cc2344d0350b4304144e1896913321b84210888d101e2eb20ffc5650ac607fa100c57b0b8608041d285a08d0b0f141e1800d14d5168616a85a112d217744bd45a18d722ddc43e895b145e12ec4fa42018d3e170c02d85630aca16243538201028e3d3c1b083a300be05b429fc461200508062c5858903ff01c411041058d66446c43b8ab1184100e601c85c3014201542d5810503ba07fc1e183c5040212468e68a248403322c11041ff80aa16ac08281dd03ca0bb401c80a103fe3f0c2488685090a08041b3825b22961aac384854284033f0c22681dd028e05141aa820089230284248836704b6309c8a584710a8d12460a3814506aa322c100c5c30402088432b8071056e11443448f3a844300447558eaf171a21b20ffc2ed11aa0d7c0a3813f04b6322c031914b00e21144525410580aa16ac0e480390b860284451810503ce004c17981ff0922090409f8c8d06ce1c2c38883c50d562d6419c84c301fa429c11085a10d6621dc43e8a2f0afa21a425dc2db12e24a044ad449183ce004c451849107860d3c53582d121ee195424a869089230bcc61f836683ff0bcc02a84bb06be0d94342870b027e1aac031853f090904162e188a303920284140828703b60f8c1008c8b14d6086c0828a0503161c3415b81ff1d1a249c65b8381092129ae1d283c3078a29aa645cf3722e129ae7558eaf21f23a32502c8a307c6086c1af810503161a8c8328ce90e3a3aac008862f2471177659b81f3111a1f2477c44978ac6322a01cc5c3014201542d581c9092e177417681e503ba40d45358369062a0c445028d350e160f0c1e286ab0986137426f916f10d600e441c90a707aa3bfa69ac2ed06ce02a48538d3512d226644d28955098a0f5269ac6b310ee2ac42d08c218dc23084687c4211335308643e8a2f10ee2ac4370896b0afa2eb2502c2ed06aa096c8a586ab0e122812535c2ed11aa051c29a85370d561c2c1af825b00f201c4525c42b080117762e188a30bba079c81a82f31ae20d941af8535241d17762e188a3050e076c57a8c2107c6135c1d2870b0e220f0c1e282270d5600441ac84570a91125e02a85ab0b8602842ee89c3092e07940ee8d0f06d23f0c23d8c270dc222344078a4b07860f1416891330caa1a42525cd350141177602a85ab0b86028424b81e503ba343c7e1847b08ea309c359887d145e34d41e183c505a21a443178a4b0caa29ac006886d0bba20e269ac2ed0b860d9c0a38531028a1c8431786570caa3abc0f981869a1f0bb446a813f0a6214d403186ab08f6343c1e1871522f1343e1af87210cae096a24bc5c30142228c24b81e7206a35c425dc2f306ca0d7c09f83c322ae018c168865509761a4224bc5c311460284140828703b62bd41f18c21074a0f0c1e282270022195422b8691092e19ca610c8a3043614c4082c35f0d46016a050c055014204142c385ab067614b43b38cc118422834766839500c6115480192a09843161c143921f218e3b323b3c5870b8619f4343c8a30bdd14b690a86f0820b0414050921b2201072e0f081ca8923230443041cb941a))) (q (q (ReplayFast.packedGroup 6 0x1acc43b8ab10b864274359887514ba21f451788771562427a340c64f0c1a4a22130c0a1147e0e942e18aa52582153c81a8b09258609844c689b912d6266c210857d03e63ebc5d6426181422a9458492c30d6621dc55886e106d249f40f285ab24561a7c2c5871b04c21a02961c64f251128fe2e18a3f0e2d17362e68b2c947f28fc55285c30d0619f494486b310ee2ac484e887514ba21f4517909f8dc23404502c57d140928fe2e1909f131a28fc4b5509f954a4b0481a8683213e467c0f28b752455427e55292c10d0619f49448a9f213d4b065ac8fbd0312451a84fc683206a49f437081e506d216ac84f92bd8b160982944c58722aa49762f783070b553cde79b868317ca04fc9444f3784aa195c1e189f124ba17c263cccb70cae0f0c79b8c791eab0bd47aa455d88b64af42ae89e4a3a7116c8e94ec1a1621a9422d90491d81497e307925ea09b0ab4826852f20654afe393864f0c1e497c38d52bd97ca42c25e3c98b06e21b845e388869c6f0dc455887d3119a0d0c2fb8e36a5770d0c3eb88930dc123be43a89ef10fa28bc43b81f305c623ba95cc2e31042133c51a8d1080ff01fc4924627a0ce2834313839317b93d562988f54a56f289457a9196a56b16ec1908c22a567191c3b452b19766255a957c4cf09a2277a956c99112e24aae26291aca55326048958b66a54f01dc03c8655078e1c825efc015002e0ffc65d4aad955a00445ef529d85c60d12561caeb05ba0dac731882100362b0a946c98d134e2f1e2628bc6a5170dac16e8f2ea5133f9c3518ce8a5070f0c6cd8070a4ff21dc55888cd10ee2ac493bc9e112dd3ea626b8543228e141274dceaf0e36093c7d44e2b9c56158c25e4de580be01846f24e2b8c9e1c6c390869f1c5642c474d5261897a1a4292fd25f24c108ae2c6845d045549865068bd4a4bf0174327869f1d9209f45ee525d8d3e17ac02d525980ba35b291fc00d002248fa924c6a30631088e197812104460c7a91fc87b09a621aa6f2d2a51bca018a464c4dd11913c7691f80d100ba096493a923f22960bc405980e71cca3c74288523fa13621ca91dcdd919c548e64398cad105948a63b09227922e3242911c3c522ae0044006887aa13b42744cd4de58d3e11546f24f978e223e5c2a4521fa45e3ef25e9cbd31c75486e34d8e56a433279c2a98a0b0de9485628090f11daa437a907c24f07c547ee0a38072a3f3154437851f788aa41d28f7c9e70ded359e09f8d671a5147561d28fe4a3a7229c75751d19eda40d28e6c257038d472e0b18165063147264a48abd12ad46fe60f8958a1af0e047974e419c82435c4fe504f8c22413a8dbc2f306c946d61568360a35b0b7461151a5887a15128ccc0b517b545fe123835e986b15345ab90330de22b9c61a815f21be3ef28bccad309a54566801887aa27b0dac1ec4f379b36135c79b88710c262f9422e90351ecd448e34b8a350b753ad65a3896e80ff021403f8eb4a20310846d250fd865e255287cca5d09a53b067608548a1e3135c27f50c7871a077c1768316a18701cc23050c1a06a1a242a084550cba3ef2854c58f216242a4007505b8392416a85ac0170b1a42d2854c653248907560ea824d0519429e2c6845d114d42960669050a13b2af44c0509b957a20b2827c4550ef9301e17a904f180e0032829cd2908aa17ca824c58d08ba42c44f880e49a530bb469480629feb3fd44304fa78b1e27c40074f6b849e283279dc0bf02113cde6cd88710b1a430a6cdc58f05e6366a767c2f5209d3b0e25c85709d831df40a388709d5f40d484e4eab9ada018a751c08101060f72725c00d1d5d38ce4ea8d5b21e12e3650a86f694eb0a8c2f84a379f860bb44eac36106be04fc3ac48c98b1a2322454c08300fe3b3a3acc24f00c5175643b8ab12051146e01a80330b750eee506909a83971154242410b80c242a2050c10b138a146c55281cb0b0e185405085ab131e07242d08a3712fd072e0e5851b0776175455c839924311cfe06a8fbc8777042c4ce89bb0afa072c4e08631138a244446d894112fe1adc43b887d10ea220457587d3145e27bc3a78c5313fe106c20f873f131e2dec4ea82dd06d6069c758800b012e2e644ed83bb1c651cfe08589c5014217dc45445d5a43228542a891008397042c4e2851b0c3e02840e545a18baa392a0e5c5c314e9042e28d8aa50b421cfc08585870c2a16ac5c689bd0c72072c4b4898b137a48644f183ad0baa22843ac897a971b2a9428d810b0c2a161c2d585a103962a9428d810b0c2a161c2d585a10e7e2e32725c1e5141a3b325c6d21906d217548fb48b991be16da2eac2870c2a161c0ee8a1508aa3a0a094c87710fa212c6538cc7136a3754337410b8b42485c39f851b154a2e344de898b23aa26dc17183bd0afa278c4cc889b113222743e4880f0fa6212c653810b0b7234cc259841b083e07ec72581290bee22e2094c1e3137a24e448488d30a3e16ac809808f0e7a200422385d50bfa04a41a283692431392e4c5893911a625ec719c2e318662ebc0bc809913bd2e362d0873f16a71acc43a8a87171a0eb45a94a8597f2259239fc51b01422ae41ca92190b43146c552861f0142168439f85870b5607940ee8a0d1d063b3422a8a148e7f1cfc28d861f0142170c946473f8a36187c05085c31c65168628d861f0142170c55285a10c3e) (ReplayFast.packedGroup 6 0x1182111c039044617221a4c6f71572167c1a44ac5958a1bda65dcbc512cd2c3e5e289648ba72ae437b85ab050e0e6a22bc9891bea2572111c0a11976150421e8bf10a86049c01c8ec107962a9456c81e304461c8c34f86a30b562ae4375834982ba0c72111caa50072049c56c907f0a2e078c05483a519de0f1c8a38faf0d4e0b6417782f1161e16ac03882230bee0f8435d887d10ea21fc51789ef0f0a47145868fb110ea27bc43e8a2f10ee1f4c1a481290ba63c745f184569f63288c4a84faf863a0da435d887710fa1f4c517929d23893e9e0ce895095b336241d387d58d662b6443e8d890faa28bc61991369977028401c8bf11d8208942e44701802e162465d4225941a18ac55281e10b561a7c38d87230dda0e9491587010572089426086b315b221f46c487e1145e3dfe89e91369e6f15347d442c989be13748b782c89e3b24d4482864504c1115e22b88f91252324222bc42718a5052603b801508ae05242a44ecf9d9a150c143815f00c53b065f880391d82161c30a8aa50b5607242d086b510fa1e9463b887513de21dc5758b7b20f931de4c4895d058a31da765ce8d16f63942760cbf1154a18542c38a6b0b56283485a81c903c6076476686b3073621dc0af8aeb0a86137c4168b7b10c11eb6049829187b20f6c14881730f5938ae1b589789bd3137c354849f22de15140ee90ac9bcb128c24f840100e536264c489810dde261a6b6c549248649426b5c6591ad535a655891a297e32fc401c8ce98d6621dc43e8ab1145e3b2a64accaf15ea2e9263bce6b12b9311e13d89fa97e32a9401c85c9168a46ec55280390b921acc43b8ab10b0e2fcc2d581e324f92e9622e8caf192a42d25a2c4d7218229ae0f08e4c947f16042cac8df0a1513063538595062d0f262c3925c84b349141e48070807b161c03c845b114e17d42f682590c2e005c260803d1ad1285e2be8d88940b153c81a8e1b1c9a09ec2f748a788b6229a380ce4d0b564af414646838d664a3443a4539884e1094130c2e31bd10806896926a83ff1154875405b934e2dbc4be403981422a9402d89990a72189c4e18201196e09841e18f37134a134c0ff803917e2206a100c0a10a72189c02d85c304021a0c53586270b0e193c30687008d07016c4cc80a10a72080421086271386170c4b48655092e3edc34f855d136e00e42be85f718ee2eb2100c0a10c4e1a0c33e8201168a161c380cfb1209217bc899825711dd080634180a10c4e3b04100453980b602843808563196e195c29c861f0e4e2f545ee8a0d0aa20a0c930443f887e206a3b5c57d02091c0602d898b1332170c4b480a10a724afc4db857d044119e60f9857d10d21daa29cc05b1386262c2e1928512d10b563938c3484431084082cbc514622eb202dc5c30142016c31382d50ac6159413086b310fa21d45178a5d0e0214e4889822100722c2433c813f140a0f0c50b8369020928160078011001a281443547018c1a3cdc7d3923e84c302842b285630c4e170c55284d704c214e411080390c462c2481a89030e023ef2110c0a10b861a7c2c58ce9044114e60508627154a1a0c38881ff00710b5602d85390142170c51f82d5168a29ae5d280390c422c2433c87c5027e1c8438d8a6b22ae1a8c7e18d56974b2d1405085c30d3e16242c58ce911de08825a2c0a10b862a9434180390b12162c0ff88ef07860886006822085ab02842e1805b0a7228fc32a8201092e1c847db869f0d460e9401c86b30bee167c5848877027e2ac42a18fd50dba0b52100c53901421a0c01c86a50b12162c10092b700e528fe2c3864f0c1a3ec482485ef0492095c477800d0d6621ac43d90f910e923be1e2806f0e2f137c7674539814223ac29c87270a5914e605088eb0a72170c55280390b1608040ff8717203e0f0c1e2822091d7188c584813f0d111c5e05085390b12162c100901f00e514e62c3864f0c1a17bc1278eae8493161c858405b8142016c2b185650492187c3938bd517ba28342a88283097a1acc348887d10ea28bc52e88ea8493028402d85c3154a092429c87170d03161c327860d1bca38ac845453984c214e434048eb8c5e195c006800f00223c5443545398d6621dc55884d70ac610ac8cf907f24b21d9c2978b090b561b8433986a70b160da4623909a84c3135c2c3864f0c1a17bc47382608493028402d85c3154a1a0c33e82490d0214e438bc6b3223621dc43e8875156228bc52e8a0521391a064dc896b168a266a29cc4d7154a170c34186b310ee2ac48f987670b561b843538369188909262b285630b0e17bc2f6924508ba14e429782610d6648e443b8875001a2ac452e8249254a3c744754261a0fe23aa02dcaa50142098430f8727257e2f545ee92a7141a15442a98283050e12f42d586910d3e1a942c4865700b62ab42308f7e84c3170c05082610d021c8432788ef0e42193c51f46818b861a0451f87168ecf079481a907e8d032a94050826100b61a7c34185ab0cfa1a8c35085c30bde17b43b3830704f606e422e92a500e249d46b680d101661acc073887710ea2ac44f78a5d213a2e944c183a71f5d09862e18aa501421a0413088ef931a26e44b586b30afa23ba51fc6b310ea27bc40c887d145e21dc55886e11a0215f42108cad0b7607cc4ae426184c228fc050509f88ea15227d7c9831e6236ca51fcaa50d02)) (q (ReplayFast.packedGroup 6 0x25644bf82dd1821422e84782dd2115423e75f897ca11b3db44c1508ba1162ffc4ab508ba4fa421e72c888c9f1b256473b897e9edb269c7adcebf135104a6241847b0d2900f6094803d1d82135c689854d0d9214045ac84ff02ba01544f38fc89d8300f40948ec10b823d6c3928ad91be6372442083cb0de2137430a8ab91e3a24cc0af90f69eb704a42e08ec1007a1c946f98aa5141a0a1c7268a889e471c9442086f10bbe15126b6cd6d0d4a17ca77dd12f13453b2e00a84df1e3a1522760c03d193e04a26f4c95d197a261a64fc5c10b8a327c89c4d1f9e26216433a4c9f8b8217145528d690d7a327c68f8d811877485c760857d18da30ea64fc615193d13066b482250dda13026b4cdf315b22852633cf2309c92fa62628e7e8397072c5c64b618e562344506908e909b423437a403d9bd204a401e85c523da00f40948aa517d237a442685c516c246443b5916918ce17e4318916296c337a4094884d007a2dc45528be909ae1ab42e285870d562d8471c86c90a2a37241d28d69241938e626b84ff0a0640d40528e4d03b60bda6b4d2c1206a39340e488b098cf04a471c83771d9635a44af896518ce35d26b4c37705ba04a426b86ad1ad20e9477d871e9ad335a43ef8ef09d970ddc16e84d7132e26d47658efb8d92140c05a8efb24f93b2e356871b0c5e35a441f8b2c9c7325e454a896f12b642cc4bb4be9807a37a409485c523da37a4094803d0b8a40245b08e3917d1222e4458ef89c733214091c88d02462242504ca091371213609485c5007a37a489c43c9a3d226320a4c9bf0c72271a02dc05b12ad00f6094803d09ae2a941e486ad1c720f24552803d025237a481a81e51c9a05243658a88829300f481a8aa502520794726854b0792135c356856b24b217146f48ecb01aa2ab42c481490b5610ac2fb8673087a1dac4269169137121362be8a170c6231b4426476b931226d44b3910d0ed50f26094803d154a49642e28de9079249b22b5c58b0ad53b2e0f290d51eda16aa1e4caa51c360f2464f4e3989fe4b04364871e955b01bc039807115592a263568f5b1b91041e90b8631137500f60948de90b8a00f44c689bf1f1a17144b5899b154a161c16281f3178a1f2c65387a50422072471c85aa807b041c01e81290b8a37a476586cb15113b2e0948de90b8a1ab438d862f1d9644fc41f818703e644746ba8964a0fb26847ff8990807b041c6f4803d0c5e04a42e29009209241f44ae8cf1130100ae25b82c5005616f283ece0d1506257a01ec1290d5a1c6c365858702521ab45528723007a4a242158c8d11921aa417882ef00e24812824d299130540268b289889903003c8be4a89808e320480486310bf23ffc4c08a8912bd40264ca89a11a02131421086e11baa2234448881115a61d1c5ed850f0af202d4073819502363e9a640d12d132e32043d541078252171408391db020e04a42e28de924a93ebe6c089c09c07380c2db4f8d937215f41104ecb931226d42be8eca9d833e3434b8d9e9a3f44b47c14107825217146f48d1f137e266c4b58107138d347e6f481290b8a47ac76083c98252161c2e28047154a1a8435186c50d86347c0858c8d0b560774741845b08aa0f24031807500e2472c068813d1fe603ec0594ec19d8218e45529009193d330631c8a10993f161c2d58cc103ca0774741845b0792452c64f80708793198c1e44ec1931244b476089969eb71c6c89a89329d97259c1008f5a9d830eb473f4df5930604144b046439342190c4d44de98b8204a2636c7c9101e31b2110c98d133608844b54c6d965620625f8c991044225825a2c4d70a9a0f2a56cc62923f109be25b826e825304a401c8ad9137a2d144cc84b7040e26dc137c6311272234c5968421108a203c539874710ba10e4259826f10be15e25a2c12912d200e44de8ad9131613cc4db4ad9954a04a44c58039137a161c56c86150b5616844bd836b18da161c30a85ab14d6076450690b510e23a0c26f84551d9d2b665528bf1168a04a456c89c297e304a44e1803924e52b664d284c513160dc4370888d15a62d9c4cc48499d0a237a3eaccaf24a2150a22bc2dd0d3a1dc43eb884f1866285c09391a48593212442c422385c60dc446683a7219504a601c8bf11d822a9409486a50446436c1648349141a115c6f481dd24f2198222bcbf100723b0455281290d4a088c1648349141a13742e9805f1e3a1514093803915b10d2631581db0b55088e0948bf1014200e47608aa5044617243528fb7044a1a8439186a903c644d42d586290dd60d246054225941a1ba40f285aa8447028409486a10e460e947db84d700722fc47608aa50d6621dc43e887511022bac653874f044a1f5422b85f71bea3c241118e351f5d37d64c489870c62412222bc6f706d2115c7848df504451f5626f84dd0d4a283437485ab0392076c8b7914b00de3b2a112c129014200e45f88ec10d421c8c1d286a5154a08943ea85d3024e017c89a8c0a9e1344b44da8f0912f141264c48bf912b904a601c81290b913ebe4da8ef112ed088e4b2857d12c24aac4ad412980723b04552822321b618bc82485430a82049c8a3843d15b2078c7d786a70b5617dc09486ba9f5f3ebc35d887d145e0e9c8e2504980722fc47608aa50446436c50685510c5607842d586a70b123c742a48127228e421c56c4f1d893e) (ReplayFast.packedGroup 6 0x44fc8194f1d8e5637cc30f91210de2162450682870506337c87786948c4b01ac395803d1e4644fc39586f107961bd457386250d4213740af86d30a8a302c19a8f1d00f2125485b513f8aa2154c5068ae70de644e6141905b8d2a126c25e4f2380d61cac01e91210d3e14643684d6da256263c64b8948843b01ac01e87251082372415a905b078e062479185510aa6283410e8d5d13ce09f46b685e5168144be4b9894d1dbf3b7c5709042a0b701ac3928a8900d62d8401e86ad0e4a21046e482b5078e062482d86a522432b6430f8b4082671e24099505b892e4afc3805009946216f2667cccf131225747e0c38103e60b144454ccf999e2332698c5a51a6210027b6cbc512d53bee23b85a49dcf30745164bb589a22ed26fac1dd1f810cb62d9832c9ba718e478f4d9994da25426c5ca2112893256536898694130f544b547ab8f562822649c1f319262f3a63bc1e306623f0411a8231059a08125d2c5a70392313a504c5870c1a16942d391b31dcd01ae03589a7098a28244e39149170739fc4cd4aef874e06740778bb10f9a1f243c287e1021a2edc1ee803f12d60ae45c14a0980d62bbc63b89bf007a266c21086ad134e13144c682e3141232541998ba512d6478c1628bc503e60da43e387cb15221e945ed905b04212e962c38ba4992b266c4d384c512ae14641ea8a8f12d531de52486570caa0c244934aef80d6269c48688d7131a25f416e8aef1ba6271a577c03d00d62bbc4df8c11934e2db6706899a95df1ab44c6897d06d62ccc52487291372195c32a8dc90afa249c94681890f721ff438081c915bb1a9426e8a5080d72bbc03588659306260433bce0d131101ae035886515de3db456e867695df2194035803d15de2db44c7921114de4aa25b6c03d00d601a47b64aef8b0e18342d285a7236607940ee8e8280d301a456ec587182101a655e888d16da2044306806890cb01ac432872f15de0a7c01e8f6d1bea2b742c383350da61a8464a8a5103920dc493e888d110e1ef45438b35189e25fa432c06b007a2192577d27d111a2b4c954486590ca44ac4c7898111ef0ecc73f4865853e3bec3d5c5870c1a16942d391b303c2076474140e3a4fa45e4446406b807a038c03589810a6626247ff84b7130e4a6c2c384030b5216940e481e30bee25743fc8c770f531ea443245338d5a32cc394864080d7038c57786ad00d623dc199803d0cee1a9435385870a6636643d591471837078c8284677807a131455e888d111e224440887c919aa329c3a38abf17ee100c2d485a503c617dc40c8cbb084212dc81384390ff219dc2bc807f0586217a47bc0e300d61ab401e8519151e1eac2c38aef01c601ac01e86ad0a322a3c60d8abd0806223444785a520121f245698ca70bee206421084b7098a2e546c547ab8f561dac44691670f923ffc40c406b8d5a00f43948b3b00d5038e01e8b7101c644ac4b783810dca2ccc2c3929b080616a42d281c90bee23dc62746e5930e448459b40e395de00f407186e51bea161c93e888d10222fdc20185a9039249f444688910e8e1ef4530897920932fbc4b84df586e22dc48c886e1098a22343c8857d1baa36aa372c37116e21ab401e8b3314921ca432b86551b921b4c1e3833503121c0435284c309be137470f806f14a2076c16886950bee1b944468b0f8f921e442be8b0e81c72bbc356806b0a32038c7e74aef95de260c01e90cb1bea0ccc599858720922e960f18ff11e96294435486191749446e8d990f9a4c60c1c2f94aef92e6260c01e8df51666268c8938daa8cd70b741b88a510392298457787bf0f7a2d24446866b13c137d64c190cb13221084356907d1a4a268c6fa872921830cd43694ce3a256248445d8b3513a2226c44c889f201e20445698ab10e8e161c5fb850b0dc215c44c3846b084e0e0c2fc8ce29b3336642a14e77a1822af2608cabd16db0b8c7704add9cee49f4608888d11261a5c408874f16da2b720e2c98f038a49f277dcb7124fa3b864468887150e48446d48e9d137539de75f895899c326a44b98aff929a0eb46fe8ee08faf338493e453380ee436c39181892382150c2a48af508ea18b423081a38b121692071c3a706e23bec26190f901c6137c35287d716e20e741a18345046e049c29987230526196c0d18eff1cee3a320d1cb710fae0dc41a2812701f200f40c981a302ce15142ef85a508062fdc57f927c8a671a9438785f50bde14cc70d816f0306068287ccb710dc2223444987bd0f221d3c2be8add16be254277dc3a71df543de35590eb8376169a77dc7d716e20dc477d8345024e43aa3ebc7d7112649f2875cb7106e2147c2a1854908ea158493e814d111a221c449881114fa1d3c1a1834515ba3a1426287910afa16046558290a1970e9c7bb406b8e5237241d286ad007a1b4c52486550cae2ccc1e381891eee01ac184c7291b921ab401e86d31492195432b8b3317ce080c18486a50d52137c26e806f03ba294c8a281c6861306248e085430a9211d423085890d560c242d4406b86e20cdc38086a509be137403781d90b4e16a42fb84030dca224454c806a8e03150c2a4847508c23b2c3804f7783de25326ccc54915ea11d47bb8d990ac14306449874f209542ce72c889aa16313146e5cb471b96226284dc28700c5422e051815d01c128b616c869b145a0c62608d08b138e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x381c4e347ab984a410a372c6e50d2e0be43d5898f163a372c4c44b1d9e3a07160e2898c92570c1c2f747ab8dca0be43d5829f0d2e15f449585c515ba367c4dd492b8d2e24ac7c586970fae2e0c4e347ab8dca15f434c8f1d05f20a7c2e387ab1dc232144dc492b930626a41d68e7f13211b962b285630d5a15f42bd86e5163a3d6c392892b130e44bc728492b92561c94356857d0af643041b58b23225e453c4da50c1801a004400780191c1a3c8a495c7250d5a43042be857b225e24ac4a8512f8c2a196c8aa871ca18324ac77f4f5b963a1b944328f5b0faf1a5c17c927d0fae36ac446802310222b4c32f850a963b15942b187290d5a15f458e8f8d8cae19941538c4d8b82451258ec729001a0044007868110d91b962b285630d5a1a5c2bd8d250cd6196c58e89a70e4a18543724b1d8cd61a4c4d1865b05f2449c4c8927b0842206c40f8ab10fee278421985f7080649149298a0e8d271ab434986648dcb1c7490386f08cd700340088b1c8ccb1ca432b871c874319ac33283a1225626243728c4d131e372e31c892111760b6c1d98b3f11361f245698b8b064a0c9c28581fb03f2499a626c98d0d5a1c9459192a91302257440f8421251d1b964c18bff12910e8633286e50cd631347c684c51b960e84858cc9f15b9313607186650dca19ac2b28c4d06d613143568f5b0e4a2c8c85890b30842305431786310e3a453c30a83c70b0e4552859cdcf12bd42c64b3910d02093d6e5b689be9e470034008800f10d5313633586650dca313439286ad05f214647e74e69874e24ea626c92b12ad1b964d186e513522d1c6b6889a8dcb19ac4d386ad0e4a1b945f88b23866a31a258ec00f10f5229631889a08ccb19ac3328f1d13191a4e30691548ccb038c7ad866b05f231346bf829f0b8e39a47c6872b1cda1a847c58f23163a44fc3ee86f10dea0dac573815f0a8e12743328b23114a1a4a7c6d0b1138d39a616e8f8d21662cd2626c0e31eb619ac35685630aca1ca42e08f1d0da6313419a8220989b0b744ab892706d639a432b8c4c9eb719ac4d38f1d8b823c72736c72b0b8e4302372c2f9074e44ba335c6e510ca3d6c73686ad05ba1b948658587132210845fd84c30d56268c4c8912705f20e9c94c85c50cd6005400b82f6a19741f44d146e585f2432c89581c50e520b6c34086e4a197432c7adce6d1eb5432e86587290d0145163468b230d25432e86582dd1dc20be493e50cb8d5a1ca48658e6d898a39b2865c5c10da6432c19a8bf09d83133c2128bfa88af0eac61940e380d6115c2be89b7134a3b0417c899901c6451261dc0c309d1115e03589a5098a262c736806b13160be476089c31876115c8a2cadd138530ee28f806b131633844d292bf187528fe34b8a3ea237007c91d485f8a9a217a00ec081003943c63078bd48a53131c29441078cce041a6d6cd131b5943b619380f501e643b2561c03315851656040859482af37640ab488396ce220a698c5891a61359e6b380628ecf135c3b34c07828e301a32fc0350cbd12ee34c84ba960f109c58348d585da235242fd2311ef5007600e885e9fc307cc7f04d5785da355a502c587140915762b1855c844b08946b450b98e4e4a9a21dc06108753f2627e8fc8a157136c280507b832241ea0f8c57d03e1275e16e89d6975f0b6c5d74e0f9b5a383a849c65b25053f6e0c89224837b136c0de4d9d8b1e36727c5c33f1fb50d262c583489ef715348784e9d85de42aa73cc71921710146145805083ef28043ae89db03ee27f2736c2dd1f163212721cf0b081537a61d581991ef5374e040808307bd371e30a8e6c9b33030c73c4595833216520fbc63d03ee16e26a5c63b13b5115e03589a5098a25ec4db857d235a1ee44de836b0ffa07246a585f71572154c1d384569a9701ac01e85ad0806462269cd271134d33864698909134a25ec4e284c505ba0dac1d68b471136226444f8ad30f221f4c3a38e650afe16048d88e271d6e3a4c6e34c958c8e07ec8984c3b80d600f44db857d12f613148d687b906d61ff48c481c90806187c2d642498c1a09225e5cf8b24f902ae93e888d16e21e42035c06b01562e7601e8add8b0e18542d2911b0b4d18962c386150b42169a10ec3ad13c6390c61940ab807a01ac10e8625173a2f2c055833319c22b740f18c3a95bb2b742a091b30b5216b435386291f7502ae19989bb138218c42be8c9510ba36040f1899d084212dc0558d4b1c0532564078d7513392f2e10e8b711796325410e86251796485c4f1889b16e234e46b684c51d3a367a6b6cdd3132134e68968a6d13692f2e5b889a911b624444a089bb1eae15f449d4b9d8c4a08745ce8bcb131d2e7610e8fdb173a1bfc44d87c91ada13141718bb11b3132268968c88973b25644dd8da90afa2e725e5d12b131225244c38d39179535b65d8894c992b44ac64a4ce19ada338403586e9141a154401e81e51bd13e364c789591b522e726b6c06b141a33843748551043a00f46b681e11bd3169c2d68589082935b68c7829f1bd225ba68cc3ad17a5338610e862500d600f48a286f107961bd435286a10d521b4c56c8d691572057c605807922de424c67083351a3133865b883371ada07647ed8ce1038e07a47c6921725254516035803d0aa2154c5068df315720a1c5a085ad21df162425f462580d600f43128f238e56) (q (ReplayFast.packedGroup 6 0x2afc407881117ee3a142018113126a259c44ac80f11c21f240f98b8b0b7a3be41d788de82271ab42e08cb30e52125c36988950af61a9435385890b162cac4358147022522562d485a51c46228c584915705e604fc1b341f18d6201a401f8811004e2afc65c8783174a1ab44078811112a2fdc7428953122a251420185c11aaa1ca447080ab092e254477f857d03e205c445c403f95a6009c262803f010f2d9c4b8403f807e009c56987c91022131455f80871e933c7449a8f491381021e4088abf15a61f2426280871f1724f47a489c6810f17144078811098a2fdc2018f8b0b0e02ac04389c09f172cdc4438a87167e267459689ba807f009c35880690d5a32e401f8f5b92f2355439484971d1a3d2e2b283c50e3d00fe3568ad3098a00fc5918729221a142a01fc783007e2e926b6c2db16bd2e964ab80c1256100fe2e28811098a22545fb8953080602ac4a8857d1099009e358806912e62e94013888d113635b431c803f135135b65d28b3f135225cc01fccb91e96269a013c6b100d22e944b987c919aa2b4c01386b100d218e44d48cb91be6269c01f8961058a264412fd063177900fe35880690b8a18e44d486311342327c2c3866704be0cd44c89127084210e4219803f08062b942d481b70409097e4a682db1b4a16d412f40278d6201a45d280271ada26a2013cba512e632e44d38df3004e171483e8991224e161c2108b491ff5315e25a857118ae2782013c02712c137ce4d385f70bf237ca7a5c9e11d6617dc6f9c9a10b0e327c6b58c5f1af219aa65cc72517e337cc56ccad920e92e964b989a31e9626a465c89a31e963c744d383810b821ef45f886430b0e18345d24bf193463c744d38f4b17e226a27a5c6ad1aaa1ca424b8c5f0cd615946e44f498a16109c2128eed85b60ecc8764ee7857e19c2770cd751321372e7468d81878a35e264fcc9f05ea051c7f34d79828a06fc671c0750aca23bc072c45d01c9327e32d825521261634637c45d0be9317e1e1922297e3317c59b4a5594aa285a5e3c45b0ca224ec527807296c31f245698b8b1df20c9c934850a961f1bfc37d83a50c5e366a49dc58d2031234659b888d109b0b6c3c846e59d0e2782332cc6f166913ce07a9266898303d407989dc850b17147a540e395222ac48068bf680d301a44c580e3138a269426283ad2529072e0f18df50549038e03480e312f6072c2bd857d136e0a1430a85a10b261892142c98b134a1f5c4e141cb80d2038c4bd89a5050a270c16989bd098a262c484893909e600f45528cb71a9a0a3c4aa893b12d20cbc4cc8d8d098209bc4db8615039513ce4c58625136e13cc1d0c26f13310a9611a8231054a0812169c72711a228344268bd4850b01a45e389a48157161c776406b8916446a034c0e305a602ac2be86990d2e038c034806b0742199464f86251376484444d8285161d199684687d716390e8633290b112ed01ae034806b0ac615941d08bf100d615942b186e50afa1a5c3eb8927137e26e46a68957066648d44cd842b103e208c21084b70fee1f3c2198bc5080625ac69a88c905e2219617780708faf16042bf869706e21b84446889110222b4c3a38bf7157e2f6c2698f191cca15c40488fad00091b9633587d7134d0e86356857d0af622dc48e897312ee3a3414783a112fa1c9489743a18b021a5c1b886e1111a22444088ad30e8e2f6c732850b1f36024446f406987421b945b0908d0d321a5c7c585c100d2235c49e890d138e2d1c583909911351b9678e8664874315f403585630aca0e84349c57d0e521ab42e08b3b0d2e15ec37286931a9a2542372cd4d1dfd0e862bd89770d263a32055c0e301560b4e4b78865130644ac0358b61131a0b4c4c783b31cfe170467142d38d5a158c2b287291f1a3942055c2d301c60e840558dcb1dc213143728f8b193e18946bc8d81191639fc44d87c9103135e64e08cbb10f2322a169c0e3074202ac6e58ee10dca0a16198806b1afe327c0f18df5040a08b46bc82d3062e0a143538f4a9dc313144bf8b711b763ad26e5c0ab00d61ab42b185650dca1c946b48dca9cd3206c41f8e651c0f28d44ff4dcb898a247447689791d1a0a3c49d895b1a9a2c8c4a34d4d97da30945d84d1795222ac4773882099c3131455e888d1122204456987910e8e2afc5fb8bdb1e32395417582e91c4e15cc4fe819d0eea031249dc2c5178a1f2c3e687c90f4a1e543f08a6511062e1468b46e5898a0b8c6118bfb110e108484e40ab81560b8c3724665a11e25fa055c06b0d5a158c2b280ab16c222dc48e88ed1d1a19941d28b71127502ae05585338b8214ca055c4c5015625f21d0c0e312e60e844d48b47113642345b08d6d13450e861d089a717e31c946b443a180d615942b1866b07421f5e865865b0b0e268c1d3929905c617140f18991224e38dc2d484210fe635321d0c6ad0e522f9c5f840e38742372c2be89b70af6262c16e89a5098a242449c88d301c60be428f8ce106d6158c2b28cb70cb60a3c3eb8615248a494c50690b521e221c44de808f074e373c70387dd0f721d547a447d793161f5c4e14e0793de29745c58ef90a1607e446f4dcb874226944c582dd121224e44698e689b3f41344564c858c2a26ea065c0cb0da11b96262879310421e5444c84d30dc9032e06586d88dcb2d1c4ce43a181c61b941d04b1d8d2e) (ReplayFast.packedGroup 6 0x16fe2c382ed03ba473229bc2ed164e137c26185870f7624ec00c883903e618cc17685870f7620e416285af193a35cc435833b8c5e072465487a9042103463588069004e01b417680d1067617042df87530a6e1a942c4858b147e051c1898f4f0c46079457a838d20f648ac2484a3f8b16162442b887b126f1314609431385da465c0a38d8f11aa0c4c059453785da23dc29b801703ba294c02f8fd5071e04fc6948ad504a20f3c03b8461229914de47b853710dd23de02e81e514a521be7e18063027e23523a9c5bf004e034419d85c10d6201a40368df511ee14dc34f85190dad14de31085a50ea614dc43748f785da3f0c7e9831903ca422c46a45378c4214da319c4dd09be304c42b45bf804e034419d85c10d6201a419985af1bea188431989a913422cd444d880f10de16b40f18f31132210842df486f88e6103c23f91588c670cec3588069004e16bc31085c1066637d4068806d098a18cc4e389bb0afa345c41f87530b5a078c4b6928113391d4e239840f08fe400c437463386761ac403480270b5e18842e083331bea01b429b857b098a0ecc59a8e7f1132345c4cd4537898a1694239840f08fe400c8088872867703443588069004e01b4176872f06761d4c47b8537134626844b089a70bf20b1431948f7938e27044dd896d2316041c431d177107a2fe23a9c3310f761a7c74045379d76226c569833b0ea6322219dc333222e46f486584c5242e2cfc19d8899136a15f468b433b967e22648008f6e81a31ac4034802700da0bb42c3833b0b82092444a860d13e2169c0ee81e50a6e28dc7e1806323e20f3c6b0806f09be0344603453788aa103c23f900310f621bc43584c511ed0cee01386b100d20bb42c387bb067614dc3508863146e0e942d78937134626a44b0894d1bfa2eda49bc4c50ea6304c4a945af866616ba431c5870c2e1154931929f230e24dc2258549028e4a823ddc5c506623fc23a9c4c5182638344a545af85da3f0c7e9831903ca035c0314537964e24ec26184df10de006464c886a8677161c17681dd04ae468430c81fd8c2e34a2036c2ed1ad20e4465c806d03fa1ba42a88553141a0cec6658fd309be051c1f186cb158e091c8ec85ac83fb0e443ec8ab90c5218ac09f8d29158e355c12883cf032201dc605406d8b0e185419d80598b5601542d3403f8a6e0d8a017c2df0009009e3588069007e1eec01381fd005e016408982db070213140368ad30a1616bc3c840598d5a1ac4034862f0c6201644bb8587193e1d4c2b18bd08ea7327c391871b078a3a34453845b0ea5016631d863d07023cd440887c915a6218c042808100b2374a431c4c51e322e2c5fb876d0fda383472a840b08de315a017c6ad0c5e00bc4df8d550e52292424b8565124d00be49e88d712fa131431e863b05b600bc3e48ad317161e442d78a3f01e6143a017c97d17fe243449e88d70fc220cc431896b1f3638345888571005e22e61be88e890c72ffc4468833040e218c25b842109a615dc40f81990fee31743b641fd804e1ac4034803f0f7613140fe88b9170a25fc4e083810b820b6c59b888d10221ef45fb8c4f080607247f785a8970b13143328ba71cfa161c2e0901091731ac4034803f0f7618bc0a489c70b823b6464e88950c1a3c1a0fec4c50cce18f431d8639020e05244bf88db122225042c3838103fa20443de87c918762fdc7428403189e2e2c0e489db0b5217144ce896d204e101480547bb8c5e3c7465c88b91382485c2c386150f7522e665c862f0c6218e40838c850b0e1eee2f685ef2366093c12b8a0e8ea7293c2fa916f1f2d1c0e7a7825a807f1ac4034870319721d4c01f888d10ba1eec4ad811312fa199c5fc92030bee161c64f8d6b1b951eee35880690e061d4c01f888d004e380459b8421197225ac0f98fe70b7900be25784b5058a2e1416d8d9907b20ebc3b4802f11d11c0e01f889b1eb61d4c01f889b111a21743dd88b90e0612dc59f8675058a25b25d2cb37138d1eee01f889b174900be68a87bb005d1d4e01f889b10661ac4034875312e23d6c5f781129f170ebc15f83dc9eb72cfc4bf4a978702169c2d2840303922fdc54b8c4e8e073c744e08fe90e051d4e2e28027007e226c35880691c023fec28c8753196632e42e28f5a8ea72cfc2e287531f162dba7fdc5c50d6201a47fd86ad19722c8c3948f5b9fce3d6a806cb37137d3d6e2108b2b09a615ec40d881f01c63d6c4df4aa7896e2a9a7c5c80d14be3e2a7fdcb3f0b8a3e2c7f3c8450f2a134a45ccb3711713e2e2108b2b09a615ec40d881f01c6271c78e89c11eb712dc5a44e018d6201a401f888d1136218c5d2cb3f13392a9e3af867491732cfc4e3486399722cdc4cd4753967e256201fc0271eb6009c01f8ad309a6218a10bc425154d00be3a9875d005e073c10b4863898a2b4c78c8811157e203c2728e8511722e9425a8f0b1c02218a7adcad31e93134c4b84d85884236125d2cd33000922e621283e90b6d07c635689531aaa1ca424b8f4b1dfd044e3568f5a807f203c01384c5007e044c0f8897912fe256c2e08f1d12fa2cfc807857b179d07c60138113007e2b4c3e48811098a2afc0f88f4915a61f247c541f190222afc74281f0912b170405541f187021b844438893150e1d3c6e98b3f112a25b2089c6b100d21ab47ad86b100d200fc01381f11022))) (q (ReplayFast.packedGroup 6 0x3400789271e4603bc43687db104a0674210857d07aa392c3d4811305b61f041d885111a923b045fd8ad309a220cc74f89de8f830c9c57090bc87ab303434d83d4861330d415a86ad09ae1f0418487a916e21a4c38f85651dfe249c72883a717bf288c5708e8e8d270f1c38c81890a922f7c5b44309856a1f0435685c10da60cdc184871f0aca39443498c8886130f1c38c830899133bfc7918e511c960b8c60647c18d5a292438e8565078d0ad63568f8d00ea1ab415a871d0786023468987c10a2a3dcc59e908d16e2482405a83c907023f2a3e0c2a707860e9435684d719b21aac3e08d1322d642648af8a6194c2322266cc3a507860a9c7cc87c19a261ab426b8cd90af645ac8af87c120fa29863b5863122cd1f0602285c5190a08bc8c88371039229843df8aeb194e1f7c5eb910e856b1ab431782b50e3e1f046898515211a033c05a8b3d0da23dcc26b8f990d56135c2158aa509fe14bc339807105e606ec90485ab18aa0f242fb89d68f83364403a862f056a246c15482af0f8210ac35684d70d56344c38f909321320bcc03885c508223b746985099808a3ee62e28c851f720bda849c4d719120bb417980710ce6104429e852f0a0a3bbc1b14c89a2d6457c83e8c890ed5364603a862f056a246c15482af0f823e62080cb7102011f0635684d71616344c3e08cd98d5623fc16c8101a2be45ac1b8919124fa223444788930f92329c3a78b7d1d020e9c66c8fb102023642847c4d704863ef2644c57d22cd1f066898045211e17141178c8522be45ac0e4859b03c240d47de80b5232229843e08aeb12a61f7c82547c194c2275c3e085f91911423e2bd8d1320f9423626b86d1154a140a83ed15f22d61dac636c37122ce31b442e8d052165339e2108ce71b492aee2b18abaa0f72594106895e981b10840f980ef181a2eb2827ca511c46079c030841498ab26244ae8987131a433c4b74c0b828a0f142b2807500ee01b438184dd05da150c6058af518a908a611489a29ae30144347453f980e35c429f504d80ea01bc17a8702a033206c2854c7598ea25f2381c70306cd369e4bf904312b135be12786130bdd1f160a387c51449302e6b88c0b180f017c6b747c5a13e1f12520cd73180d00fe2a89075141a154c4f3824f007d151652086a91c66186c22a86f71b4e1512520c6ab0776290430e86f69df7151460584731df540462a4814706b23e5c3554fc1878a0f0c1d28e8d22ae004400689271c963f0400c4b8185da3f0c5c0862ca01f1dcc4da500b938e26fc4b589b91d76219c8bb4ffb88a212127f7c9c112fe3f044b64fe7938e25f44b5814905b607cc50e4fa79ae60f8c1798070977701d403c914b03b22eea7d1c011001e003400c8eb310d936ee16d8dba9f3316242c580709f2f16242c5807296170bd45854f6f87660b6c6ccc1f31b3134de69b86fe9edb3d1489285429eb71a847d185429e8b2894128824722a601c278ec587049e386c2f94ad995b21bd2783cedd0b4a11dc0314edd8b520a242d24e8185b63f2a504c99b1412255a700c0e5028a1c5c0df806e81cb01d403b80e49bfb079418e4df3866a35da6e9d08b0639280e46589011262280a6e5c4830c59366631c8a1c9af33db44c640538b16014a6b9d1b506c935a634a868b05520b426b3c5890b1621ea6abc55315cd34a61798edc9a33202c25c4cbb99762622685c96f17b2251a65cca611e5a2782644c74717cd32162e283310395318e4fc8b46803b00742bb4c5d86d63462044c08915c9315612d836296d315245b4854297cf3e9c6ea857697a31bdc2429074979320f48bb4bb788a241d25d3c553141a2ae45c2c1e10b4d08ce154823296230a2c1d1452da43214b201fc03f2441287650e86fc9437152409f856091df078c88f486398aa0c923d4c6ad0e522f9a319c2e70e790346176858f04ae03448738651001e05141b2904f1f8514ce210833b898a286a189cc6316690346329825521cd02fe64f800f22ae35e201dc2ed072202fc9078d5b00e200ea05fca0d0fb2186c6b3403b80de0f3a013c02701a214cc01d406d8aca23ba01dc0d10d6201a4013806d067602fc35285890b1618cc01d85c50a6e16fc18985bf21aa02d4066916b098a2f6c406881314ba329c5f6910e8c671ac4034802701a20cec03681e30c66268c4d08df312c21d4e31888628077162c2c486a50d6201a4013806d0d5a00ec3a9831386660c4c0308af52006289424e84608ea7435436b80cd0a3100ee2c58589006e00ec2df8331046118ce05f858b0d4a1ac4034802701a20cec03681e30c6616fe2c585890b7d18ce0f286b100d20bb40a388d506d20c5405980e71cca206c40f8ab1145e1b848ff40bf8d6201a401380d1067601b435682ed0f761aac26184df0c6607743d48aa51f3217dc29b8b8506661b9c66580bf147d1b9e02f8752817f0da47e18b110dce118c00f888d111e22444498cd515a6329c3a3874f00fe3c648878f9b033a03bc05f8d0b07be143c3af910c970b07741768e9d062e02d41b48b11979228fe4df899b041a26e23d4c5a70b521204883875380ba18b2319c4df09ba16fe00c886d10e63d1441c4537934641f44d3433b8d5a0bb42c38c9f164e24ec3dd84c309be080c2df801922de01bc41c8537058a07cc552886b07aa3bfc19985af191a11542d5833b0bd9) (q (ReplayFast.packedGroup 6 0x24d448288cf221a26d44a98f610bfe180481680ef05b6411c0fc8f5f156221a41c48bb50eb9012628a8df28053044c394806d23220b6c1c0804706ea012428a80290bf218144658901126226544b28421058a07cc44583af076202945d681870c761db43b48c270f923c3a052c2db107e211c57587cf0e9e0c0419484fb016a37b2014d07b058a00a412f899480930fbc2fc89951baa01244a880a512c90fbe83d8029132a375402480a512a10dd61c0910d136a259c2be8aae80db135c356802b00a6044c394872505da040435580450b12321403685bf01f62c9217bc4d70ac6196422d91d30a9216348fd42938556327c26b82931d1a16342b1865923a50b060068011006d058e0cf816302ce1402155c07719c50a4e64f806d10c23a340a38aba846712dc4188578842b2f9c63d8da4811b07cc02082150f4e29cc6c2404992a226541ea896480570234024803d0d5a145436b833502261ca4392810124120f241c08233131226044ae8421058a07cc44583a50e4618bc0154233811a012401e86ad0a2a1b5c19a81130e521c94080920907922dc426b851f05260aac2e585870d5638e4201838116e242cc25b83a7084210cc3f987fb15622bac3e9874f1e1a08ca149c3810ed60e9c4b38cbb0b96225c3e387c905822bac3e987e104670bfc1808381217a30fc89d819b03521eb2046c049007a044c3948725011a26344df8957074e2bbc62640a58d2e0fba046c045009200f408987290d5a135c24b8233011a1c8c05290db0b0e1aac17b85490d12177c5c240a580921ab4089803d008a08cc0468723092e1ca426b80a50b0e0a4c32d92a30d550296022803d09ae46441c080a500f2127c2a08af7206a004c59b81e1040a223c449822f194e1d3c15c8b97221d029601e84d70112246c33087010d9a0aa48a3822f232a1402046c4d7226a02340c4868903c202942c386190b4d02960c491c116d2162476e408da26a135c1e3808d014a0a9c366822f03c21a2481a91828467125c0898729055a012401e87250d5a135c9048233066e0e042c386d70d560dd432d86590aee0bdc2a1868909f23b7217bc5870272050c70d90eb05ed15de7258dcf1ca10dd62c387290d5a1c8c1d2837516e217dc30c8ccf0d12049c8669200892f044c39482ad008a1ab426b8c850ad608cc2c388ff092e0a4c21588d910722a0c41644978b0e23fc26b856b226a10ac46c849684670ab48b4857d0c6231b454440898112246c11940a5a26a0f1c04689228093044c39487250d5a158c2b2870d00920294080851512fa37cc1e440a58202145426b80a50b0e1aac4738501019e036417b8e1b24890b360678502814b040428a9191014a37cc155d16902463aca080c51509ae3fb406d833323a2145419989cb00aa1b5a052c5151be61daa024c1130e4a1ca4024898d137e255c4cd819d176212dc7e285768093044c39482ad059a044c39482ad09ae1ab42b185650e1a04042c388e7008a1aac16c89c906e222bc2fb92450bde08dc02483a7068629f43ee904b17563bfc42b89450556029485585c5188122be1b885871cee2454457894b074e12dc2108e371a8e1f1c3f9881b0c7643b472a84328feb3a9c3e647e3911a2ac456987f51b490b364c08ce71291040608987250e52040416685e5808a3212166d15f14c245aa156c9531cee2622089c2ad0d5a1f8c3e082cd0226135c7a58c9f1a52179438e82930c5e003477f8f230022067400c84b71e3e20cc2bb45e58d5a044c26b8d29193e3d2c3f187c1059a0e942f2871b1d5e18bc32c83091dfe3c8c74680ef20861f2c3e68a2f0f2a34822f2c5631fb6003477f8f2319ce0062156c6ad0226135c1568dc90e3600f432d86d1078e06242a485430bca153c27c8f06855b344c35687e30f82044c2b18565055a1c74317865b1ca2249c77f8f2320963c7c3f042ad8d5a1f8c3e085650342344c61a839d008a044c26b8719078e0ab415385870d56239c2f785f51f72386c29e80a502dd31364c689571dbe25f261ac7e30d5a2b861988c688fc70b3408986ad09ae1f8c7a58c9f1a522b8438e82930c5e0034725801100320b147918b3d884212dc68f4ae195c2044c3f1852d0d5a0b3459e871b0cb23f0259ec5631f812b86356811309ae32c43f1cd13059a044c3568ae1189a00f42b28c350ac61c743f18b3c986b1ab45708c4d007a0b3408987191869313636886d30a2a0cda61ac4d7186a14543688aa5140a13fa61acd1324120f245b884d7066e1b4c5528a050a0a4a2405a85f720c12b8668982cd02261ab426b8d7b15c22cf638f871d0526159432d8927001a392c0088f711ca12b8689a84d702261ab46bd842b0b0e236447f8497a3c24632166c1130d5a30d424b864f16661c742b283a515c21ea42e38cb3228a14541668eff124e336c7464ae18d5a044c327871d074a2ccc2b28497186a135c5708d55124e392c0f98cb11d1a0e0444582b918992b863408112951325744c083d512910ad6466927682271ab426b81130ac6372438d849f20220ad23e0c5151ee50c2619890c6856b044c2b186ad092e2a22089c6ad056a044c330871b0e3a1594008800d001e21b41e383090a2a3dcc59e8d131f810c26008800d001e006477f80ef197e21aa089c1130a2a07c62e08cb2822730d433382b50d5a0c247a581f10022) (ReplayFast.packedGroup 6 0x85426b80af0a82150c512813f028a34f43f982f3001e127c226881d0e42018c34f83a506b616fc55281db038e44240f482510dce1adc43e8875194e28bc4f791ff22220caa128c6b710fa21d451789ef1df244da08bc029042a135c05785430a82094401e87ad1f92492c6528f0100ee33ac28e84730d3e1a8c054825f00ba04f40ad825d230a0aac0ee811685572dc453481d9038e07a46c486b7074e27ca12fcab900c61bdc14385a684a302bc10a84d70a861504512813f028a34f4160825104be0d3c841425f9a7a0d7c83a844d1e46003c943425186aa291c37b4215842a00a401c82d509ae02bc2a08079194a01d42a1907f1f52195c03c83c3027e3d1439186a306be2c441d18c070596097a10ac029042a135c057854100f232942df421580f210a426b80af0a82329403a854300523efc7d4815d01460aac55c8f9900e216ac2d281d90b9102be2b182510a9612f481a80af05aa00a42b280390aee44cc4cc89b71386195c1658215084215f48a2868f13160dc438885f704fe1b8c15b8837111915de05780290072158c128854b097a40d4131854f05aa15dc32b82cb16121a3a2bbc5650ac600ac0068f23001e249c210886d0fb600b44128576842b158c32b83c30429094612880af05aa15942b1802909ae00e43fd91331386262c38090df0822104c09384bd10ae17dc11147fb815e00a401c825105aa135c3d68fc921be104420985650ac61fec0068f23001e3944210886d0fb62094359857d10bf21dc43e8875145e3c4c2dd864525711fee2b184bd10ae17dc58485a3027a01c43fd815f05de0c723fdc28f0e261fea42bc6570d161a3c38482cb00c604f47cc90f700e11fee46b893d133626e44c6897d084215f435b887710fa21d44408a2f1e261d3c27885ba8f5b135c83f8fbd09fe48bc28e80d9019e3c1c2c4858b0ed720b494588608e2749fc35944f18c8a2b0a128c5650052158c2789133015e00e426b825100a61c047238411200601c2380c4d71f7a13fc28e80d9019e2c2480985a489e302bc014803909e2094638987090d461a7c057856309ae387c3458621161204fc128908e89e302bc16a84d709e2391c86f9003027e10442098053104a018c436886b0fb600b44398263084215de68886b701ea21d456f8f131e1e191495944f1815e00a401c82d509ae41fc0298fbd09fe02d428e80d9019e2c242d2858906eb21cc662886084a3158c09f81690a8e35cc0158460815f00a4057854d04a233a48d54251815e14c481a856304a2455c8a842518ac610ac057852f0ce615342b287f306ea0032057c02909ae0944278857708063f2455290df0a02049c28e80af0d3e1a8c8d585d30dce1dac58b91691b1217e411146e7865e3fc22e9cd890d6e21dc43e87d3145e47fc89b83a72275088678989e8815f135c12884f1005215dc552841121be08847e485010a3a104c8d585650ac61ccc05742219b0e1fcc373858b21ed02be057813d001a1aac031857b0b36165c2e982212455174e006871d20ba0aa4146822186d20e7482882210ed62acc2fc91688aef00a42788701235513c6128802910be14742bb840309e226644db8cc9137913c6014825110be14742bb90df082610442018d130e12135c278856b171a353c09e8ab889e300a4128885f0a3a15dc20884031a261c2438687110aca158c26b84f11a9e003c51d81c103860adc15c8d890d6e0e9c43e8881145e1d3c7bf44f18052094442f851d0aee437c20984031a261c2438687110aca158c26b80af027a00343558ab900c615ec37b827d05060adc0f487ad0ba626546ea84f08f5b443468145d393d607a44ff457789ae41fc7de922f01b2033c2e98ab90b12162c37b8d07218509462b28563005215dc8d587ad154a391c208841321be400c09f80630fe60bcc0ed800f04a2455c2c585a706be2e0458847f390da00644358fff10e51eb601485770e03135c2dfd07f0d6e21f451791ff226e0b6c86b45779b1a00a426b8d130e221c2402985770806391c20890031a9d15de26b8fbd09fe147406c80cf15720aac5e882c100e214f438144fb933226dc10689bc892f050c5b4443989ae150403c8075194a3ea21f7cbab12bd0e364df8c5113350e26619898c86eb0f0c7aa807085830bcc18642ad976a3c3a155cab90dee2edc5e84293977a25c200ec01d0871097e25e868e842b40d42a58531048e0b2c25e8d7106c5061e0cd83da82270bb48eb838d04f60d9205bc2ad137d02960b18ff28057158c2b280108053044c392802b0052029435684d7193e34a415582f7124d0296089872500521ca44df899b096e10848ff8a3f1372211440785fb0bfa15f4318874710ba380c046cca9003901b61c08e808053135c356802b00a6044c39487250052327c59382ab05ee081417a82ed1e460b040088293084200641c084b700da17140248ae51dfe1b34862840308661fc452e8da480db1c9426b86ad00a60aac64f82f70e522c9c17a8011003212dc21082ed05260b0407e82d90b0e392c162808d10ae14540b18ff3023a1b2c05a8e230602100c756402982261ca403691910d5a00a402480a5016e17e44ca89510842085205bc0b7132a25442108f60816f0b6c1c0857d0c623acc1068ce5149a223445f8925129602dc3de87c915a603bc17f8b8b1e8206a446f8da4814b)))) (q (q (ReplayFast.packedGroup 6 0x6f6014887f0e8e376443e87f710ee2ac426b808d0ac615940cf82d50556100c10c82c1017e193c01c82ad005606f42fb90a900e20bc406a84211a2210cc07384a901661a3c29e8a74837b233445d81bc817f02342b1842b11b100ae2b28563193e02fc248802b1e462094165c7db037908661558403011a067c16a8219233e0b0646b893d037a266a10cc5650ac6327c0158218855702342b1819f0c9e00a401c82ad05aa10ac2b284d7119241fc10c82aa855b153c81a854b0a5e2f9425e85f104f21a3a155c0390f59086664f80bf001a3c8c746892705b620943ed802d08421adc1c0887710fa21d456f8aeb145e297417f8b670d2e2acc2dd8273034e0ab20cfc0290ac610ac04684d7033e234c49c8999196e26f464f865b084212dc4c582270866100c4648219138649cc155907f206a14bc4738db103be163c02891c310e10aae4e18dab12f5089e21087f114be29747898b671e06144431d91228433153426b8fbf1ef62324917851d08aa033c06c807113ce493a0cfc19f044e092c1c686b310ee2ac4628821884a3036c60d42278aca158c113808c8497266c123ccad1301089e64f80bf005600347918c510031067e689854d0052023426b819f044e41fc5528624844f02340cf854d0aca158c014824708aa089c28e8f7b1e02161c7668aa502d2097a113c08d0052158c2b2870d033e091c22a845d0a9a092c20185871d9a185455285a706d2072411388c112e1092e2a684d71f7e033c06c89e700c6397c3b542478a9a1b3c28e84e301fe091c4cb88f5124a25c44c08f230d660dac16e828f10ea21fc6f48eb114ba1d1c7138ea5018e1dd43b4863b084e3c4a123c54d09ae48bc7df8403044f1acc43e87f700fe21dc5758b7114f206f6359887514ba21f451787f7084234447818b6708663c4c04e80f50d2e123480e419f8e121c34388854d0aca135c64f84911a5200ac18686ab1c6617ac30d85f10a8e0d5437b41179762254a085c42101de2e5479f8d210d2e1a6c268863b0b76288c057c3b113bd0236014810b011a46ac01c89990842270c4db857d022e262c0cf80af0a9e40d458488f703ca16b43538fc90636089c3f08105209606f2113c98b0f922f145d881bda1fa25a2057c0af0052135c2a0854320fe10e47e48473194a492c2808077092a14741c483c72499067e014810b022e262c04689b7138615f44cc897b05ba479c5e5888d099e1f244c5897b05ba24e446983a71b5612ac8764117821600a404691ab007202bc08b854f206a152c0cf88f7203e404a0cfc9c309ae25ec03e8b37111a1ef462781c911d6294c1239012822f042c014808d235600e405784d70a8604fc1608700811b042c0578029168a1c9c4cc89bd136e18c425b857d09f610846ba85fd0bf6380c422880f0e8e2174046410b833e02bc085803d022e153467481bd153e089a120c2cf03be08d2113c54b206a153c26b86e111ee07942c5858906d2470c55641bd822e1534085899b137215f4210898d127a235c42f86b2833f045c2a6810b0227467c46b893d133626e44be898d0afa1adc210887710fa2204517874f165a16ec32384f08217045c2a590350a9e00a408584f909fa06f41768fc30876044c8eb8319078a02a40ef819f008e46e20dec117021600a42a6854b206a02bc26b8227007209041d286b711d6104443b8875056e2ac44f781bd1f1e091e0a387c51d96152424a868f04f20a0c1f141bd92fa21cc8218b8905ea051c4ab80e7037909060148039015e1c5c35b88eb082221dc55882b71fe9089e08b854d09c6089c1d283c3078a0942113c1170a9a00a4399810b206a02bc38b871f0d3e1adc43b887d156228bc552841123fe44dc3f989e103b6321a085c029022e15342a590350a9e02bc0858039048e0e9411388eb0ece16b2113c029007202bc4758edd0b5a162412081e104f60f8c2c58226848f00a401c80af09ae1c5c15582ed1f8610ec1af80db048e09ec13c824b008a337462242ab8d6e0aac34f8edc855721dc5588edd00a616247fa410b8052045c81a854d0a9602bc26b84e30e660aac1d283c3078a0944176810b203e1a7c1a7410b8216406c2fb82ca869f20743558f9712650b2e359887710fa2ac451786dd23fd094612886b7006621dc43e887511022ac45758a2f13de1d3c8ff91371d460e0485e82db17123e8c0fd830117ae05540cc8091090e3922155c0af09ae1c8438f87170d3e1a8c87a8fc306be091c1258de50cc10856023811a822f0aac01481170072085426b80af0a8615041658fc9249632942398077092a140428e834f06ea0e2634f86a311ee1b9c03182d1027a1a3c2d190ac869f00a415582cb09ae02bc2a08ca5090e045c16a80390a86049c1a78375a26a49321a7c69f16e21adc43b887d10ea2ac43e98a2f13de0d3c1ba897112de25dc91985cd11990dd65b88aeb14f22ac465c89211302261c5c584210afa21a495785ba869f25f44c683a7071239bc35b42cb8052045c01c87ad055700a408b803909ae02bc2a1813f05560b0626b91cf15362c2415bc58b03b6169a155c4d7015e150410a8543028a34f409f8a250052045c01c82d520fe3ef478380b50b160dd208bc21509ae02bc2a08029022e1ccc15582b724de47041e342b7815e0aac08b802909ae150c093907f0ba50aae08b80290e66) (q (ReplayFast.packedGroup 6 0x36cc19381f901e603d446f8f130a1618ec267826084b3196c3938d9e848f26dc4e189a5137a15b4558824684972a4455f84c5049501ae014802700d508663eb8ce082f7389c7cd876907061d720abc7890d3613445da823f02f5044e35b887f0e8e38a4710406b8432044c169828f04b201ac46989091332270c269881b15a62ac441986e11f360e0c0ab406b84b2044c014821905a6199c35b84c510ee21d443f8a91156229743a391131dea48d45fb86dd0ae22f6c0158cf50c0201aa12cc02905a9044e014825900d2044c10c80390cae158c3939145054e22b434f912084b3086401482d504b20b2c4cc89c300fa19fa165c6b70ac60864165802904b20b5401c887710ea297417b42cb8d3e0b2c7cc42f7898a038c91a42598786096483342d5934a230c49489a11a4a264421086b710fa21d451789ef14ba3c4c2dd8b671e06191405742cb802a00a41e1814705ea22b429f8d72843300a4013821905950aae17686ab0556404a165c029134a26f415ec9b70c6215f480289988433086417c8029051e0b2c4d086b3120224c426282bc8597086417c8029051e09e44d18935120a44b435982bd90ea21fc52e874714ca143477a8b671c4e1094359887f0e8e21d452e8bed01ea03cc4ed87770fd603145a5802b081509e613c82a38d6621d452e887f0e8e376415140ed884a18c426286b310ea297478c887715222afc43e8ca710420bac17489fd11be1dd43f480ed018a390c5a542ab828e2c2c563925a85473bd4262850d10ee2a4455f887d145e092a13cc02917f902be268869b015e43b2137c2011311092e53284251c0d09267218bf6848f18c4262857d182a1094213893911a639a2121ca350a190866014821900d23624359887514ba3c248898c510afa4ab210cc02907860864386824284330f0c01482190e12090e121825920e1090e87d853723560b6c35b887710ea131452e8869222508661e1824b0052158c38e873304b208641238015028e0bd4585900308c2090c6b9847706d216b412488a2848f0f0c38e873304b208641258f99048d096650685310799092e354853b148a452a123c7330496151c12186ab07860f3416c82f300e2114483a806320ee17dc2d484fb03921adc43b887d10fe2bac5178747226e091c181424b8e6604fc3558353210508668ee82190e122b6210cc21905e617245dd8a3a84333634014914b0432015483b84851ff614f403882f51ae60da42e48249840e09244cc89b704de26f2124c6b310fa21d45178a5d226e444c1258f9f016602d4124424b9dc2268a124c2db1d6108661e1871d0dd62ae42fb8029027e13ec359887710ea21fc5488a5d0e8e444c10c8bdb048f02d47c3816e8433268c106899082872e5c4a4408d878645fa03fcf45174100ae235857080530234014864f0056092c01e85870c1a092470f85ef0b4e1a3c1518306805300a403f824b131600ac01e808d09ae08642c381430a9e40d42a68e1b1386169c0e481e5116225ea0a1ccaf0a82150c22a81390286018c70d82b710e1086604684d70b0e08644f28659114e40d210cc08d0b0e00a403f8999137a12dc899842b0842236410c854f206a386c92942198056092c01e808d005201fc899865b193a08644e185871316266426b85431f52096420182470bee10cc4bd8cd71f25092e03f802b011a00a47578c9f057a092c128cd812265091e2c382591c36168c09e8865215901fe015808d005201fc3278039048e094413c85870c1a092405588f7193a169c2f784370d120964183427989ae01dc155854f206a152c5f28e5f097a1a3c13c8283050227ec8e1806e855732bc2a0854308aa04e45f2923c84a3094403f8247233d0946014808d00fe091c01c864f04a201d42c3860d1256169a128c029011a00ac03f92bf0072193c2c3860d0492387c2d385ef124e2be44514247805200e4046802b0c9e3abc15e80610c2635bc25e868f0d3e1a9c1418281059e1c8c6228684833f0794726407f84a200a4046802b033e00f415582470b96161c03f84030ece16a203fc6b310fa1fdc03f8877156229fc4678989221a3c4421984b10dc21b741bc8f468583161c76e42ab805202340158251033e00f431284d70d6621f43fb82ab252218bc2018a0520fd0af632c845b149e0bda156c4d705790aae517899b137e108459584b70af62d22128c19f04a21adc43b8ab124fa0e32128c02b007a023426b854d0a86150410c845502721f5403189e7056d067e046802b1d5e092c0cf82510c5e19646c090ff1e450946014808d00563abc125873300ba386c74d424b8a9a187461e419f8052023432d802b00ea327c01e82190e66092c38d87210d3e45542fb82510d6621dc55888cd033d094604680750056327c01e838d0433135c2a68f3708263b3c6e341bd8afe3b020cfc6b310fe1d1c5f78988817f1a6c1a2402b805202342b1819f0c9e00e40158cb718f20b544e182ad0aca02fc306822b215221c42c386810e1223fa05fc039133210843808403133200e430680bf111e479a05fc7f7086612a434782a3165100ae2b182ab0806159405f86b310fa00ac3fb800d1e46003c03f82ca805706f443a89ef10ee2ac426b808d0ac61594014819f05aa0aac2018219058202fc3278039055a00ac4c088cd0bee42a443582f101aa140428e82511031) (ReplayFast.packedGroup 6 0xe94137814d15722f6c3ec80b5141a07940fa426f8c62000c17382e506ea211c407874f10ba0e3417b8df10bf60afc1c583d8800718c487683250002000c10b81fb1be2203c42e838c844b2fc401489a5158e089409f870715720aac29a87d884c32a443188029134a24e44698261103e208c51787cf18a632546998b8b1091098601489a51522121c48483a103e645dc51884c5187618c44ff8ef9101e21741a041578cc20b54899408d80fe01ac0468157136a00e4313827882af023413081570afa00a435b887704de0b4c5b88be284f342e4169872722421a7c35287490d261c6a130c08d02ae1adc43e8a2f192a189c26286b710ea29747da887715222afc43e8a2f0afa24d48c982e705ca237c165850e82af00a428f88c311f234944d182d312e61adc16d887710ea220457587d313de1d3c3138983074e36cc5e291ad06d638743aa913d03f60b1c0ab87b2811b00a413c89a11196240449884c50d6e21dc43a8881152227bc52e874f1f6a0e8c1c4898705c60e9c0468bb11b6609841508fab051e00041bc43a3884e3bd21c4c02913421adc43a89ef10fa28bc1c48217074607ec1d788628747131443a8a5d1f6a21dc498890111961db448b817a871300a44d084c50d6e21d452e8fb510ee2a4449889011196199c035862f0c7a276c3bb83a3152a08941d283890b6a16c4287832110410e8e35b82db02f50e3616185fd0ce10e2635d8877152222043a78fab098a21d44f7832506560b9c07780c50e9508965638723027e1a7c55c87d91c8a08921bac21713be27fa1a0cddf157e13147da83af13b60bdc2fd8de285ef377c55f86710cde3eb43af42d5828a0f1439186a11eb615442a142bd806a00c426542a793fa03cc286428f85c60e9c26282a116320af2125c0350062428a03fc029004e01fa123c8c31252269c4c189a106e21adc171887710ea175455987d313de17fc3008eb9068903b64c6898716ba262203fc06b005201fc0768069134a270c64f83c3048e195c01c87230d3e1a8415785a7054e2a5c2d28af512f611fc089c1dd10dd03b6014807f049634e40768113195a199c14782d484b33adc1a040ed805201ac03f824b1a7200f407685870226038e35980e310ed044e147825881db00a403f824b1a720a3c07681130d6621dc5589001157a261a076c9b9137e03b44c642d7937215f4341424b805201fc03c806b193e0f0c125865700721c8c34f86a1054e0abc2d28ca508fe286a157cb090c4204fc7ad42a780f23db42a0813f194a3c1a125c07f193e0a9c3598877156201ac1e187330e3e1c84351862f055e0d7c1b491e50d6621f45178877156215f42db824b0dc226fa125c4c50d6621d452e887710fa28bc6538ddf04961432153c07f00d60f0c38b8c9f00520a3c4d38d251f32080432b80390e461a8c110c6b710ea29744f7887d145e21dc5588929118608844b982a710420b941738fb511be3014165c3210b750a9e49488c3099e142479880af0dce109c6d2894c84430e044f08f2d118108064d08b5d134501fe035807f0cae00e4110411393121acc4da857d0052080443b40ed898a1acc43a8a5d10fe1d1c43e8a2f194e15f431886ef210a314c6ef850d1c4e03b203fc02900fe01a4359887f0e8e376403f828f0052044c03484c50d6621d452e8f1910ee2a4455f89ef054d0af655f837513b50a9e285853905ed01fe089807f137a327c15e41b789662a9a03fc113098a1acc43a8a5d10ee2a4455f887f0e8e27bc43e8a2f078601ac03f82af1fca18bc64f828f0a1a142c6ec81b7048644c20dbc977171634cc933407f97e20f0c64f80790e461a7c35086a30f8a01fc37683950dd60e4c7a28a9b1d8e16ac03881b70e72076416b42218e4e0e247db82a70d1a355c1e5408d8d7621f443a8a2f13de085c130407f80fe02345064113844200a44d2828f059601ac01e86570e4e044a110c029134a01ac1e183891346327c4d0863104420f0c1c489a31252230c4d286b310fa21d451789ef14ba27fc121c425084e02bc12143898cae1c9c39043759f560dd21a0c36d07b209941a043798ec61dec35b887715d62a44026874b1be203140d38b7a86eb3a8c3af8a0106da0f62035c029004e15942b1806b196e0d4e014866b0d6e21d452e84d31e450a462628c1f16ee1adc3a5887710ea21fc56f8a91156229743a38cd317ee1b847528571018a11ac1c18dda84b324f446b898d05c61acc0bdc4c510ee21d44108a5d0b023bd42798e6480d700a40358c9f00d209640bd851f0b960a44333828f05aa3c9c01a8427084a1acc43b887510fe2a444f78747157e376413042d591e2248435b887710fe2ce45488747084e10845fb8f9b0ae21d140158d188523269c4c18371074e1adc17185d510ee21d44408ab10fa627bc52e874f1d8a0d0c1a28db3035a3a4c148417b851e0b2c359887710ea21fc59c8a91156227bc3a38035084e109455f8dd904c22afc4c4898d1c4e2fdc7cd8571005623a40bd8ee484b301ac16a925f04b10d3e30a85931b8d0b5616a834f00520a3c0358c9f00d21acc43a8a5d10fe1d1c6ec82f713de21dc5488abf006a14e21a7c02900d6327c793806885ef44ac45d850b0a1a03cc07a88df0b020b945f142d580d6327c0148069051e0b2e4d1898311f224a446183a705c61aec43a89ef14ba))) (q (q (ReplayFast.packedGroup 6 0x13ce36a8b310dad12368a2848d216d00960128dae89e31a8c35080dd1ee9132e23f831d1faa13f42ad432b86561f2489444b380a205b42c685ab08fe0fd47f1806285f71364208850500a216aa17bc92d0006250216bcab11522131c37086dd09ca09d40ac846f0eba1d0c027877b0fde214c25984cb018a0bec16b82f71041132e000840a89672a4426384e508de201c202860705ae031404a80931042173c29442d7952213942378e8505ae27f224dc0931e6512562668c98892311fc2af444d931e0b8c226448d897a018416844398872255a226c3d5138e25645ef898e887327644e3443792ae25ac4d8899b033a323c02080ef1e55106e6a08d3a880f1bfc5378ef487c736a400183cc87ab0ecc7ab432b9b66480419543cd898a348a09ac2f1026a46a21e5c5c7151d0de616d8378878f07cc20f863b0b790eee7a7893f06c10e8659a83b322ea226a1c4c97f1ea6271a1bcc36b1cce2df2166c51509b60b32085c80f15a61f240854375977226ca1a9ca5d17710d0620d841f13b90bde2c1860685af0b7c30382d58b0a2082169cf651fda0b2e0289094857f063c15742bd8d4e1aa420042af8ad2000c2b740a180060282155cdb9133d0aa64d982a7899a304a151c049008e0a4606e83330a2a40bc092428f933a25644b68f7d0d2e0f5213cc26100f20aa470f868a84c3126c70f869484b3263c4bf836b074e0922128c2ed06323f4c06e828900c509266d389590f921f845eb42258f923cd2110c70d0e1e064a0abc157125e3c8c2668b67084212dc5a4881e84031a8c00185f50386365c6e0807900ea42220ffc5871c3616ac0f281dd1d0611d40314177988e42d20bac17702ea0c9a0ebc1e50b4d055e0088c80822725246b6896e81db078452940e58bfe18043b040e380220034007886c8053077402c40038052009c001407f934e260c4d1905f12c101ae7ea8cca80d337bc062403f828a2da201ec6230d1d000e014803f00d2000c2c3802900fe00fc035851f1a7200f4071898d098a1adc43b887511022a443e989ef14ba1d3c55f82bd07463ed417183a719f23a8c7d5832703f607e44ed80f30f1609646f8407f800601ac01f8029173900fe001807f00d600a40ab803f04a2196422d8a4f22de45c42a48af5027e051c03181d710e100fe08980ed226603941e2803f05a9075e2c681fe82af000c03581d702ae1a7c35087150402116c90e85f482af055c001806b0402196422d881d149e45bc2ae85490d4e051c5e3420183ae0f1410041d78006075c34f86a10d46088432c8d6b13ca01440ff89d48443055c03580031c02080603f835283af055c03580030e463fdc38f40ed82261964076871a807f05140df803f00de179c585415780d6000c089815717e2161c387803f807e15120abc06b0006044c39185870c2a3af42f78f6b1d99044e35086a30a5a0eec3858d5a81db116c527916f22e20eec374824f0be100e6153875c800700a407689a500d601fc00181d710360e8c4db857d00d220fc41889c312722424469851f044225ec100888d111e20444278bf7080608944de803902ae23dc2d285a90c42044a0abc0290d4a055c80942259ffe17e452a4201a05232541004221966e0b6c84341d7938626dc01489a515222ac45ed8bf7166e1b8436e8abd0ada02d4201897b06d217dc4c589bd05da0c740eb81dd03ca44cc8b79197202600e42d240ed8052000c28f80ed0442089416b424783c616b2110c983074e091a0ebc145078a0d820abc58b256d03b6014800301da055c01c81d70052055c11082258d6e21fc3a38dd910ee2a4455f8290844326e411086b710ea2974262893d057a21dc548806b044a0e945ed86b710ee2a44440874f1f5621d452e83a3098a3ed443e8a2f192a276c3bb857d0d6e21dc5488abf10ea29742628be304160b9416d88df21e5089632a87170e463e5c15785a50806326a110c07f00d600a44938c0b028a0f14179858b06ce0d8477d81b902da294a0ebc039005234940eb84871342269c35b887d145e325443f874710ee2ac447c892911861754100c6e10dba3e6c1c1885483af00a44d089a70d6e21f45178c9500fe01ac62f866b0e2e302c6b382f30441055e4d18935119e0a444df40ed8052000c333815701da32b416b41578052000c35988810e9e21fc3a3887514ba27bc43e8a2f194e21dc5588a910cce1ccc0ab824b157e0a8c49889b924ca0e8c7cd840303ae0e947d58cab040218f43b68a03080e489a100c2171e1648a20ebc9b9005201fc03587170e3e1c8434f86a10cc2127c6f2854115ea372c2d581dd1a59055e10089a6811b09ec12d40038052023403480030c4e26f2001c06b00fe023401480690cce055c24389a5098a26dc49c890911a608943e3881b107e216c7da917712d2000c4bd839105da18c46298c951a66085c12488df029a023c1738da121da075c8ea4003936e00a44d284c51f6a01ac03f866702ae121c49c890911a60b6c00188170f86395c124c631071a325447489db0cde17ec5004003890e131461d82db1f6a18c41a08002844b121c03b802900d22a44130824915a620cc7cd8224849300a44d284c51f6a08963188029134a24e448482250f96329c5178d75192a085c3b687ed049109be0f1832f062d08964bd8667067e00a44d289391212234c36d806b044a) (ReplayFast.packedGroup 6 0x24b44d983b322f62a445fb8b351136227c3e48ad30e8e142c72a857109163bb21f4c027006e1564395872507d220c444c8b351d210fa619f8027079a0fa220ec46707ca1d741cf8449095e123c61543e9952230ec7428bf7100e0b6c4108f330a420fa423381b710661f245698b8b0a1604c42df841d100506de7cd85710262122440140378ac606dc2e38481004e1564035855d128e00dc4bf85191965157635882db17fe3a6447285cf0ab912062b180270ab201ac0db83cd0b8e0cfc73686ad0b3225fc4ce82db16ce206c4348481137516662cc897505b629b424089aa8b332cd444d8899113e228440887bd15a6201c3a3874f1e6614846ec8e270ae215cc2328f4907660b6c1d08a630eaa3a2c6e24563804e156403581b7079a171c4b985631cda1ab493d90311351158e16d894d192e157628c80ca836f1664013855900d606dc1e68c2d066a157447a88bf0b9e26743568b228abb31a42e286ad09020c8e16d841f14da0c8a20fce0d13810c8e46589010b9e26ea0dbc599004e156403585630ba623b445b891d12f225c42ae819d096e20cc41a883b0f06203c653874f0b8a120454a89770cde44c462985f7083e1bcc1b483db07620c8c79d81b68ba70b6c0608943098e264c4d6819d171e12dc4198af30f061ef4407810f16be10bc1b48a7118a626aa2b1c94712a6253c4a584c717de1d1c2b185c51c1d173e16d8f888b9b1f1c40d922d21d916fe40388211e660fa4098878d0fda102a2dac3c50786038a2ccc0270b27268c2bbc9910ad30f3461745659b921c7425290db055d158e4a882db1f9915764bc8947171e25c22a2cb8f138114fe2a7802681a7034c037453b995e2894037453995a620441e68bdb24f5137626e8aa28a6f095c8db45359e521b72298c57f1c590226572807501110fce1f989c280e7169c2d281e50826018a038c4df09ba01be037807300e2038a238c4710bd904e609c85468a5f25e44a989bf033a1f92296c6ff14de36e2294d035243d13062668aa88903161c30a83538de2169423f8b40816322944d140a7a26a1c74252871e80d700ec035801500260c441768391098202c42948ecd0c2a161c053917306a5029e00a80a706321b2c1a9c4bf0b4902c601d84c1079a0c441a9872507220bb4477806b0e56028c05883190d822c9c24091188a530bb41c8836511aa0174030827f0ab61f62260c06b06220bb41c884db01aa470c18c81e50d9a3434280403b80d6005400983110e4a009c26b84c1144a400c39f803b1c8d0b264a882a71355094631c800e80d714a403587d90c2a0e4417688ef04a217dc188872b0e4a0d4c845836515aa08dc1d2852d138226ec4b681070ee60b2471a452da42e1bf444c889d1096329c3b98a85201d14a61c882ed11de01ac3ec861506221cac392831903ea1b042cc86ab0986442c240d2171d763e0c44d8ad3101e3c5488e425180d61f641888391157218a406e825103ea1b342d1850688f308344ce41a389fe1404240865c80d70c441a982ed07221ba426088c500d6343413d83170996038636585ac80d701ac0dc827b08f203840b583190b121b2c3608aa10b49038623c80e100c60c6423f86cb034513062a6802686a70bb41c883331f0a0c5c18c802701ae03341a9827b00c6130437984830de91306176839106660c6406b8f85004e03341a98317037209ec39284c100ea096c4f384790b1a018c03b872b08a630e2260c2ed029635cc1e78ad488f301cc038806f00190d4e176839121023f92188c2ed07221bcc37a8a71157218ac0b08fd503ba235214bc59f17350a5601584e482fb18542c38ee8820b21d44f781f310fa28bc2dc869906520c940be857f0b7a238452e87a5178603bc07988df13fa3c5c14a40e381c642ec0069133000624bc35b887506a63c8a071c00d0e7644ca016c1f30dfa287444d8699200d00465f585bc801f37fc6dc400d9e46003c0068011005a00640718ad12175038e007800d002200b400c84b7000624bc6148bb8805b00b4791403781de40c4732402d8022003c0068037062214b477f8515005a20e402483350a5100b6188852d1dfe1454006800f002210842e0847921760ecc0f9802d020a2eb44168845108e1e543e78bb91df220ac74689cb082616ba016c1f308420044007800d104a1f6c016857b0d2e1a642c0857d0afe3bdc07187cb0f9a18343d28a2f0f2a169c2de850f1fb2072414b84c08a5b11e44ec90ba8a531a840524479800624bc18884cd0b8232cc28a8c131dfd105626387d116690c460078011001a21ec01b85c1004e24bc26385291d1a31dc1888927082a225407184790afa392c008800f001a20943ed802d091a18bc5e7883f15222ac4105882109ca40a436e82e5080a1cf407244798022003c006872915d910560078011001a21ec013892f0a523a342e0803718ee131c201841508f212042728061101a35a45438729166a42ea188c5c10e56187c188841508f201846b443118b4a16b434f86d306221bca294c00f0022003443d8027125e131c2e0852910e61cac30f852d05b61a7463387c3080616b40e490790de514b630f80110af615f42d280e3097e40ca294c00f0022003443d8027125e131c2e0838111a215ec2be8a5101c6072444a8c4f08061d3228ec61f17a9142602e824f1d9113ee34f861919fd)) (q (ReplayFast.packedGroup 6 0x24c0db40198032032c4d68aa50a2a07044bc80cb135a000c7f48291137e1cbc11286d903e60cd44b342918a2a032c4d684d703be000c00c8f01007615344f380cf12160fa2065c291038225e428a89971772206c5698ab111362cd44e080cb0e4a4032148c1c112f214544cb829113821ab430e8f730e4a1d8c4df461d803207044bc899712ce167430e89b50d2a07cc28f82db132e24d448288cf1df20ec41d78421099a1c040088c270c5e1db424388848c3b259c16d89970842133433c429183821be44bc82db0e9217144b341df81b2153c28040198a2a0a444df81c112f2077c4b38047059a0b6c00c8fd101b2187436a869f157218ac2d582310de51876392874880330a444df81df038225e430e87c715d6006230ec96703e632ec77c8fe901c31c943154019852226fc0e0897905b6145400c89030a0602d418083031c5607244c4862b1572038200cc515052226fc7bd81c112f2077c16682db09861a8426c87390032187428380b501b20c041b491ee8c3b13642aa8d0d0c3a490c12685d308bd0a460e08979132e0a4400189ad0ec72cdc2b1c88d15a62ee2148c1df12ce07044bc90231381077e28a81df09fe240c28a85c51be61a7c76e90af0b49077e19a85150d4235da0e0c51501b6060414881df0a061aa426c81c10031077e0c08291066614540ef86a31aed077e06d83330a2a41a47b281c103be01bc1fb840d0b26018a148c2f103c642920c0c0db06661454023829118ca158c0c0876301fa0bc42098f6521360c6a3b1c563066614546328181059a03f2112c2251df11d36292852102a20f944fb474b90f22d1a3a4c9c11fd2322c43c8a208e8b1bd41c98a0b1a1a1bc237ac6f50aae35722cbc5150076153478080d923dd15be4d189ad137e24d448288cf05af2a4416b8bda851f2c0c17f41018006009c080869f0d461eec023828f0522145424bc0db12250406001899d004e04040228003004e04044ac8c85174625b20f6c33109ae040428a80db1fda1a8c8c081ed063511e639786d8861b0ecc4bf42f589ae0bd42a4918521890bd626f801500ee125a01dc03b004d08d66f0896c83830cc44e6403b8252000c26b854d007607047bd8fbf0a2a48bc21e82350dee17dc17a89bb08f2270217ad2171d76226444f884b0e8e331c5f3423583823dec01d8fbf1a261b2437585ad046305a414383150735070601d8d130a9a04a40018fc921be3c0409385150d921b3435f80450826070450a815f22860e6c1438283046a0bd20e0c0030a9a437c2088045024e3f2426b86f70b2e2ae42d186ab027a0c7c1869143038208c417acfaf1f22485c10e40df89ae485201dc7450076153426b80030e96145435f87491f7e0ab476a8d7f1e7215bc67782f501be3bbc02e836300a6096a17ac54d00260bd23a4c54d0e911d2e2a684d709fe1d2686f813f0e910c8e09483228e93104c55c907685eb135c001814705ea289479c8d7f0ade33bc38147459a26009a335c9510cd63ec239fc3c501c518ae8388d0d0c563e0201bc03720e11ce6094897912ce26d416d886903e632f42be87c7107e270451085b90e4a312a38fc85d194e1f246a2871e8e572654654896485633dbc4b142038562080a38fc813106a13a42bc80b51fad1c5e4ad897f1cfa0ecc016471592f2256c4a38d1d12e101ee1c0807a8e23196432d80e28e1b2a643d347098b8a162c869470188423d345b346ef9326131c4c846e78d361a5c266899312c630344a746e3899a26ca35ecb6712bd1a563e6879517711a4e1d68984816702cc037468f9a9a251a32bc71d03221c6a23dc0e3055e195c5244353931e0b744bf421f83221c7210ac2150a3104a639585c10c3e04a41a9869f0da61bc4379816d0506018c23f847b19be087c6b443538c3e170439583528253187c2e0872b0de204a482d427984c209e42d34293858a0a4a0d7c581104206bc2dd434f8c2a161c004834f0995189e1978b9a82fb05f4313468d90ce2f3a14bc2971c351a2e4a4895d1a3a2602168c191055d09e613c828105a11a1617782f100dd132e26586f68d07000c2ad41ff862218546de8a71000e05b40ff41d78c56075a340c4e100a515963928564894b1294157467f8d3e1a8c3dd466b984a323a330c3332141194e2c3860d1bed19462e280450395189e2c3861514e21bc40b68063050e12cc77e461ba0ea3b320bec61b0de2290c23f817c83873e9c6b981c30c4b0bd403746138b361412087c99d138212dc26b8cd50f7a263c1bb82dd060202d428284031a4d04362c38d29164e388c17a841100dd0326086810f01220322303c6510ca6038a296c95301de14b22f3c2ed06c917567ae88988ba71a942e7c5ef093e17ca2dfc5ef0bea11dc22f45999b762cd22c9c0d902da14022b1c5150666036c090455d90ba32a2191c9c1133a0c8c244ce0d13510c8e28a8df30a2a267421089c1096e1a7c3508323080610cc3f88a5f14ba35d46a889bb136615346898f010d7a03644f383e9a30e11cc12f43239ef632844d94037804e156401b87250e5601ac191897912fe0fa473e86fa87d3227c3a3904886470fa40138559006e1c9439585930b960f3419188f5117e173c4ce448186ca0d7c0c483ce87d3009c2ac80370e4a1cac1f489a313522cd444f87471c7d0fa601380370ab21c941e683e9118e) (ReplayFast.packedGroup 6 0x136403780fd031a06fa08ecad30f9236e44b18bc51309046e30686151c36043c01281190a2a006406c85f702ce05940ad85070a02104426d806f0a6e48241e492470dbe223444787c915a6329c40c8bb9096e1fe44b141198bee046207ccff901f104663738a0922c21b9c081881b103e2ac465389e1015b0a4c4ad40118d5a00940878e1b0c2a18342fb8047015a372438e862f0cb217842ef84a508560afc0c581850ce600440889161023207041b34119823225c44a5898112be0ddc0f987e30dbd04662108f1310b22efa088c0d90a2a0472008c9b112d6266c21081f3099a0042081c50d16ce03bc4a540ad808e080c0568025021e18542fb84370206491c36f86e703f9040e35680250c2a18342c38fc10cb21c6c24e84a1149e17d4339806f06ae23ea056c6ad1c36161c06c85150da2167c2ce8903059a141c35484d900de01440b08167038e14dc08e82531699009605682ed026a1ab408786191c3618342c38025066232140f186511aee2b842e281190222045418f80490b52057c8d982010c5e196c32c822102ad009605682ef05e201bc17686a9021e386c30a85f7004a037420885030a2a10dc3738214804b02b41788135021e386c30a860d0bee161c01280190666011c08182ed008e035c2ac81ef0236065411987f51af108ce36e888d15621f241198818823705bc054811a83df0bb40a480d706d2059418591e30dbe046c2d4888d01ce100c5698bf70555040e1998e1b01ae1ab414b816521c6046c3648fde804b185408780ad05da0b6430685f7016e01fc0a481ef004a26344ab8d79074e482a012c2c50dba0094446898512921e8c3e484c703e6305c194810309d107be4ae896b074e07bc4a240ad826a02b42c386ad0d56130c3dd810f0c2a17dc21b829b20562d9a14dcc131295085636e81fd911a1f245698b67103105ae4d38f7713050526406881113de223436e8d78827723fc67e806e815b161c09a86ad0d561eec70d86170c2a18342fb85af01ae00641998661191a472c36b82a3042a0da405691e301fa33dc36e818d111a223c39187c9194e18bc0fe413582d6185c7e1829b0b5e043c70d86150bee04d409d83a50872052414ec2a912b104ee21c856705da17dc56a835f027604dc12a85e30bc201bc00683fb094e1b742548c36826b185c0b585af0c2a161c7e1829b0872043c17686191c3617dc593813515aa0d7c0b0865d0276178c27891d700de0f342d186dd0802223420b8c30826b05ac1768b270c2e16bc30a85871f860a6c21c87bb021e386c2fb83a52206112c12a85e3079e063409a806f09ba475c06e829c89bb161c2d18a4a88970e9430b816b0b5e18542c38fc308720bb43dd810f1c3617dc1b2816109e20a761e681491ef90a6e176858704ae0774187915b090107f65df881882d705ac30a860d0bee1cbc57083d5053607f436e919d111a1f2431c8cba82d71854087860d0bee19fc1ea829b02d607f431c919c82d700640b541fd9af221e4661416b8a5a26b20a4cb050dfd043e30c8e1b023e043c0a480270a7e135c92c80dd02d6168c28086a30d8e0c6a0a4c5f70c1a047c0a48b73000607f44de416b8b0e135c0b588ff0539052600186150c1a047c4e389c32292271c0a48a8a821f000c30a860d023e043c22585f70e25112e61089c6821f000c30a860d023e17dc08789bf138226244bc8f93110e2a1c58f410f821e000c30a811f004e270c4e2898b12f618e419cc37716a9043e30a860d023e18642fb903500060ce44c789c712fe3e4c087888c8673000c2258339077d12ae4e3844b8292266c58e8d9287d30ef486643bf931e2b444c043398c72278c44c889d1562329c7c98bbf12e10a762b5806e83fb2714660898a827b04f4037416b89ae11742088528823f05ac08f802682d718342fb816b03fa26f436e8887150e000c56789c483fb2dcc0b5411f823e386c09f8619053905ae0fe86150c1a047c70d813f0c3226fc4e1816b134e0a7626b90350a8e3ce422e85e303820b441b3416b921a000c4e3897d11ae05340b586b710ea21fc54389ef0e8e0efc16d85730ae205d445c416b927a243400189c711ae053435b88810e9e21d44f78a8710ee2bac1d982db189e0efc77c863f07b61d540d381991ce5047e0fe8e1b027e000c30c86150bee161c34484dd004e07040b581bf0a6e095c1d2836902d2059419c89a713863024073829d067210e428b811e867334dc55989c4853b0ce40ec81c703d20a7435b89c3044a25ea14ec87710ea27bc4448c75138d05ae70d813f09ba070430c86150a760fa4037805102d6137c52041fd9c3604fc30c86171f8607f429b85e3053a152426e84df00dd0a7670d813f0c2e3f0c1768d731ac20a7407141fd8b0e07f4829429d8b0e000c14e8617220628da1f4c53b22de116c2a48161028e018c225806e852313f46fe903483830bcc31241058d72032e43e8875020a28bc4f78a5d1fc22eb407a86970d32309c58c82a10ed9006600c89a3132e009c4d684211aa2206c5488bf708121014569889b1066201c19d80ff0196270435681c11646259c4d189ad0842354440d8a9117ee10242028ad31066207c517833b126a241446785711f3612ac40384c71e6614840d780930e7a209c400876d0b7a191c22441c18e4a15ba065c4c71e6614847138b87168e))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c6fc43c192ca0b1459b8381111e224c653874f07be066c0cc83c08547145419982a3092d10de3188994859b02b44cb92171382000c16689ac883b26fc31889b8882f041c4e04399873235cc2a18547093a038a1ccc145144d0c6e17d81e51582140c18c84110d090bee18d82fb063d034626b8a3701a21154308854b0a8e08ac0a342fb8d4e0bec3424235846a0e5e6868397082d08d6110841d157203741cc85050b46104411a441d886e107456282f38b160bca21bc2210a0a10762098b8c882f155c6868ab903ca105c18e86a70d0a10442d544179a1a07942ab8ab909fa105a200c62b05da1004686854d0dd20794265831d082f16ac1a482f288030bb411087d9157218a406e84f123ae184c35543fb8e7625fa1e9c971128e2e8c4ad43c98df21c5a1e0c965058a26543958bbd0c7618f4301860514050efe0b4836286ef09fc1b1432b9792495a194c63d1a950c366a6895682fb07fc0be40c1929e03044cf430b8caa1cfc6e442d5870a2ad215ac3b311550aa62668db50a1508ce17282d482cb025c74b414383920a3a089c49d05a1044628a904080ab01544c18027130a131c089896f16e2050c4c48129131a491c5e58111051d050e4c080551525044e4c080551306044c33b412189d202d419990e3122604840ca816501ce15e45168fc68227050c4c786ad0b821ca459d81128287260402a8983004e261424a8b351312226c4088232822725244c08055130601140138985098e48042108ba30a1e257440d8823190a2bac3c387cf12de044c82180c107a622d2088c57d0392194c4c3405580aa04444c482b500aa2574088898912de050c7b7898e828701544ae896f022226240f982a90e4a263492382c50dc201b44468893016a1f243a7904702860f7c02380e70a2a3f5a154c6ad00aa25745b88111131207cc4c084210552261c2be863119da31541d281ce8553262416289810d5a25bc6d6898d248e222c1d2871d0c5e33c2088c05512ba17040888cb30552260428a8f2512dd044602a895d022225bc1ea898f03e6060419542a980aa25744c0818117462522088c129131a01544ae81f307aa089202ac055066a25244ec898f00060a9c4c2405593020aa40888729131e0f544ec8e7f1292133402a89848223262418580030d5a2614024811086170efc4c442a98b8a31a436c86ad0a2a0aa44c742f38b1201ba178cc7b17710b360ce82cb981e2ee215ac1810d150aae37a82cb1b790aa64ec8948852f226c78783c10ed10a4e28a86d6838b2ee44c040558006009c12981c50a2a052c01d85971ef63c044f3823100aa371a129c1ed004d08d6342831c8467138c26384e911762484094898d1302409c95484c710362b4c55888071066334c37086dd0a4a15cc13a809302e64322114c40b1a7e12e2110c4f503ba035210ac5d90bb618dc31a8f04842710b427242038e4a3592100c0d50d5507de28d81f683fb007c3a640af899e02ba0f7c6f91915077e34c8c26839f04a42b2418593b20aa20b0c0170e11056e0a0904c8297135c0ef40d589b2052a037c0d500dd05060a0806e819f033c03740cd819a01ba0a3c14700dd052e26d806e8147028c037408f811e01ba00ac0150295004e009814a82af31ac5df41498c2a04744e1810f136213348d786ba823b17dc3068615021e009408c81490aee052408e86dd16d904760a4811d16d9052600c852e823b047400c81a4823b22443a3888d17de2b4c408811d12e222fc47a8c5705b62d947428e551b8504d61d7876c824b070459341198022171430a860d0232012428a83350d5a11e208cc025021e185430685f70a5e04444ba89b11326253c25b8f94822313340818ad310662fbc14d40ad8032254a054ce3d129501fe6cc89628023185400880250c1a17dc03f8fe9061a01ec05489e1111e329c11a40a98c2a00442fb860d004a0ecc03fcfe700fe25e42ee896680ff3fbc38b821313c101ee1d989c68023009430a860d0bee161c008807b16e202a403f814924120f24923828f03922e7a03dc07b0153046400886ad0df200940878e1b029a185430685f70b960f8c05686cb01522824088852e815300640548c10815b3f3c00c8047015a258c4ba899f026a264a056c11d004615dc5b680ad1c1a14d44b8895f124a073c20e41238e1a084203dc5870d5a048c35584c30c1a009408c86d7066e006430a80110bee049400b8a51039201ec056c047015a25f44b5899b026b0b6c0f982c5096e1c7c5de40ad8dba223444787bd194e022c056407b934e01ec4b94125a09e0fdc71141238c1a009435681190dae0cdc00c8615021e00442fb858705e6388c201811d8aee2db45fb880d1022297444689e11e9104660088025021e185430685f70b0e04740918119134d048e28c801916da046635686810a32046400c411d8a32006490483c902460ad208cc6f907c61ab436e888d111e224c4088ad3194e1d3c35e927b05260b145fb83811892100c3648e2281530064023811912c625d405489928237346c5de41198dba223456985391b7202d4073812082231c544f08381111a224444988110e8e1d3c1148b6f17de252a07ecb67132502a625b90630ff1004630686151c36043c01286ad0022046428a80d9008e17dc08d8111024a039c36580a9023a223490482b5079102a6054810d09b6) (q (ReplayFast.packedGroup 6 0x33c0688129136605340e589c7066a13cc35085010a0611fc4ce855f0842164c154924912fd034609489c7016a0a7406d806d12fd033e0a681cb0052135c28080b501a2263c367845508ba033c4ac819d06f225fc06e806306620392067c12903da052c067839d17ca018c16781d481a3072c01484d70a02053409480d112b20cd40a584f317ca1a7c351822b05c227c4067800d04ae05148ae836681a300a40e584d70a0202d40a68129138e08bc34f8bb30f022bac7a9897f01ba0c240688eaf1cf243a2117c14d039603fc05a80290252271c1e58d2912fe3b5429d83810a8e0e2422e8aeb044e1f7c2c885ea8397072c28a8249045e25fa124c14d03961454080c331133a25640ce82cb020226ca0e5c2910396092441942918a3209244468ba506460532124c99d15a60dd20e5c99d039603fc5f784790159072e4ce8959008a05344bf83310a8a171c0e5422f92b22674117882f0fba1ee43bf8249033a022c4e38129089509264ac82f9029a081c4888941033a2ecc5c98e9f05fa09241ef83af0762019c3db8b8f058d090622e81c0845f297488042058b0e01620e9c90911a627720bfca2103e64022076c3e71ce903962e381ed008a090201ec14706c900a6001803d0052271c2a68a0d0aa610cc1a4844d0966009c0f281e10d4e16244e2897f12da0b6c4fa918f074a051c7a7403d8006028422d814c8053000c076869f0b16161c014814d004e0f0481a854b009207841678045045e081403c82b3097a00f2014c003138a1ad443a89ef10fa28bc43b8ab1000603b42c389bb0db61a9c2bd88db1222147c17b86dd0dc218042ff836902fe40d44d483d30052263c171837b104203943ae8a0109921e6c720823f03f206d419281d3077219145e7417f95621b6c00180ed0dc20da45f986a700c201742b0817f03ca0a442d640ed81da000c25c84bf004e0f0481a810f03c2016225fc00304b112e6001814d04b103b600180ed138a12e44bf88f7206a26a435b887710fa2a4455887a517e62cbc02c85a512da072420181f304222ad4272869b07a227d2076c003029a03b401344b980060e0425c8027156a271225cc0030a9e03b4529814d039223044e244b3941a10cc76e40eda06a153c07644a783820d9222dc5c5014111362198ab90b5910ce219854d21dd10ce5528003174e05344e286b710ee2a44001854d1352100c1f184e48053000c013825907a625fc4e38ab10dba17dc219858b005110ce01380a100061cb403884330b12051c1cc8af511a910ce59788f71ad22d4443743d38006271c0138b7713890e5e257857084bf161c12f8058860f3b5c1578540844308841cb905884b326744e28c51138108c630a8a7100121bc425984be83771a9c16c8a2a827301c40b68169027211740594177802e163c20b40898b0e0164001808902ee1cbc2a68f0104621bda0bbc58700b243e426b808908aa000c6898177206a14040dd865d0d1105de02a81e103ca05341b9920881130224689858700b243e40bb851500aa115400181bb04be11341b983d303ca077412c425f83b2078412cc063027a1a220ddc58700b243e422d80031afe0c1c48f40898b0e1454022805921f2115422d84d700061cbc36686bf0d9215342d08ecf0d56097c37b8d7f05b206ec275805d0bde079c317808903d209641ea8a1c883f01c40a3854723ee0e62017c89f0e8e226c569881117ee2afc7718e551d0a00bc6e8422783821aaa0a6c99d12da05345d18958829b107c0c0897f12da089c09489c705b614544ce85c1070210cc4dd814d028615ec0f98b7f18fe20fa0a6c2db1282236c48885f7161227840a6814b111a224437187bd15a621343a38f031a2a161471280388287271c0a185a68867107c113818112fe25b409489c7133a161c30686530392228c0f98421094e022a113c41f030225b44ce894111b627041e084b703e610842c38011097216ac2018227086513662088124897325b416281c9114608442f787a30c5e1572254c4d90a0213fc06c89e720e5129e2f788430f7d0dd60138374883f26a407f899d083e127e4ce84798252271c33389a91282236c488802713662ee416b881a8637036c18d444b963627020c4c27d0be1004e0c4801282770bb409d8257140e14da20bc5ef0be6127c22f43c1882e26ec4e089c70782223c6538d05133910761988d76878326ec4e083c1082f26ec083803b0afa26743718c70878315b44e342cd8fd6102a101cef51e7a206a08dc5f90235041e16686310406129c0834203859a041c1e086ad0406107439286d10a2a11e21e0c2cd0c62041c356820309522a5420b895108960a4c19a83c088970b34318899508960b32254c2cd020e18c4356820309522544199829308962652254c0ff059a041c31884a780060b2220bc977166e224444987470e9e0e040ce866d07bd0a8e4d682a70159080e90b84170c5e1ab415187250cae21041578203074a00ec89a806b152a125c31889ab05b619ac2538a2112ca1f0423c44a7854618bc20b82030d5a1c9432b8841055e44d40358a9500760e9424b8631135613343e6879516ce265224bc0ad092e26b2250c0ad135a25e424bc7ab191d12564ba8947191e30945114479886e112e70680b08237046c2b642a3883a0b3421b85c5020e1ab4023863112ca34744a883c112ee) (ReplayFast.packedGroup 6 0x25c208bc12900d61ab4067803d07aa0f340f7889b0f921a8c34f87bb1cfe2062063c1290d5a033c0f780c711362b4c09487c900d601541698117101e1ab406786391e2a072a169c6a30d42145419991051ed21bb416940c782521ab406783b30d5a00f406781ef11360bc4450874f15a61ab406786b1010e031c10783a0818f1e443e487bd018e2b4c3e485810afe088407980d3865a144a063d04309c60c9c07987750eaa061c06380d306050bde1f882f584a61e3a069ca2101a50bc60f7889f0e8e226c3e482e1099a133c46389ad072e09fa0c3c37f030d0b86266897485af383c2e2817c85a3297c4f78c928597088409b41d383ce04da016c1d30c7200b20e9c95f17d225820a1ced9029900c60188142810302040e942bf81023d1a017c031005d0ad6018808106510856040803104290a5e0408031052d07f6018808103f9032e018808101950ace018808105ad0ab604085cc853b02040188e94852300c4040834082170204085417b810205ea057c081015d090e0408242807300c40408038851300c45da428181022d820fbc08103ed0016018800484ff0204776427b806202043af427981020e2a0efc03103bd098604088de84bf00c473d425d806223a2129c0310e81092e0188b98849302040188e10847700c40408e14845f00c439e4221806227f2102c0310102276a0f6c03101021db20f3c08100621da2033c0310102019a0edc0810e85071e0408764809f020402741a381021d8209ec081140104de040875c81f700c46e840d380621cd2052c031010208ea03cc081146901ce35689d9019d01be4ec8946807b009c35686a30d3e00f401d807300f217dc311828b04fe0a2488b80a5062e0c743628edd082201ba052c1070d5a033c3519143014a0d9419c8054814b1ab48a180cf024e02941f48054814b1ab48a180cf0d460d7c1d286e480f301cc01e80270d5a033c35186a10d3e01640e481e504f60a1c03c85a50b821b0c88a91430a060d7c16d80b5074a2b243dc830280f301e4039869f00b20784023828703b609ec14081e500c200f401386ad019e1a8c3508aa5082213e427e80d306ca02cc02a813720b61b040528d8f05ea03ea052c6a101ee029209bc3732285034e013841100e61a7c02c81e103b60794356814703ad01e6039869f00b2076c14081e503c200f401386ad019e1a840698aa521be104405181470a0201545b886bf04c24a5a039c03d004e1ab406786a10d3e40d4039807900b2034c55290df08261044031865d027a04fc28081d900aa2dc435f8279252d01e601e8073004e40d401d86a10bee04dc86f84130822168c0d180630a2a04f409f8079194a0c1a03cc6ad019e01541de8b71024e1a8c34f807904ba071c21c81e9219a2ea450e41378bee00f40398027206a00ec35680cf0d461a847de84ff016a14541568ed51afe151c79c80e308ee11840c880170e0601541ea8c4d2422491c45089d70e9e342a039c027206a1a8403981370a8e437c23b8eaa826f009c81a86a10d3e068c36186c71bea04dc92c8fbd1e0e028c1838d950a8104de35184130b463eea039c0270d3e01640ee80d3154a437c208813d00e5034e350869f206e169201ec0270d461a8434f810f040a00f481a822b05c20c1c22a806301a603740ee8137027a0afc34440d3804e1a84087869f007a40d4170830708aa08ac10280d300c61ab40f381d71d5e04fc16881be807b043c10286ad0d4607840f2827b03b60a1c4fd803d03af0a7c02a41cb93b2252a069c6a30d42097c0f081d9057e14f403180d3016505fe2e08b0900e501be0378fc90d5a1a8c34f848122b634aa0a6c96b1a1e05fa0a5c77d08ea05da082c08100621084082403585c6262a019c5f5093a16fa018c14d11fa13340198031006a052c48485131036207c4038a2f0b7616f42bd857d0c5e240408e81ca83ab020436e86e10a42149413a846902a63d1a0e5d0bf0bd9052e0a5814d800624448188031006a14420a5c8fd099a27b478c414385ca18ca09bc071027a02ca09ac3c506be093c1b0813700c60c3c0a0858d07c2050c001817113ce17b4379862f0c9e1c94383814b029a343423f86ab0d6621dc40384c306c2049c09a8525133d04d635586b310ee2a442618361024e13a409a80b520360c6209ac6b310ee2a44272802310ea29744f7887d145e201c1258f33010225d46998e8505b60e8c39e81351921053609b91ee82970f141b0835f02860c3c0a0858d026e279c2f686f30e4a193c12786f7137a34345c8414384ae093c0a0813708a6018a080cad31aa102164d68129135d020e40284488103021417b89d9122a020404182cb1249020e0a18939020224644968253123a0bdc041893d0702020415a4083828624e404282f7025224d40418dd8810b24941788dd8810720d46538083010a35620a1caf11bb104066ec88330f4622a2072c4110441037e6e381d70c2a169487c8473236634345c640cf81be033c1e089c1029a171408c85870b4a267420188f31945037e06789c109122672067c0cf004e0a7407f849f019f05340e58129138e171c067833509e61a7c35086a3133a108406f897f07020b6c07280290a0202d467285f70285039615489b281bf0cd406d8f651fda07b4068c5030b261242067c14d0202072c067829d0052037a067c0cf053a))) (q (q (ReplayFast.packedGroup 6 0x171400e8073246a206c569883303b22b844be82db061a26340428869137107663948bef137d060603a83c50e0505861779014822702f406182ca821f01cc0894089821e0222091cc9504c104862618b6a82372fe45df895e81a3135c2a691ef027e3d9c12080d08233155c573407f8aaa34342a6824d02ed011e0088de6805b1bfc32583b703cd00760398335052500464c9807f12ea004415b8045190a007401680cf0e5226b403f897500220adc4a78d1d12c5004603f8975003a00b40678729135a1c9408a8963002234744a74011803a00b40678729135a1c9403f8975022a258c16289b1023626ac2c38047133e12dc08c86c9002205848d985ab039207cc091807303e6084409087a10f3e1e9c34d8ab113de1d1c3708aab0649058600e802d019e1c94394807f12ea04544d68963058a26c408d89ab023200443648587008e267c25b80730bda18bc654885d102207cc66686970241046600e802d019e1ca44d6872500fe25d408a8963058a26c408d89ab0b0e267c01285a508063eca08ac0730b8a058419881e3083a0604022811520a2435418f8685050a16a4145840f004a18b2042c58700e6171408c85a70b4a076420881c1040101fe00e802d019e01fc44887470e5226b45f7899280ff007401680cf0e4a2cdc4d8402d805a0894042896300fe26c415b82a4805b0ecc37f802d11350896112894e854b408c4ba429791462f32112c6f9030906060f185c506620a92042c18112ea078c042899f132601fc4d886f9003a231c1e6872f08422d9c73f8b070ca640f456983b51356180414b418180fe19944d8408580e60124022807f136202146428974810b295c4a7407f830201ac34986ff1136203c03f85c503c6371c4d586b1010a06466ba8992830325d4358808505621ac4042863900e6276459f894f11360124016cad3079a03f200ec02d129e00740c2402d80e62c8c4b1801d019e0ecc0f9807f136208944ba8b3b0302170401689ac80ff258c3588085025201fc7b7805500d60f22089cd5506161c6a00ec1130b8232cc00e89ab0afa01cc4c9819112c62c8c63e894e832307cc5d18701129e14541e64113803a26ac2be89ad020e044c4b18ccd1325044e4d6801d135601cc591890f197e264a00ec2d7136201cc00e8b330e3637244d6865903220f1402a83711cee373c4a78b2312c5007608e858700e6044c317864f135a264c21084b7167a3c4c16282c3105e1fc4712801c82271c7408985ec80ff0b8c1de807e85af36b416b42bd857a070219cc4e11af501ee34d8a5f14ba01ea196c807103508fe11f8220865739dc4a54329809e1fba191c4a308550c6e3948a49091a126485b431792ee2a5419542b78a2a0ccc15b4309873e04da0c4c1891b990c1e0e388510c110bee03981cf0e4a04a40c889330cad0bc62aa8d0d0dda44e2160c0d50a090ade06d831b1d3a035207bc0f70165086e20881c0832301cc15780e323fa37220c7c979074e125a0c6c0db065e078c17d4059882601620adc953054e26b209cc58721f216aa08fceb512fd036606c816e8143163c2f940778b12162c06640598c4216b201fcb35019d00f60a2807709ae00f40c6803f03820adc7a783670d3e40d43448ed7031e0284230815b08ee06e402c40a1828a0d847a78455037e04e4031403f807e047c4fd822b049e40d201fc4110b12005c01e818d028a01d438182ed014200fc34440a181423b7201fc01700ea135c81a825b1dae14147d0845120ea24fa01ec14500ea135c01e8053007e40d43448ed70322086c28282b708a21174031825b02d23e8215bc053024a056a10dc4d70822049486f403f807a051426b803f0822070409291c11e9d00fe26b803d00a6051401f8f4f0d4e0bb476e85c5043616ac1458376807f000c067803d028a01dc26b83a503222d64160854d0b8217146c18a05007e402c5648589110e45b459b9142831b05140c8868909ae0c1c178814503221a240c684d7154a4704208811f03820adc0594307828a06445ac868909ae13f4178c0a1058301dc76e82c10b1200fa0e5c63d1dcd04ce03881470a8d045e07d86fe81df00d461140d38c0217fc09b40d189ae0e62043c19b033204cc09b407ba56a143a039c6ad019e00f40438073136201ec2668b8280e71ab40678b35113622645698ab101a601cc0688b37177225c2068c073007a2cdc4ba407380e61454043803d0d461a8406840d38d5a033c59a88991562226c4088073007a3afc4e886e1166e0da41c1838501a625d44cf833323324922069c6ad007a226455886e106d201541e688071136204403980ff0d461494290812708d20d846b983cf02e2034c098878d0f1e1de40ed80c50046139a069c03d079a226417380f301a62082039c0730d5a00f4067894f099a0ecc73f81ca81a33da406d80d12209034e26686ad019e034c40d88991c0a144a069c4cd0d5a033c3518ab1100e1b842928369024e22f41b0889b074a1f2456980d28107201c558856d0dba1b8429285210c0a180c0a983eb091e013c04140c7845e07b2043c0c705c6015403582db0d5a033c0948e7d0df6226c569869b010d031e09486ad007a033c35881ef11362b4c06383cd0f22045c286820f05a603bc4a383b30b020a02169c6b1019e07bc44d8ad3079a1434107889f0e8e006493d8bef01f6) (ReplayFast.packedGroup 6 0x19a477940fd802226bc35b887d0fee26ac4d889b3028203f4258846f1a4d050600889af0d6e22043a7887f0e8e17dc0c3819b074a0f7c15c8141163626b20a0c64f0e4e1c7439086910d3e419414484bc81fb00444d786b710ea297443e8a2f10ee2bac46380fd1e06108434b869b09a216ec17f801b04e60b2a090c01116ee26ba03fc30f03820d841af814104aa24ba00bc01701a900ce00889af006626c435b887715621a9436e86e1166e17dc1b4897502c2077427b85aa806700444d78017135600cc5f089b280a702d406d8bb3129d00ce0238033135a21f45178017032226aa019d0d10e4e25d45ab82a30411005e09082b1006601fc2c78017057e26140aa897500a60aaa090c011135e04844c942bf844e1c2c3a240538e1635ea019c011135e1adc4d8805313620ac403f803305de2612019c6a10b1e005c008825722ae19642e980330e361834399405390ee2ac4158807f0b1e0bbc4c2825722ae014c32c8a4f09f617bc23b80630bee0afc36f89e106d205844ba42ef90ea27bc43b8011135e01fc1d28ea905c625d44fa832705de07744b19069121d0ac64d9807f074a062e565804683132ec44a7407f8b1e00444d7818b130a05544ba82ef03ba01fc4d882b103121adc4d68875165e27bc185cbc512c501fe30a807e856300444d789b103121adc2d5887d08061fdc65189928317163c00b8011135e095c18781bf06d2057c70d82b10296104c16085ab20d625d203fc07f03ba2e3420980088303062c0c04109895a18ec33740eb832e03ac0844309839239aa160cfc3082616ac0ee831505810afe32e816901ba14dc4ba815513090ac63ac8416854b0c24223428988fa11c20d3c7270c3e2f747bc847f20e905ce1d8820482ab0e9c1b5804711021d3c1ed82dd10ee2bac1808155034e3bc43aa8b7b0fa60d0c61981a902e6024c72e41a7834e26b2141cbe3133d08264c281a7802226bc1b583a705c6199c46386b710ee21d44408aeb13de29743a78b7b19f61d541ec81a70412002c16387b3051203f2124c87514ba2c646848298845700fc02d421b911a221c3e48a870dfe369a068c7450a9a03440e0841e8377086c0dd41898bee386c55980dd1ec503462a680d10dd608aa00ec5c70039046684b82a31316341c2ab81191a1a0a0c13e8189049226dc2be82a520ca42e2152d09712f60b7400189af24c218bc26089988493193c7048ec88313343413e81190aae425c1518369000644d4124864f03123b241ff8b4e849326dc1d282a50afa25ec4c582dd000626bc469879104910a9600184cd135d0a8e836906685270f141e180e30caa183c1518a39093a0a4c2f842a38c1e1a7c2f78293869a1bca145c6dd0dc240a413a846f057d05d6440874f10ea27bc1d8817507b5093603b90d484830b6c43b8aeb060222043a7887513de1d545c48bd703460244775423d81ae01dc529421f8882148210cca910d2e349427284e901da10242c0811283b3066c62d41b784ae0c3c6038176835f273c09241a5845e20020a4c091064d045605a90248107008c00f84ec807f020c01f805505f20862080c95f23ea265201fc1a5007e000c15184e3007e000c00884c7020205240d74101834a0454041803f067e000c00884c7117e257c14d82c5066616bc23181d90c0a1b740db81011119076626381d915222ac44038d1709d240a4292857f0b0204dc049822083b31e8440d88311106389c3ab81a2822b138c0d286db022a020a053c72900e6029c10f847a834b00fc394808309c601cc0f885c10c81020e12681a501fe00fc0018011010614cc00f8240810703fc01f80030022131c04188bf05b62cdc159888d103620c4408823c810700fc0018011098e3e941548b370702007c041888d03b2206c418881103a909360d280ff007e000c00888b712e209065dc8e0d0566206a0d2c93709c600fc28c894b03e238340d2423d83aa1e420dbc03f0006004426386dd0a6a2234447888711220fac4088ca70fce1d1c27484e502361494713809308ce041c2e581b6835f31645f7414997de20cc4188811101e14e45588abf0dba020c13a81af0291076626386e118b62234443889110221f9c3a38abf09d213942908525072e00ac5f7809307ca05cc20580050fd21e241cf81e7044a112431b823d1499075677a8abf0cbe15c201fc4e303b2033c01f889915621b7426388070a4211a437082750a4a054c44f87471136203c120802307ca013c3f7840b17de33d440a81d4848300fc44d881116f1089604981510261080659a889b1132227c408874714c615cc0ce82b283b3009c008414d85ca0bd40984149898e2a445588807204e1394370840502b2068c24d822e82872264403889b102213a40a88524810b1d2c6ee405b80b610e402d81d9138e266c1d98149010a25ac00e81428293016c4cd89c7056e050e8ef8e7e810b25f416d820700b6271c1d98085029a050c317858702921a1c32941d980b61704042c4ab137d016e02d81d90006004426692351036207c3fb8a2f14122bac54880850e5201cc368899b12d6343c0018011099a235c59d897d0a2a269c25d81af1a2a14c42998f1b022507662e08085933626fc0018ca10021016e0018011010a269c263899b00e648d440d8ad3152220cc5f789bf0f521ca4591805a810b000c00884cd1336)) (q (ReplayFast.packedGroup 6 0x17d41fa84ff0a2a410476a83be81a3004c00788dd027603444f3855e81a3366c58985ef1f8641d4353858d01460eea009c0d1002604ee24184750be1004e00780d111ba004a068c00f1b36035403984d90a09004e0078d9b01aa01cc2c382271d9210442af8504801f01cc00783590026017e06a8b268027003c1ad80731a52135c1ac8cfd0b1e004c02f811d082d003e03980d10276003c694858f04ae14dc08e8177006645542e99157180e04a4331412192e232a44ad40d984ae01440a5400f80e6055467e83570696163406a813b01a200041d2812102521d140a0910302b2003c37491c6801f01cc0a080cf0dfe2264403889b0f7a33f416c858d067e47bc0b780d9016a01bc180830304e205ec2fa862f001d05ee21e8163899a14820acc18302c614540d0412180e6055467e83570b1a016c0ac85f50be618bc09085f7078a3184067415980e6055467e83570b1a035409d80d100020e9422983f508b2056448380cf00b60cfc28a821b0dba17dc2f7806f0c5e0e1c0074159878a0f0c006415581aa01cc092414f85c20526609894682831c943a2413b81a200040358073074a050435284c301aa14dc1b4838f027618bc09083c5019e1bf444c8ab1100e052485f877c82932c0402d414180e632c2090c7111fd5034601e8003074a440c1e78feb01a22d6401e82ae81a3000c067807309ae34a4068805b206a429c0e183691d0e1b82082cb11036d003e26686fb113e1ec429085250e8e226c3c1800f161a15cc2b8814f1b8a11943c4813681fb0f3493d40f7884a0012078c4ff02221412076c27b07be3e2c1be81d281d301544c540e5819e271206bc44508820b2a057c1c900110276167828c812b0dfc18040919782069c2e183691aa5021e09e880880ef079c6f540538c1a011e2c385ef0bda2fd486e40338b1e415a008c0950291000600083b3031500060008975006626141768010806701dc01989b0802302440008975008e21fc3c28053000225d403b89b1008e21dc5588c1d002226bc463831d03c6021a048c077136200444d7800112ea231c4cf86b710ee21d45488ab114ba40a455e86e10dba26141b4838305da027405a8319063a078c19e80ff079a139423781a30ef20314048850c813b004460189ae812f0bcc2cd88e2810f258c082899280ef00044ba8011135e231c03b8985012e0da450a84630d6e0b8c1d3887710ea22043e989ef0e9e1d441a1834507b60f641328099010d025e4d980970d4e0b64342809d002226bc35b887513de062204ec0e5013a258c0f1862715721bdc2d5840f0d0502760089237135d025e00889af0d7621d44f789b3012e253c137830a812f2f044d688c7033a025c4b181e3063a0d3c05a89ab008e21f443a887f110228bc4f787850e9e33ec3a880eb1f1603a44c981f90522314a04bc011135e0e9c56d4077936600044ba83110e4e26b4008839105da26bc35b887d0f4a025c4a7826f12c60b14184839105da0c7406b80771572132c2d54097802226bc0008975072210044cf86b711021d3c17689b306221c9c4d6833f0db6231c07f819d013a025c13683dd074a2b5484581f518020c6204ec19d01fe00444d786b711021d3c17683db1c320e944b18ad503c6374a04bc6b711021d3c0ce8f8b10fe1d1c3c28877152215e45c784af096a09e40ac84ef1ffa03ac07682cd040901fe39383108067394c023401b8066035200bc6f706d23cba000c121136200444d789b3118e005c2be8001003626b435a86310bfa17ec43e8875194e28bc4f78c5305b62a741f68c9522ee34cc03f809d012e2e2475883b106fe0f4412e867480ff08843cb813703a20dfc460401b82aa261416d807e80030b6c2be8011135e05544c288c700fe26b435a8a9d0c62193400d887710fa12d42578001012e212c6538eb1142e0e341bf82a480ff00444d7906f0505006e2be86b50c62193443b887d096a12bc4258a2f142e175c62989ff07d6111c0d681a4802f04844d88011135e05544c289b3118e26ac07e817b135a1ad443b887d10ea22045758ca713de1d3c0e58017074a0f0c1e28187125e121c16d8b891df21d540fc801b00fe02bc410407f8afe16c4110866f096a04da00dc6b510ea02740788c2304ba16c414c4017936604844d889ab01fa005c16d801b00fe05044cf407f82aa261476687450dd201fa060c6f700ff2c4c1278d0c803700444d78155130a05ec4d686b510fa329c0e58a2f118e18bc32c87110cde19c403f8171026a12d4257827b07c2081416c837f1d6202ec699824a802f26cc00889af02aa261409089b1135605ec4d680fd0d6a21f465381cb145e0da400b862f0e222fe4337867102e212bc16182050f32230469981d0802f05544c2839520ea282c4d9817b03221bb42c38011135e05544c28d9b08c60da44d686b510fa329c0e5887514ba28bc43b8aeb1522231c50385ed046e09541a88355089e114c23980e3011e05c406086ab0986005c124850b133e09842128c3b05be160400d81b5039a07da060c011135e1a8416d8eb11e5e02d407b80c083231c745218a1282f7193c393860f02f503f609080fd132505ee5ee82930e3a41d41ca869f1486357a0a0c011135e1ad443a89ef118e3f740bd40fd8bee26c400889af13661adc43e887f194e1d1c07e836917ba26b425b857907ae) (ReplayFast.packedGroup 6 0x25cc00680550252016c754881b00bd00660068055003204a402d8045007e009c4c88abd0ac6000200cc045004e00040128107006e0064006805500e61ac40258b3b0aee0f3401f805b0e4a033c37d83ad1b7e0944568889b1132375425a820f102221a42038bf705d20bac07b404b8b8a01140138025006e0064006805500961bbc080404b808a009c01b85690031011615b80378bca00da01ec003000100de01b805b001a015401e80030dce10fc0814037804a00a40128129020e01b40674025804a011401b806b190a05f4392803c806f00dc01285e4806f00dc1558725009500de0128083006e016c0018001001a01e402a4083810601cc570804a8107020c0128045190a012e012803d819e00341ea804b0079020e02d8025001a015400180010e5201e61958ca1016d009615b802500f21c9400182d680f3003402a80030002016c01f89910ac62af2012c00d00aa033c03c800d019e161c0128285025200641fc8b1e80f33afc02d406d801a015437d889f0e8e318c054406b80b600fc0068055074e05aa028c0030002133400680550252016c7549018807b003402a82e3144239846ee4029801a01cc0144037801a2ccc32780a68053073c89a82fa801f06e4046400d801e04a402d86b1007a03940148003000207c428a8045099a040c40d8ab1001a321459b8148801b07c428a872900e617043698d55021e003418d8337094a1c6417680510302358421d858b03ba0e3c6d1400f8d6200f40728003000200a4070805b00e6003c0248045190a133414d84210552053a007c6b1007a039400180010052038402d82a7015a32844af800f058a1ac401e80e50052038402d800d056e0c5c909899480531ac401e80e500da01e401f805b00d6000c0068073039e0e9425082fb090e1c9408383cd000200dc014803f00b601ac006895b12ca22cc16d857d10420ab203cc06d0d6200f407289a3000615da036c6b1007a039400183cd0002003403981290e52016c01f8d25054e25345918f310e02264201ec6b1067e003401e805b00760004266801b00d600340949140807b2cd444d88990f922b4c4078ab100be00f459b83b300e601bc024895b0976288201ecb3511362b4c02f82b7008a321401e405f807e009c07e405181ba0bcc0bf403d95a61f241d9810308361a6c6c54029807a131c014403d805200f40908ca905b62d8c4ca403d90ba216c40887bd101e020c5e79177223a1a644bb8d15043100a66928961199a2642007c00d020e056c00785f90591003e0ad8c7310b6046a006c00f00b600fc00688c3004e000419f83cd005225cc16d8b37070201b44468887051e1f243c887e7171606ac292852101260bdc1124029801a009c1e6800f00b600fc01483690dc22234569927a80530034007805b007e009c1e68c13129a0ccc039833905da198418c80b5019a16348b683f707fa00a429c888c805300a4007805b001a009c2ac86dd0bee48842f680630cb2193c21484848053003c02d803f001a230c01380010b960cfc03980cf13a22cd444d889915a62ac440386e1166e0da41c1838512e60bb41e683390a4a14840c2812708d225341b08d73026e0ccc1e78789073e0c640b880cd02620f840798449091e144a00dc2db166a0e842cc8a291136226410781b10f7a201c2928521013205e41f8822f0f1a089404a8130801f0034013806b025237ec09482db001e004e39282d6801f0004067800f0a6222640f7400f879a033c16981ef11361e0c3e48ad3161a3bdc2868b0700f1003600780130c5e003426184d70036035418781bf02be049c014814113ce033c3be8b3f087a14ac44c4029801e003406a84d70052003c00680d5061e016c26b801b037e049c1b484c3007a17dc36f88870fce149201ec00f001a035426b830f0d4a03641604029837e0c3c0af8104801b01cc092800d001e01cc67e858d06ba00a42f983f5007a2374769403d801a01cc67e835d0b1a00a42f983f508a610f4694803d05da049c0788001002618bc2af8141019e149c7ce86fa805300340398cfd06ba004c317800f0bee014446e848313ce016c2af8c61005101460398cfd05da0034208850509fe0574088400d80e6004c00780d119fa0bb400685e106c60144208850509fe05a4088400d80e6003c00980d119fa34a4006811d00be140c28280e301f21d1202fc40d00be018a071c073007a33f400984f90abe114c071411d80e634a4007801301a200f40068cfd05da16348208515023a04cc1278063081a283a099c58d06c617cc52c83f509fd00f601e89fa823b1d1425480f98dda34bc686400d80e6003c00980d1001a05a41b185e9082201cc007801301a233f4071c32305790036039800f0026034400683f50bd22374282400d80e6003c00980d1001a19642158672801b01cc007801301a21634071851501f234a42f9803d19fa0d44931862f019e159c006816f032a2bea006c4f902ce0af40c984a30019038e03981ae81a30704621822680bf1a9c0e083f52441004e009805f03820bb4353800f1b36093c08e89d3141d017e039800f1b36017a01ec255049e00f4757903501c6127479c813306ba24ea009c00f1b3601cc00980d10d4e31bc0e040d199fa051c1b34013801e366c039801301a233f4051836681a30344009800f1b36035435382ed0382)))) (q (q (ReplayFast.packedGroup 6 0x4962d581c9060904861d78172823f22043a781870481047652e89ef048503f62e1824681ef03dc08e8d9d01f90476070858d0bd9046e353858d01fa0d9208ccd33023215fc11741199a6616e42db81fb052103d607a80f3010102ee03781e7010202ec09b411782ae1bf2054c0df015103362e18cd100e503262e1803b0b4e1a943538589016503163f387b88033131c2908f33088a102c0a88328800b01ac2be801901ca00f400280bf899a1e4c3ca809f9772014204ec319063a078c03c40958e4e147404a8bc08133199c035857d0032039401e8005012f012c2638e5918ce06f44198bfb0ae2108421380cc811301bc08b40198032012c0028e1300d5013e043903e808341c437980e320e900ee2c58cf2803b162420885a4803301ac002803b003a00345c388a10e9e227c44c884b100e1f4c44d87c9008a015437c806f0bee021c00c80e9178a01cc0c68049043a3be45c4818706d63f7433d8e63013207e41ec83430ba20104378806d0cce013c163805108da1ecc148849303cd01062be806f01de148402880bf04760a44236849280331be4043857d00aa01bc2fb80190c56012403681870cf62884333804f00e6118c7279075046e1bdc04e8d0c803b00ec02a86f9000a01ac2fb801d0092006484a80e900da0eb40ce8bd31c760dbc44f80410e8e40ea00ec6f9012e00740438bd6803b00ec02a806b01120674037801d08da00342ba40978fba2a1c08c4089833a1be4333806d0c56317407440418cce01bc0208275009d01061d6806f0cce013c5ec82691da100ee0358005007601140208049166e2adc44340418df201ac0c68073001a021c519403b8df21b6c035811109c601bc2fb819d012e0be4006803b070a0224028804100e600c62e18030808318042ff81a30ef201040648ab70efd00ee37c803a812f067403e8c5a807706740438bd2803b0df41bf804e800b0014022801d01ca01ac01d89f91c7500ee00e80868063078c59780970b59007601e8005054e0112002c005009601ac01a82db05ca0b9c024801900aa18042ff8051003a03940378b350076226c0d18ad31e0608ba00ec05100aa01bc01e803b0346035c117811b0039001634d869905b200c402a82db00920314072803d013e20443d18ad309ca142c286803708de395401a82e506420e44002826f178210bc0398c1700bd027e01e869b00d620a441985250a42389c7cd8445006a027c037833f0299031601882db0092031437c80550d3600d408e8cb50ae10476569850b09162044188806d09ca084c3338e550199031644d8118809f013c429860a806301ac03785f90c0217fc01d804f03b6068c405877b05b600ec07f806f05ce00c40628bdb06762a4420c842310623b0a08dc32d1e05003e2f38d73001d02fe71883bd11321c1405f87d31c5e135409b823f068504665c3806a8227066c0cc81d2817f201c3e98edb025602fa088c06b0bf2017a005c57d00164382087c57d0c8a2a0204ec1e10139041e024803d190625c203dc69900f5032e21080ca80bb017478e41058a3e156a00ac51f0029040e28f845e8003151c00041018a86000207ec147000103e62a9800081ef04fc00040f1828a0002077c54d0001038e2a8800081c3117400040df88aa0002038c0710001036626b800081a3131c0a140cf968601ba066c46b0451008e263821e803f007c089402180420a72002c023000902de3598054815b161c06f40a98a820002053c5490001026e02f8ef300a100360068ea0812b003408c408d801a03ba01ac00d006902060068080811300341f94087801a286203ec00d00f902160068c44810700348cd4079801a0cf2039c00d12d101be00688d280db0034398406b801a26da02fc00d1379016e006872c80ab00344e14051801a2662025c00d13490126006897a808b00344aa403f801a1aba016c00d0b9100ae00689c3134a000c07288d30b96199c262803b1d7e03a401f800106260e0c0158463026e2c1c016889b11322044558828b17ed00ae00688d300fa0e0c51b83a50dfe101c44d889f10221d1c5fb802b0ae210b42458086807f000c0728667040100ee1c281d8806f36e4266809b1d261e4c3d88524804f0674920402597722062001c64f0b0e18342f68025087a000c00086b310ee201c0b140258b0e193c30685ed001a266421e8003000213345b3832d003b000c0b1800080330e44200401384b200360068055074e004c3e48db30d62007407280030002133400c8b71186216cc3c840138d620074072800d004e01541b5888d0dc2004c02d401d804e003402a836b074e009400c8b710d622d1c042889b113222841078a290f7a1f4c754874f03d20d0c02d83d9035a0ae401b803b003a0004266828080772d1c44d83a715fe131414040378b8a003402a8335045a00a60e487fc804f00640068055074e00940398027019e047c037889b00922b4c7a48972804f0064012800d16e201cc001849500922c8c4b98725045500960128036803b007400680890075009600e8019001a0154001818f0002004c02d9209248e3aa465087df07dd004e001801300510076094805b004a009c067803f003a006400680551d1201ba01fc027006f006400681d6804f0094094805b0032003402a8003000207c428a832b099a1084028868e804b04a402d803f0032) (q (ReplayFast.packedGroup 6 0x21d443f8ca7145e27bc3c28747004e3f7401487270c3e0044003898301fa385a014c9a11186268c058838d0225009e00582d905c6260c1c88011134645dc4ff89610642078c13781f5004e2532011c6b711021d3c43f874710ea297443b880715be230c1f182331f6a35446dc8e27162a15c429080f30916111406b824b04a60814090867b04d608e43c782bb04ee0db4098401b8afa01b2008c07f0001002609d800e8003002c008800100de03940258049166a0b6c07d40018022008c2c380010036002c39d89a912fe131c35b887715222bac2728403001202ac0e485c3189e020c1b480288023008c2c380010036002c17c8b21005e0394025808700e62cd4263889b1132227c3e488070e8e148450f843d1afa181c5e28010805f006c0118b210002002c39d89a912da131c35b887710fe2a443a384e5080600240e481f3133a29dc2188570802305c444d87c91022226426380d109d201040088068805319f453840018046006c0058001005200bc02480e501d200cc1b9402f8016006c0118001005200bc14f80338b862b72017c3d5159a263a014c5870c1e07fc0568d6301be46cc5c6819f0051000600d80230c1e0004011801b0c1e03c483a853700e200bc0198ad704aa046c8aa4033a0ea0d8c12780290ded00be30780f120ea00bc053824f01c2129a000c0e301be00043be8070805f02a4080802981f2018a011c02f0036002c04c804b0052131c072806b00de021c37f84151136226444f8811100e212c119874709d23ccc01185211f36003404981fd088611142be85d7049608e41024029805e006c30f80870052226c44c87bd0f921f4c03d80e9006a00cc024829f06d630cc5d782ff0602049c07381c9016a0322019c02f00d60394005804b0052226c03d803501d2006c40780cd11421d3c3e48899010e187c02e8667040e078c597800d0af61a9c4108033047a414203dc02f01ca021c005804b00f6012416d808880f7006c017806b01ca00a444d880f019a227c3a3807b143e0112014c02f01ca00340144041898e2a44020407b8c3e1f6407c80e300c6079411e81f4805f00bc39d89ba805f00bc5f086b710ea2974269899c805f002c01789a880671a6c0378045033a28747ee803303f2097c3da406d90ee208443e8a2f10ea01ec10582330245010640384e9044a3cca017c64315d1006e005801300da00bc04a804b03fe0124050833f0082131c00d40a1805e01b430a86f114e205b40ff800b014102a607180a8812b01b401780950c5e2ba400940a187360a1c11840958c2a1bc4538816d0b0e17bc2f6827d1486018a047d21b1875020e30a85ef0bda228c8d98008805f020c02f801300da002c017804a8103389c7718136805f01ac0028e13170e083401a8311005e0122020d071008203e455c4067888a020202ecbc500e500ce1ee903907b500a604386fc802f081c016400b8016005c04a8128802f08d40058033002e36b4014806c806f1f1c31787d3212100a607280e9075a01241b586ff11361ef414f85c30052371a019c0171b5a01b42c386150016039411a804905b628f403985c31b8e16940f084131a1a186a00bc00b01ca0144005800d14b601aa005c017046a002c08380330d6a21d452e805d0d6a21dc5758a7b11021d3c43a8a5d0fa600f40e2836b029e053401b8eb080bb041c01e82dd038900de2668d511d4a20842c08260806708d40058107002e1adc43a8a5d13de00f427180330a3a2f0430f82f10b860092019c8cf1312265c0a1836b0d6e21fc08f87471c49005e31582350016041c01e80370c2a00cc38780170986035412b80a1037e1adc21e81270a5621da019c5870c2a00cc28480d51a1a017201bc00b20de00f403388bf132e265435b84370afa21f443a887f194e28bc52e8747071a389c53382171f3615c401b84b503ed019e07b800a802f161c315906f020e017468680170a1200b4383810c80bb161c30a86f706d241d42098505016a049200bc5870c2a00f46868555049e017453585cf0822040a005c0c102aa054430f8667046a138c00b873b11b626744c7918f06a60dac10385c300761acc758801d011e21dc43e888115d61f4c2988a2f0e9e2dec0a781c91b8e26ec434800b021e07b40338779045e1edc0a581cd1ea1005e060815502a2187c11a80ef01b21bdc1b48d070d6a21dc43e8881028a2bac3e98a2f0e9e26744c7918f06a62dec73182070b86005c0e48dc7028e05044dd8063024e002c0878263068e07b40d48e5a828b055406086b710ee21f443a8aeb145e2a1c4f78a5d14f62d1c4c08f151e06192413f40c182ae05540a882350d6e21dc43a8aeb150e29740ac81450b0e187c37f86fb01822c3c1d2862f06d20e4c83a83950376368c64e85c3052d056635b887514ba2a1c0ac8b87028905665dc899482af05540a8861f01de036437b907508260b6c00b4155846a0fea0a8c01300da36b43158b52829f04b422b414d87523c820a5c19b02c9044e2b98571072e12d4089414985b6041a07bcc830079030637f86fb074a18bc060400181be0004078c0f701e2181a041c1eb0105051e06c816902be05042824145977226720a1c3a7131102ce6dc80e7027602ca0a0c0011c8e040209fc3c5002904ee0938b14826721d45438b35237d04ae216864c825300f402f8ca100a1) (ReplayFast.packedGroup 6 0x201c52e87470045004e00b803d0e76004a00dc017004a1adc43a801b002e00b435b887514ba21dc4038ab100c6002c02786dd0dc217dc1b4801d00fe0354059402380160cfc36e8b1500121b8426681530f1e09d4290846903b5006e01e87370025005e015803d002e1334005804f0036004400180330afa07cc3808018802f00ac001803d0df2199c07f86b710ee2a4400b8afd0566008a00bc02b007a002c001804f0d6e21dc4038ab10dc20da4044813b001f003c00b40318062005a045c09d002d022682a8016810b2c8400b4083849a005a040c18d002d01fe0b0801680fb34d400b407ba0a2005a03bd1d7002d01c6042801680db3f4c00b40699c16005a033cad5002d019606e801680c7036c00b404f85da005a026c1e5002d011e0ee80168087078c00b403b865e005a015c0170e76267400582ed00361ad44b688db0195006e00b832f03c6093400d4025802e0cbc00582ed16ea3d92005c00b0d6e21dc5588c1f0099002e005803d00c6002c01586b510ea27bc52e8025007900ae00b800b007a0cbc35a887715222ac40f1818d049a1b742fb85ab08062af45bc89828037436400b400b8016469c00d83d5151a32b44c4401ba34e00bc1ea86b510ee21d45588a870dba2cfc71d85f70c5e2ad40238d008017002c6db801a802f00ec083804f05b600ac02f806f005200f42668065111a223c3de87c919aa203c3c88ca701163d4c7ee8b8b0af615fc2c080510842042c00b810903da03d43cd81df208e07442d89020802f01440e4805f005217dc30186050b56005c05d84030f3a0f1c256875b008610d200bc1c903a2005c2d34065809e00ec0148b37020d013e01d803d009e018e6418018809f018c01dc02b002600ec014807d00be18e4027405d991e254a015c05d005201f40158003000a01ac08382db007a15f42668f5880bb00ac08380030d6e2ddc01e8033099a0172031cb77020d01762be8dd6809304bc063403f81a61b72015c02b007600a4000c0e5000200140068087233900ae01d802900920394015902300e500ae072802900ba03a4015806b000a17545c3402b807e00aa02ece89005100ee39d8ae3003500ae2e1860d005600740e0402b8b861834593803b01a90006000802a80b700048ef405580024392026c0012391010600080b68073000446b4033800226e2017c00100b500a60008054804f00044ab40218002269a00fc001137d006e00089c6803300044cd4011800225aa005c001131900266dc85731b8a2c52003c60316b500060008007020e00f4005801b0012199c001806b05b615f404b40098036017c000806f000e041c00c801101d20dac1d38009004d004600c8001000e041c01e800b0036012c26382db0022017c037833f003e3d0c05e80090f8e1f7c40d883110b63e6c1cb8021009a0b0c07683d9075e04843c587ff0262013401e83970b96131c0378ef50b2a10940e68449189e03142914009800200f4005801b0096131c003810715222bac2728009189d007e00c801b00be007c3e3883110b60004003810706fa008600d8001007a002c02585cb000e041c26382db00221b6c0378571022612d46a182a1060e19c200fc001000e041c00d801906fa0cfc2e5803d0016012c26382db0022017c03786db15223a1427284e905fa01442048405027a071c18381a3003e1ebc2c081f90ede091403282b5177e20f408c40198002001c083803d0016006c02582db00be01bc035801901d20dac1d38021004f1f7c4188e63029a0f641cb81e705860202010c36b098e1f4c40380a50685006600d8001000e041c01e800b0096017c19f806b0afa0b6c263806b00423d0c05e800500de1dc43c8869d0032213c3f088330f863e6c1cb8c4f0eaa099c0e683af00ce0852010c37d0032160c2c284c705b6004403780211f3631ec7da4021898e008440d88311dc600e2010ca9100823a1417a4019898e0b6c3c8879318ce20a44198a99098e13a40378bef052a006200dc01b00022f0428e816d06d2187c0018007020e00f437c800b020a1adc2318d0710ee21d45488aeb14ba0f8c011808f1ce20b6c43482ff012225946a884250041008e01189a0803700040038107007a009c35b887710fe1d1c43a8a5d0035009e0038001020e1adc013887f0e8e21d452e89ef007a3f740148eb102ea389c5338c8f1d4a01da014c00b0002001c08386b710ee21fc3a3802715d629e443a89ef1fba268c1be8112804f001c0a4800080370b6c54884c703aa2082008c0c306fe3d0a004c403015d001e00380010016012c004800300be38340284009800200f40038009006a01ac2be80be8013001c000803d0016012c2638c13008a0e44176801104de017c03982c5001218542c38135069e1c440e485ed03e610f410890450f4100260038001007a002c02584c7182601141c882ed04de01cc008805f000a1d4c0354007800200f400484c7000e185400d86b310ee201c64d8403217e04e200dc001007a002426380070c2a161c1c882ed026a1c4435b85ed10ee10f482240098016000435a887514ba1be41f1927a800f0024000803d000e1acc43f87471f3621dc5488a6310ea29744f7801b130e354408e8cfa803721dc5488a63098e006a004c007000200f41c882ed01721adc05a887703ea201c00440078002002c4d086b710fa))) (q (q (ReplayFast.packedGroup 4 0x3940078005001a3182007c0070022005c03980e5002628f43178699001d004e01780528023001c07480110012001c07280e9075a0dc42c3860d010a01cc01a8bc503e600dc50e4011800e00240728005001a2842007c68d0df5002e003806e801300a4003c011000e307c01340078022002c0098009000e00f402786b910ee21f443f888115222ac451787850e9e2c345ba808b016a422c02b8067129a26842da8c9505aa006c24381e7007d001e00980090022003c35b887514ba001c01e400f8016005c5ba800b0026004403c8019007a013c045807100ca011c00a800f027e028a00ac03d009e0d7c1b0825b014601d400a40098026000c01e80110d6621d452e800780ba004c01e86b310ee201c43a8a5d10fe1d1c008800705aa405c3c28b0d03b61e3c005833f0011006e008800b009e065c1d880eb07b60da405a808a80330184026806c802f010c2e1803100b22c24032807680271ad409980118056006c01c801300460042009c081002e006c35a887d145e004c01084c7004a007c005804f0076010c00e807b003201a405a803300aa04ac5a54025804a00ae00d8040804b006c2fb801d002200e4011c0cb0031007600d800b009e00ec0218081010616ac03d8021080602d402d8b4a8037006c00986b3019e21dc43a887f1562) (ReplayFast.packedGroup 3 0x29f426380e9006a00540468223000606cc2bf8048801f001c000800f00a1000600080050012001c006804b0bee04442c3801700e6004401682c503e600f42d385a50392100c10887a115222de200bc0010012001c08885870bee0144006804b008616ac201842104050056003800901d200d41b883a72575004e0358fff00a1003e003800501ca021c31c8116801b003c0038011007a00340284011800a00040038073058a0394043863905a2216404d400f800e01440408c7d0089003665080058002001c02f400380120dc41d5812d0689000600380090002000c002803d18e6206c04f4001800e00240008009000e)) (q (ReplayFast.packedGroup 2 0xc01e80730dba223444788110f46329c60c87f908622de2005c0070012004c0024003800e00240218001001a012c007803d098e1b7444688110006013c005803b00f6045403e400b80120014005800700021b74446805102160112001c005000e002400580510002003402586dd111e329c0e58109110e) (ReplayFast.packedGroup 0 0x12001c002800d00960144000800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466245 : (runProg 6 (evenMask 217) (s2466245,get4 s2466245 0) p2466245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h43 h44 h46 h47 h48 h51 h52 h58 h59 h61 h64 h91 h100 h114 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u112 := (R u48 Z2435 48)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466245 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z948 u91 91) u115 115),Z1687,Z2762⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3864,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1095 70),(R u70 Z1950 70),Z2892⟩,⟨⟨Z528,Z3969,Z528,Z528⟩,(R (R Z1292 u28 28) u58 58),(R Z2166 u122 122),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),(R Z4078 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1494 32),(R u57 (R u51 Z2503 51) 57),Z3433⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3722,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z992,(R u51 (R u43 Z1754 43) 51),(R u114 Z2791 114)⟩,⟨⟨(R u65 Z396 65),Z3886,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R u71 Z2002 71),(R u121 Z2937 121)⟩,⟨⟨Z577,Z3987,Z577,Z577⟩,(R u27 Z1336 27),(R (R (R Z2297 u46 46) u47 47) u61 61),(R Z3261 u125 125)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4118,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1531 u96 96),(R u114 Z2583 114),Z3509⟩⟩,⟨⟨⟨Z161,Z3787,Z161,Z161⟩,(R Z1025 u5 5),Z1860,Z2815⟩,⟨⟨Z437,(R Z3916 u100 100),Z437,Z437⟩,(R u32 Z1174 32),(R (R Z2063 u100 100) u112 112),Z3085⟩,⟨⟨Z618,Z4013,Z618,Z618⟩,Z1449,(R Z2323 u125 125),Z3323⟩,⟨⟨(R u65 Z832 65),Z4164,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1553 27),(R u114 Z2684 114),Z3569⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3830,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1056 u69 69),(R Z1901 u69 69),(R Z2855 u115 115)⟩,⟨⟨Z469,Z3941,Z469,Z469⟩,(R u57 Z1226 57),(R Z2112 u107 107),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4037,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1477 u125 125),(R Z2381 u112 112),Z3375⟩,⟨(R u114 Z884 114),Z1640,Z2730,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,Z1704,(R Z2778 u50 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3874,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1102 70),(R u7 Z1962 7),Z2904⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3973,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1297,(R u43 Z2185 43),Z3243⟩,⟨⟨(R u71 Z726 71),Z4086,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,(R u121 (R u114 Z2522 114) 121),Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3737,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z997,(R (R (R Z1796 u100 100) u107 107) u115 115),(R u114 Z2796 114)⟩,⟨⟨(R u65 Z405 65),Z3900,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z2011,(R u121 Z2944 121)⟩,⟨⟨Z583,Z3993,Z583,Z583⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2301 u46 46) u61 61),Z3295⟩,⟨⟨(R u1 Z798 1),Z4122,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1536 32),(R (R u114 Z2591 114) u122 122),Z3515⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3801,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1034,(R Z1875 u5 5),(R u51 Z2823 51)⟩,⟨⟨Z446,Z3922,Z446,Z446⟩,Z1190,(R u57 Z2072 57),Z3095⟩,⟨⟨(R Z627 u69 69),Z4018,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1454 u61 61),(R Z2328 u125 125),Z3333⟩,⟨Z845,(R (R Z1582 u91 91) u96 96),(R (R Z2698 u100 100) u115 115),Z3575⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3835,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1067 6),(R u6 Z1915 6),Z2862⟩,⟨⟨(R u27 Z477 27),Z3945,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1234 57),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3198⟩,⟨⟨(R u70 Z676 70),Z4045,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,(R (R Z2430 u107 107) u112 112),Z3382⟩,⟨Z898,(R u1 Z1650 1),Z2742,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z973 u28 28) u52 52),(R u114 Z1727 114),Z2782⟩,⟨⟨(R u1 Z370 1),Z3878,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1113 7),(R u7 Z1977 7),Z2909⟩,⟨⟨Z562,Z3977,Z562,Z562⟩,Z1306,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3247⟩,⟨⟨(R u71 Z732 71),(R Z4102 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,(R u114 Z2568 114),Z3477⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1001,Z1812,(R u51 Z2807 51)⟩,⟨⟨(R u65 Z412 65),Z3904,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1153 71),(R u48 Z2022 48),Z3052⟩,⟨⟨(R Z601 u5 5),Z4005,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1416,Z2306,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u1 Z808 1),Z4138,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 (R u27 Z1540 27) 32),(R u51 Z2607 51),Z3530⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3816,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1041,Z1883,Z2835⟩,⟨⟨Z453,Z3932,Z453,Z453⟩,(R Z1210 u96 96),(R u57 (R u43 Z2080 43) 57),(R Z3099 u122 122)⟩,⟨⟨(R u6 Z638 6),Z4027,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1459,Z2363,Z3341⟩,⟨(R Z868 u50 50),(R u32 Z1589 32),Z2710,Z3589⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3841,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1074 6),(R u70 Z1935 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u27 Z486 27),Z3951,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u121 Z1252 121),Z2145,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z686,(R Z4051 u100 100),Z686,Z686⟩,(R u32 Z1485 32),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3388⟩,⟨(R u51 Z905 51),(R u1 Z1659 1),(R Z2750 u125 125),Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3716,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z984,(R u43 Z1748 43),(R u114 Z2786 114)⟩,⟨⟨(R u1 Z379 1),Z3882,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1122 7),(R u71 Z1993 71),(R u57 Z2927 57)⟩,⟨⟨Z571,Z3981,Z571,Z571⟩,(R Z1318 u122 122),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3257⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z4110 u100 100),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1526,(R u114 Z2574 114),Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1008,(R (R Z1824 u44 44) u52 52),(R u51 Z2811 51)⟩,⟨⟨Z425,Z3908,Z425,Z425⟩,Z1163,Z2034,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z610,Z4009,Z610,Z610⟩,(R (R Z1423 u91 91) u96 96),Z2313,Z3319⟩,⟨⟨(R u65 Z824 65),Z4160,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1545 27),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3563⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3826,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1051 u69 69),Z1890,Z2846⟩,⟨⟨Z460,Z3936,Z460,Z460⟩,Z1216,(R u121 Z2098 121),(R Z3104 u122 122)⟩,⟨⟨(R u6 Z650 6),Z4031,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1466,(R Z2376 u112 112),Z3355⟩,⟨(R u114 Z875 114),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2724 u61 61),Z3602⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3860,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),(R u70 Z1944 70),Z2886⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3957,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1269,Z2154,Z3211⟩,⟨⟨(R u7 Z697 7),Z4059,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3415⟩,⟨(R u51 (R u27 Z913 27) 51),(R u65 Z1676 65),Z2755,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3666,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z949 u91 91) u115 115),Z1693,Z2767⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3866,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1097 70),(R u70 Z1951 70),Z2896⟩,⟨⟨Z529,Z3970,Z529,Z529⟩,(R (R Z1293 u28 28) u58 58),(R Z2167 u122 122),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4079,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1496 32),(R u57 Z2505 57),Z3434⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3724,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z993,(R u43 Z1757 43),(R u114 Z2792 114)⟩,⟨⟨(R u65 Z399 65),Z3896,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u71 Z2003 71),(R u121 Z2938 121)⟩,⟨⟨Z578,Z3988,Z578,Z578⟩,(R u27 Z1339 27),(R (R Z2298 u46 46) u47 47),(R Z3263 u125 125)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4119,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1533 u96 96),(R u114 Z2586 114),Z3510⟩⟩,⟨⟨⟨Z162,Z3789,Z162,Z162⟩,(R Z1027 u5 5),Z1866,(R u51 Z2817 51)⟩,⟨⟨Z440,Z3917,Z440,Z440⟩,(R u32 Z1178 32),Z2064,Z3086⟩,⟨⟨Z619,Z4014,Z619,Z619⟩,(R Z1450 u61 61),(R Z2325 u125 125),Z3327⟩,⟨⟨(R u65 Z835 65),Z4165,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1575,(R u114 Z2686 114),Z3570⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3831,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1057,Z1905,(R Z2857 u115 115)⟩,⟨⟨Z471,Z3942,Z471,Z471⟩,(R u57 (R u27 Z1229 27) 57),Z2117,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4039,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),Z2422,Z3376⟩,⟨(R u114 Z886 114),(R u1 Z1644 1),Z2736,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,(R Z1716 u50 50),(R Z2779 u50 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3875,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1103 70),(R u7 Z1965 7),Z2906⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3974,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1300,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3244⟩,⟨⟨(R u71 Z727 71),Z4087,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1506,(R u121 (R u114 Z2523 114) 121),Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3739,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z998,(R (R (R Z1797 u100 100) u107 107) u115 115),(R u114 Z2797 114)⟩,⟨⟨(R u65 Z408 65),Z3901,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1148 71),(R u48 Z2016 48),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z590,Z3994,Z590,Z590⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2302 u47 47) u61 61),Z3301⟩,⟨⟨(R u1 Z802 1),Z4135,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1537 32),(R (R u114 Z2592 114) u122 122),Z3517⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3803,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1035,Z1879,(R u51 Z2824 51)⟩,⟨⟨Z448,Z3929,Z448,Z448⟩,Z1193,(R u57 Z2074 57),Z3096⟩,⟨⟨(R Z628 u69 69),(R Z4020 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1455,Z2360,Z3335⟩,⟨Z847,(R (R Z1583 u91 91) u96 96),Z2700,Z3577⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3837,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1069 6),(R u6 Z1918 6),Z2863⟩,⟨⟨(R u27 Z480 27),Z3946,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1235 57),(R (R Z2141 u44 44) u58 58),Z3199⟩,⟨⟨(R u70 Z677 70),Z4046,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1482 32),(R (R Z2431 u107 107) u112 112),Z3384⟩,⟨(R u27 Z900 27),(R u1 Z1653 1),Z2745,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z975 u28 28) u52 52),(R u114 Z1736 114),Z2783⟩,⟨⟨(R u1 Z373 1),Z3879,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1116 7),(R Z1979 u47 47),Z2910⟩,⟨⟨Z563,Z3978,Z563,Z563⟩,Z1307,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3254⟩,⟨⟨Z735,(R Z4104 u100 100),Z735,Z735⟩,Z1516,(R u114 Z2570 114),Z3479⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1002,(R (R Z1820 u44 44) u52 52),Z2808⟩,⟨⟨Z417,Z3905,Z417,Z417⟩,(R u71 Z1155 71),Z2023,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z602 u5 5),Z4006,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1417,Z2307,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u1 Z811 1),Z4139,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 (R u27 Z1541 27) 32),(R u51 Z2610 51),Z3545⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3817,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1043,Z1884,Z2836⟩,⟨⟨Z454,Z3933,Z454,Z454⟩,(R Z1213 u96 96),(R u57 Z2081 57),(R Z3100 u122 122)⟩,⟨⟨(R u6 Z641 6),Z4028,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1460,Z2365,Z3351⟩,⟨(R Z871 u50 50),(R u32 Z1590 32),Z2713,Z3591⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3854,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1076 6),(R u70 Z1938 70),(R Z2882 u52 52)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3952,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u121 Z1260 121),Z2148,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4052,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1486,(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3390⟩,⟨(R u51 (R u27 Z907 27) 51),(R u65 Z1670 65),(R Z2751 u125 125),Z3653⟩⟩⟩,⟨⟨⟨⟨Z35,Z3718,Z35,Z35⟩,Z986,(R u51 Z1749 51),Z2787⟩,⟨⟨(R u1 Z382 1),Z3883,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1124 7),(R u71 Z1994 71),(R u57 Z2928 57)⟩,⟨⟨Z574,Z3982,Z574,Z574⟩,(R Z1319 u122 122),(R (R Z2272 u107 107) u112 112),(R Z3258 u125 125)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R Z4111 u100 100),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1528 u96 96),(R u114 Z2577 114),Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3764,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1013,(R (R Z1825 u44 44) u52 52),(R u51 Z2812 51)⟩,⟨⟨Z427,Z3911,Z427,Z427⟩,(R u32 Z1165 32),Z2040,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z612,Z4010,Z612,Z612⟩,(R (R Z1424 u91 91) u96 96),Z2315,Z3320⟩,⟨⟨(R u65 Z826 65),Z4161,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1546 27),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3564⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3827,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1053 u69 69),Z1892,Z2847⟩,⟨⟨Z463,Z3937,Z463,Z463⟩,(R u57 (R u27 Z1220 27) 57),(R u121 Z2100 121),Z3158⟩,⟨⟨(R u70 Z661 70),Z4032,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,(R Z2377 u112 112),Z3357⟩,⟨(R u114 Z878 114),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2725 u61 61),Z3613⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3861,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1089 70),(R u70 Z1946 70),Z2887⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3958,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1275,Z2158,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4060,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1491,Z2488,Z3417⟩,⟨(R u51 (R u27 Z916 27) 51),(R u65 Z1681 65),Z2756,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z950 u91 91) u115 115),Z1695,Z2768⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3868,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1099 70),Z1952,Z2902⟩,⟨⟨Z532,Z3971,Z532,Z532⟩,(R (R Z1295 u28 28) u58 58),(R Z2168 u122 122),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨(R u71 Z721 71),Z4081,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1497 32),(R u57 Z2506 57),Z3437⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3733,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z995,(R u51 (R u43 Z1760 43) 51),Z2793⟩,⟨⟨(R u65 Z402 65),Z3897,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1142 71),(R u71 Z2004 71),(R u121 Z2942 121)⟩,⟨⟨Z579,(R Z3991 u100 100),Z579,Z579⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3291⟩,⟨⟨Z792,Z4120,Z792,Z792⟩,Z1534,(R (R u114 Z2588 114) u122 122),Z3512⟩⟩,⟨⟨⟨Z163,Z3791,Z163,Z163⟩,(R Z1028 u5 5),Z1869,(R u51 Z2818 51)⟩,⟨⟨Z442,Z3918,Z442,Z442⟩,(R u32 Z1181 32),(R u57 (R u43 Z2067 43) 57),Z3087⟩,⟨⟨Z622,Z4015,Z622,Z622⟩,(R Z1451 u61 61),(R Z2326 u125 125),Z3328⟩,⟨⟨(R u65 Z837 65),Z4166,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1576,(R u114 Z2688 114),Z3572⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3832,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1060 6),(R u6 Z1909 6),(R Z2858 u115 115)⟩,⟨⟨Z472,Z3943,Z472,Z472⟩,(R u57 (R u27 Z1231 27) 57),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u70 Z673 70),Z4043,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),Z2424,Z3378⟩,⟨(R u114 Z889 114),(R u1 Z1647 1),Z2738,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,Z1724,(R u114 Z2780 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3876,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1105,(R u7 Z1968 7),Z2907⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3975,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1301,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3245⟩,⟨⟨(R u71 Z729 71),Z4088,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,(R u121 Z2531 121),Z3445⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,Z999,Z1800,Z2803⟩,⟨⟨(R u65 Z409 65),Z3902,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1150 71),Z2017,(R u121 Z3026 121)⟩,⟨⟨Z596,Z3997,Z596,Z596⟩,(R (R u27 Z1348 27) u59 59),Z2303,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u1 Z804 1),Z4136,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1538 32),(R (R u114 Z2593 114) u122 122),Z3522⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3805,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1037,Z1880,Z2830⟩,⟨⟨Z450,Z3930,Z450,Z450⟩,Z1196,(R u57 (R u43 Z2076 43) 57),Z3097⟩,⟨⟨Z633,Z4021,Z633,Z633⟩,Z1456,Z2361,Z3337⟩,⟨Z850,(R Z1584 u96 96),Z2704,Z3578⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3839,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1071 6),(R u6 Z1921 6),Z2869⟩,⟨⟨(R u43 Z481 43),Z3947,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u121 Z1249 121),(R (R Z2142 u46 46) u58 58),Z3200⟩,⟨⟨(R u70 Z679 70),Z4047,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1483 32),(R Z2432 u112 112),Z3385⟩,⟨(R u51 Z902 51),(R u1 Z1655 1),(R Z2747 u125 125),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z976 u28 28) u52 52),(R Z1741 u100 100),(R u114 Z2784 114)⟩,⟨⟨(R u1 Z376 1),Z3880,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1118 7),(R u71 Z1988 71),Z2911⟩,⟨⟨Z568,Z3979,Z568,Z568⟩,Z1312,Z2265,Z3255⟩,⟨⟨Z739,(R Z4108 u100 100),Z739,Z739⟩,Z1517,(R u114 Z2571 114),Z3483⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3761,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1003,(R Z1822 u52 52),Z2809⟩,⟨⟨Z421,Z3906,Z421,Z421⟩,(R u71 Z1156 71),(R u48 Z2025 48),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z607,Z4007,Z607,Z607⟩,Z1421,Z2309,Z3317⟩,⟨⟨Z814,Z4158,Z814,Z814⟩,(R u32 Z1543 32),(R u51 Z2613 51),Z3546⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3821,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1045,Z1886,Z2840⟩,⟨⟨Z457,Z3934,Z457,Z457⟩,(R Z1214 u96 96),(R u57 Z2083 57),(R Z3101 u122 122)⟩,⟨⟨(R u6 Z644 6),Z4029,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1462,Z2372,Z3352⟩,⟨Z872,(R u32 Z1595 32),(R Z2721 u61 61),Z3593⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3858,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1077 6),(R u70 Z1940 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),(R Z3955 u100 100),(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u121 Z1261 121),Z2150,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4054,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3412⟩,⟨(R u27 Z909 27),(R u65 Z1673 65),(R Z2752 u125 125),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3719,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z987,(R u43 Z1751 43),Z2788⟩,⟨⟨(R u1 Z383 1),Z3884,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),(R u71 Z1999 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z575,Z3983,Z575,Z575⟩,(R Z1320 u122 122),(R (R (R Z2274 u100 100) u107 107) u112 112),(R Z3259 u125 125)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),(R Z4112 u100 100),(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1529 u96 96),(R u114 Z2579 114),Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1015,Z1852,(R u51 Z2813 51)⟩,⟨⟨Z431,Z3912,Z431,Z431⟩,(R u32 Z1168 32),(R (R Z2059 u100 100) u112 112),Z3083⟩,⟨⟨Z613,Z4011,Z613,Z613⟩,(R (R Z1426 u91 91) u96 96),Z2317,Z3321⟩,⟨⟨(R u65 Z828 65),Z4162,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1547 27),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3566⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3828,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1054 u69 69),Z1895,(R Z2853 u115 115)⟩,⟨⟨Z466,Z3938,Z466,Z466⟩,(R u57 Z1223 57),(R u121 Z2107 121),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4034,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1471,(R Z2378 u112 112),Z3372⟩,⟨(R u114 Z880 114),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2726 u61 61),Z3614⟩⟩,⟨⟨⟨Z315,Z3862,Z315,Z315⟩,(R u70 Z1091 70),(R u70 Z1947 70),Z2890⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3961,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1286,Z2161,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4061,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1492 32),(R u57 (R u51 Z2499 51) 57),Z3420⟩,⟨Z925,(R u65 Z1684 65),Z2757,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R u65 Z21 65),(R u65 Z21 65)⟩,Z951,Z1698,(R Z2776 u50 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3873,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1100 70),Z1958,Z2903⟩,⟨⟨Z538,Z3972,Z538,Z538⟩,Z1296,(R Z2169 u122 122),Z3242⟩,⟨⟨(R u71 Z723 71),Z4085,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,(R u121 (R u114 Z2519 114) 121),Z3439⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3735,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z996,(R u51 (R u43 Z1763 43) 51),Z2794⟩,⟨⟨(R u65 Z403 65),Z3898,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1144 71),Z2005,(R u121 Z2943 121)⟩,⟨⟨Z580,(R Z3992 u100 100),Z580,Z580⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3292⟩,⟨⟨(R u1 Z795 1),Z4121,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 (R u27 Z1535 27) 32),(R (R u114 Z2589 114) u122 122),Z3514⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3792,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1032,(R Z1874 u5 5),(R u51 Z2819 51)⟩,⟨⟨Z443,Z3921,Z443,Z443⟩,Z1186,(R u57 Z2070 57),Z3088⟩,⟨⟨Z625,Z4016,Z625,Z625⟩,(R Z1453 u61 61),(R Z2327 u125 125),Z3331⟩,⟨⟨Z840,Z4167,Z840,Z840⟩,(R (R Z1581 u91 91) u96 96),Z2691,Z3574⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3833,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1063 6),(R u6 Z1912 6),Z2859⟩,⟨⟨Z474,Z3944,Z474,Z474⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z2139 u44 44) u46 46),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4044,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),(R (R Z2429 u107 107) u112 112),Z3380⟩,⟨Z892,(R u1 Z1649 1),Z2739,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z972 u28 28),(R u114 Z1725 114),Z2781⟩,⟨⟨Z368,Z3877,Z368,Z368⟩,Z1110,(R u7 Z1971 7),Z2908⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3976,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1303,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3246⟩,⟨⟨(R u71 Z730 71),Z4089,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,(R u121 Z2532 121),Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1000,Z1803,Z2806⟩,⟨⟨(R u65 Z411 65),Z3903,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1152 71),(R u48 Z2019 48),(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨⟨Z599,Z3998,Z599,Z599⟩,Z1415,Z2304,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u1 Z806 1),Z4137,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 (R u27 Z1539 27) 32),(R u51 Z2606 51),Z3524⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3806,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1039,Z1881,Z2834⟩,⟨⟨Z451,Z3931,Z451,Z451⟩,Z1202,(R u57 (R u43 Z2078 43) 57),Z3098⟩,⟨⟨(R u6 Z635 6),Z4023,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,Z2362,Z3339⟩,⟨Z856,(R (R Z1585 u91 91) u96 96),Z2706,Z3579⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3840,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1073 6),(R u6 Z1924 6),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3948,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u121 Z1251 121),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3204⟩,⟨⟨Z682,Z4049,Z682,Z682⟩,(R u32 Z1484 32),(R (R Z2433 u107 107) u112 112),Z3386⟩,⟨(R u27 Z903 27),(R u1 Z1656 1),(R Z2748 u125 125),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3715,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z977 u28 28) u52 52),Z1746,(R u114 Z2785 114)⟩,⟨⟨(R u1 Z377 1),Z3881,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1120 7),(R u71 Z1991 71),(R u57 Z2926 57)⟩,⟨⟨Z569,Z3980,Z569,Z569⟩,(R Z1317 u122 122),(R (R (R Z2270 u100 100) u107 107) u112 112),Z3256⟩,⟨⟨(R u32 Z745 32),(R Z4109 u100 100),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1525,(R u114 Z2573 114),Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1004,(R (R Z1823 u44 44) u52 52),Z2810⟩,⟨⟨Z424,Z3907,Z424,Z424⟩,Z1158,(R u48 Z2028 48),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z609,Z4008,Z609,Z609⟩,(R (R Z1422 u91 91) u96 96),Z2311,Z3318⟩,⟨⟨(R u65 Z821 65),Z4159,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1544 32),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3550⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3823,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1048,Z1889,Z2841⟩,⟨⟨Z459,Z3935,Z459,Z459⟩,(R Z1215 u96 96),(R u121 Z2096 121),(R Z3102 u122 122)⟩,⟨⟨(R u6 Z647 6),Z4030,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1465,Z2374,Z3353⟩,⟨Z873,(R u32 Z1601 32),(R Z2722 u61 61),Z3596⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3859,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1079,(R u70 Z1941 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z501,(R Z3956 u100 100),Z501,Z501⟩,(R Z1263 u91 91),Z2152,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4058,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1488,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3413⟩,⟨(R u51 Z911 51),(R u65 Z1675 65),Z2753,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3721,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z988,(R u51 Z1752 51),(R u114 Z2790 114)⟩,⟨⟨(R u1 Z385 1),Z3885,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1129 7),(R u71 Z2000 71),(R u121 Z2936 121)⟩,⟨⟨Z576,Z3984,Z576,Z576⟩,(R Z1321 u122 122),Z2276,(R Z3260 u125 125)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4114,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1530 u96 96),(R u114 Z2580 114),Z3508⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,Z1022,Z1857,Z2814⟩,⟨⟨Z434,(R Z3915 u100 100),Z434,Z434⟩,(R u32 Z1172 32),(R (R Z2062 u100 100) u112 112),Z3084⟩,⟨⟨Z616,Z4012,Z616,Z616⟩,Z1428,Z2320,Z3322⟩,⟨⟨(R u65 Z830 65),Z4163,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1552 27),(R (R u51 Z2620 51) u59 59),Z3568⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3829,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1055 u69 69),(R Z1900 u69 69),(R Z2854 u115 115)⟩,⟨⟨Z468,Z3940,Z468,Z468⟩,(R u57 Z1225 57),(R u121 Z2109 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z667 70),(R Z4036 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),(R Z2379 u112 112),Z3373⟩,⟨Z882,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2729,Z3615⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3863,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1093 70),(R u70 Z1949 70),Z2891⟩,⟨⟨Z527,Z3962,Z527,Z527⟩,(R (R Z1291 u28 28) u58 58),(R Z2164 u122 122),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4062,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1493 32),(R u57 (R u51 Z2502 51) 57),Z3432⟩,⟨(R Z947 u115 115),(R u65 Z1685 65),Z2761,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466245 ok2466245)
