import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2477974 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304359002361) (lf 286725) (lf 286725)) (node (lf 4228259887) (lf 14630838362) (lf 4228259887) (lf 4228259887)) (lf 128107668906183) (lf 13208364209916567142438)) (node (node (lf 1712273) (lf 3277083) (lf 1712273) (lf 1712273)) (node (lf 66524816023605) (lf 126455917625396) (lf 66524816023605) (lf 66524816023605)) (lf 14027448519) (lf 1630363545428901930)) (node (node (lf 6509830173) (lf 3539273) (lf 6509830173) (lf 6509830173)) (node (lf 7084401006900703232156) (lf 128657491050586) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 5973385289) (lf 132507192058031)) (node (node (lf 57728185999399) (lf 3506553) (lf 57728185999399) (lf 57728185999399)) (lf 1597507) (lf 69825498701915) (lf 140754200363192))) (node (node (node (lf 565253) (lf 141303956250849) (lf 565253) (lf 565253)) (node (lf 16040452263) (lf 12483436602) (lf 16040452263) (lf 16040452263)) (lf 12175256455500821782594) (lf 66528037642343)) (node (node (lf 466977) (lf 3457321) (lf 466977) (lf 466977)) (node (lf 136901614280873) (lf 16644489336) (lf 136901614280873) (lf 136901614280873)) (lf 62128917192781) (lf 62129722662957)) (node (node (lf 11476967587) (lf 3539287) (lf 11476967587) (lf 11476967587)) (node (lf 106115691372703) (lf 138553766936676) (lf 106115691372703) (lf 106115691372703)) (lf 52232909840411) (lf 62129856946225)) (node (node (lf 128105521160357) (lf 3506559) (lf 128105521160357) (lf 128105521160357)) (lf 125907571876035) (lf 1144037465621381278) (lf 8658067565))) (node (node (node (lf 630789) (lf 3285391) (lf 630789) (lf 630789)) (node (lf 132504104607919) (lf 15704662122) (lf 132504104607919) (lf 132504104607919)) (lf 6241755211) (lf 132506789404901)) (node (node (lf 102815008776339) (lf 3440955) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548349) (lf 116561118134336) (lf 1548349) (lf 1548349)) (lf 8855446076609906933904) (lf 139104396091597)) (node (node (lf 125906229436579) (lf 3359079) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862583841) (lf 139654889193596) (lf 70922862583841) (lf 70922862583841)) (lf 53332555816989) (lf 141303419363505)) (node (node (lf 10994736881380318609451) (lf 12885991488) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 56629748359235) (lf 123710025179297) (lf 1720445434923434046))) (node (node (node (lf 1695889) (lf 3211535) (lf 1695889) (lf 1695889)) (node (lf 103915996881045) (lf 123156577386536) (lf 103915996881045) (lf 103915996881045)) (lf 15906480325) (lf 136905372803273)) (node (node (lf 10805813397) (lf 3547567) (lf 10805813397) (lf 10805813397)) (node (lf 106115557187765) (lf 131954818023496) (lf 106115557187765) (lf 106115557187765)) (lf 188022797303878) (lf 62129856897071)) (node (node (lf 96218610196643) (lf 3375473) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744825) (lf 139103053766869) (lf 991285)) (node (node (lf 4094009381) (lf 16107217008) (lf 4094009381) (lf 4094009381)) (lf 1035941177349128326) (lf 6778560549) (lf 70927023808625)))) (node (node (node (node (lf 1597573) (lf 141304358969585) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 15704580202) (lf 4228243495) (lf 4228243495)) (lf 119310502109321) (lf 128108608413863)) (node (node (lf 5704687637) (lf 3522851) (lf 5704687637) (lf 5704687637)) (node (lf 4362543145) (lf 138550545711156) (lf 4362543145) (lf 4362543145)) (lf 14966972619) (lf 1941613)) (node (node (lf 106113677910173) (lf 3490127) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298010295745849426076) (lf 139652607492186) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8120901705) (lf 131407411994831)) (node (node (lf 89464347790445215167578120) (lf 3375485) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1450199766641705027) (lf 6376087631) (lf 2089213))) (node (node (node (lf 1613957) (lf 9482770506747171700960) (lf 1613957) (lf 1613957)) (node (lf 35737416622121) (lf 13422960712) (lf 35737416622121) (lf 35737416622121)) (lf 129206509478091) (lf 66527500754985)) (node (node (lf 3825475593) (lf 3260715) (lf 3825475593) (lf 3825475593)) (node (lf 1116998273120780456) (lf 109963645616186) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 101553901350691461298487312) (lf 110016824868412175078228012)) (node (node (lf 24741763391523) (lf 3490139) (lf 24741763391523) (lf 24741763391523)) (node (lf 105015911309471) (lf 136354877866086) (lf 105015911309471) (lf 105015911309471)) (lf 1558296054712582170) (lf 62129722499121)) (node (node (lf 8560118005452542083208) (lf 1187845) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747322053) (lf 70925010313249) (lf 68726792364093))) (node (node (node (lf 1679505) (lf 3449251) (lf 1679505) (lf 1679505)) (node (lf 132504104607913) (lf 16644186232) (lf 132504104607913) (lf 132504104607913)) (lf 7315529805) (lf 136905372803303)) (node (node (lf 981886983952629915) (lf 3277117) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723839311931) (lf 126456722931776) (lf 68723839311931) (lf 68723839311931)) (lf 12544200349672429617172) (lf 9298240007368016167116)) (node (node (lf 125906229502117) (lf 3506535) (lf 125906229502117) (lf 125906229502117)) (lf 70922862469153) (lf 68725718605853) (lf 132507057660081)) (node (node (lf 129204227498147) (lf 14228168788) (lf 129204227498147) (lf 129204227498147)) (lf 5302181955) (lf 141302345474257) (lf 1720444884026638398))) (node (node (node (lf 1433759) (lf 3326223) (lf 1433759) (lf 1433759)) (node (lf 103366241058964) (lf 131952670539816) (lf 103366241058964) (lf 103366241058964)) (lf 5436465227) (lf 9150666052579048063176)) (node (node (lf 14832345237) (lf 3195205) (lf 14832345237) (lf 14832345237)) (node (lf 103916399665325) (lf 119860995244116) (lf 103916399665325) (lf 103916399665325)) (lf 8120901717) (lf 61030076833871)) (node (node (lf 127005338443943) (lf 3482023) (lf 127005338443943) (lf 127005338443943)) (lf 106115557171377) (lf 123709890928797) (lf 827477)) (node (node (lf 12684992683) (lf 16912523388) (lf 12684992683) (lf 12684992683)) (lf 44535120453641) (lf 128108474179749) (lf 70927023743041)))) (node (node (node (node (lf 1335443) (lf 141304358904001) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 17046757502) (lf 11879702699) (lf 11879702699)) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 117110136283283) (lf 3309861) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 13423263816) (lf 106115288719541) (lf 106115288719541)) (lf 16040845519) (lf 62129722712109)) (node (node (lf 864779649745649808) (lf 3375445) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 69823350956091) (lf 131956428636256) (lf 69823350956091) (lf 69823350956091)) (lf 136904298930377) (lf 9372026984762366017742)) (node (node (lf 97318121824421) (lf 3473789) (lf 97318121824421) (lf 97318121824421)) (lf 111063963566275) (lf 123710025195727) (lf 2089195))) (node (node (node (lf 4899282953) (lf 9482770504547611443392) (lf 4899282953) (lf 4899282953)) (node (lf 62125695672361) (lf 14630920282) (lf 62125695672361) (lf 62125695672361)) (lf 129206509461699) (lf 62129454227497)) (node (node (lf 50031738724379) (lf 3522863) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638710399003) (lf 125356808634426) (lf 34638710399003) (lf 34638710399003)) (lf 132506252353743) (lf 132507057873101)) (node (node (lf 55528357437477) (lf 3408225) (lf 55528357437477) (lf 55528357437477)) (node (lf 9371810785588751548590) (lf 136355146301546) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 14967070923) (lf 111225344864161882050265136)) (node (node (lf 58827026571307) (lf 11275378728) (lf 58827026571307) (lf 58827026571307)) (lf 7822338331541218279556) (lf 106390194929471084095471648) (lf 17249050813))) (node (node (node (lf 1679533) (lf 3383707) (lf 1679533) (lf 1679533)) (node (lf 8855301943827497287824) (lf 17046839422) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14027432139) (lf 136904835915945)) (node (node (lf 6241361947) (lf 3309887) (lf 6241361947) (lf 6241361947)) (node (lf 35738221977645) (lf 138551351017536) (lf 35738221977645) (lf 35738221977645)) (lf 121510330671253) (lf 9298226494919463764140)) (node (node (lf 8412526040113556504708) (lf 3441003) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96718788228421268019740704) (lf 68725987057741) (lf 9445818464107210014896)) (node (node (lf 1053944579064422562) (lf 15033475168) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12027736546106405347394) (lf 9445746397716005191888) (lf 141304358756543))) (node (node (node (lf 1187857) (lf 3408153) (lf 1187857) (lf 1187857)) (node (lf 104465954168998) (lf 12215287860) (lf 104465954168998) (lf 104465954168998)) (lf 5302214727) (lf 9150666052578913616040)) (node (node (lf 12819112095) (lf 3211591) (lf 12819112095) (lf 12819112095)) (node (lf 139100906021021) (lf 128657088397396) (lf 139100906021021) (lf 139100906021021)) (lf 794713) (lf 69826438291535)) (node (node (lf 127005875298467) (lf 3277173) (lf 127005875298467) (lf 127005875298467)) (lf 141300197728417) (lf 139103053717661) (lf 2039929)) (node (node (lf 15906250925) (lf 1187975) (lf 15906250925) (lf 15906250925)) (lf 99135754527523827993837576) (lf 127558718357668) (lf 70926889590849)))) (node (node (node (node (lf 1089541) (lf 141304224751809) (lf 1089541) (lf 1089541)) (node (lf 11745452199) (lf 12080783412) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 62129454243941)) (node (node (lf 954862087049461892) (lf 3309863) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184567) (lf 15302312036) (lf 136902151184567) (lf 136902151184567)) (lf 62127843434569) (lf 68726792478797)) (node (node (lf 2885984291) (lf 3408215) (lf 2885984291) (lf 2885984291)) (node (lf 1432213955031851054) (lf 126459138850916) (lf 1432213955031851054) (lf 1432213955031851054)) (lf 136354476007624) (lf 9372026984762097385646)) (node (node (lf 128104984289447) (lf 3383707) (lf 128104984289447) (lf 128104984289447)) (lf 97926090784102505085681668) (lf 140202833862815) (lf 1925307))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (node (lf 91882494649641645491191824) (lf 15302008932) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1053962173263995074) (lf 66528037642313)) (node (node (lf 102815008792731) (lf 3375413) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371881811994) (lf 136351925076026) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132506252353737) (lf 130307900350637)) (node (node (lf 99517145063587) (lf 3514795) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 138554572243056) (lf 1581121) (lf 1581121)) (lf 1810525) (lf 141303419363565)) (node (node (lf 58827831894059) (lf 1491077) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172896167501956) (lf 123710025212113) (lf 141304224522429))) (node (node (node (lf 647215) (lf 3260685) (lf 647215) (lf 647215)) (node (lf 11363464596172608667668) (lf 105564391079976) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432133) (lf 132506789388457)) (node (node (lf 10805813403) (lf 3440961) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311901) (lf 123158724870216) (lf 68723839311901) (lf 68723839311901)) (lf 120960574849172) (lf 62129856929871)) (node (node (lf 56627600613411) (lf 3309933) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421857) (lf 123709890977997) (lf 9445818463007429755056)) (node (node (lf 7315234859) (lf 15436128358) (lf 7315234859) (lf 7315234859)) (lf 127007486173379) (lf 9445746397715736690848) (lf 70927023841401))) (node (node (node (lf 663569) (lf 3522841) (lf 663569) (lf 663569)) (node (lf 12752183462) (lf 116560312827956) (lf 12752183462) (lf 12752183462)) (lf 7449731143) (lf 61030076604459)) (node (node (lf 14966841503) (lf 3408201) (lf 14966841503) (lf 14966841503)) (node (lf 139101174472877) (lf 139652204838996) (lf 139101174472877) (lf 139101174472877)) (lf 53332287332425) (lf 140203907735787)) (node (node (lf 8486322024707295297670) (lf 3408249) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602264933595545760) (lf 9298167940976408625308) (lf 141303956185273)) (node (node (lf 8707709976289488486564) (lf 12483354682) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119310502125765) (lf 61029808136231) (lf 70926621089889))))) (node (node (node (node (node (lf 141841429446660) (lf 141304359002353) (lf 141841429446660) (lf 141841429446660)) (node (lf 7449485359) (lf 15033491552) (lf 7449485359) (lf 7449485359)) (lf 119311039013061) (lf 1612349146650951718)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 128654940913716) (lf 3825639465) (lf 3825639465)) (lf 14966989007) (lf 16040960235)) (node (node (lf 53330676293661) (lf 3162443) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808194401697964) (lf 131956025983066) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66526963769417) (lf 140203907735759)) (node (node (lf 57727649128457) (lf 3539321) (lf 57727649128457) (lf 57727649128457)) (lf 4765294659) (lf 6510338127) (lf 140754200232120))) (node (node (node (lf 1122437) (lf 141303956250817) (lf 1122437) (lf 1122437)) (node (lf 16040583343) (lf 12885426193) (lf 16040583343) (lf 16040583343)) (lf 12175328513094859710530) (lf 62129454243913)) (node (node (lf 729121) (lf 3506473) (lf 729121) (lf 729121)) (node (lf 136902151184553) (lf 16912924796) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192777) (lf 68727060930637)) (node (node (lf 11476983971) (lf 3359067) (lf 11476983971) (lf 11476983971)) (node (lf 140200686117047) (lf 139653278580836) (lf 140200686117047) (lf 140200686117047)) (lf 1558297154291458122) (lf 62129856913457)) (node (node (lf 6789194545579406164104) (lf 3539327) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747289283) (lf 1144036915530023070) (lf 8389501021))) (node (node (node (lf 9887797121271134814212) (lf 3326211) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 106114751766697) (lf 16107044881) (lf 106114751766697) (lf 106114751766697)) (lf 7315497035) (lf 136904835916005)) (node (node (lf 120407194820755) (lf 3473723) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738222026805) (lf 119859653066816) (lf 35738222026805) (lf 35738222026805)) (lf 8855446076609772716176) (lf 139104396091565)) (node (node (lf 99517413531813) (lf 3408231) (lf 99517413531813) (lf 99517413531813)) (lf 35738221944865) (lf 68725718605909) (lf 132507057856721)) (node (node (lf 96218878664867) (lf 13422362629) (lf 96218878664867) (lf 96218878664867)) (lf 5302198343) (lf 123709890961617) (lf 1720445434923302974))) (node (node (node (lf 1302663) (lf 3244303) (lf 1302663) (lf 1302663)) (node (lf 103366442524836) (lf 125355600674856) (lf 103366442524836) (lf 103366442524836)) (lf 15906611405) (lf 136905372803241)) (node (node (lf 12684894365) (lf 3391811) (lf 12684894365) (lf 12684894365)) (node (lf 106115557187757) (lf 136352864600136) (lf 106115557187757) (lf 106115557187757)) (lf 1777753) (lf 69826572574799)) (node (node (lf 100616656707747) (lf 3408241) (lf 100616656707747) (lf 100616656707747)) (lf 106115691323553) (lf 121510733455517) (lf 1024101)) (node (node (lf 7315365933) (lf 16643981317) (lf 7315365933) (lf 7315365933)) (lf 1646665) (lf 13134568226422339960868) (lf 70927023808609)))) (node (node (node (node (lf 1204359) (lf 141304358969569) (lf 1204359) (lf 1204359)) (node (lf 7449468967) (lf 16107233392) (lf 7449468967) (lf 7449468967)) (lf 128107668971721) (lf 131407143297191)) (node (node (lf 10182981059645553156100) (lf 3178789) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 66524816023593) (lf 139650057355316) (lf 66524816023593) (lf 66524816023593)) (lf 16040714443) (lf 62129722712165)) (node (node (lf 123705863954589) (lf 3178833) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808193998979228) (lf 125359358771296) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 123709622493385) (lf 131407411994799)) (node (node (lf 89464347826474012186542088) (lf 3391869) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13356277955) (lf 8523604059) (lf 2072811))) (node (node (node (lf 1122439) (lf 9482770506747171700928) (lf 1122439) (lf 1122439)) (node (lf 62125695688745) (lf 14227767313) (lf 62125695688745) (lf 62125695688745)) (lf 120410282221763) (lf 57731273269289)) (node (node (lf 5972959241) (lf 3457325) (lf 5972959241) (lf 5972959241)) (node (lf 1116998273120764072) (lf 116560715481146) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 123709085573325) (lf 110016824881924623227781164)) (node (node (lf 29139809902627) (lf 3178845) (lf 29139809902627) (lf 29139809902627)) (node (lf 140200551866551) (lf 138553901154406) (lf 140200551866551) (lf 140200551866551)) (lf 1558297154224209946) (lf 62129454063665)) (node (node (lf 8560118009301034123400) (lf 1089553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840344261) (lf 53332287299617) (lf 14020102025498287898684))) (node (node (node (lf 1417349) (lf 3482023) (lf 1417349) (lf 1417349)) (node (lf 7084346957107568115856) (lf 16912449553) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241755205) (lf 132506789404873)) (node (node (lf 981886983818403986) (lf 3309885) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570860085) (lf 128655746220096) (lf 68723570860085) (lf 68723570860085)) (lf 121510599237829) (lf 9298240007368016167084)) (node (node (lf 6641602578041397330052) (lf 3539303) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 96718788228421268288241712) (lf 53332555767885) (lf 141303419314385)) (node (node (lf 837765199746654370) (lf 14630469637) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151012419) (lf 123709890896033) (lf 17249067247))) (node (node (node (lf 1695903) (lf 3178773) (lf 1695903) (lf 1695903)) (node (lf 846777897163456660) (lf 136350717116456) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436465223) (lf 8855486620552901755048)) (node (node (lf 14832607389) (lf 3227973) (lf 14832607389) (lf 14832607389)) (node (lf 103916399665309) (lf 123159530176596) (lf 103916399665309) (lf 103916399665309)) (lf 729173) (lf 61030076833839)) (node (node (lf 127005875314855) (lf 3506545) (lf 127005875314855) (lf 127005875314855)) (lf 106115557171361) (lf 139103322218701) (lf 827445)) (node (node (lf 15906218155) (lf 17046683653) (lf 15906218155) (lf 15906218155)) (lf 48933703852041) (lf 130307497435301) (lf 70927023611969)))) (node (node (node (node (lf 1597587) (lf 141304358772929) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 11274616849) (lf 11879702695) (lf 11879702695)) (lf 8560262138234951729288) (lf 127558852591782)) (node (node (lf 117110136348821) (lf 3162407) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107974313) (lf 14228570196) (lf 101717107974313) (lf 101717107974313)) (lf 8781650092566125297862) (lf 68726792478821)) (node (node (lf 1008894837821505680) (lf 3391829) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 69823350956079) (lf 136354475212896) (lf 69823350956079) (lf 69823350956079)) (lf 123159866671304) (lf 9372026984762366017710)) (node (node (lf 101716168335525) (lf 3506557) (lf 101716168335525) (lf 101716168335525)) (lf 1613893) (lf 140202833862875) (lf 2089179))) (node (node (node (lf 756683911430455428) (lf 3162371) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62126769446957) (lf 15033171985) (lf 62126769446957) (lf 62126769446957)) (lf 981897982156300482) (lf 66527500738633)) (node (node (lf 155035032059931) (lf 3178801) (lf 155035032059931) (lf 155035032059931)) (node (lf 33539064422427) (lf 126456320278586) (lf 33539064422427) (lf 33539064422427)) (lf 123709085556937) (lf 132507057873069)) (node (node (lf 55528894308389) (lf 3440993) (lf 55528894308389) (lf 55528894308389)) (node (lf 9371810785588751548574) (lf 138554169589866) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 14967070875) (lf 111225898279995991998988336)) (node (node (lf 32438613270563) (lf 12080021509) (lf 32438613270563) (lf 32438613270563)) (lf 8412634141899923931268) (lf 106390194929471083827036192) (lf 16980484285))) (node (node (node (lf 918828892453732484) (lf 3178765) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1482805) (lf 98967321215016) (lf 1482805) (lf 1482805)) (lf 13758980293) (lf 128108608430249)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (node (lf 35738221977629) (lf 139650862661696) (lf 35738221977629) (lf 35738221977629)) (lf 120960776315076) (lf 1957999)) (node (node (lf 8412526040113757855876) (lf 3457387) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 96718788228420168508112928) (lf 68725987057693) (lf 8892402629997261095088)) (node (node (lf 1417261) (lf 15301640197) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 8302034753247350751392) (lf 17114718399))) (node (node (node (lf 139273) (lf 3424537) (lf 139273) (lf 139273)) (node (lf 12752191671) (lf 102266661453876) (lf 12752191671) (lf 12752191671)) (lf 6375989323) (lf 1925227)) (node (node (lf 14966595743) (lf 3227975) (lf 14966595743) (lf 14966595743)) (node (lf 106115557138605) (lf 131955623329876) (lf 106115557138605) (lf 106115557138605)) (lf 8120901705) (lf 69826438291503)) (node (node (lf 127005875364007) (lf 3342709) (lf 127005875364007) (lf 127005875364007)) (lf 141300197695649) (lf 8265136760400524181660) (lf 8658034777)) (node (node (lf 12684992677) (lf 11275395112) (lf 12684992677) (lf 12684992677)) (lf 99135754527527676485877768) (lf 129757741613220) (lf 70926889525345)))) (node (node (node (node (lf 73733) (lf 141304224686305) (lf 73733) (lf 73733)) (node (lf 12819226795) (lf 1490961) (lf 12819226795) (lf 12819226795)) (lf 58829979623499) (lf 66527500755045)) (node (node (lf 954862087519248516) (lf 3375401) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136901614297257) (lf 15436529766) (lf 136901614297257) (lf 136901614297257)) (lf 62128917192783) (lf 68726792478765)) (node (node (lf 2886000675) (lf 3424599) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405495) (lf 128658162139236) (lf 106115691405495) (lf 106115691405495)) (lf 1794139) (lf 9372022478413690945710)) (node (node (lf 128105521160359) (lf 3408255) (lf 128105521160359) (lf 128105521160359)) (lf 97926681115943859833552900) (lf 1144037465621479630) (lf 1794235))) (node (node (node (lf 630801) (lf 3227907) (lf 630801) (lf 630801)) (node (lf 132503030849709) (lf 15435874321) (lf 132503030849709) (lf 132503030849709)) (lf 1679437) (lf 66528037642281)) (node (node (lf 120407194837147) (lf 3391797) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414163272302936090) (lf 138550948364346) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 8265082710607389065360) (lf 139104396091621)) (node (node (lf 125905424130211) (lf 3539297) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738356260913) (lf 139654083887216) (lf 35738356260913) (lf 35738356260913)) (lf 53332555817045) (lf 132507192107217)) (node (node (lf 58827831861283) (lf 12482723845) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 141302345490653) (lf 1153060608667254972))) (node (node (node (lf 148439304618000) (lf 3293453) (lf 148439304618000) (lf 148439304618000)) (node (lf 103916265447589) (lf 109962437656616) (lf 103916265447589) (lf 103916265447589)) (lf 14832771277) (lf 136904835899593)) (node (node (lf 10537361557) (lf 3473729) (lf 10537361557) (lf 10537361557)) (node (lf 95507501207548606221221916) (lf 125357748158536) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 990910679573102740) (lf 62129856929839)) (node (node (lf 56628003282983) (lf 3342701) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744829) (lf 139103322218715) (lf 1024121)) (node (node (lf 3288703013) (lf 15704342533) (lf 3288703013) (lf 3288703013)) (lf 927851487757353094) (lf 9445746396616225063072) (lf 70927023841393))) (node (node (node (lf 1187977) (lf 3162395) (lf 1187977) (lf 1187977)) (node (lf 1515577) (lf 119858847760436) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 1630363545496281162)) (node (node (lf 999903581619609754) (lf 3424585) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139101174472861) (lf 123159932829786) (lf 139101174472861) (lf 139101174472861)) (lf 66526963769429) (lf 132507192090831)) (node (node (lf 1384489) (lf 3424633) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 1826911) (lf 141303956054201)) (node (node (lf 1433647) (lf 12886007872) (lf 1433647) (lf 1433647)) (lf 128106595147973) (lf 1612349146718330950) (lf 70926621089857))))) (node (node (node (node (node (lf 1204357) (lf 141304359002337) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 15301927012) (lf 3154468903) (lf 3154468903)) (lf 128107132035269) (lf 131407277777095)) (node (node (lf 10335977619) (lf 3359011) (lf 10335977619) (lf 10335977619)) (node (lf 66524279119913) (lf 131953475846196) (lf 66524279119913) (lf 66524279119913)) (lf 16040730831) (lf 15906726091)) (node (node (lf 6510092321) (lf 3195211) (lf 6510092321) (lf 6510092321)) (node (lf 9298023808194401697948) (lf 136354072559706) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6510288969) (lf 140203907735727)) (node (node (lf 89462576903014139050622984) (lf 3187075) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033730115) (lf 8523620447) (lf 136904768684216))) (node (node (node (lf 1220741) (lf 141303956119745) (lf 1220741) (lf 1220741)) (node (lf 8781505959783715651750) (lf 12886089792) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113813212455107) (lf 62129454243881)) (node (node (lf 466953) (lf 3522857) (lf 466953) (lf 466953)) (node (lf 864792845495992488) (lf 17047142526) (lf 864792845495992488) (lf 864792845495992488)) (lf 101553310987325458780586000) (lf 68727060930605)) (node (node (lf 93469629776035) (lf 3391835) (lf 93469629776035) (lf 93469629776035)) (node (lf 140200686117023) (lf 128658296356966) (lf 140200686117023) (lf 140200686117023)) (lf 1558297154291458074) (lf 62129856716849)) (node (node (lf 8560118009301034123428) (lf 1105925) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840311491) (lf 1843297) (lf 8389500989))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 132503030833321) (lf 16107315312) (lf 132503030833321) (lf 132503030833321)) (lf 5436448837) (lf 128108608659657)) (node (node (lf 837756402579759250) (lf 3522875) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026797) (lf 123158187999296) (lf 35738222026797) (lf 35738222026797)) (lf 1744981) (lf 139104127590605)) (node (node (lf 125905692598437) (lf 3424615) (lf 125905692598437) (lf 125905692598437)) (lf 70922862567457) (lf 51133398294557) (lf 132507057856689)) (node (node (lf 102816082665643) (lf 13422862408) (lf 102816082665643) (lf 102816082665643)) (lf 56630151028807) (lf 141302345474265) (lf 14093889002892771967038))) (node (node (node (lf 1433735) (lf 3260687) (lf 1433735) (lf 1433735)) (node (lf 103366442524820) (lf 126455112319016) (lf 103366442524820) (lf 103366442524820)) (lf 8707854109071898132676) (lf 132506789159081)) (node (node (lf 14832378013) (lf 3424579) (lf 14832378013) (lf 14832378013)) (node (lf 106115557187741) (lf 138551887888456) (lf 106115557187741) (lf 106115557187741)) (lf 6510288981) (lf 69826572574767)) (node (node (lf 127004935774371) (lf 3441009) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744817) (lf 123709890928845) (lf 1024085)) (node (node (lf 90673421238059478307651620) (lf 16644087928) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 48933703852103) (lf 130307766132933) (lf 70927023808577)))) (node (node (node (node (lf 1335431) (lf 141304358969537) (lf 1335431) (lf 1335431)) (node (lf 7449600047) (lf 16644104312) (lf 7449600047) (lf 7449600047)) (lf 119311039013001) (lf 130857454854342)) (node (node (lf 99516339626131) (lf 3195173) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705081) (lf 12483739706) (lf 8120705081) (lf 8120705081)) (lf 14966972615) (lf 68727060930667)) (node (node (lf 123708011454623) (lf 3211601) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (lf 136904298930389) (lf 140203773452495)) (node (node (lf 89464347826477860678582280) (lf 3416479) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13624713411) (lf 69825364451407) (lf 2072795))) (node (node (node (lf 1368199) (lf 9482770506747171569856) (lf 1368199) (lf 1368199)) (node (lf 62126769446959) (lf 14228267092) (lf 62126769446959) (lf 62126769446959)) (lf 129206375243971) (lf 66528037642341)) (node (node (lf 10330573028833030733832) (lf 3522861) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1531963) (lf 119859250413626) (lf 1531963) (lf 1531963)) (lf 132505178595533) (lf 132507057873125)) (node (node (lf 55528088969251) (lf 3318163) (lf 55528088969251) (lf 55528088969251)) (node (lf 140200551833775) (lf 139653412798566) (lf 140200551833775) (lf 140200551833775)) (lf 14967087323) (lf 111225898279995991999184976)) (node (node (lf 8560118009301034107016) (lf 1187973) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377215173) (lf 106390194929471084095537232) (lf 17249050861))) (node (node (node (lf 1417373) (lf 3514795) (lf 1417373) (lf 1417373)) (node (lf 8855234388183685070992) (lf 16912621692) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497029) (lf 132506789404841)) (node (node (lf 1286173) (lf 3162431) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 131954281152576) (lf 68723570860077) (lf 68723570860077)) (lf 121510599237781) (lf 8855504637150434525356)) (node (node (lf 8412490009117514285188) (lf 3359083) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 96718788228421268288241696) (lf 68725987057749) (lf 132506789224625)) (node (node (lf 1053937981860438178) (lf 14630821978) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6912794691) (lf 141302345441489) (lf 17249067199))) (node (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 138549740404776) (lf 105015777091751) (lf 105015777091751)) (lf 6376005711) (lf 9150634525732254580904)) (node (node (lf 8117414157133615939732) (lf 3260741) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021045) (lf 125358553464916) (lf 139100906021045) (lf 139100906021045)) (lf 6510288969) (lf 69826438324303)) (node (node (lf 100617059360931) (lf 3539313) (lf 100617059360931) (lf 100617059360931)) (lf 106115557105825) (lf 139103322218653) (lf 696373)) (node (node (lf 11879686309) (lf 17046741118) (lf 11879686309) (lf 11879686309)) (lf 99135754527527676485877828) (lf 129757943210180) (lf 70926889590897)))) (node (node (node (node (lf 1597603) (lf 141304224751857) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 11275477032) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769480) (lf 130857387475110)) (node (node (lf 810733704834072708) (lf 3211559) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 14631223386) (lf 136901614297269) (lf 136901614297269)) (lf 1712209) (lf 59930565189709)) (node (node (lf 1335331) (lf 3424597) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 138553498501216) (lf 69823216705583) (lf 69823216705583)) (lf 136354476007636) (lf 8855513644349823500462)) (node (node (lf 128104447402149) (lf 3539325) (lf 128104447402149) (lf 128104447402149)) (lf 55530236715075) (lf 123710025195679) (lf 2089147))) (node (node (node (lf 900799099506311300) (lf 3187075) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446953) (lf 15033573472) (lf 62126769446953) (lf 62126769446953)) (lf 1053955576194228418) (lf 66527500738601)) (node (node (lf 155037179543579) (lf 3211569) (lf 155037179543579) (lf 155037179543579)) (node (lf 34638576050203) (lf 128655343566906) (lf 34638576050203) (lf 34638576050203)) (lf 132505178579145) (lf 139104127639781)) (node (node (lf 88253503491431971867082756) (lf 3473761) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9371810785588751483038) (lf 139653681234026) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 14698504347) (lf 111225898279995991730552880)) (node (node (lf 58826892337187) (lf 12080685108) (lf 58826892337187) (lf 58826892337187)) (lf 8412670170696942895236) (lf 106390194929469984315408416) (lf 141304224653533))) (node (node (node (lf 385041) (lf 3195149) (lf 385041) (lf 385041)) (node (lf 33538661720085) (lf 12215189544) (lf 33538661720085) (lf 33538661720085)) (lf 14832738507) (lf 136905372803301)) (node (node (lf 6241394717) (lf 3375425) (lf 6241394717) (lf 6241394717)) (node (lf 68723839311925) (lf 116561655005256) (lf 68723839311925) (lf 68723839311925)) (lf 120960776315028) (lf 62129856929895)) (node (node (lf 1368103) (lf 3506539) (lf 1368103) (lf 1368103)) (lf 106115691421881) (lf 105181121531399715324264476) (lf 9445818464107209818288)) (node (node (lf 3288703019) (lf 15301910628) (lf 3288703019) (lf 3288703019)) (lf 127007083520195) (lf 9445746397716005191840) (lf 1153061708313116862))) (node (node (node (lf 270353) (lf 3473689) (lf 270353) (lf 270353)) (node (lf 12349530278) (lf 105565196386356) (lf 12349530278) (lf 12349530278)) (lf 7449731147) (lf 61030211084363)) (node (node (lf 12819095707) (lf 3342663) (lf 12819095707) (lf 12819095707)) (node (lf 106115557138589) (lf 136353669906516) (lf 106115557138589) (lf 106115557138589)) (lf 729161) (lf 110621361578709332299202606)) (node (node (lf 6715398561535624495238) (lf 3252619) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7121298999747529801888) (lf 9298167940976811278492) (lf 13872528070709319761976)) (node (node (lf 15906218149) (lf 12080701492) (lf 15906218149) (lf 15906218149)) (lf 99135754527527676485861384) (lf 1062977070777794724) (lf 70926889525313)))) (node (node (node (node (lf 172037) (lf 141304224686273) (lf 172037) (lf 172037)) (node (lf 16040452267) (lf 1491089) (lf 16040452267) (lf 16040452267)) (lf 58829979639883) (lf 57731273498697)) (node (node (lf 270357) (lf 3408169) (lf 270357) (lf 270357)) (node (lf 106115288703145) (lf 15704965226) (lf 106115288703145) (lf 106115288703145)) (lf 53331750395977) (lf 68727060930661)) (node (node (lf 1306066984232058915) (lf 3473751) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 106115691405471) (lf 131956697071716) (lf 106115691405471) (lf 106115691405471)) (lf 52233044189259) (lf 1974385)) (node (node (lf 101716705222821) (lf 3441023) (lf 101716705222821) (lf 101716705222821)) (lf 112713432342723) (lf 1008928926708908190) (lf 1144052859522465978))) (node (node (node (lf 237573) (lf 3252619) (lf 237573) (lf 237573)) (node (lf 106114751783081) (lf 15436226662) (lf 106114751783081) (lf 106114751783081)) (lf 5436448843) (lf 62129453998121)) (node (node (lf 102814874558611) (lf 3359035) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814563866) (lf 139650460008506) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8855378520966094717072) (lf 132507057823949)) (node (node (lf 99517413499043) (lf 3375461) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356260897) (lf 138555109113976) (lf 35738356260897) (lf 35738356260897)) (lf 53332555817037) (lf 132507192107185)) (node (node (lf 10994520702001000833058) (lf 12483338298) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 43435608825923) (lf 123710025179345) (lf 2089087))) (node (node (node (lf 1302673) (lf 3326221) (lf 1302673) (lf 1302673)) (node (lf 103916265447573) (lf 116559507521576) (lf 103916265447573) (lf 103916265447573)) (lf 15906513101) (lf 136904835899561)) (node (node (lf 12684861595) (lf 3506497) (lf 12684861595) (lf 12684861595)) (node (lf 95509714816837451367415836) (lf 126457259802696) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 778329) (lf 69826572574823)) (node (node (lf 56628003266595) (lf 3285391) (lf 56628003266595) (lf 56628003266595)) (lf 106115691389105) (lf 123709890977949) (lf 991333)) (node (node (lf 4094042157) (lf 15704563818) (lf 4094042157) (lf 4094042157)) (lf 1035937878814244998) (lf 1876069) (lf 70927023841377))) (node (node (node (lf 1319057) (lf 3195163) (lf 1319057) (lf 1319057)) (node (lf 35737953542185) (lf 123157382692916) (lf 35737953542185) (lf 35737953542185)) (lf 100949364644900102929465414) (lf 1630363545496281130)) (node (node (lf 1318945) (lf 3457353) (lf 1318945) (lf 1318945)) (node (lf 139100905971885) (lf 125358956118106) (lf 139100905971885) (lf 139100905971885)) (lf 6510288981) (lf 140203907735783)) (node (node (lf 57727649128487) (lf 3449251) (lf 57727649128487) (lf 57727649128487)) (lf 9445602264933327044768) (lf 6510338139) (lf 136904835801273)) (node (node (lf 3288719403) (lf 13422878792) (lf 3288719403) (lf 3288719403)) (lf 119311039013063) (lf 1612349146718330918) (lf 70926620958785))))) (node (node (node (node (node (lf 1335429) (lf 141304359002305) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 15436144742) (lf 4228243499) (lf 4228243499)) (lf 128107668906181) (lf 131407277777063)) (node (node (lf 1220629) (lf 3391779) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 136351522422836) (lf 8120639541) (lf 8120639541)) (lf 13893198023) (lf 1071986469458493610)) (node (node (lf 10625756967207516209168) (lf 3342667) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9298023808194401632412) (lf 138553095848026) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8120967257) (lf 140203773485287)) (node (node (lf 89464347826477860678582308) (lf 3219847) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033746499) (lf 69825498701903) (lf 1153058409375531192))) (node (node (node (lf 1351813) (lf 141303419248833) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 13422362641) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 66527500755017)) (node (node (lf 729145) (lf 3195179) (lf 729145) (lf 729145)) (node (lf 1116994424628740264) (lf 105565599039546) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 101553901283135817486237712) (lf 110016382146554406048989228)) (node (node (lf 1351717) (lf 3440987) (lf 1351717) (lf 1351717)) (node (lf 105015911309487) (lf 131956831289446) (lf 105015911309487) (lf 105015911309487)) (lf 12765570287955624935450) (lf 62129722695729)) (node (node (lf 8560081976655523119240) (lf 139269) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377182403) (lf 53332690051161) (lf 8389369917))) (node (node (node (lf 1417361) (lf 3416479) (lf 1417361) (lf 1417361)) (node (lf 132504104607917) (lf 16643981329) (lf 132504104607917) (lf 132504104607917)) (lf 6241787981) (lf 128108608659625)) (node (node (lf 981871590655615122) (lf 3178813) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738222026781) (lf 125357211287616) (lf 35738222026781) (lf 35738222026781)) (lf 6241820741) (lf 139104127590573)) (node (node (lf 125906229469349) (lf 3457383) (lf 125906229469349) (lf 125906229469349)) (lf 35737953509409) (lf 68725718605901) (lf 141303419347153)) (node (node (lf 102815948431523) (lf 14227767301) (lf 102815948431523) (lf 102815948431523)) (lf 6912811079) (lf 123709890961569) (lf 14093889002892771967038))) (node (node (node (lf 1695879) (lf 3293455) (lf 1695879) (lf 1695879)) (node (lf 101167217803412) (lf 128654135607336) (lf 101167217803412) (lf 101167217803412)) (lf 1695823) (lf 136904835670185)) (node (node (lf 12684861589) (lf 3178821) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472891) (lf 139651399532616) (lf 139101174472891) (lf 139101174472891)) (lf 5973385289) (lf 69826438324327)) (node (node (lf 100617059377319) (lf 3457393) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744801) (lf 139103322218709) (lf 1024053)) (node (node (lf 11611234469) (lf 16912449541) (lf 11611234469) (lf 11611234469)) (lf 57729796874311) (lf 130307766132901) (lf 70927023743073)))) (node (node (node (node (lf 1597575) (lf 141304358904033) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169894) (lf 16912539772) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7969930299079227113608) (lf 130857454854310)) (node (node (lf 117108525670547) (lf 3227941) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639529) (lf 12886392896) (lf 8120639529) (lf 8120639529)) (lf 16040714439) (lf 62129722712141)) (node (node (lf 123708011454621) (lf 3342673) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356244527) (lf 128657893703776) (lf 35738356244527) (lf 35738356244527)) (lf 136903762026697) (lf 140203773452463)) (node (node (lf 89464347826477860678565896) (lf 3441021) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624729795) (lf 8523604047) (lf 2072763))) (node (node (node (lf 1630343) (lf 9482770506746634698944) (lf 1630343) (lf 1630343)) (node (lf 35737416605737) (lf 14630469649) (lf 35737416605737) (lf 35737416605737)) (lf 120410416439491) (lf 62129454227529)) (node (node (lf 1269787) (lf 3440943) (lf 1269787) (lf 1269787)) (node (lf 34638710399019) (lf 123157785346106) (lf 34638710399019) (lf 34638710399019)) (lf 132505178595529) (lf 139104396091627)) (node (node (lf 29140078370853) (lf 3375457) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200551833759) (lf 131957099724906) (lf 140200551833759) (lf 140200551833759)) (lf 14832853147) (lf 111225898279995991999184944)) (node (node (lf 1400875) (lf 11274616837) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 106390194929471084095537184) (lf 17249050845))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 8855301943827497320592) (lf 17046683665) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315628109) (lf 136904835915977)) (node (node (lf 4093878299) (lf 3277119) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860061) (lf 136352327729216) (lf 68723570860061) (lf 68723570860061)) (lf 119311307415701) (lf 9298240007368015970476)) (node (node (lf 8412526037914533249156) (lf 3391851) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96718788228421268288176160) (lf 53332555767837) (lf 9445818464107210014928)) (node (node (lf 1053944579064430763) (lf 15033171973) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6912860231) (lf 123709622460577) (lf 141304358887615))) (node (node (node (lf 927837191354318982) (lf 3375385) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 104465954168998) (lf 139649252048936) (lf 104465954168998) (lf 104465954168998)) (lf 7449747535) (lf 9150666052579047833768)) (node (node (lf 10805829787) (lf 3342661) (lf 10805829787) (lf 10805829787)) (node (lf 139100906021037) (lf 126458065109076) (lf 139100906021037) (lf 139100906021037)) (lf 8120967257) (lf 69826438324271)) (node (node (lf 127005338427555) (lf 3195253) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728433) (lf 139103053717709) (lf 13724936103171109584948)) (node (node (lf 12685025453) (lf 1105937) (lf 12685025453) (lf 12685025453)) (lf 99135754491495030974873608) (lf 129757943210148) (lf 70926889590881)))) (node (node (node (node (lf 873787397950718084) (lf 141304224751841) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 16040468655) (lf 12080021521) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443753096) (lf 1908841)) (node (node (lf 954848892909928580) (lf 3227943) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719529) (lf 15033876576) (lf 106115288719529) (lf 106115288719529)) (lf 53331750412361) (lf 59930565189677)) (node (node (lf 2617548835) (lf 3359063) (lf 2617548835) (lf 2617548835)) (node (lf 1432179870104240174) (lf 139653010145376) (lf 1432179870104240174) (lf 1432179870104240174)) (lf 136354006204616) (lf 9372026984762365821102)) (node (node (lf 101716705222823) (lf 3359103) (lf 101716705222823) (lf 101716705222823)) (lf 55530505183301) (lf 140202833862863) (lf 1925339))) (node (node (node (lf 237585) (lf 3195139) (lf 237585) (lf 237585)) (node (lf 91882494582086001678942224) (lf 15301640209) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1053962173398221003) (lf 57731139051561)) (node (node (lf 87421711769747) (lf 3309873) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414164371881812010) (lf 131953878499386) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132506252353741) (lf 130307900350669)) (node (node (lf 88255274414894044026257412) (lf 3490145) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9371806279240076607646) (lf 136355548954736) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 999920078253801626) (lf 111225898279994892218925104)) (node (node (lf 58827831877675) (lf 1490949) (lf 58827831877675) (lf 58827831877675)) (lf 8412670172895966150788) (lf 123710025212121) (lf 141304224653501))) (node (node (node (lf 647185) (lf 3244301) (lf 647185) (lf 647185)) (node (lf 3557072917) (lf 102265856147496) (lf 3557072917) (lf 3557072917)) (lf 15906480331) (lf 132506789388489)) (node (node (lf 6241361941) (lf 3408193) (lf 6241361941) (lf 6241361941)) (node (lf 68723839311917) (lf 119860189937736) (lf 68723839311917) (lf 68723839311917)) (lf 118761551593620) (lf 69826572574827)) (node (node (lf 25841275035683) (lf 3539307) (lf 25841275035683) (lf 25841275035683)) (lf 106115691421873) (lf 123709890978005) (lf 9445818464106941382832)) (node (node (lf 4094009387) (lf 15435874309) (lf 4094009387) (lf 4094009387)) (lf 127007486189767) (lf 9445746397716005126304) (lf 2105473))) (node (node (node (lf 401425) (lf 3490073) (lf 401425) (lf 401425)) (node (lf 104465954168998) (lf 109963242962996) (lf 104465954168998) (lf 104465954168998)) (lf 6375989319) (lf 59930564976683)) (node (node (lf 14966579355) (lf 3375433) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472885) (lf 138552693194836) (lf 139101174472885) (lf 139101174472885)) (lf 991321) (lf 132507192090855)) (node (node (lf 8486285992611741450374) (lf 3375481) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595545776) (lf 9298154428528259072156) (lf 141303956185305)) (node (node (lf 15906349229) (lf 1491079) (lf 15906349229) (lf 15906349229)) (lf 114912455614661) (lf 1892455) (lf 70926889394241)))) (node (node (node (node (lf 303109) (lf 141304224555201) (lf 303109) (lf 303109)) (node (lf 12819226791) (lf 12482723857) (lf 12819226791) (lf 12819226791)) (lf 58829979607107) (lf 57731273498665)) (node (node (lf 270345) (lf 3424553) (lf 270345) (lf 270345)) (node (lf 136902151184565) (lf 16107618416) (lf 136902151184565) (lf 136902151184565)) (lf 62127843418185) (lf 62129722662989)) (node (node (lf 11208532131) (lf 3490135) (lf 11208532131) (lf 11208532131)) (node (lf 106115691372719) (lf 136354743648356) (lf 106115691372719) (lf 106115691372719)) (lf 51133398212635) (lf 70926084202605)) (node (node (lf 128104984289445) (lf 3473791) (lf 128104984289445) (lf 128104984289445)) (lf 117111478853827) (lf 1144037465621479582) (lf 2072701))) (node (node (node (lf 368645) (lf 3260675) (lf 368645) (lf 368645)) (node (lf 132503030849705) (lf 15704342545) (lf 132503030849705) (lf 132503030849705)) (lf 5167996997) (lf 66527500509225)) (node (node (lf 120407060603027) (lf 3391803) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844155546) (lf 109964048269376) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609906966672) (lf 132507057823917)) (node (node (lf 125905692565667) (lf 3424613) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356162593) (lf 139654620758136) (lf 35738356162593) (lf 35738356162593)) (lf 68725987057755) (lf 132507192074449)) (node (node (lf 10994736874783114616866) (lf 12885426181) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4899528771) (lf 141302345490649) (lf 1720445434923434078))) (node (node (node (lf 1433745) (lf 3162383) (lf 1433745) (lf 1433745)) (node (lf 101716973625493) (lf 119858042454056) (lf 101716973625493) (lf 101716973625493)) (lf 14832738501) (lf 128108474212521)) (node (node (lf 14832345243) (lf 3522881) (lf 14832345243) (lf 14832345243)) (node (lf 95509714830349899516968988) (lf 128656283091016) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 778311) (lf 62129856897103)) (node (node (lf 1324114368627269666) (lf 3342703) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691389089) (lf 121510733455565) (lf 991317)) (node (node (lf 7315267629) (lf 16107044869) (lf 7315267629) (lf 7315267629)) (lf 1035941177416278150) (lf 59930162274341) (lf 70927023841345))) (node (node (node (lf 1450129) (lf 3244315) (lf 1450129) (lf 1450129)) (node (lf 4362543157) (lf 125356405981236) (lf 4362543157) (lf 4362543157)) (lf 14027448523) (lf 1630362445917274154)) (node (node (lf 4362346525) (lf 3490121) (lf 4362346525) (lf 4362346525)) (node (lf 139100905971869) (lf 126458467762266) (lf 139100905971869) (lf 139100905971869)) (lf 66526426865737) (lf 132507192058063)) (node (node (lf 31338833174537) (lf 3473785) (lf 31338833174537) (lf 31338833174537)) (lf 9445602263833815416992) (lf 53332690034767) (lf 140754200363224)) (node (node (lf 3288719399) (lf 14228185172) (lf 3288719399) (lf 3288719399)) (lf 128107132035271) (lf 1612345848116068390) (lf 70926084087873))))))
set_option maxRecDepth 524288 in
private def p2477974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x279a449c7c90f8215ec2c587d70fd21f7c4e589df13ce156c25885d691072e4c4d98baf1172214445e8893137e04141618883139d224e5c989b3053209dc1868781056e206416589e686932e4c4d98349177626fc4dd810505862ebc4e788b910a222f4441c2b7172626cc18889eb10161dfc0bec50d0eda271a02cc9b702fa185c0aa80fd1352269431d86290c7e277c4eb89c30c26183c1eb86d30dfa1c045dd806f13d626ec02c8001041209e419089bf020a1f944e787c10972265c42888d506960b243af89e7138e206c2b3850b0bb500064d3800100b6057c431810792ea225a02cc62913ae18ec4ef89b70c2e055430786fd13d618fc4e1861307ae2eec4dd89a9134a1c0403780fd015e00f44d3800100b2163c0af8893112a20d441c888310fa02d428d8ba5061a0c4407d81070b4a166a495c819068b0a643c04239837a055405180a1007a269c00f801d003626dc11c89e3172626cc495818f113622744288847132e22ec5d789bb01662eec43e827504f2119c41c8299061a0cac43089bf13d6016c1058259068a1f025d7cb931366007c00e8259058626fc5cac29904e924ae0aa89b7176207fc5c989b3007a269c495805b10c220e443e80b3175e2ee45ca4bbd90a222f2495c467177624ac4dd4bbb864e09e2495c467069226fc1a1833f172a266449543499352269414c827706420c7c0374239936e055405180a1003e006c11c818f1142212c4bf87610eea26cc3ad89e7107a2ed44df42398146028401e89a7000207fc1a489bb016621ec43e8835107208e443088950eea016c0af897710a2245c5ce879b13950c9e4d489a506520c9c0374349837a028c0508348976f1d844d94349976e0cfc1a183490eea25dc5dcc851117a0ada5dbc9b702aa26fc3b089b3176b0a4413a4bb385321e0a5d8c30d067e09dc14c89be975f089c07e82c106860b2c4df89e7053220641bf492b844e03f445e8997056e0b041a189bf053224ac1bf4bad875a105a5d5c3f1175306fc4514b9b8c861dfa495c7d7101a208c4f589df0dc61f02420c3f1037f213447f41bd82aa081442081bf136e06f430b86250c5618a44ef89c313c62e4c4d9876d0ece271c4f3850f102a1dfa2aac50f0efd06f64db81bd0566028c050803d134e007c00e801b031e226c44e88a110a2211c4258917128222ec4bf825913662e4c4f187750eb6279c2aa805b10be20d4441883d137e041c14887e304de0c8c4f5483d8fca1e244f54555879e138423d85fa837f210410281bd05660ad40aa80a3014200fc01e89a7003e007400089d7136e057c4498895112e20d441c883d125621f44538863016a06fc02d841d0b12155430b8ba513c62e4c4d982591172214448b8b9a974b185c31d89df0c1e184c36986fd077627ac2708ba18f9216a648d897d13391556020803d003e007400d818f113622744508851108e212c49188bb12fe148c12c89b31726278c3ba85a90ebe1d6c2aa4b8f853e208c3c048f392ea23ca420c205037a0acc15a89a5135200640bd803302aa028c050803d0042007c00e801b02fa210405a89b7171e2e544288917173a2e844f18b93136609643b6876b0ece22ec4e389d313ce211c47c8ba5174f270c1e383f0974b0eb4287865b08261dfc1dd881709c215f44e74ba1934e016c42f883512161d844d982390eea25fc42588fd0eba1d7c3ad89d3138e279c5d0827497471b9c3e04ba18082269c010801b052226fc0828235139e277c25485670d76206c1fa87bb1386096c5cfc3ad0be52e762c483cf09c12e5611380fd003e007445c897704b226cc5c989e30eea1f5c1a4875b137e279c14888a8971f26dc1028155134e007c00e800113ae057c4498897106a20f4431805b08ce16245c789e3172626cc12c88b911762144423891711f22e543278b9b89c22e661dd8612972f1dac4e94b8f9352269411c877512ee09e442889970f862e3a5cacb8b13852e3e4f5832f065a01ba5c6c6fd0ead2e2e010801b171922a617b837e908305f410281550146028401f89a7000221ec43e8881106a20e44208861112a22a402d81bf171e26cc4db8b8b128221444bb8b9313c608e43ba4b93852a09d25c8c8210efd08e64598883007e00f44d38349020e1fe411c4b8f8142007c00e8259117221444a08b8a971b0fc423583f4971700040af83cf0dd217ea0dec03f007a000405981bd110225744544b89933225025c3c3af099e09a417a8b8585e6014a5c1c903130a239a5c0c5f10bde118435f805296ff17c42f7846107612dde2478b7696fb1a2c33e4b7b84461bfc0374b798d2619ea4a6c99912992dde111806e96eb1b545864b7392822dc64cc889a96df25a44a34b6196c2000a41bc83700052db62f985ed0cba052a5b5c86110ab010c41c885496d31b542fe4833906a20cc0014b678006010c419898510a52d9642883c716c725042fd442f885e0e425b0c05b106e261c4304b5f90c2016a5aec16b0c252d6e27b877496932a3c54f828d0eea185c5a486210c721d7c2f68aef075a2b725acc3ad16af051c2f84b55950218845424b5385022a3a5a8caef0c422bca5a7c093143a014a5a6c4ef09e62b625a5cb49163e2ca430c8b3696932d2458c862116392d2630d862d164d2d1e2778b0a968b2d1427484ef15d52d1657a84e516252d0e3ae875f15d9) (q (ReplayFast.packedGroup 6 0x2fec3c04c498036007405688751096228447e886f10a2265c439884911b20d045ff89b3189226fc14c8c4d0f021e0c3b6876b138e274c2868655139e1f9c4ef4c4f863609ca626c03d134e007c00d87c304de1f042c7858b0da602d443e883910c2016c10586f30dca06144eb89df135e1924625c16b0c1d2ffe010801f00362e4c14a81550f02185c602818b17fe270a5f6c79513760b245f64c4980360074056886f10a2265c439884911b20d0462387df0fd6279c4e7878f13762f644d982c310e12f665ec8bf6988f09bc1a843418fae0d044df8825101a273c4f58c1f8b0a1f0a1a0c7d7069a0d4413789eb10020d044f3426f807a269c3e187c10b1e162c101826e89bb26dc27184f709e213d426e80a713c6273c4e18c45102e307c4f38bf3861a2fdc5f94c45981a1dfc4d9865b172d307e3eb8825102e208440589bf13ce277c4f587c3132e214446a834d06a20b5411a8c1f136506f60de8bf498871efc619c897125d21c600f801d003602b412c8c3310e1310610f806e987f24542da8c3d909224ca61dc53f0b5d30e6324877e986f05545c9446f88de1efa602c01f0036185c3338c04986b0a7c3c14c33931a22ea618c3f50946277a617c6c300a530b60568c2b930230a649c8876984f19843bf46038dce180a612c3a909a5308e424897a984325ec4be88d8983f26bc60ec66717611c8e3e1847b0f810d061648795137509be02d80b510c2261c43e41bd8fca0d443e08775044e1b4c30b87230eba277c4e986bb0ea1016605080a300b206f44df89b701fa26a44d2801f00360d044e7826f061a0c8c18f832113d601bc2c28c1913c60a6460e89e70fba1f0c4cb899d10a2212444d891b182e1d8c3c089d30c2e19746024c1785320c8c4f585851352269418f832100de00641ad87670ec61d9427089b313a6271c1dd8c16983b0a64010801f003620643c087830c2e306c4d9876d0ed6271c4e9850f0cba19544e189af13be128c0c58ba907e9306e14c88190f0226a400c82f71726098c1bf811f032a07b41268655029930662c289a9134a00643f187c3133a212448d875d0ebe1d843ad84e113a6271c4d989e707760bdc1488c1784ca098c04880930292050400b805318270e9c212839084df26fc4db826f13c6304614c8272981f1d9c4f34bfb83322fea137c9bf136e2fd44d4876113660bdc148833d06ea098c137881d042607b40c8824c868326fc4db80fd0682304c4f18299104a303c4f387650f0614344e34c0f904a0a646088c0e9827304c5fa4c15917a1f0a609c0fd0ec226cc608c81f1352269418f832100de006417b829106fe098c13a81ed023e06440a6824d02ee1aec258864116f61d3a1a0c9bf136e0d044f18299104a2fdc607c9b302fa1e0a1a0c34117eb1d6c4f34341937e26dc40f8bb7067b0bdc1488378837b04144e789b700b2028c050801f003a006c0de830d067e0d0419e8bf513c62fdc4d987670eda09644f389c71176205c28688470f062274605c29b17f706144d74bf5861a2fea0dec105139e0ce44db80590146028407e8bf5037a278c41e8c0b13ce1d943b389c713661434606c2950f05302e4d48bd913661dac3b689d3138e14342b3877f0baa176c32d8655090612f4193804f00a21b1418087ba97b3269400c8b93052a087c3c187810a1a271c3b489d30c8619740bb8011023e098c13382ff012d20f6405881713d6279c3b187650ece274c4e389b30a1a2e4c14a87851802190c4d78bd913ad06f608289cf135200643ae875f0ec21d6c4e989c71366279c41e8567037a277c40d86bb0f760bf417f805318130ebc26c8c0784c217ca0dec1bd179a26ba602c18b135d300e450834b1096236a600c617101627ac0b5866713ae270c5eb83c7133e2dbc2ff4bff87e226bc1e3816b13ad2fd608289cf136e016405180a101fa26a45fa89e317ee26cc3b587670eda274c4f389c7102e14342b3877f0baa176c32d8655090612f45fec3af09a52fd608289cf17ea27ac3f28bfb8ec226cc3ad89e70ebe271c2b3875d13a626a400c8bcd04e626bc0de89df10361aec3dd825d05fa0bfc26c8bf9875e014a0dec01f003608d431d8185037a1dd25fbc29504e52fd65f789e30f1209cc4f3829517e71d9c4d94bf1909622825f7c75b17db1e244f34beb8746134a5f4c6c700a52f9e3288be585461e025f1c7d710461efc37189de97c304840e64bdf931a262a5eec29304e52f6e412877e9173225c45c4bd9803e006c14a87850f06185c5eb818b16e32dc44cb4bd78fae20843e086dd13bd2f5614f878097a71f8c5e8c5810f852f3e1488272979b26a400c875d0ebe1d843ad89d3138e26cc4f38293028e098c17e82ff00a60ebc36285f2837b06f44504bcb84920dfa5e3c6d30c1d016602c89b7135e05545e389e317930a6c13a4bc7936e26bc0aa8761178226ca5e2c2a3049206aa5e1c2f900a52f061498274977f20643c14bbb902e1e0a5dcc89711ed2ec61508784974b1f8436e87750f8222f64bb88979332265a449c14704c5220e4bd834992fa259211cc75d13a506f64b4897e80b3055405180a1037a08e430b89b700b2278c1a4846702aa2e4c4d980fd007a269c00f801d110626ec059887d04ea09e441c8299061a0cac43089bf13d6016c082820b139e224c4cb88511172096416a88958f1e) (ReplayFast.packedGroup 6 0x311414d8617138626bc5f9818f113a228c423884d1176244c47f825907ea0b5424a89e70bb614e42b384c9138d2fce11a89df0caa2e5a26fc0210036226c4518851109a265c47f87c309be0fc241ec9b7107a2e2e5d989be907b006c00e80ad10ea212c47e88a1136e008400f87830efe311414d8617138626bc5c583f10316063c11483c700010cee4db833b139e205c4f3876713662fdc5c9830d02aa20f25f1c2d510e10cee3eb89b706761dec5f18105137e206440689e713d61d9c4d98bcf061a307c4ce88491236305a5f1c7d7003a006c056886f10a2265c5f189bf103220344f389eb17e6307a5f1c01b003a02b4439884911b221bc428899704e61f5c186834d183e27ac400832b13ce0b244dd433b936e0cec08289bf1032203414c89e713d616143b389b30f0a185c40689eb05321f5c00f801b179e2e4c186835b02aa1f0c1318997032a21444d7889b03150cee00d801d015a21d442588a110e62124499886f10a2265c3eb89b7067626fc4068823053227ac4ef8785189e16144dd87c30b661efc5f1831509461b740008c0513850cee00d801d015a21d442588a110e6212449988d910de21444cb87d7136e007c61f89b310e20b544f388151002277c4f585850f8616cc3df830d06260cec24d86dd04e600046054c3f803e006c5fb8b93052a0c340aa8785069a185c160818b04c606544d74c3b861a2fda617cc3f099121ee010801b0946188c36e887b07e9303e61e88fa97eb1bc43df48a59386128c1fa44dd852a1e12051c0a309b9227e35e805290ef260c0c581bd909e229202cc97d113d00f602c89b709ba00f44f181bd10ee08e61478287051a26bc4d989bf04f608e25dbcbcf176d21de00d801d015a21d442588a1061a2f344d7887717df055413c4877803e006c0c586170c7e18ec31a89c313be274c3ad875f13ce271c35d8327875a17b20dec1bd137e21dc1934bd78d821d625bdc6bd0eb10c9e0de89bf064e007400d80ad10ea212c4508bd7135e2edc14889a9134a007c00d8bcf04ea0c7c191832102aa27ac037818b030a306430b86290c76089c4e789d713be12c45bd875697af2edc14b8238934f1b046174327864e21de13d828f050e26bc11c89b286830c8c5e7423984720bdc5fa423984c6051c11c43278fae007400d80ad10de21444cb8bef0eb627ac4f387c3103e0c9a0dec01d00360a34056886f10e621dc4288849109a265c46c8981068206f444acbef13d50d063eb87750eb6311c4f389eb1006277c5e6863b135d00f602c84dd136e00f41868bf713660d044df8299189e09dc4dd887d05621e04438828317da26bc4288941189921f640c8c0e868309fc43882b105aa00fe44a89ba807b26dc02c84dd068209ec01f89eb007a21844df832317da2fdc13b8851136625041418781189a26ba430c27b0042006c13f8289136626bc5c9816b0f02275c30b86671386210662683c704df21044a4403d868209ec4d489a50fae20344008809101626fc4f389df139e09fc14489b3135e2e4c5fb815502d6059c197832b13ae01bc4dd8467059200f44288941189a2ec41378765138e143c624426f8c32188c4e989c3028e224c13380e7060e07bc0fb81ad081217d201ec03d134e2354497834f045a016c430883910fa02d42be8c3a807f01644db84dd068209ec01f8bd7137e2fb44288941132e09bc4d98283135e315e3c08be70c2e199c33189d71386277c62ac3c718a31b742fd426f80322e4c5fb8c0d02aa0c7c3c08617189a26bc62889d70c9e190c32481711386277c13787e70fb6273c4f38c1b05ee171c13187bb18a707d40a6426f8042007c00d87c304de137c5d5818898a326bc0aa89a5003e006c00c85f7174e05dc47f8011023e2134131826711460bdc17a818913ce025c13787dd0a1a273a626c61702aa05ac33389d71893270c600c3c70bfd2fb613d88f7127a26cc14189af17da1e0249ec93d11ee226c010801f00362e4c5fb8c0d02aa0c7c3c0861717da26bc0c48ba713ae193c32186491386274c4ef83f50e52178a5d3c9a50042006c00c85f702ee004408f826304ce0bd404b850f174d2fb630b802100362f9c3338ba713ad2f5e13d8021003609fc14489b3135e2e4c0b5878113ae185c33386631386277c1e387e90dba0fc443dcbb90f8100fe1a0827b0fae00fc4df88251032208c4e789e713be16143e1899710a224bc2d985af094615344e189c70a1e1e1432d8bec807f1f5c1a0827f051226cc4d78b9317ee05ac4eb803f0f862f5c193c585139d00fe0b589d702aa26cc19c87d704f6265c4ce8851109223544978945007e0c9c1a7887b13ce205c40a89cf13be161436e85b30e5617f243dc16b13ae055443d8c011762231e2868765138d21ee3cf899d1092246c4cb8851125e1f5c3de89cf105e161433185af176215344e3850f17f6270a193c2c10592098c4f38147102a274c4ef80b38dba18642fe403f933a212448d899710a224bc46a87d7008200f44d389bb01660c9c43d887d08ce20d441c88c71216218402d803f069e08b44ef8821139e16142d984a717f70f1c270403f936609ec01f803d05820b74131814717db1d8c4e94341803e007400d80ad10de21cc43a88511092212c4cb88d9114223f41a08bff136621c41608c4913d62fb44df829906460ddc13b822702aa))) (q (q (ReplayFast.packedGroup 6 0x329c655ca191953303450e4ca78eda28b2652c2991449328e11c897699431db450c4c9f8ebe292264ec4151451326e11a872e992f0c345fb8a1c991701fc03d8c45853630625a7c6d70f7d217e14c8a1c90932124640485185421e0241ac83510be016a425c07f00f609ec62248498f122904271808100fe01840248a5110a22d3c6458a350f1a28c421b85810ed228b4267875d0ed6292450c850f012228a464b891b123a2124425899d128e32643ab87810da60a7c3df87eb1449326630b8649190a28f264bc9f1135a13841dd83c7072228f450e8017192b05c45c94c9182e21852647c1710c25322e6458c66969f21445a785dd0092011c36687bb099a3222428ca4114a21e345188851146a205c63348518b02323c52286d70ed228b4648899710a224bc63387d709c620642878a251452324e082883c99231f5c3df4c8f902a319a646c78f0f1a28845188bd186222f42645c50d19131da45164b4f9902017c02e8049008e26b43b58769143228b412e82ed05ee1e2419a8273169d237e4d1834d109f213c46f4c8797262862642c3c719071b9c2fd4c818ec6293263fc10500620a240564c7d98be286263dc6d7189931e625187f30e6d31de14a826298eb128c3964c738ffe128c39b4c7180fe01ec14d81ac98df1b9c2fe4c6d85220dfa635c28f0ee90e561ca83bf07e131a63c685a298cf1d745244c658c0e09e2631c53907261362630c649102a1e0262fc29514390d261a4887298bb04141a94c5b82062dae5b5805a8da31b443a94c5983c2076c1a94c57878e128c396896116c726645b14839854206b241bc839106d314e14d8a1c989b16143df4b8d810201fc4018b8c98930554623c30d04f1214e4298042988b06ac0b58a1c987f0a3c50a4b6596ca25da618c1b70376149429180b1083e106c5b349038fd20c443e24305930a240a181c305009a0c0a5bdc4b716f5306e14b8c1982d606aa5e1c2fb1785305e22e84590bd9302e380816f0c1d301614b827097ff118c029856d0da12fce05d853697db117c1d84be388be0eda5d3cba717c6296c3188ada97c718f43178a6297b31c043ab4bcd95ce18dc5914ba7974e2c725e5ca450fce29425dbc283175f00c40564ba795c218dc5344b97972e2b7431b8a64972f187430f8a5a97171e243c68b3f0b022c1249ec7f30fce2cf4489c789167d23fe17b826491fb0f5c30648cf8dfa1832463c64b0c1d22ee1248376914b25a447e48a18afa16ba137c26f0bf522760aa8274912b214448b84e090fb0c8c139487b90a225042ff486590a2265c60f48478b0a307c255c5a909c10d0e4be891a8473266448b403f846a063a000c03f13c608e400040a380b60c5c432895d119d00f60a386590bdd00064db803f13c6028c00089bf007a27ac1918bb6807b26fc4d489a500321d743af87610eb6274c4e389b313ce2f3c14882f7061a0c7c190827504ca098c03780930122047c0a48c19002e014c4e783a50d8a15bc21284ab08c900064db803f13c6028c01e875b179a279c4d788950fca007c00e801b0f1a1e2c3c789cb13b626ec2c583110f86265c4cd8851108e21bc44d8977117e24940568775057a0ae4295862903720d0c20e8001030921861e385fa908b051c32c86ad0bdd11be236846e90830a745e544df85c2098a19dc05b108a21a201fc9b7014600fc13d80a10676137c4d98283135e1e0432e8b9689bf26dc01f827b0146028419d8861137e2fb44288783132e250400c8bf717261e0418f832313d6315c26f89cf1082279c17b8c1b04c6171c08f87bb0bce314a420c9b7007e09ec05180a1067621844df8bed10a21e0c4cb84df118e273a26fcbf7064627ac190831f061a26a42d28c1f0fba279c17b8c1b04ca0384089433b8676137a41ec4a30b650cee19d87d717ee2e4c186883d137e209440c880d1046273c4f389eb13be161460f899710a224bc2d985af094615344e1850f138d20f610f81550eee09ec19c8289135e05ac4eb8841139e205c41e89e690830ce418687770fae20f44f388151002277c4f586dd0b0a307c43d8997133a270c42888490a1e23544978945138e16cc2fe87690e56274c1a782c1112520f64d489a500321d943b189c713a6143c0a3803504ce098c0d684cf012607bc2fa80530d7a093a19dc33b09bf26cc13f887d137d0cee13d87850c2e1f5c4d2802100362fdc5c9830d043e0cec4d78289137e2094406882306b6273c4f589df04c6307c08f899702ee214432788f711490cee30b80210036307432889c31082275a0bec941133223da01fc0a3136e0cec41e803f137e137c4d9889d02fa273a44ec2990f02185c62789bb0042006c3b6876b138e274c28786550c86270c4ef89d709460f1c1fa88f711f221444238941117617fc0aa8bae89bf26dc051833b107a00fc4df82990f02185c00d801d113a02b407e801f179e2e4c49e830d06460c7c0aa885113d6306c4a08c5713ce26bc0c588a3109a23fc5d389d70c92193c4ef89c30fb6137a44ec021003621d442588a111fa2ffc4d987810eda1dac30b89c713a6143c2868655138630c44e7403f807e04144e7850d138e22743b689b2913b2f643b289e6807f007400d80ad10ea212c45088fd17fe26cc4388be3058600fa41ec9b7107a2e2c08289cf01fa30344d98021003e007400d87830efe) (ReplayFast.packedGroup 6 0x251c03e8045009202a42ba85d9149a15dc2c587d70eb61d9c5248a19104229144018a2910d3196c5d6480389ea287414a87850c86340451e47b98dba2912054c947146216dc040807d015221a4524897b0fae1ee45228cbb1a1a190432b86591006207430b8a35147a28a450a8a51144a140c2c0828b122f1dd44bb88079332245c5fd47b990d2292464c87b91452201c52888691492251c5188045009214e451a8573175a185c32289451479201e4bd87d710d229244a38a310b6e020403e807b008a01246818807146a15cc51283ad175a103c30b865f07762854145857d09de138465187748f731e244348a490e3a25ec3dc8a310a72329464c8a34994b294452485a50a061604674883092f721a452480a9128e28c42db808100fa011402485390bb228d42b98cbf148a1fe46528bad145218e4251897b0f12285452885810ec2338c2f781471431338e34486b514821b5c6648b4e975b020403d8bac997f020403f8ce4994b185c6528a3d0c8a191c5148a1512f7020403e85d9146a140c3fc807f0f1229442c08cbf126624dc4be893912f626843ba87c304f60a2c1868ce2994b020403e85d9146a1e2452889458dba25125c6c3bb09c125163fc808100f616043df899d132e25f44cc8945125e32fc51483ad081e0eec2fd4869928e28c42db808100fa342c522878b148221a430b865b0c8619745148a3d142a1b545c68a35094634643c18789148a196c51484a30cba285430b8a51179616043df899f12d2259c39a8a1d046a329268cc7d7100220645288a250b021efc11a8d17933e1cd4689c96912cd2e3640b85d890d3251c3d7877e8df313b41e384a307d902a64a386f9015229243c5805f00c21c5c38a8801173502a637c8a450da6251c51885b7010201f403d805f008a0184024853910d21a243da86b50bb21c5c38a8a350ae602a45c68a290c8a105a5c6c7f9171a128c396896712d224d42be8cbe81531fe429c8393075a28a45c6850309461cb44b2896712fa25a447d897b126a0fd43ba80a90b6921a637c8a450da628c44348a3d0f1229446898d158ebe28b2689c7e10a72159c51a85810f7e265c4cc892f197e28a4688c645064d340e40285d890d3018437c805f0bee1e2438c46f98da6251c51885b7010201f402280490a721aec68186730df21bdc5288a3d1a1629246868a350ae621a42818a291a1f195c1934d0d90361762685c6bb010201fc40a8d098caa1d62434c58100fe01ec03887e30f7e26744cd899712fa26344cc894512f6249449785ad1a121dd413d85fd0bf6148c0aa846b070e10f4211890711a621a402d815b142a19640d54d098c2e189c2f68d07875a28a2681c6bb0da628c4040807f008a012429c8d030c821bf42f6875914a21f5c40a881d103629245128a350ae616041d687bf1452265c2818d05933224bc6594d0380be01843c4871a99f3051c32385f098bf0c443e04947928e33e4524850d145a317c67c8a49009201144a3850d0aee14445148a2d0b8a138c518876d143222a45128cf10b16287414a87810caa190c5228a3d0fd2340636e83c719ff12ac3df48a980fe01f414f88a899f332644a3486390c6016a675c6410bd932663ad875f149a159c51649479462011402485730aea28d4271853919d629242878a290afa1e2467c8cff102a2944271808100fe28f41e384e1123a247c4b48939128e26846808cbb0eaa1abc64c8a409a032054528808100fe01f402f80610da61c6c3df87c90d5e1fac1868759144a1df41be4cff902a020403f86490f021d6435d8a39143a33f614a8cfb8ed6286267cca510afa29145e584a30b5a24dc49c89a1169e1e2c5204cf7878e33d6270891d19e725a44a385fa99d733ac678c78914a133ae265853919d533be31f877499d728d43f185810ee2138c28c8cef12fa24cc4ce8cea99df020403d891b12f613841dd84110c2e1dd43ae828f1472197c50a4ceb8b0233ac50e4ced8da61d52675c07f00fa1f8c60f85af0ec20c340828a19144a0bdc148837499d31f8c03f807d103a291431c8cbf126624dc4be893912f626843ba87c304f60c341ba4ce7986616ba672c6bb0ea930f608287fd0b5e30f43ba484b851e212c50a4b8d8c2e189c31c8a3d171a2912671c37d1449335e49c8936999f103c5144ccd874e18162f68605072116de6668cd71492287466785b70fa22fda2dbca1d199e335c5248ccd0b6e018402e8c0d0a1a1e4c2ce4ccf9432333c670c7671499337e2788cb299bb334c2d74cdb943a3366406807f00fa0c8c14c837c99af333c66ac75b1499334e11c892e99a31d6c5244ccf8b6e018402e85610ace1672666c5b700c201742d085570b45332e36e87be99931cb4663c997198b26644b04cc397be24c2660c6d50bf532fe3fc84a30a0616b2426c84d126d32f604882689977020403f87570f6a1d4a65cc08100fe205465bc6490ead32d627e8cb3820a16ba658c4f9195b128c2d64ca9933a32864be89448b6f28b4030805d0b6e16842d1855b193f1d9452645b7809201142db85790b2615da62fc76914712136639884d12d516de2db8a2d19421d7c3b687691492286451c880118be1e0432d85128b6f28b42db8c9e994328b464fcca1193d30f661e897a994328b465685bb19523282657c235031932b6030805d009201142d085791002)) (q (ReplayFast.packedGroup 6 0x25a4433476f92e21dba455c96f0edd22264b9876e88fb242423e438991c60e22443c8e50711083e458820e910b22bc10741e5915a0792433c8ab03c90476443811c90bb222408e4859910a047202dc86700b5010e42e804290af215c021484390b2010a001c843000520fe41f8002907720ec0014d4b8fba35c25c3c029170d34fe0178d4a997f1fcc69f4be58a1e32fa11bc65d17c9022e03b8236803b00740454137803e04da09ac01f02690e660108398873700841cd44a580f21292254c0790951129e03c84a69abb0a746ae48a9903222a2699c0811a652fb60148bec991719446454be380522f8a49ec7f91279130604084c087c300bc1f043db805e0f6a1eec02f07b90f7e01783de876b00a41da44c38102130a25dc081097512fe04084be897b020425e4095804a025204cc0250131025e0128096849b01fc126424b80fe092a128c07f04a1044603e8110806700ac0194035805600d2089c07d02252dde0178b7682eb00b40ba43b180520ec204dc0250135093e03f824e82a7009c0a94179805a05e20bbc02d02ed0ede01483b6876700a41d943b980520ee20a8c02702a10536013814c829f009c0a7414b804e052a69dc07d1acd325e2298c969a7334ec69c4d978cba1e126cac6b70bdd364e082827f0699145e28b85d09b23331c3e04d8f8ea212143ac4d8d8716184a6c5cc330b65254e4b48952973305545cc4d8992ee225c5a74d878b162ba24a7c98d129d36161d585f48d6712dc2eb46b18d621acc0294d838b2e1f526c0c3f307ea0e0c1cd485b808624b442d4d7f8b1613826bec53f15d135ee3ed84a3199231326bcc2270359259e4b38969126923ee4be88fb07e535de087837a91d725d447548e9930e23a26b0cd61152535d63458af09ae70eec3064d71989a35be663872e9adb1b745774d6b88ae1b3a6b4c6e70f7d35961dd8d649acf03bc06c81129acb12542074d638cba1e02662c72d128333144a04d61852e313a6afc82709721d5a6aec14709bd356e5ef89629ab30eac2f6489f8d121cda365c6bf113d1b2636480510d95355e0b582709aab18c464d4d538f8235461888a8e9a9f013c02686cc866715f453d4331866601a41984d4d99e61f026a5c3db0902123c3a94d498ae215bc0294d478ad615b40294d458b0616cc23584e09a87013c02883009a8303e419a4d3f89461b54311868d0e5934f6133826301ce025a69dc7930f362af269ccb090f2a2ab269bcab505922b2a5bfcb7f005217c2699c45d0975349e33188509a4b04ec2f74c41805a310265dc6550be932963b6876b15d9325e1c68434926f2c142878ad692371d7451c409f81521e3404f4579903222a450c409f8152293448d8557146a027c3ee87f71a65027e04f8a450152246c2ab8a35149a15e451e85391976138c2878a29126e19546524937878e29343c98a510b0a34944118a25020a16bc49b893913421d9c60f8c9714313496040807f0eb234946524cbb813e291465d86551a4e294469ac8090efd349e04f8a450a7202a42bc891b0aae28d465d8655147a32fc51483c709da020403f85851a4a1d643a988230da62894682cc4d132f34144cb4d258b0a1ab452086e70956313265fc661197d333e11a8736813f02a42bc8a3d1a4a15e448d8d27149a02a42ab8a35147a14e404f4869810201ec1dd83c7199d027e3f98763147221a451484ed09460f1c311809f0bf534ce5128cdb14a134c62fd8941133234be47b8d2d80620fca693c579147a246c2878a290c460f1c0548557146a128c2718a4d0fe614e404f8623078e34942fd409f9282266449788f707e6027c2da4d258daa1e5c520457981521e5c2bc4c9d82e209e262ec50f10d1262e054855b0aae246e6948a4c922b25f448a4579815215e43218a391a4a32022bcc579015214e43bf87d7123620844048823146a294451285851316265c4cc892f19bd262e4108a35101229444118a250fae34b460f491b948215e448d8a4d148a1a3405485390fae32745168557146a1e1413d8d270f2a20345108a2505921eac4c5898d11ae28746458a15046a3172693ca4d105e0a7c3b38a18993b29042bc8c9f123702a4040807b0a72156c2b08a35145a1dfc27287d7100220545288a450dae16143df899d132e25f44cc891b125e138465683bb193934962b08c888af3349452685790c8632922bcc4e3015214e469387d70b8a28d42bc8809104629445128585020a16bc49b893913421f0c696c3110f362882693cd251a4d34ae0c98612927f25f449f45798092011c69286cf149a01146958579099617b46524d2b9a5602a2693cd270f0134ae2ab8d298eca28b2693ca4d18fb1d9c63e4d258f1a02a2691c99d10e725f44394cf399e6267a690c80d0f05347e4118c389a3b208c61a4d1b92fa23ea4a3c1470be502a60548a39128e319a65fc08100f627c40308415082e0e7c1f04cab810201fc36986e70eaa1abc52049478152251c65f8a390ed632aa68ccd1311b53436251872d12c226644cb87be9a0730c433e485f80fe01f4186885f06f933a6082834c99cb04141a84cad89da32b265fc7af197d338e65487be997f29340548ca499772934652c763147125ee6118774928b190c30748038a121dd2054c5b70102251c03e8045009202a42ba85d9149a200c528880b19a1200e51885b70102) (ReplayFast.packedGroup 6 0x80c105818c9d8f268c4278ce49d8b190c2f74ce585123392761c1590bf93b061888c1e9d7f0e3422983b299d30c446744ebd878e0fb275dc84f12751136250844d0e593ae60938e449d6f0efc2704eb58206035c2d74eb3810e1362758c20103193abe2b084d49d5b158472d4eab8d461cb2754c5ef0be6196c1d84cf38de20f146798bf49d4f08c4352872e9d4b185c3c24da180f23682751c8c5125d3a861888ddd8586377274fc3110f853a767038b6a9d37120425f4e99894638a274bc50f1cb53a5635685ec9d2720dc73a4e918c821aec2f74e898a823a22747c4ed1d1b128c65680d50b653a2e24f868f0e593a2605885249d0f00c41f844478b66111c2d74e8582e61852741c16d04e13a0606d8083012939fe15c8e7d917e235a73dcabf103a2b8270cce1916bd39e635a85f29cef1b946e24e75862a2d7a739c49707860fca738c3111cd539be30b86350c7e29fc1938a769cdb0a3c5294e6b859233a2734ca190016003c00689249afb15346be4e67801a2422732c00d12b912762a8849c814b02941f94e638caa0d12730c2470eb1397e3738b289cbb0eb42fa4e5b875a134a72cc12b16cd395e1d384d29cab163c2558bf49c87161c7214e53950a1b745404e5195061b5c5424e4f88f21382726cb0d0dce2c3a725cb110dae2c3a724c1230395391e0398077031d39161c985f29c8711bc2d64e418dba2b2271fcb1d0dae2c6a71ecacb0dae2b3271dc72f0e5a08ac6d04e398caa1e0271bc27f14b138d6079837a9c67003c005802c9c6300c40c64e2f8cfa110c3404e2d8d5a389a715c6b90be538a601883f49c4f19042f74e258d3e12843964e23868a2a8a710c6450be1387e37b860c916322c44d14e1d8c86195470dcb0d0dba2c4270cc54f0a96215270bc6430be1385656386431591384e25186d70e59384651d8b6a9c1f18fc56d4e0d82ae20d2705c83511cd38264298e078a7a127624e85ac9c0b049c2f74e038be217b40fa814a9c03305c25d4dff846a0d2a6fec18f031a045c0af4dfb846a26aa6fccabf05322a426fbcb2f09462b7a6fac6430caa376c2518b269be7335c2d64df19182249c61882b69bdf0e4c09385f09bdb144c3bf4deb82ea005408f8b7e9bd3334c6564de79bce2bac2738ad89bcf13942768ad49bcb213c4d14de3868a2a926f0c34514e1377e32a85ee9bbb08d413e834a9bb7190c32d8adc9bb3266c3df4dd7891e0f6a6eac78b15bd374e321860c9ba319045404dcf84562daa6e6c6bb0bd9372e1d383909b93120425d4dc78622364e1618d929b8b08ac39a4dc3862a2daa432c86512ed37063c58b309b7f19243c04dbd89e22c526ddc4f114f923d609882c5045e06dc47a4db9862236de1618db5983e268c4278d929b67193c3bf4db180f201d42d94daf82b605645b04dad961615f457e4a319462003c005800d11d936ae27584f115d5340e462894d1a0523d634b8866850b05540c6400388e20f4400188f485030a14145828114a50a1652c828514e936a66d485850b162bea6d4cb170afa2c225c5cb8b1625369e589853f16093696241848d0829368e52c863115993686250849b16d5367e04982f504c936761478a549b372a743498a989b330a3c018818e9ae32c5c29f8b089acf1b2c0298d2d875e17ca646c21d04420492628c16f0c2930f6325860c974b18d461e4b75890613022d8c1050b612d3624683e094232c3c29f8b00941f2a34506cd510f85282e59a86931645282654f8b4f1539281e36a867a9093212451c49f993f22cbc3498b1c940b128c696459f804e0094133459b8b3e01ac2cd4a03969a2c4c2828ae294030ea420749f189ee27c24ffcb75161d27f6318863b163d27ee1448a5493f31a3434e8b1a93ef2794524805293eb2c2c29f8afc93e7135c07484d293b300444ec49f189e22c4a4f7c02f005a18524d2c121134927a630c8a6493b302444e6c26704ca07cc0a649bd8766134a4dac50f0c9e1e124d8c50f135b196c3c249ab820a0a241a949a583ce052a4ccc5b112ce1cda4c6c7eb1919261e3108ba4930b1f74626497d8c32314200bc9e1002d25d64e4898492e727044be4971937225d24b7c9e912e525a64e8897092bb27944b7493993da25a2496c9dd12b924a64e28938924b26d4496492393b224a248fc9d5124924264d88922920b26f448f48ed939a2422469c9ad120901be4d588ec8057008c01540198032234a019c023006500d60118034801f003c037400d801a01ba005c00b00dd005e5058016930b27fc00b497d93f6005a4bac9f7002d25ce507801692e3280c00b496f941a005a4b4ca11002d25765048016927327f400b492d93ea005a494ca07002d24965028016924727cc00b491f93f2005a484ca01002d24164f8801691db27bc00b406580ca005a031c063002d00be0178016805b00b400b402b8056005a469c9a5002d019e03380168087234c021400391a6000a02dc92d00b5210e4ae8842907f257441f48e592ba23b241dc9751075223e4ba888e9157261c45548e3930e2412453c987114d22364c3888c919b2614466488792fa221a1c4c98d071104764c6811c91c3263449248bf931a22fa42cc99910b123164cc8922841f238410741e591c2079242ec8e110b922c647088c490f3238443c447d927211f2457c939125122b649c891e90cf)))) (q (q (q (ReplayFast.packedGroup 6 0x2f9a7d2ca1d001a002c00789709f47207412487589f433e7c56887e516813e7e3ec87f115a53e7625c88270bb50086010801f0bc53e6e307860d07aa05c401746a78086256c353454b8942152c79541038206153c2d74f9994ee2a1431183c719ea3e5e36a8a829f2b101c5f64b8584662daa002c00517093c7e0028f1e97d300145f446b9800a1ae2789c0051e252fe60028bf89c6700147194d67800a359a032c00500c9018e002806280cf0014033402d800a00b2017c005005d27be00289ee9a9300146a446cb800a1b2a6a3c0051a8d1ac600286b09a7b001469e4bff800a2ffa4d3c005134d2f0e0028bc2970300145c04b6d800a2db2029c00500a527de0248047008a1d844fb4f9388c20eca7c8c6d519ed3e3e2c587be9f1b114c2194f8b83de093a7c4c0dd01893df6002802d1efa09d44b84f8783ce072a7b6c0051ed93e16796895c9f031e247c04f7b85ee0d7c7bd4f8381c20dea7c0c78f066d3dfe07281129efb0a444b84f7b81c209927bcc46d16bd3dd63af89749ee708d46724f6d8da61b744f789229e7f099413482a102993cd633385129e5b1d7448f4f2b8b0a16b2786c131025a2d9a784c6611db714443bf4e178a2236ca4eac6630f0d26e64128f08924b162c5a7459f8c9a312a011c20116bd00261e380078afa1382002c0050012001c4dc859f00460a544924023804627540048007000a385a2a2cb5f0a8a215276cc22f0262061a4f2c03113c93b4e109837c9c2f1d744ae49ed89621d3a4f2c3c107e1278644b89d113bb0c341394925924a008c79649d18b161f0a2cfc02313aa001c00280090b3e3caa4e0c76312dd00a640c8780804f19447864025842a093a011c009000e0014012895d1eda00240038005004a25740118029004e27044f086bb0be527063f08f74804b00240038005138227740128925004600240038005002e3b6c4e887e71ee927760048007000a270400b89b9004625bc3fa87db12e627b44e2c29910f9270601480270caa17c2011c029004e3cfc4f28f350046278435d8cba8047002400280071e7e279470b89231e6a3b644ee8029004e1c7436a89c50bea1a247b98781103227040118ed312113dce0138029138a17d43448f351db227740048005000e3cfc4f28e1712461b544dc829b053224244e08ed38c4a08d4769872e938b3cfc4f28e171e6a3b644ee8009000a001c49186d5004a24944dc86170cba196c48489c51ee60a644e082351da61cd425189d11db71db476d4f73800e3cfc4f28e171ee619747bb827513713b4e003800500123cfc4f28025124a09f470b8f73061a3cd476c89dd12461b544dc896112da225c4278ed3120a0cac3e089ec9eef087c0bb4e178052009c70b4f738052009c2f88f351db227740048005000e248c7b98f3f13ca197432d89091382271430b89b904f2001c0028009004a249413e823502aa00c40c6889b171231bc7bac78913d93dce4dc8f3f1822279279ac007000a002479f89e5004a3cd44924f71844205da012c9b9004a009c14a82669e7f00a401385f30ee200947b887b304d23cfa7b8c009000e00147b64f6f82e609e27b6c75b12dd3dae0bb82789ed304342e94f678daa1cba7b2c29304cd3d8e10481ff06953d8623584a89873205461c4f5f904230e27aec2351eb7128c39a41db83b60d2a7acc64d0c1d396616a87df069504be0978e588b1f163c1e184e09eaf1b5c3e04f558ca21e127a9c7830efe19741524f5182ea18527a7c6ed10693d3630b85f09e97210c46448bb903a22ea79fc009000e001479f895c9db70024003800512ea143476d4f4984ce0d541344f47870a108216dc84311920b6a7a2c2f704d13d0e2be8cac81a70d44069834a9def163c77b4f418afa3c9279fc76112493cf64128c348097184c38081748047012c01180271e7706a40d68213049d3ce611a81869e6f175c3bb85d29e6b1d9c4b74f33878e3302798cbfb19a632c2797cc3319593cb63b589d49e571dac4924f298cce1e12793c7eb0b0a283a792c7ff19591ae635c86b700a53c8e1e3862b006217fc0bec17d07e53c861e683cf16c13c7e17e82ff00a53c7625c841487c30e2c1f04f1b828e17ba78cc2350c761cd278bc2d901fe0d4a78ac7e91206331c6aa40f381e604421ccc43f07313c4e0a386b90d6e098c13380e700a525a651a800d001625a2788c29504e13c3e42a8f0e928325043974f0f88ee2d7a786c16b053606a2731c8231cc52fe626a84d701d62fe25c2cd9f17093c2e2f385e908c93c262868bb29e0f0ebc6754f0580f201cc1fa8a269e0716343df49c98ace15ac2ad80a913922f0c5604bf58b1e2fd2780c3931d653bfe2c58afc9dfb091c1bd4efb8b162c1a77cc2470ea93bde37183c319fd3bd63168a629de72a4c778c82517653bbe1fd838b07653bb62ab84d49dd717542ed848309793b5613e8ed49dd332844304ee7904a3b96288865b0efd3b8e24a85d89dc301e403b8734862b0c5476fc6e50f812fa63628be89dbb03842ed4ed98d6a009c01485f28b6f16dc76c4edb804a00a44e4856709b516de03e80810b6e176a76cc07d0102176276bc4a50086243a76ac3111da637943e14ed3858637fa768c50b1d9f155c72d4ecd8c921e12746c2891ce112762768e8d093a2daa475c39b11d6215a765c2310e6d3b2627284e08407) (ReplayFast.packedGroup 6 0x15e46784cab8022047c69e4c8b8f2628c2644c3231c9d21b603e8a3500e226a42a88553108621b400e4c67901232da463c6fd118d15e62bc8c66990f01f42838a348b6f1b4c4c245798b6e28943b1876b0af22932639cc3501291ee600980948da332a43e345b78b6e1b4464445b798ce16dc50e8c8b147a32ac64046d198ce1ee4514807d146a04142c28a1d0b6e212c04f86d30fd60ce43de85dd142a0a2401886370bbe29143688a3d078e2f9644a886f11ee02b478083f08da3027c040807f00be017403086490eae1b4430683db07161e6426983350ef609ca2efc63700620a240828235094616cc499893500b2346c689818f1c52177c63947b998ce16dc50e8c890f7233f44da484b80fa212a3dcca3d17ca1ee2638c1df03c60d4a424c44f089216d22dbcc67143a212430b85b71916285431b8a290c622914030805f00ba341c03e8a350b0a1fac14a87850f0226d42718815190e28b22dbca1d00fa28d442485850c2e1fac2ee8047147a187c30c861d142a2914514829b18e22f942db8a2d02a213946938815190f2934082854d19ce2612424c849062228843c78c808247048c13c4849943a01f451a87eb109228f43ae8a490b0a1f1c4ce8ca10bfa05543b58c86909328744248a151916319a424c84919013f8e0a6811f172533ee08f814c9093177450e817b0eba29243de833900be0174023878b0f1e0cd467d829504e205c40a689cd04c621243d887829b231a844294cab8dba291440a8caa93171b5c6c88d548b6f01fc03d81ad023e06aa054c92f0b6501f60548a4d19a24044510900d0b6e202c528831100fa262c0409001145a14342e9857b104229140548a4d0592401c3e189a3109e28747f18a15046a3fe41a54fe38b6e4004516850d0536365c7f150118b6e4044528880b2025404603e898b010240045169011149214342e987bd00ba01843cd85a29fc73f8c51c5013949240460548cd4a01f162c5fd500d8b6e28940548a4d104a3342805c011018916de8008a2d015216dc5265009806232ba803d001145a02a452687d70b6f16dc2868cd0a00b18ec50a4b85845a2e12801ce63143932de040807f0dfa32da800c0a9193d3ffe32187809ffb0cac5fb4ffb912a23da7fcc07f00f609ec144827f142a28643b18a39028e19740d64e4f852e355a23dc47b1c9d3fde0a082689feb18f401fc031051200fa402c09704d1156e16b834a88db11b423d872c815302a440b8a490fae201440d855b14a2017c02e80610b163f725aec64716b931a668a8a48982b322c50e40a98f1202a4040807d0bae01740308c688ab7207c5128a51182a0c443c78a208153156c0544c1594a2291440f8a25100e13dc60a828d0ebe1dd451686390a1628a27f9c1df0695066e13c819b04e53fc62b080a89fdf14642694fed921a129a7f5c4f319ed3fa60dd88329d9f188c7678cbe99732dbc4cf89848da3020403f8047009232e43684fe78e361d4a7f2c7671cd13f8e40b8c809fb7188c63a4ecf92ca32847994d078ed639a264ccca90f81246e3118fb490d3162c518484b89e228d2403c4f7100e28f47ed88691452212c30b891b0c8e28541478775130222b46838c991d6d341e42586171fb6201c51e891b0c8e2854147877512ee326442586171fb6201c51e891b0c8e2854147877512fe2fc43208a4510d228a402f805d00c2225c6838ecf1fc31d847344ecf820e28744d4803110763abc6fe8235144a332e6658bce9d5f08ac0ab818c9a0f201c51e884b1236191c50a828f1fb621a45148807147a212c48d8641148a2eb444b8647142a185c038877512fe2fc401888630dca08ac3e3820903192eb611c858e909721a45148fdb100e28f44258ecf12ee225c3ad875f0eba1d845268a2d147228645d685ed0bde0e9c0a088d30122135475780a8975b1d7451c875f145a1d6c5268fdb0d6a1aec5208a451a0e2eb45a74ecf8eb61dd43ae8761149a18e431f8a391432291450a86bb1e35341e054856119a921a6434891a99970c343e14bad810201f42bd85850ba628d2434c807147a19145d68d14900f3f6c040807b193221a44bb88970472341c48d8807145213841dd84150cae332c5224d078f7a020403e805d00c2341a434c7bd010201f402e806110d2341e27484ef09e628b451a8a290eba28e476785a30152174a434cc991fc23f6c03f807d0eba1dd43af8a390eb61d8413d8a2d149a28641468a2505ee0dfc40e8a450dba33d41e38d0710d13f862fb808100f6018430b862707c228a264cc585146a01f42bd80811932174a7efc4a70b653f763c68a3087c310541f084169fb71f5c3f185b714692f8618d8291009a3f6406d80e1057e0dd43cc821117c2098a7ecc29104c93f5e1648a8c9fab09243a84fd38cc63f4614d87809f9f1a2c33d4fcd8fc21efa7e5c9a3109e0d2a7e4c2751eee09ca7e3c0e917da004c04b4e7d9cfa0ada76fc26704c6039c76f4fc584c63f0e17482eb00a53f0613382630bde17c407384611dbf07dc029420184023b7a7dfc65117613ef615080329f7700cc2084fb98eda29c2457c8af13413ede111833700d61c5a7dac4f519ed3ece3b18a989f63118c075805281b314dc3cd80ef01b203127d7c68f083619ea7d6c7bb1f5713642f582689f5312e428585d0919b05a43074317862e23344294fa7901a)) (q (ReplayFast.packedGroup 6 0x20403f87c50caa208c3ac47c5814a27dc5288883072615e451c807d146a017c02e8061148a2f2c251900114821b5c8088a4d1032217c3c68237146228542c0863d0a0a1f145dccbb91c5140463468070a00327dc030805f2002294451e8a450dba188c03e8a35179601743cb8a310b021efc803cee91339400602483e3191615e451c888300be011c03086430bde401c00887992002072c3cb86d308661a1a800d001201b1e2c52650078af228e43218c5911a5400603e8a35148a128c4fb8bcb14a2017c02e80610f2e28c429f84ed130a30cc7954c8b991602941c589f7110615e451c807d146a017c023806100921a247e68f01148a1b3c52087170946319e6e98a3d0c46319a645c579147202941d38a2d1106322c40c8c9e991700544fb85791472220c052805f008e018466d8c8b1a121c6432187810bde0a7c5f3814a9a130e3400a805f008e1a1c3cc81ca991701f451a888319b629142518579147202941d38a2d09f20e2c4fb839300be018438b8dd3147a322c3118ebc991727dc528807d146a2f2c52288f7112e322a66dc5791472020403f8d0893ef336c441ca4919aa1e242bc8a3913ee286452480a5008e012452890010bd63f347808a4514821b3c31c86d705ee220c13d8262a0032924528807d146a1f8c2bc8a3913ee2864281875b0ebe293451682f71fe21eec40e8a450c7240044ce8c2318d61dd450a827b1125400e2c0853f0b5940063c58c8b80fa28d463d8a40910701f451a85030d123f3452284a30ff21cb4441877498cf291436a807d146a017c02e806114a22f2c3968961112e2d3c2c08fdc982b00c4144818e814b02942bc8a3900fa28d46458a3d0bda1a247e68f01148a29042518c1519f2285431e90011a6130561f180a5191628f42bc8a390be2319c62c8c151c0531660308015023e3162800c047009215e451c89178bda3f3448b4d31948a01f451a8a51179634c2633c0a507c6319c6344d318dae332463d4c67808e01242bc8a390bda3f3478086cf1fe2319a645c0a50af228e403e8a35008e01242f686891f9a3c045228a410d9e128c31186d51e6632844b2872d0f122f2a436c07d146a017c02e806119150296052886d1491245e78087890d9d21b630b857914721954522865d142a190c51e886d14a2245c5c48f331a5f1e44520491780fa28d427685791472190c51e83c70c2e1954522865d142a128c697486d878e01f451a84a309da1b7469840a580fa185c1f1857914721dc405286470c82291448b8a410f2221b45284917942a01f451a87f909da245c3468a4d18d625dc44b8cf198f633c2645c57d1915245e03e8a350ff201c4526891712ca308c635491780fa28d466c8cf0814b185c2bc8a39147a245c5229001014a2e247998a410be63c062bc8a390d121ad478040a580fa28d43fc84a3078e13b44bb88f7014a1dd2800c9170ee20f8c33785791472017c02e8061028e3f82195c32b04e1245e30b8a3d0af228e432c8c3f122e29447fdc78919a93fe62768bfa922f01f451a84ed0fc6161448b4fe5802202527e6c57914721a2435d8f009e9734f40088fc89e0301c45264e718b0e1b8c7e6407180e234a2709c655171d336631e8e1299a315f46594c7d90aa3de2038c06100be0174038875b14923f9441cc5791472197403f807b1071319e03e8fee98b30f6c3094839828e20e25f2c14711f70a74131486d8a32201a038ccd1142a01c44368a3d0c2e15e451c8c5d145218f45228c6714a228747318a25041231f44d4420980fa28d43ee85791472317450a805f00ba01842718289020a161447d817117ca0f6c30686d30f7e26844d18cd7109e16bc738820897cb28542bc8a3918ba28a4018809f00fa28d41d38e0309b22fdc043830d015a348c60f48fb8af228e462e80610c260f6c00a83a71726380a436c579147218a43158a4918ba28a2104c53f14421e6c518407199a228541048a3d11f60eec50e85791472190c30686d30c26055403e8a3518ba28a42828031098a01c452887dd1e0216144c28a45133a26844d18e6310e6016466b884f144a04141448767015a16bc0c58c5910d901c66338cd9148a2894144807091f728541048a3d0af228e403e8a3518ba28a4282803111f629146338a5117ca0fc41c98f4b14392f1e0aa8bc69e9715e451c86430bda017c02e80611cc628947a587390f020a547f24f4b851201f451a81050af228e432185f1024e317451485050062027c3078155031613644518087185202b25f2c07d146a16147fd48fb942a082451e85791472190c03e8a3518ba28a4282803100be01843f984a307e623dc68d889712ca333c3968a250da6374c30783db002a0e9c0ba8e0317ee33641868c1f14a1082603e8a350af228e462e8a290a0a00c41e38be5148a128c47d820897cb15e451c8be5200628925f2c5791472195462e8a29013e2f94528880918fa1e025f2c07d146a0a2408283c70a0a00c42c28be4841301f451a84a30fe62594104872c9353190c3c2420980fa28d465f86dd14821e44528407180fa28d425187f30a0a00c403889a9020a08d4667896512d625b402c8d1b19ae213c0c6818f1c520fcc2da85b306a60d4478b820903c2112c7874f0180fa28d42bc8a3918ba35ec5144cfd8242053216ecf4b05b932de145877499031e2452645799902) (ReplayFast.packedGroup 6 0x329e4a488ad09da16145fd49d58546208c4ea4c9f890e0e3c2194c8781c20442640c68d150531ee320860e98d319143074c678dce2a0a62eca7f0ec62a2262ccc33183d314e1468a74988319943ac423b84761d5261fc24706fd2f2e07c85d6974b01143a8874f048e12dc6a38bc30f7529461ed860c949b344c3974a4981f209ca522c167180916de44b85b6948305cc3074a3d89ca15f42d64a39956e1a745584a358c3a18645704a2d950a3e5c54045439afa2bac2a18afa834b055411381a49453059c1384a25808a0034007800b12dd2886110805d808a017250ec3391e4d28661458a188e271f9c63d47118e2201b4389401f803e3c3250cc507174928563138fea93ef1b5448d498d89ea3c8a4b9c7eb1d19248e3f58ce8922f1fdc73548fd93ae3842469c6bd1e0d22a63fd8f1890db1fac6e3485f89da39ca001c3870005212e31f8d989073188c799480780f23de2383c7070c290e661c283988f8b0864724457982423e1a28ac045001a002c007892281030114006800b001e25ca03fc8fd00fb0114005800f001a27ba030ca6b02d62ca202fc045188101760068e32808f052c2f9404580fa29242bc8a39008a28a4030805f00ba011c7348c5d194d01f6030805f00ba011c7f0407b879a17ea038c3ad09b1011e0388a49008e30fc023827b008a28a42bc8a3900fe01ec0a3865f035901c62bc8a39008a28a462e8a2d008e20e450a8289144a22a464f4049861a2f3a023c579147201145148081144a011c454865b00e1011e0238a490c2e212c03e8a350af228e40228a290cae29143fc877512ee225c7fd804886170a44052c32304e101265248579147201145148645147a01f451a8657148a1fe452886dd18f626148068a40808f29240228a290af228e403e804714a2201c02483ad0a29012603e8a350b0a1f8c4258579147217b43e28fcd1e021dd45228d891481011e52485791472011c02480a5122d01c60388a4c814b15e451c804510be28a2040c84b014a29240408a1c814b212c052899d18460c2c2bc8a39008a28a403e8a350ffa1dd43e2885f875a34523e2c579147217b42f88fcd028e4014522430b808a28a42bc8a3900fa28d430b865b14921ff43ba40a5814a2872038c0710d1201145148579147217b43b283ad145902960228a290af228e405284e3190e292414a89ac814b15e451c8045145201f451a808114921ff405283ad0616293403886890bda185c32f86570eea28545228983046a40444278a410f32288416489aa861715e451c804514520eb403e8a3514921ff419c8ff1061617b430b865f0cae1dd450a8a45130608d4082884f06a60b043dd878910610c2e03e8a350ffa3f347808a4519e22902052cc69010315e451c8045145201f451a8c5d0cb620e414a8a2d0f0228543eb8105010224ec4278765149a342c522823513ba339204fc011028234f2040c07d146a017c02e8061010216bc2a6853b1fba2932040c07d146a16144368a50808b15e451c807d146a020403f87c5144a01147e6830b149a217c524865519b617bc3a98809024e1b4c528809f143a029450c8839052a28541448031041226744c2420980b222740c540a58616338204fc85f14920c2c5268767143220e450a862b147a34a442f8a490af228e40228fcd0caa17bc0a088390616293466d880914a2027c3e28a25014a0f8c02f8061074e234c04884d507b608240ba8612910736341d8485f861633521a3c3c71d0d0c2e03e8a350f8a28942bc8a39008a342c52487fd1f9a017c02e80610f121e343c78a51146228842c08e9f133a308c18586170c7e220c50a430b80fa28d43e28a250ffa140c0228fcd0af228e43ba87610516286401e8a14808b1f14512807d146a29144fb8a51061629240228a3d0c461b741a38a4d200e26321a3c9f714a20c2c5248045147a291436e807d146a1f1451287ff00be0174030901114821e5c3cc8a311442160429f8f2f12050c2e4fb8a5100fa28d452284a30f8a2894281863919aa01f451a87ff00be0174030878b0f1a26345208a31133a267c4d086d70b02308c6898cd70eea1cd41a385b2808b15e451c80a517960e9c4fb87c507c601f402f8061008a20bc3c5871718cd0116022885f0af228e45e586430bde027c05283a713ee29443e28a2507c6017c03087bb0efe1e0452683db18b2184c629820902e9011642f857914722f2c32185ef014a0e9c4fb87c507c601f402f8047008a01846848c810f021c5c12d878b061534263d8882e99170f1c1f68b6311ed32062bc8a3900c2319e1ed8dd2979727dc528885f00fa28d43e28a25148a1ffc25180a507c6012451683b109f201f451a805f00ba01846338a4d2022290468487970da62f2c5184c6780fa28d402f805d00c21e2c3c68a4114621b5c5e5c5810a76310c2d649f79a5e29148088c8091073c6c7f0485f808e012478086cf0f12291442f8a490c723c04520868900fa28d42518d3090bf011c0248f010d9e1e247808a41008e0124367868900fa28d452284a3014a0f8c2bc8a3900be018438b885f07620e2c633485f9e02017c0308717148215e451c80a50d1201f451a8a4509460f8c1d3885e8f8b0f8c2bc8a3900fa28d402f8061110627dc64587c50d123f347808a4514821c5c251885f87b634c46e9862314791f1644185791472))) (q (q (ReplayFast.packedGroup 6 0x2a0453e8a8b150a29dc653842685cb19bc1729040a1df195484650ed89161d52846d08d20e31d9c8385081a1822cfc8408b40a1d7225c5d141cf80da01ac008879702e2049472481cf009a031429b848709163242870c06b0f3601b43c98337066a0ed400a8011061a0ecc027805108a6116406285370f2e1e342bd8591092239240e790e121d642943358f9702c604e409250eb86ba208c3aa878306ae133c874c26521cf3e5c872cb210ed62a22600cb2d18022b9a871ca7d0fba2a2a870c617218e43043e190650e232674650875d219d109e5408a83107229da1dac015076a17a4388842721b33aa486f43678ba20d9c2e9509f8eb62ce2388c3b50bd21e6c036806b002a1e4c19b90d921be195475480510e2215ec2c88797039e04940aa878d0cb6195430b90a5212642746d5909f0eca2bc46718aeea1bf1e3483c50dda00a436e14882628e2301ac00a80110f2e14dc38880c5009e0ec41fd8405092543662f4806d002a1e5c32281710762049402881cea1031fbc58b43b58f3601b40358015076a101c3c98337066a42045d9881920f5435e3c6907aa1031e348404e4d9c9a43566508763219d434e7cb8aa29c9b26743e187c90fba3932868cae51666321459550cf96362c646428adaa19b4194865c75b20cd0d761b0835d0ea9430667490c1167933a63ec87e3162911462288ce89cbf397c59850c996361b9c58c428185021dd2863cb3f0eb62d02862cb3f21871d7459150c18fba2c4a85fc763163d42f659f90bb8ec22a2a85cc2a11f85429657290a5167142de1508262a16b1d8c59150b38ec62c72858cb410b0a2c52857c763210542b62c28b0ca1572cec2c28b10a1532cb45648b0d14ca2c9438990a79bca3dca852cb4116662c545958ca71071428e59d8b27165e4264850c6e719e9427e58b8ae715f22cb42a68f30a13b2cec5938ce3165d426e5728b39166627dc5955099964e0f1c5705097964642563b58a8aa0f741ec590876915ed424e8498b3b0fba2c42849c7db0fe62c5a848cb3b0fbe2b3283cd079211f1d6c3b28af4a11b2cf43b08a88a117161458950898ec22a12843cb47163d421636b8d7aa10716145855081a0f641a283fcaed0eba2bd283ec7f50fe62b1283dc7630eca2bb283ccb3d20ef1d7c57b50758ebe29e2839cd1315222a7c54e8a9b197e2a5a838c75b150d41be538906d8ece2a8a835cd3116722cf43fc8b14a0d32cf4833c75d1641419658f87631679418e2018459076141863ad8e64a0bf321c2e9505d8eda25d282dc763123d233e32488ce8613013c0288308a0b3051c14e826aa0af253c4a1503982b61bac2fe4f9f801a40e2228cf9f159e1f7c59f439d873a10442288390a0ab15f427784e0a0a7142c82548d182762dfa18cc05b11a20c62828c6470c1d413e0588b66a09b1fec1458dfea097191466a504994da2ce45028b14a08f059c13c5045865a0cbc0074f078e1a3c1a7acc6fd1eb1410e0b59041852e09d281fcbc30f7540f63f68b3aa07708543aa50398016003c49c41db83b608bc0c750378642017c5da503595a61fec59d50338eae1d3c0f8824aa063223c42b502f8dfa20443ea502d8526355a815c0e3022140a6149900c9b0705cc02e870d1b0529363468a4ca04f0b1c6d05025884a124c22c83909843141c31d8c211ee53d861f88f6107e9408e0d581a903da093a514c29314512ff65fe8052a04334f404b804d029921de147803110ee1dd280fc1ed0499407624083daa037092c69f50198282099a80bc173065a09c280ac1491dbe17ca610cc210ee9404e5968a6f151633e45915011842609327a7c6ef1e9d28563738a14a01b05ac13a500585ea0bcc0295001853600ca7fdc6670a1e0a6c3c24ff385263b7a7f8c28d151d03ce2ed80f30ba13fae28786611a693f760f481ce9f9b193c0144f738ffe3dca7e2c13b0be1338e3738ce318dd3f0e09c82629baf183c6eb86129f8320943c14fbd8522367a172c17102c619ba171c2e505c6014a178c64500fd0bbe17882ef00a53eee20d8b6a9a5b2fa46964fb18552098a7d0c58b1f6907860f18ff283b707840ed4f978ec63e1e3b38a7e9ef33de4531862916313de630d863514c93cbe589853b160901160228fb09e4f01147de4edf808a3b7a791c0451f893c7e0228fc0800b01140024f19808a3c7a5f4c04517d11ae602286b89e2701147894bf9808a2fe26b3c0451acd0036022800c80170114005400f808a003a6a4c0451a911b2e02286ca9a8f01146a346b1808a1ac25ffc04517fd269e02289a6978701145e14b87808a2e1a5c0c045170100ce0228032806b011401a4b77808a2dda029c04500a53c3632586ff1e0f0f5c3084f01960e27445a04e8d808a158c2af80529ce70a345ad4e6b8f121e345844e6783ea09a2732c045001e3992724c48d09223242719ca2104f138460228d490d9d371e02281471e3617c42308ede9a9b1b743118d4c9b3301147e14d8d81d60c1a6c4c0450c9e3eea6bec045001e399a698cd310fda1fbc5884d3196261fcc59b4d2f8fda1fc45664497878a125c1f94d29844205d268ac4d509b2142c1d94d0b808a15942b480528da31b7436880b29a130114006800b001e2412678cbf7152933a67d08b3c99c32a9c3f28ab899b71d9453c4cd5808a0eb472d85ed0be227cc23181f500a5) (ReplayFast.packedGroup 6 0xf1c6a64f91966a2b9c59d8f91165943ae846879306ce02548758152a2971d7c3ad8af6a1d734ec19a8223043e01b48a286150b4214cc228830d0c2e452c89290eb20ed452e20384050cae0e84415806501e644de0468084a1d71d6c89243679a761e4c19a806d192e087c111833102a60c3430b85370f1a43841b384d5075a138c89b845104ea09ec8a28615224a1dd43ad8977166643ac5a05125967e2cc45718b2917460f1c88bcca9190541268248ae4a0d32a8c796c7651525393655f8ac910722b3269dc06b192e43d21b3c7930662054c2f48095066a01b4111821f06ce004c13a91450c2a41e432d8ea917260b943be877908b21742334c2c305710d9e19a806d192e14dc870821f044617a403280d9018a0e2c1d083a501ba1854134908d0caa0b9425e8f3682a71e6c0a9435d8dce1f220a9c78d21ae054c04a879320d20d741b383371f6e01b410f8d3b0cd24514866850d104a18543c182a306be1014335466982a60d9c88b833686cf054c18f83670cd226e4796466986ce15ec18683930c2e449420384cf219a0a643348651214a393485a4669a236443487d87c3133a267c49f8d130cd2049c13390e6a24b0d9c2bd8393219a0a645d9835b2296449433590a51f2e453e5c9819504c5452e88d910d061a185c327865121f61f0c4ce899f127e344c334812704c6439a334c5e30ca72b6c58d8a631616336458e43678ca626e41b384070ce2410c334436782a644f464b847f06cd194e0a98653219a0a648a58407099e19ac8529137032a099c7cb514ba27a449475f4653863e054c329864f1d7e44f489b805d0c12181c24984590985194e329913d080e410c3384653992e0e3475f80670ca6452c4ec908ca2970a44846513da29e14da1aed0690f26054c1ae914b066e088c10a8d3b227a433479e90d298cf319c54051518fb22a8a8a7d0e109a9452e86b906906ba26e4866512f852227321aec79302a60d7419b806d0b4234ea1aed0690f26435c0a98095225e452c26785a10922120c1ae90cd10461d541ab90e8a29b1b9c80387c8a29743348a4c823176544be89786630c92208c7bb9137176544be0a9912f21c214dc64b838d00ce0244878513f8a321352834c79321ae054c04a83350662088c10f913f20d2451e5c990e6a0d301b48a290690c2a19a47cb8407073e13540488064a28b0fec89d514185361e0a89fc1530f260cd469d8215044601b419885a1227a43344108c0d21cd44f62de85bf0ea944565588ac71646298c585910fa22a3a7a0a9c06b02a534ee3c990d7061a01b40348223043e085464b853721c21354203910f227e34ec286913c9a77325c29b90e109aa101c30b911b22821ddc3be8d3b06fe0374062801307b618548a1d0a5216a43fc86ad0d513394506203913ca27f101c1989137227b19a430a913b87160f6a89bc77d04e9443e86b806921c213542038215043e088c036910f226e143487c882708b2173c1d980130716031430a80dd0cda21048465137a25a1d541ae877706b60994846510fa1ae01a487084d5042a087c111806d0f26025419891370a1a443c846513996661b9c595510f80d2438426a850d080e443c1c58615178219b2887c06921c2019468a80bf00a244048875137a25a1d543bb882ca26b3ecc551507da0fa2b343fb8b10a2671dac59051318ed62ac2897c4d5080e1462896c40508b212ea796c5911e59053e0a781f89ea319447a8512b8016005a796c00f00163cb47324b5396a62a82894c7e31621449e59d8b170ff22cfa892c6671f91448e40e8754a0ff41fc890c7690ebe2c7a88fc75d167d1c463888b3f0fb62cda1afc36106bd438604190e0a23b2ce456887ff16290d7e1af85daa237424c5a08b390fce2c5288cc069222f01b42d05113880a11641dc510f818a020c5e0814d04d1440e06c85d2a203013c0288306812b1e6c04a503d96822ce43f48ad0839f04f40fc4095839e054c006821b00be02542f481248e231f6481e43b58ece2a1a0a9c0f901ea440429b40958f2e1e4c10d821f00d2440c0e780110726185c64b910f076a101c3888125024e4344333866109aa1e3488987d70f06097c0a9804d0129444e87d857b061a1f0c4ce899f127e344c87b8b2121922c745318a9913f21cbc18f9109846a2b1a87bc5e30ec64422868c78d21991c4687b8536876b443c0e78c970f26085411180692206005400883b3009e11640628537076a1c4486887d70eaa19ac0d087830a1a1682868c57b0f1a0c3430b91130f86267465090d521a144566f28972a2271e3487d51118ec62d02388c57b0f1a0854111830d0c2e19a43aa87d720ca430c38887c2a21f088c88783fb18a1443e0e78223002a0f6c628510d93f24424590510b8fb64242884cb330d162ce2875d0eb1655441e59191058ed22be2881c1cf21ae17a41da91018f2e325a87fc7c30f8242ac36e90aca1fb1d9c53850fba16a2d0287cc8270ea90ed61da90f581f203d429b43b5801a017c10d8124839f1e6c1da8793039e101c1d683a900d601b419b90f5066943de87084d4a1eb135487790f38f1a439a878c78d211943be86e8093027a014a870c0db0189073e035879b00da1e4c19b8335076a43842f483af21ba1e340e742e58caa43c20e7c79700d601b419b81cf066a43bc17289b921e34294820c767084f)) (q (ReplayFast.packedGroup 6 0x1e4c83c83af0bd227bc8ba83ad0bd2185c8f590c722be463a8f5c06b075a0ebc25e8f6923d32e1c84649efa1a21e4c3cb9079075a19bc03583af00d21c5c2f4825113de473a8f3d08b167d27be03583db00d232444f781d10186442c04240ef8b2a03bc29b51c1a3821efa8f2c75b165546d68da8c5f1576261455740ef81de175a8f1c3110b0a2aba720ce41159934260408d091d3e3e7a8f0c29304c5477e8ee90d09ed316547b451dd875a41e275ecb2515be37dc75e51db961a218456c51d98ec229f28ebc73503be1cb28eaca5d1bf62b028e9c4f709d62bd28e8c2d5154d473e551875b1541472e5488a970946472a8e6ca9117f62a6a8e5ca911d7a2a6a7c1c0e71f0547266d88a32826b40c409a51c78bc61cbc884d10914c547168d690c2a387153458651c195361b7454f471980d21c628dfc767150946f60a18262a3771d9c53e51b98916325a4f7cc9113dd31464f78c51220616542c8800ca36f3dfc1bd4f9d821a3e720e7c0930122401402981cf00c546d65698c4d158946ce8708268a3632cac5fd8ae496872d0c55051af961e467460f51ad8eba46828d5cca90f9146a6380824121f1469e3b18b2a96a72d4c53851a5880e10142e851a38a6e174c077913ca3432ac41888ac6a33f2aec1888ad0a33b2ad41888aca97c7155c5f1519b95762c545688d93151102563cd8094a333466436e86d71649466659386e7165d465e14f8264a32b195433083b2a3270e9c83c519194ce38a456f518f96622b8c59b8b13167a1b5c8c6c68d1af5462e8c38b15167a1ff45685189855209928c3d187159e1fdc58951878fde1fc456251538eb6289204ac7970129451e5458a851502454c53b4f9589963e522aec55d21222c443f48ac4a1231f9c3f58acc8abb2c5c59d87ff15a50cc63b68a8a84371f943f08acc829f15740294095829e17a404a821b00260e9c3c9878d21be190c32e833119b540f6848903c866343648a38331052a3d2a8c2d1550eca2b945958b3922a62d028a1caf122862be28a3c0971e91450e5d18aeea1b303a407582688437053c2f4809508be43642ab83ad09a2132c2b08793228e450c321821b06623d24172421b8c860eb42f482e5000a086a8c1c06b2305450e2b084d10bd2450c1988f492119450e2b084d10bd2423474682670a5e09a4136808503d204948a1895ca28f1e4c04a90d90ac213440a785e90c2e190432a908d228e3d2419851478aae158484083ad09a20c34892908d22873a342b0826704d209b40f481250a5e1d6c042896ea2832ccc5728b2b10722ce282cd00520b143660a785e9012a117c86c50758ec241d2896cb13166e1ffc56750f795e62bac3ff8ac098430a346105061a0c234be6978b370fea2b3a830cad1167a1fec59c414f8f2e053a81dc0f5010a018a165c2cb059229d27bbc00b20c13bbe7cb90a486ab4014135421f844640ea0a7c793012a435c2b084cb09a2155c22f821f029e1984873821b053e4014132421b866220bc606414f843e086c04a845f1dde435c26587930ac23a342688557061a185c1d9801506aa446c7bb814f2285434e4ce8ca1219d053e0e88651029e3edc7a8414f976644bc1b2835b029d3dde19a8331105e01ac3c1871704da0a6c30a866a86ab074433186491eee434c12388230f0630d41aa814ea1a7451c198436186c22c543f58ad086c31f7c3ee8ac4843f025486b85612199086e04a845f1dde435c26587930ac23a34268855700da088c10f8215225a086c00a839f0c2a43341b090d30cd642947cb81431e91434e4118ef886c30cc41b0866b105e45021b0c6630eaa1de47e4421b812a435c2ab845f09961e4c74685610726185c1d990cd0cc2199c32790f70662086c61a90d284370cc410a821b06b60d840fc90d3027a276403250f7a236085410d830d063e20bc87d8c0d21fe0c0c7cb899d03f22c8449f812721ed460e0368336a303003c82dc00b144a003482d517d90322eca891c247224502563cb8094a2ef366413449c19382247a69dc941197b2c7c5cac76b150d25063b0875d14fd0d9e3ae8a98812b1e6c04a435f99522e8a0a9c2350fea1b543468940812b1e341b38d3b02a617a404a8793172a0e9c1d683af22ee19548be833700da019464b84bd197a46042d0850d104a0d7c3c151818c8644f48bfc50d05c945f6321800522f726e41725179876a2cf28bbc153172a0ebc1d3879306ce34ec2f4809522ee0cdc032908d197b401465e517782a62e541d783670bd245d6846800585220014131517396622b8c5948a6b0dce0f1c137c03104dd0d1e56f8a67068e2c925cacb9520d145c63b28aa2a2df2d048b6c76515f1336e8ad876719b545ae5a091698ece2a2a8b3c7d916662cac50a8ae4972b0d9c18f8153012a41e4321865d02ee2e528b2c4c3092501f638b807c89d313cc2748ad4a2af455c57c47118e222d0459e87e1167139467288a8aa2c7114c1c683b0a2c32acc36e8ab6a2bf1d6c551515da00a09a21b3c78d06cd43ae15c8ab886cf0d9c69d8793066a025410a821b02a617a487583a7075e019488585330109442e048808f060607e402950eb9a761e4c19a821f0662054c18690eb0caa190c32d8b932216456e57b91598eda2a22885d1592123424488587f515a545663b29154a2af139c573515595f22b545798aef22a7) (ReplayFast.packedGroup 6 0x9ae2678782839f03bc8738be322f60ea40bf866701de0a7c80289d9039e1344746826b027a27020e7cbe322f60ea4802817f053e101c03e809509aa024c029826303ce07b41ba81cf02252f8e0778be321cd3a0e606913497c71e4c03e817f080e20bc60680ef226901f60bf917b01de1e4c04a83930c2e2f8c2868e830c9e19243288ebf076611648d18591228a01f48734c51a40605cc138407d8a1a3bb43cb91a30b22165403e857b221a3e540488f3d18a2019481e86d3191a049c87d8a0f133a267c49f8d130bc6471c58e4e8382fe45ec28680ef17c63a0c8ca8821009e11643c191ff01e53a0e0bf917b0a1a3bb40778be31d063afc1d9866b08b2468c2c8859520b6439c28680911e7a019488090b89d0705fc8bd917f1d0626e48374e83a2fe05fc202917b0a1a3bb40778be3012a41cc04780e10bb6174c3bc85910b2a416c0328e8320dd41ce077817f22fe10148bd850d17c60254839517fa2f605fc2868f3d02fe45ec2868eed012603bc5f18405012a03cc3bc8273226945ee077907aa0e741bc90182729f2b014414a8f111e7a3af667d910104c503be3c680ee8a6346646a9899d15360d5668d8ca1152e3af464190991a36472a077c17f0cb6190c32a85e90f2603bc1d785311f2a13441aa85570cb6190c82fc79705c90d5682f829f06a9417e2ab882f181a1e5c506d11b20e514c6077817f0f262834298879720de196c321917a8a632834077817f0f261e5c82f853120dd417e32d864322fd14c60bf879301de28343cb80950c86196c17284d5075e196c32a8e810a62440c29b8595190e176c3bc82728a63325c298806b08fe417a506c0ef075e05fc2f48a0d240b0a7c8028262941b03bc0bf85e90f2602545fb92050f2e481c32a865b075e440c321903d141a41ca881c4bd00d6120c89e4a0d875e135404980530122190c32a903d0cba17a430b910301e615ec3bc8aa3151a098c5528a0d03d246644b8899f024a344c0aa909d153a338c3468a6519362b22902c09502fe1e4c2f486550c86196c0778bf70f2e325c035848908fe4814903c4cf0efa099a902d03d09aa024c08885d320e74294552919920e646d2077c17f0bd21e4c754879701de336a84dc8250ba215ec84d52038ef203ca077c459009e196c8b18bed0cba190c32a85e90c2e480c14f8267240a481c3bb84e30a2603bc87085370af63e4484d9199141226745488ee91535481e79e911b22de2a8c04b80830a6e15ec8398a08a40b0a7c7a55203809e40f4880880504d2098c0418779052a1df4079853722de15ec5519073141d426e84d8a930fb6480657084e7214547fe14f90e6a3fb2c643b58a80a3a31d8c55851c3957644763b38a7298b341f488e4251a3862caa0bfc78d04a2117c86885e902fe19043228bed09a2155c3c991fd23a22b8c59b8b1309462cfc55c906b0a722b3c1888b131406316479551fd8f2643440bf82510c8a2fb422f85e923fa423486e915ea3fb155c32286410a7241ac863875b16722c545728ad1233e47762c28c591e4947468ae917882ff0944868879302fe420438885570cae2fb20bfc79304a2117c86885e90726185c8e886570cb22fb4268855702fe2ae45948b3f211a4574567831116262b8c59f8a0323ce307c2d48bfa82ff155c50190c70eb62cac5368b1515ca0f1c2c291b1123a22b44528b6f13020fc42ff817f0ee947463c9825121a20e4c30b91d116522cfc59b86dd23ba2fb457185571626128c5718a03191547ee56791f9a1ba2a828e8c25121a217a48ee8bed0cde13448e851f78dba317a8e8d08d1eca457a165c2cb23a229ca128c78d04a147d66f28c5ea3e700c46fe51f18ec229c28f7cd53151947b63b08a729c833a7c72087bea3d72a2c8f2ca731d3e29d2128c251239d477e1e38a90a2eb2ad45998b0f159625cc53342518f264344128879720f2185c2f486570c820ebc84690dd08a2431c892875b15a22cac5728b331ce61b9c5b2510b95520c4455f497b8f8625ec8ce49ef80ba09da4bdc6e71ed1094612891ce91f71d9c54045d58d1a1cba29ad00511f514ce0438268898725ec4ce4347990e1752128c095033643442f49079075e45d486880950bd21e4c3cb834723be41e41d7866f13de130c64e8f6f04a201f40e8806704f2442c3048607010a14d429984929903320454249efa1a202542f487930f2e0d1c8ef9079075e19bc38883930c2e32747b7825100fa07442c8806704e609e4885827b0c12181c26a808509c614d42498495218e27bc3ba8b3115c629ac59e8b37159e1a347148ccf232306fc4b549ef92fe25dc68988a5112e46444f786d70f821cb4346919e93df2b847148a68868f1e5c3c990d113de41e41a391cea2e72a946a88a8c868f0ebc2f4917500d2190432c806b192e025413c8177002209cc13d81550cae0e4c30b8451068e280c8639173224b2ae48c79124a2e71dd44bf897716de225c8f291ae868f114432086590cae185c2ca80d922e61d2c1a385d4a2e71654228861722060d1e27190c722e61dd44bf88a516de0d1c8f2cc6f23c947a63df8a9b0dce2a728c7c311159d3da65598311159127be3cb806b192e1e4c86885e9012a41e41d783ad097a27bc323819b231e2a848f48f690eb642928c7c82b01de1c448529073218e46648da5073a0e6267a4f7c79721a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138c1dc523b9b3e359c91cc1411f9148de4138291096e1d342589005206e0dda919d03704e540560289014a3671e348af8977112e01243e050f18f1a1e6c03e90f1236648cc0a385f322be48d67f9910123c148ce3c6879b0cde427c8a5875b1da2467c5688a6d18422c528d9d0f10f1a01f430b8659246617cc35f91b30d9548ce3c6879b0f2e05248a5875b1d1a2cac599919f15a229b42698ba30516138c261523195661b9c55a522f81221362916c2c124570a241a55227965e2c3c6fb872c9cdb1d84736521b92a6267a909c507077145364bb88972299482e0a38f130be511de2f386b71dbd11b6236847712ca32846414b658dba2d92902c30d033546ce83c8be381262f8a8c2c33b121e4612758c15b1d6146161f883f3088a12a28abc0ff16d501f62f2807ca29b42c48e35129933a32843ad9140a22746643e0495d8af61c4459b8b3f16622d3c4ce8ca112b940d65958f99878e2b92777c4ad0ea9399618687c097c73a3426c495d96522b8c59b8839166121665998cc116710dc62e883710ba515660058e6481f7043407d414f8ab2053a27fc4e719ed0ee63ba875b051e29b21bac42b12b909462158970825704ac0ac885881df40d427d84fe812b094422f807d22ae190c32786490ca20ee41d984cb09a215842ab8015012a439c14f89cc812b1e4c3cd90fb06ea439a03eceef00fa03bc04a8be3194903be3c687931dde094422f807d1f321e6c07783a1002617a4894911319b640144025129a1b2336a889d03d230a45bc8cf876515820c44555426b84d605da777c78d1ddd3bf677e8052a1d32bac2518ad4a1ab172c1bd50858ece2a0a777d07900fb1e4c86a82510aae158474684d121d242143cb879b00fa0e7c3358eef0542050c13350e9a1aa094432a8561012a48bc89a50d584a215848669085874e42121dcc6430c9e0ee284dc76d14e9416e3b68a7c9f33195433083b89ea342cc59c4e8394c62b6c7418b0a9e6f46fc59c4d3d9f322a02652cca514f21da453f4c738ec6482c58c4a29962a14d63b18b0a8a631f8489443a58ff22b32135c219242508ee382823a84a302548428013071a455c3cb878d04a214dc3cd8793145209ac29a907b2236004c1c986170bd20e8432183a519b645bc90d8bf7214a379c2988765155514d63cd853701b23cdc2028459097a444c03585e92366336a135ca29071a1e4c00a879b0a6e004c06c838b074e0e7c1d18c731a7a194477782a11aa202ec02981430a6a099c417826a9aa303148708f89009a3cfa69ec66b1a7a01ac03487171ea134f629b90e11f1244f43be90e898e7143488185d2945319243318655071a00543cd8013145201a40bb8279226928a632a8537018a43847c4804d1e7e439a128c7930f36489c842879722ae0254128806d00d21684514907b14520944036857b002a004c30b85e90742190c32e83a51f2212f4639903d1a7a336c82d909a9a7b0a647e44c7380da12f432e857b0c2e190c7c891c7133a268c650884f228231cc6588cdb17ee416c5468d51059243543bc8d3ca1ab176c07e89fb069931ce9028cda98a30a7c1314a2984a201a403685a104a201b41cf83a3097a0e9c034857b0c2e143426a8c730fae209487d8c510ca245348738a291f65314687d850d221a19ac873809318a23ecc5998a6d233e2b44590898b167131ce2868c730bb509462bd922b245a435483d80150cba190c0bb83a12236094478882e4a1ab48ac88d857b0716005430b83a7073e43ec9188651214a43548e35231a45a19ac7a8cf51245f2fdc873522d89221c5a915c5910b2a003a726c76d15ed32c67268aca86ab1d8c56d4251871600547a88aa5238e26744d08cd720f6185c54b83930742379c1aa8b271bb62bbc1288cb0a4531dac54152278f1a455c04a9085002a1e5c3cd92270c92198432a857b0c2e1e4c89a8bf721f63e5c8a652278cc61954411907b244e1df426789cd21cd489e8ff8782a44b0d845a08b170fee2b4a911c65520f548866068aa4a43f1d8c563514d96662b94595919f229931ce00984d501c231cc088521d981a2a8a90dd005236609a405d8096a4330a4c13251b39f1246ca8abc78d22ad459e8b38b3116522b8c90bc6e71f6940d656a850315d525ee4bd87be8437086c59f8b370fd22b3a10dc21b2069485690a8b3f159e1fac5895215a42a1f943f18ac4a42b2c5c3fe8ad2a427084c0fc44ff89fe2b62908c9330b5d483e576876315ed464e24184910ea9455e842919321993e468ab8f909a2f345c3df520d8ed22a4a905cadb1646433c6538b0aa4132c9459a8adf161e4664903cca710c1472e1258754a38f46643df51959d6e2d828bfcb4f0dae35ba0e3c1c7024945ee59387db165945163b5891ea22b2ce436b8b408a2f209c28b50b990c22a42842c79b00f941ce56386931595416e3be8d3c9f2b1d94577407d8f1a01f25f1cbf7039f2a4c0bfc769153101f6077879302fe025403e81cf21ce193c324861717c53a0e66c8b1a97c71e5c88690fb17ee2a8c3b18b0b163a2b6c8428b1a86eb20bc6068aa322361d8c58585852229073e0bf917b01de02540e790e7232a01443318be310460a7c3c184cf06ea099a5f1c05122022f8c267877d04c92f8e74187791383098c1baccfb1e2244d20e7c07d01de1e4c04a81cf0cd61e5c0cd8fb32149) (ReplayFast.packedGroup 6 0x296a95ac76716813cb6002907b1e5a336c959c29f255a41a41a28bcf1f924ac61ad92af828e4782956c1411e3d4aae3118ee8a4ff20343c04f2d800a49fc7968abb16562b4466d879316824aac38c903d18be26746508aa3052a1e14288879722814aae4109163a4ca2a8a796d27f20f6001466d92ab1e5a0a54932878501b614442e2853722c61e5c80a8d6b0bd94aae002882125514a8e0f68758a4ff49fc5518cdb20f6001495152a9a4ca3cb2953c5130f094a960de896ca5470a5404f8dc71f9149fe3c9800520f6336c3b2922515d62aac549927f25430a546e3529f95d62b0457c8db914f14a766f28c1ea53736842da5265852a1e0206dc0db04ca099c880926481b7020c06d8096a4ff2bdc57c8a5d24fe2b0294cc62b14c54a5e58687ff15914a563b58b0aa52729d43ff8a7ca5232ac4947c76b14e54a0e53f868b150500163c6800496c72d8c4b08734a3472b543b68a76a31b37944364f95933a32846edcc370bf9262e40b92828e871a2c4c5407d958e1da456040058f264a3c93980051f2a01f49468b0d1bb61d0c5958b2d164e185c3cb8b2523324632881d10323454a3e00291a6a0bf1d8c58c4f95800a03167ca8b2a800b1e4c93980c50cb601f4002928f251a417a947c00519b54a2e18f824ca47346441f94a0d812a134a38ccb390dba2d02128cb1d0dba2c8a06cc06b0e31031687380058f2649cc945923900fa4a345f1865d0cb600143a18a0d245e134c3be8777202a014c128853701b20314183806b04c61304785425188ae17cc0a0825081b3036429b80c500d203d4126837c941b001493992390e864a2c03e928d0f2e196c7469015053e2832690c29f1a41103e0178067081d48e60029134a1a7466436a8b34800b4a2c939829521a601f432e8be3202a0014183923904c5001614a90151d1a48bc5f18053251e05042f9845700094a3e14a8fc8a1a749cc94587430f260a543cb86c9012a4a34869850f1ff6134c26b8c0d0abe20bc8778fc8a1a71e5c3648095251a185c86990a4a51b155c28684d2a2570034895417d82fa17ea945d27320f61974945928915454a2e939907b0cba3cb4944c2952413027c7e44de7a2de446c6f39209250f2e4c5fb8155061a0d7c5b44de79bce42ac851528583da07bc13452838a22303292bc00b24ad4a06093808704cd49fe2c2910e8e871e5c3a1527d823e00b2423c3c7108d445e330851317651d0e9398655234e49cc3a188230fae1e4c3308617222e2aec5a08ae522722b448038c5ea22f1d0c93988230fae1e4c32a86610c2e445c85a527b90e600c4282828924f3041405651178ec62b6c1e38b1b222e49e23a1d2730caa1d0c8d349dd93ba307a3a1c7430f2649cc330861724f62d045728b15227242c41e384ed19e9300661b8c00a4f7185c93986610caa1e4c3a190d38ec6434a002c0050abe14dc06280f517ed434e5918b1b16161f7484190d2a4f32c6c8d08ba2a44710f42544743a4e6488c2ab850d0ba2134c3a18094a4ef319c54550c9a1922c8a93acaf10dce2be28d3d1a71631488e91192738f26053a938c1ed03e60dea937c7fb0ffa2c421d2c3a5158938663fe8ac89ab70b2464d8d5b0f55160e27c84a316521b5452389e310c20f1c4a48ca119ea335c4b285830e6a475c082822d1c3216d24a6c94d12c149b60a485f2a4d72adc52b8c9b154d49a60828b0ea4cf2acc55b8aa91e662ad27b2c1471ec949960f980dd00a5050e0a191e0a4c72b341618a848e2b01ac0348714a4c30a44138525f8bfe25244568bfaa4bb2a8c1a08a88a4b70d044b85259947648ec5135257801a003c48f5253a4a62b6a92ac4d9139a099c09e8e8ca4a72fec58c525195de218456a524f821e175a5f1c04d17c5237e46f8ba2a49b20dc403524b88d63b5a924c28714e5491e1898da0834707cc0f781a2881f12fc2075245892a1cd28fbcb3915a247dc55d40e381c2038c1324e3581f238d2921d0dd027a3f22920c6c305f21eea4b4c00f12d148fe0088096a47b0a740a181a2a1a7434c6b4523b80f201cc1e383f2a46f14045715205933a0d0c8d9c4e717f5459e124829d104e40141bb5151a3c22a828a6c4f515c50ba617491bc829f1e340a751298512248a378c6f1079e17ea892c07500ee0d426bec00b1af9444e23585faa1e312d423244fba39228ac27d8a32a117056c37985fc8ab708bc2ad4cfd83ce33f228bc2e70f750dd640d87ba829f43343c6814f218d066e81b8bce829f1e343cb807d0c2e066c840871108a2195c846908b154248dc1489015029e145c6cf922f0d96014c6b3846502820dd228bc14f22ce15ec28b508b80fa1f648a88291246e40540a790791b3e48bc36580531ace11940a0842b12dd066e3c6879b0f2e185c8788b29167a2cc455c86e722262cdc0cd865f14d62a843b38a8712ba2b3c14890791da2422c526c89d19c5257662f8235149a267a0cdc78d21e21e5c889879b00fa19bc8bc895d028e17cc550829323c23d9491a8ff3202a011422b853721c20c840cd5113a1e21e3403e86170cb2195c550908d22260a4480a923b21bd444e3cb879b224943c63c6879721e2453432f915f22521e5c9029112a29b43c43c687970c2e19bc8a5875b1da22c548a69212a1e343c43c6879700fa185c32c908d22961d6c8af9139052246cc80a8e8d09a6)) (q (ReplayFast.packedGroup 6 0x4e8660e8035266d30762878c1ca73f334c2d94b63878e128c5b1539d89ea0f1c3158cf4940b143c333877e8aab196c2aa48cd89e21894502470b8e1623329cdc3db26c94e665bf8e03029601441d8539782d62f229cac8170efd4e4e5548ab70c7a295a810d02113994e4634485ed22194e3e9938acaa71b2b445368ae50bbe2c528eacaeb23aa2bca9c5c70d27130f64306538790460d12607cc0f19594e1624684910c194e0e10b82130c1d086610c821d0c1d4e06542937f8ed62c729b4d36915e5170e2e1877ea6fb2b8436b8adea6f738fc5914dff95a637fc5375379a6ca017c5bb860ea6ef088c38b521b8cf6486c3e05375805a00bc3094d8987ae3622217c3d9085d4dce40c8be6a6e32b64570871315bd4dbe9918a98a6db1dac591536b8c2618341108716a6d31b5c5784e4b9c962c5a94ad29514f94d9e14d8d56a6cb184c510860ca6c7144c5cd44878916121c30653618c1e123c309535f8066105a97cc62519354bd681e8b4116422ce45688a6d0e862cca94cca8f0fd22a7a5cbcb9725322b6a914d22916354a6694c8b18a5b3341c92b4f2d802a380a2c9c00f0016003449485151afa24b41e3862b21410316368879b25b23cb406285910b2a4bd42c992f8a6bb1d8c55d535b81c20dfa9accae10fd22afa9abd34d0bda115c0295057a0ae19ea9aac76916454d4e3b28b40a6a320e4548534f8c460d7a9a6c5f103ea17b29a5c76314fd4d264ed8a3f16d54d1e4e98a3716d54d1623186cea6870a8c41186630f014d063ac874f042e092a99fc69315054cf640a8fd2a67710542098459097d4ce639684a3152d416e82d8aeaa66f1974150908ea6574cac5655333a6662e4a99acaa91eba295a999c05f17ed4cc602e9022a65f0a6c79452b7a56e2c9c532863d15b9026e074809aa65b0a6c6b1532b961e49a46fb85b2a6532b246718acaa64f2c3c5978adf0bbe299a1afc35f19054c965938a650d163552991c76b14e14c8654c8a9d0d162a7a98fc5b3186635a298ec1450bdd4c6e10b81aaa63300b413a5317868a2a7298ac299189d42de0a390b6a627202469353119876307a987d2250f7d4c361948bf6a6171af46ac5309809e01343675307809a05245c053059f924c0e32e82a11b8d4c062f980950bdd3d6e3118f5a8da31dc43cd86d0a5ff128c5c28734940b0f1c50252fb95be18ac53352f18caa3a52169c8091fa62a8a13fc9c70ffe09fc08285b30e560d4c1a882d105a6491a972c72f1a320d4a2a7c54f020304042d74cc5933a25944998cc50b653b4e3508da0998b1f1c19f873493df1b5425188390c4633122e0c5110cb61e1a2c9c29f104a3bc481b82710b823b4c4f740c59e5a164c2bd80c5156629cc5558aa7157a4b943c68abb0fbe4bc455b86dd0f7e26741a191b315522a3414a92f2a5e34b94410865524ca2a32972c78d21af474455d40c5a5ea435c3c680c525e23cb42c9857b25f640f4720899d06863284834829525e64b948d9876515c94b9657992e515a94bf632e8f1aa5f7208432a92a9a4ca4aa455152f19e5a164c2bd92f116762a9414a92f315ce188c3cb8f90a5e714444d652f190421954959d26515494ac632f8dc6a41f0d04550508f828e4ab488b46d18da2423c3c68b3ca2e34ab47e45117835a06a41098178a11f423c368c6d122e1379e61d87c28da31b44577878d25e11b4697a878d0f26445c88d8f2d0af64be46f38b4116721c643df899d19422fdc5c9830d02aa1b442fe8b210c4a4bcc9588a6c9bcf1d943c6920f1bce4aca97cc78d20d14bde1a28a8ca22f208c88b878d15461d944118a93222f445c1a252f58f1a336a979d2651bcf185c32d87971bcd4bc63b28b2aa5db44646a08bf6a2e345c497652ef8542199c3c051719e5a1e4c3c691191a82336c5fb9170a5db3cb496c8a790f2644646a08bf715254bae0aa8f10a5d3499454952e78546199c3c352e58dba4b8e3118860a5c30d145494d338eae34cc3a852df95460a6413b49298016003c0068928a5bb1b5457852db8cce3f4296cc76d0ece1e3457b52d788ba12fa95ccac10fee2baa5ebc4b517ad0b9632182e492bb1b5c4ae50ff8f7a43fa8dac36123693cc63be8f308bbf14142ef4c218ff2308243bc63f10ed13963f384e49d431fa4750526f8c3a218291ec70f1481434e38e90d297c30bac5f0449d8fe6127271dcee11c750b9632d82e49ab71fd46ad495d8fea25728dac7bd2369480e14892b8908f13b4423440f8056103a887c7dd221d3cc614c92028bbf1ffc2ef4e5589f23cc266cc3cf1ca921de28488768a971f9c66c44e589ca152a4f2c62b13c9422e30f908aa0071f748014a3d8a7628f25d2c827174928761568a1c8487090c91e50d38bee434a891c6c3224538462318e10801313b40045241903a49021d2d26f0749291618f8a44a5a30a4447f4fc7891a0f6a7a3c43f1e8d3e362688fc6871b0e347c6404583ee0112419c85510a62d7c9688832a5ab01d403b8352a5a71ad42f752d18dc24b3e0ae85fca59b16146b452cb81160d3a964cad9157e21b453b52c78622317c4588668a58b051c7e452c38f6e361478c52c188ae1b3295fc9fb151d4af63ac8d8f09754aee53e8a750fd62a2a796c78d1e594a4e9498a849ad717b46b58390a573051c8f0836f03594ade95b862b0c4629a295bcae10c4a) (ReplayFast.packedGroup 6 0x2e04066868921b217c49818b8f244a28846e69069099e24e413491770f3a0b048f7851b17e6266c4d089a30af62f7c4a78cd7109e00048e4917508661eac2a8867b0cfa0e1c2388421120e010c0d8833a9b9b19245c780c328061bf402581411c4e1aec91287390efe1ab436994270d7a0054a1885f1255a0a545c0906909c6050486c84cf127245dc8f7879d133a2fcc1a193e68187030c324804b028217c49818c0b002a2e3c3bf83f9203a0f6c666c6ff2065030e02581411c4e1aec32492ad052a2e043bd90d920d2024c26a404b8c92030c009804b1042373489484dd199a3e6c2894ccd809620840618739199944a6025881520d2373602580c30c924c1c46983a700a617b44f980930ef633fe26c804504c9012e0618649171e4994428877f0096138c1dd838b07aa0f642f885ed0d761b2c35e8dcd0a1a2f8c7008bd920661b4c37e9225288a36a467f4dcd81861924428926500960e2c2f686bb20d1030e3249303018649943bf804b261a143c1fc8dcd22514c3680e83db17b205d49b051298c92030c9544bd9a7062f62025c04b280510ce5368ad122522aea061c64926ea10cc89b843300d201ac40488150c924dd498193070d96014c2f683ab08a60f6c70f861302ea4c34061879c886719249ba9303260e2e3ca13945508661b2c02985ed075644ec69f945780da092aa2ac60f26c21c040055427a8061bfc9b244338c924dd4046804f10122054981860b284e0a540ba806d0432021405e80bf08661e74a28c6ad0d0d509e0469426a3730b243d542eb85d60afa89bc0b7226d333637b86490bda46e43808f1b0716184c0ba8ccd09b92886a0186ff0c92184c5108e1f28a22a5c14a926502e2318439c85ed2372333458a8bf728a61d945755453899e40ea666cccd0742144a061c0c317ee021487a808d08be014aa28c77f1042137454b544f8cc62ec2473cb410e321efa23cc8e711de20d4021847923ad513636a87911665512e54b8581152936468de80528d3f1a7c6c8544991ee08e400454478a1a4e52a22c939288705240295441902a508495e87bb0f0207b40ce8369049550fe00a943d823e375a3bbc5ed0eee1eeaa1dc6bb1a1d50e61dd8dd287830f041e28b60984f208c61341018a820402a1bc54116fa07546d04f2f9e5e2bd2a1acaed15fa14ec58545438a862c1c58a853b15ed50ce32887809aa7326c6638d52a863121c21a515786960d34114915696ef312c5ae832116ed50be1ea83a1082135660298be91ab1168657b8b070a7622822cec59d0f261682a0bd417166e24f45894243966e2ca45b48b30847b090c029416982d208f40d5542d87aa0e72672c229061e3392a15c6450bd924e649c850f075a27ca49cc939154a50a6049829509ba099c13285e901d6136a49cd42515a6024c02784e30a1a2c5c0829429154a3d9414a8a6f04ca24e41448f191b322c246d48b41157a14fc2d7893b109e30ec48b54298126013402787d7244a3c646a48fac92731e345f193b70a1a2c5ca128781127220baa12c29f1b3d24e657385050caa024ca1285ed0bde0e9c0a08939154a0a54a13c26501ba0212a12ce1315a604142d280930d121aec5a09225284a17ac5f18b091b5214fc2d78aa512620a545ef826505821eaaa12c04f1dbe0a545525421a84617b4036821728421d3aa11c5ed1b1e1d64a10c4031c01507e14d8aa4a83b07d4029541b8ece29ea9eac81b1f514f3e9e793d4a8331f8455254178a62449a475cb450ee9112e22588eaa82b308c739541394122a92a08c7931549503e0a485eea257003c89553e980ba4fa2a06c6471e3548ae11a922aa817075c16d492d801e002c006892ca8130a3c52c54078ca22142a02c6bf0ea5500e320860ca8032b2456e8f5d14c94ffe1c984c89b272bac5608d9314f14ff631085fc82f3047c0bc5045865e411498cc00b26314fee78c92aea7f3034c6d053f7828e4b0c8f041e783ce0732119c2330d221cba9fac69110653776161830f037239f46ee53f39b421cd26e2c6db1b8941460b59050a7e31a44118872ea7df18e49eec63b14b54efe3ae8b1ca77b2e141a84ef593fa2cdc9ee8b1c93fb27f477a8a6a8c674ef459b8b1d0c662b829ded3bf277a2b8a9dfc62d277d4fb65c0814500a5160e2c18ae2a7d70b1442a53658c864d929f4ce69178235f2385c6510e154f9e2bd84e0a7cb2f3c55153e3a25a2b749f0c6331631368e6d18ac6a7bf43a45794f3395e62b547998aee9e0f05ac78348c782e6231a9eec63514d14f6e58e8b0b14c644244d58ac69ccf01147334fc58cbe3f129ecc28714e14f5e8f88aa0a7ab2ccc59c8a0716554f4e322934ca7a305042f953cf87322e0c7a3444b889611142d65047865a411a9e6c3d5072149e654b9279151d4f2e3a98211842215e29e4caa924de2ac29e3c1491c552fbe5f785fea0af1b54346905710714f163138860827f04fc2f7512d8c36189c56d43a5874a44b29e1c4a30cf6253439653c1890e325c2f6930926ad4efe31c8adaa77b18bc58f53bb967218b459053b9967229b464d8ad0a76f179404a442f885e003a9dacb31163e1a4c59e53b38c6618d452d53b189ba439a9d7d21f15a14eb615090e6a7570e3c30653a9929a3f3a9d3c8091b7d4e9640090e6a74705ac81152679942499a998c94d0cf94c6e9988a212635))) (q (q (ReplayFast.packedGroup 6 0x34007800b003225a4286851112524eac00b8d090a2a03147768a3080330064494800d0016003c02e8971172639a48a2805d172639a42d293ab001a003c005802f0056196c99d850f20b90066006800b001e4eac00b80190a2a188c0118f9f0dba481a011c00d0016003c9d58017003214543c98a31001224745b788390f2224b200cc00d0016003c00c89090ca24dd200cc00d0016003c9d58017005e4d9448f80191f3e1e4c518857d0bbe0204006800b001e1dac92d8e68803300c4006800b001e4eac00b802f26ca247c31784a31a1201bc00c85851eda51940118e29072e31344cf89a11a26335c8eb87351d1e373a011c5850c5e128c47b88a51a36225c49a89650f8e3a3c8eb8e250e6a21540115465975a23dc42f545f853202929d5d3ab1f492f163318bc4984f143c61353ab801e003402e800b172639a49d58e6322894eae005800d001e01745c98e69275651763b394498f1225ba9d5c00b001a003c02e8b931cd21d9c4b782790f1e0cd298cc51128b93426684912b0016003400784e3289200bc01584f509e224a4a2e8968a303003c00693189a13342427a89289a131c749d5944909c60034007800b005e00aca2f8d090ef2104c99d9395075a4602a31c2991f49342668493ab289215548c052d9a5b251869998fa49a131e2427193ab28921e343bf85a31a12159c8d284d2a8bf003c006800b28924eac4d88d07923e01744b88b931a0d4eae006800f00164eaaa2ec6611e3928062598a00a8b3159c26a544989ee15629d5c4eb12e934262788968881f50c4a1d806700c601941d6801712d2103c02780510d8a356468885f30cbe196c28a92731afa052c2ac8a311efa1e3c3fc857d01020a2c9d5899d0f123422207c06700c601941d6801712d200bc037802b003212fc207841109c6143c30b86450cbe156428a92731afa1fe41478a310eea25fc4bb8b6f047241545ce83cd1b5e2da43c5892ca863142c2b38e5aa7d722f496653ab98461d7c4ba834300c6019c03284ef00121dd43ad89290c4225bca1d912aa7131d842ac52eda5da1e0a8cacd1b0686217c8ca530f854216724bec3c7194e25f2976c7850cc620ba0bcc17903594bae2bd91b096a31d7c5a886bb2295153657c854d16813af66998ebd20654b9e3488ecaa5030c34975527d8ec62c1a6d2cdd31a5334a430943e187c201ac6d280e58ba217640728110a4d30a6c6cb5255904a144497350f5945e1e4c52750218b0a15f45528793152937ce6f989a09f8f51244664f5b846a188c2518031020a16d4499893500b2346c6898caf07e617e47ad4f898dba188c65c4eed8b163402766d3b7251932e665c88609d7f14347764ebd897601441254eb394161e4c5f94de7809a15d26a8ca0f0f322a7267ec105154d31fe16393ea96f32d042c08b0694a349a4565459d809631842ce907a93b305c413a459d8b3a318455194550b3b4e5c63081cf009628a43248b8f009631849d78649171e012c0e7802d1d9a4e9c63087810fae26d42ce89d91b52138c5288cb3125e225c6f34a5194de2f345738289020a00c42d7893310e6082494080ac93b32a9454b84e31b522a3c4ec834309c20eec4cb930f0da618324ecc9331965167676686490f021f5c63093a7039e012c5c78a510b3a1b4c37f870113b2005400789b509c6273404384cd0f3643d48b98a99154a1f044ce88730ec631fa4ecc9b513b24dd46eb8171226916764ec89b50b3a183c306927d1f8e0f6c131806b04ce1e6c7c484cd0a6d167600a860d0c1e0e2c1ec8b790b3a276492a84cd0f36354429b4b7980d205d487a84cd24a929464da864916f24eac2438a5096f3012c766864918c24e9c0e78b8f0dee1b4c4da8ebf08324954043879b16f100b60e7804b0c922e3c29c945909ba0a549d38c611d7a26d481089d925da01ac67e879b0f2e43d420c802d0da62de464b8eb296f343ec2718b78805b183c3068171071e00b25bcd1b5133a266c4d18873129e213c8ba8c7f16f22c2c5638a6312e62ac263fca6d162a2b4463f8ae4a1eb43d45fb4cfda8b20a540258ebd20422764976864918c24e9c5fb8275065205c401689cd01261e7470f86f70d620e3c3438cfd0f8a07a41314d719ae22d02976d459052a012c75e902113b2192499982750dfe05c49c4802ca0434e5ca2c4ebd839e516414a8c610a861e6c9d38649171e4bb432481cf0a72516414a8c610a861e6c5c780db201a012c29b879704ea05c481080132862014475e54599e7e0a846309458a8ab012c7d94f3f8a72515479f9459809644d279fc04b0c922e3c6308c39102a143c1d982fd04ba1ecc78c934108b213621d9c8150f761b0c4d386c10126136479f8015076551560e7945928a9516e68d8e28a8b31e4c3c48542a8ab51543c79068a8ab073c3248b8f261a1e3454b8a8d1b562a3c6d49445952604145528a950fd628749f3c53b19cd4c36025907a9faf2a3c7eb8aa2999b0f6c80e806d199944a655387df1575366e6cd8aa29417282c5a04dcd8b161f225f9cafd160e1a4c5804a2195fa1da45744433896e4d020e7c64910421dfc28692650096073a0d8c7bf0187162c54a404b8c92012c00a81411c4e030ca0187390efe06c4288850d16fd06c606194030dfa192402592ad052a00540a08e270e721dfc27186bb0d5a509c36986bd2862) (ReplayFast.packedGroup 6 0x2cb43158f911cc62a92889c8190cb6378a7cdc011191e3e6c24787168dbf186436f91130e594c6e0aa8caea5bb13842be8a94a5b31c742d28ad30aba3d72962ca6f0f1e2af43c682b0a53301ac036833485632b4c11a810509fa1c742d2855d161236a42d7893112762384427852513560ac47b95253846a18f466786890055494629d8b08a41b37a4004433186622be47fd8aa486630cc490692db154948369068c1d15f148363338aa527ee4d52883c81710022bac2c08af8944319745108a990a1a4832510c6510cba14343c480c50cc6185c2718bf7061a1e2c883919914421f244ce83431942494c3b492509443162c510514f85420bdc8a7525b86aa2b9292bc5a9201d493e36e8f8ea46f4cf4549522f95c21ffc55f520792660d0c00451df92ce16b200bc7ff0946005a8c0c50d17fa135472b808f811e018a473c8e71655454e57c8aeb15d24f7c801514d852a4ab4962514581c6044a895c827249d42e61ac902aa047408c034931a9f8b0eb47e250a189ee453282ec4f723a6138c825914c97fb342c5fe4fe18bde17b40a483af00a53f06049856909a93e960fa814c8c5b18b457e4f9f92ce1cca7c2cb231616160457e44e99f0a13a457a4f8589d248da7bac02113a52d0e17b8065053a098c8218b429b23183c9b08716968711740a38b4297972a5429d8a968c5b18b4581445d8ca23dda032c29d00ce118422b845d08c633e49178d910d821e2417b82630272018c9e6839109a600d41ec80651eea05a40058bcb1fde3dde40c8bd49797207c0868bcb06f13dd627183bb053a0bdc1318651033e14643c6881f06ee0c345528f751eee2c143f08b029eef162c2708343133a1f247bb8dc11efb1b5c59b4f778fc22a7a7bacaa109563db63ae8afc80cb40dc816406380c601926c8c06708c233e46c88f1da72e44d26c8c06708c233e48664067853a367c8028d9080cb019c032800a863b146426d41ab85c60c741bd41798cc63f4c01a817903553c1e38086ff00153b8e1eb8c3c9dbb20341a24edb961618c45304eb9964218c45364e698b1627443e487e90da61b9c59b8c3d165139668c587892429373e26984d5075235f604980529aeb142c72d4d51917a33ba684cedd01e5341e35d803c9927047c0ba44ab8b1612ac4e84c4d95a61e4c5614c47865a0cbc783800a841b1efc10687c2973313bc2d74a258cba49fa4f7c65f064d25c640b8aa5153625a43c68a99152a1e2c6938a9d14aa187c4b8866113de2a4c286856728b21e0c12e83b293df2a444b48a991536187c55289758dce13fe2c584fe92e31dfc271851123be24b24b4c81712d2195435d93070bde1e046a3825b0f7525a63c68a95102e2a9454d8a9f12d21b74773829f15221e0c31184e30b1633da4b4caa515362a7c36e878f12d2267465089710f162a749a888171db525c63c78aa515362a7c36e8969133a328430b865b217125a694c91ee925b162c85049299f1e2a9248fc63d17e222946578b9907e124162c589251aa1172632d89b1075a155479384170b923a5a441c5ef0bda064c265845f11051c7e38f872106a523b6197800a8e7f1dac57e45c3902e1cfc2e14559a5ba2bca28ac29f177d103e23084d284fb0a54132414f9ee62a4c8148a5c81032cec59a8b2d13de2b9a037cb27161a324c56e405d8ed22bf2017c29f052a2a3a015cc151d7238a200bc1050a0a16d2007cadb0d162b7a006cd7515d9002e005800d001e005c7cf80192891005e00b855900561f9448f402b802e15648a9891f0f16002c02e800d001e00ac28a80170ab224146be828b010225dc44b802f125a01bc36986d70c2244ac3208f84810324146be80170ab23424007800d00161d74677925712521d7c207897480df1f04186827912e100ae02e800f001600344b88c47001e002c00680170ab224146be802301020a2c3148d0904fa3e7c3f2877512ee225c2fb802f0056261c60f912b12d22744476814f00de0f1c512406f8bee09f400b800b001a003c2ac89051afa008c040828b0c5234247cf87e50eea25dc44b8987183e2744476814f12d244ac017802b00de28964948a251ee901be13e8f9f002e15644828d7d0046020414586291a121f943ba8977112e1f043798723001e0034005806f130e307c4bf88a5146300c48c24a258a163c724b7c6d525f109f63c4827c923f008c04049098c8e184a482c17b120a4fa47d24905802e4e22434c7f910791df66a387ba8b2709243328d5e84fb00645124023802e1564007800d00163df47f040199eee005e684800f001a002c9d580170032008c28a877d1f3e1f9c3f487db0dba25a4040896f04fa4954494862310c22524456900f0f1a23b213ec00d001e002c9d5801700321df47cf87db12de1f9c4b487e901021e2c01187d71a1225c44dc8bb3018a14444348592803324243be8f9f00320204006800b001e4eac00b805d123e35f44b88f6d04fa399413c427d92e209f400b82351346213c750890504f20c3472c878f12dd247e7d2829b23012426a308e688efb0034005800f00ba25c45c9945d1cd10e5e657887b1135029607e8ee28047003c006800b005e4d946834019804600644b494631f81008e006800f001600bc0528f9f00464d9496c40a5872e1df402e80a51f490e5e02e839728be3e921cbc00f001a002c7cf93750047)) (q (ReplayFast.packedGroup 6 0x16043f48105263e04046d051438a223cca664d1d515e62b043f4827f15de12fc2ac8c0d14f2332446a9107912e317c7f94cc995e62b0452e8ea11fe50d3e13f8a5d23aa2bcc560823515f21fa45778625097e2bc46508b6902aa345c66083bb069e332268bcaef04fe29748ea8af30c4a12fc2ac8af119b62bdc78885d5061a258444b9142999347546648aef04fe29745798625097e15640628ae915e2345c88389ad0cb62d3c800899f082a344c922434f95de09fc52e91d515e6189425f8af1194240e45608af90fd208d42ac80c515d2271c271834f15d616045a7917f133e26843488d1319ae04049f951d584fe475440a8cdb20f619545499171852a45c28ead1d515264ae6606877f0caa32928eaca93097e2bc40628ae909c609fc52e8aef23aa2b5431583c7125a2be43c48cdb20f64a7e32a9264a3ab14443308a9324ca0d1466d915515d62b0466d87bd0fd64a7c7f9c78f155509fe549827f20f63fcc8aac78915f1453e00b81050a3a16ca7f9c27f194a41ec99e8cc925de49945778aed15e618647f987e9229e2b027f9cad5097e2bbc2ac80c527962ba26b0ccc7169d33265778aed15e6186425f800d0ab241ec3c78aab018a2ba457889c714561f5c4008819102e441c57c8ac11c822bac8bf8cc9133608b4470894f16fa50dc618427f818a2ba457784bf15e2271c515865d15264cb493487d71fe62bcc2ac834f15d609fc6b088191dba2aac66d8af70a862be40a3868d0b02478468182c113121eaa1a7c4e30fae14444058ad51dda2be213fcac1097e2bbc7f98af3152649a4271932d0fae03145748af115d60d3c400910715f22d3c4d089a319ae213c8aa827f19c605545e4427f84fe29e28aad32d10022be43eb865d27ee2b543119286869f2bac7f98af3152649a4271932d0fae0a6c57780c5097e2bc466d8af70a86051c34691e105821eac13a8bf7131e264c4ca810502aa0c346508cd7109e2da42da872b069d3fce549926909c64cb43eb80c515d22bbc25f8af1102a202441188210a862be45608aeb0b02265c6b44d95903208da25fcd950f16336c83d8ff323aa2b546ca878b19b612fc6cc8aab200a41ec52e91550c86012c83482951e3e049c3c88af315822bdc6018af8a2ab475456a8a5d15de18ac3c880c515d22bbc8ea8ad50f16336c6ca84bf200a2b046cc8aab20f62bdc57c87df06224f2c42391550da62bac35692f10caa20841088ddea3ab36543c58cdb20f612fc8028d9915563fcc52e865b15820b0457b946f15d64fa43c08dab23aa012c40480c515f236a488751d595822bac0828af72572475441788dd0f26335c574854311414fa63c593e919b551be3c58cdb20f6196c288946c9fe74bf46b6c1471fe62a4a25fc4bf0f1641ec6b6865b0a22336ca36c4dd15255186405877e9adb1e645559461097e51bc5798ad50f16336c83d90b714ba18f46ca9473024e35b4a3683b0a8e72bdc3ed907b19b651cc3218c03158251d64128bd498071f6c31e8289046a0b241888c03007d51ce31e80c515de2ba436e93ca9adb1e2c57b87db19b641ec85b8a5d04c617cc2f88295053e1a243218ac11ada354aa36c015097e1e2c66d907b216e0e2ca36879715d20e4ca378af30f162bdc3ed8ad514ba18f4018907b19b617a4a398da51ba6137493286d309c620945608f8f0512247c4cf54738f2e2ba456a8aef0dba3e82a37c78b20f6336c32a882125d112fe3c5907b15ee336c575946f028e297425f804b018a2ba43cc87911c262aac57c8ac10b02443a25fc78b19b641eca37814728ea1e2c66d8d9520f651bc0a48053028e4fa4132808d097e51cc28989a8a8e751cc52e44bf8f1641ec66d814100c6051c0198d95090a45345494485a85e0f5425f84851ba551d652e865b0c8651ce0628aef15d22b545798fc715d5377e3568ddea8e319748478d970be2102401a546f8f16336ca36d3e904c551ae1bc837f042a0932a34c64f25d1053e57c8ac115560c440a74d9395820c4462f89a3109e364a664ccc918bd519e7ae9465998e317aa31c6dd28bb188c9e54d1795aa18ac3eb88151032205c8838af327be2b0411a86dd1a2d454e18888469b2b1e2c6ca50e98cb635626cad07b0d6e36541d5865b0bd9365683d90e919b61adc97e91531b2a19545798ad528ba5182a2fc599001551765778a5d0c562bdc0628ae90dba51728a9d07b21d22bbc8a9865515e6517c36e94618f222be2a2fd07b22a619545798cdb21d22bbc35b92fd14ba2b543158af7018a2ba43c88af928bb1f6c9e5c86119523e3a8a9d07b19b643a435b85ed182e114c57792fd14ba2b5431580c515d21e4457c8fa10f222be43cc86d30dba1a1c9e58af2a1d31e2c66d907b0d6e190c97e85ed0bde29741c983ab024e012c5798ad50c7a2bdc3c887970f322be45748aab0fb643a45608235062227445b88c14a1d3012c5798ad50c7a190c14f8bd51352209427190e922a65126a2d8932a7d30a5454953ab8c864d5a9c4c0151bad4dd699e92b49987330c7a153518ece4cee3c58b40a227143c66a438d8f0a1e0c330882e803b007405642118e9e1d44258838d04221a1a796d3610c26375c89d8f2c9bc720648898b171bc61db4545829f05ee3cf413185e90bce05246a38776a2271e34584857d0b4a131440c878b22262b9c11b8a6f26c6) (ReplayFast.packedGroup 6 0x26744cf89a31846344c4278f5d1aaa16ae3fc863b051608d445487750b560d42055c14f15e600343b8907f229641d4055864714ba3bcc16082ed05ee2aac56087fb0f122be4188904d11aa225c62f8f5d8f164da2779c00d0ee241fc055864714ba191456a8617029e2bcc8a59075138e28ac3c4878b0f1a1e3c57c8af126d22ba455587e107d62b0440f8f5d1f1e2674611877504f6098c2f38ef30f753d763b8905c87d71f843ae8761051608d41888c5f133a266c4cf89a300b2308c4a78d13109e1dd47d793f11152034c42b83eb111e063c0c68117026d3bce006914b0ee241fc055864520ea361e6a381490be63e3413440ab8156355652e800d20ea452c3b8907f281a1b146b64c7d811a018a055c00d229641d43b8907f18c2351c0a78af3138e28ac31d80ab15821e2c17b878d103e1e243c78af115d21eec57c8aab0d122fa43f09369019a474c147877512f225fc4bb894f1a26225c7d793f10e5a2d3c18a8c7c98c31b1ca0740ab829e00348a580ab22aa09fe006914b0ee241fc35a868915e61fec31d93691936441c4b040ab829e2bcc11a800d0ff60a2c31d877120fe452c2f787890f1e049c57c8aab06221e2c5788f57133a268c02c8c23109e063c3ba80ab06a1053e006877120fe452c83a86410d76341c983814f1036351c3dd82f71e32305c9a0414f801a2bac0a78ac10ffa41d48a5877120fe341c52e86410d7617bc09385ed04fe2b5463086131993055443b4c61801a41d48a5877120fe341c52e8aeb0ffa2b5414580ef19de25fc452863f072630e61dd8e8684ff003483a8aeb029e2b043fe877120fe19048a586bb0bde05042f693070f1a0e846ac8ae900c61e2457c8c3904fe0d0c4ce8bd11fe530e661e91371e0d09fe1dd9054829f00343b8907f20ea19048a586bb0bda20743c682f70f76117c2b980e925a22a4a006caf504fe0034579814f261a336a0a7caf504fe00345798649102a30e4630814f26862e3c1a28ca50d7617b42f787f52846508412383691926052c3dd8613002a117c1fc83b08feb192435d85ef102a0d145c79343174a385c3808c931e59053e57a827f001a2bcc0a781cf194a48dc2e1c6490d7617bc2f688151c2e073c63082a51e5a05c49cc814b071607cc0f694030f76170c3ac414f84fe00345798af518c230e440a8649029e329435d9423284217bc0f6819d0495053e57a827f001a2bcc61c881528d2144a006ccc91582003457c87f5029d12fe2cb945e829f003457c832b029e003457c8af5097e202c97444bf897e2aac006879515f112fe575814f001a2be43c98ae919922b0413f8af5097e2bc40828d5515aa51a44008af70a861a348dc899319ae36ac4504d5587c6144ca36414f801a2be413f8af50c860d3a006ccc9158209fc57a84bf15e21b5c3f48d87133e344c0a786430ca22bb40068d5514b9364e31e8f5c829f3bcc6c389a3109e33245608af5029e329453c8d93102e1e3c5558a931d424cb452e4d93829e33245608af5097e2bc436b87e91b262aac3c78ef29e670eec5ae414f9de6361c4d1884f19922bd43de827f0f1e4ba440b814f15d53bce6c3899f1a26332456087e915ea12fc57886d70e3a09fc66d8af720f61a343218ef315260a546e392f314ba2b5431e8c9a9de71ef441792e89b0f332456087e915ea12fc57886d718be2d3c555879b1b0d332657a827f097e2bc46648af91de6190c799871315d620949704f3395ea09fc77986431e66336c40c92e09e67266c4a7899d06862bd413f8ef30c8612fc5788cc915f21b5c2fb89c7053e2f544d48029104a138c57b8aeb0a261a342c283e30cfa19ec2709069189e000c0dd8aaa9de72bd425f8af119922be436b827f138e28ac83d8aed194a20643c7829f08ba2f5461a8aab1f9a297430b84e315aa1e34574858b00623bcc3e4899d1336346c1a1894f072a163c5be81bb03722d82779c30d179e2a4a773c713198e152a664c34f04fe2bd4406864317aa0cae3c48cda84ff2bd41958cc904fe2be45498edd0cb60d3e3c4907a84ff12fc57791d50ab22bc413f8a5d15e60d3c57587e70c4a03145748581169e267c68993f119c62a4c0aa8ee710322e4c66d4ee7897e2bc43f38581169e267465086f100f6266c4a78faf1342335c4e38a2b1766138c68bc1011065332657a8aef04fe475457984bf14ba18945788f3315ea2bbc0628ae906560d3c5758ad5129222b4004434f95de09fc52e91d515e6189425f80c515d22bc41a78af9199232947738ad51de62bbc2719143129222b48074cc9904a0a7c66485110f0533261a78af9018a2ba42c591d515e62bbc25f8af113ee2b521a7c78919b641a41918bf686572a4c57a827f14ba47545798ac1046a2bbc31284bf0ab20314578834f199243dc68b8cdb15ee150c14a868d0baa356c4b28aab19420cac0aa8b689a2f2bd43c4834e999347545798d170feb1fd46644d1790162bbc13f8a5d23aa2bcc31284bf15e2345c4b789651942450c606877f194a196c7994d17a3aa2bcc25f8af10d1a33263c48af6869f09fc52e91d515e62b0411a8aef0c4a12fc2ac8af115f21fa41a78965133a175462f8ff315ed0d3e8ea8af315822be43f4827f14ba08d45778625097e03145748af1138e32845b4903902aa345c1a78cc909c6450c5758581169e45fc4d0869119ae)))) (q (q (q (ReplayFast.packedGroup 6 0x20e40188b73031d25a632192b2805f4c0c017864316fe027c7e4802f0c861e244b44b7f805e190c3c4829512d1220e3f48c5e805f205c3c4878d0f1e49949ca8bd50f0214448b984e301864c0c201802f0fd22a443e1899d0686100c6808a9b09c20eec6e986131b4a0884649801516fd100e05587690eca1d7c3b68403166e2a1458e8b3911062c443c688170f122c0c3c58b3b0b161fd430b86430cb64802441c4030b4a220c65bccb70afa2c0a65bc79321552d4632e88509107100c055876516721d7c59b8769163a13f444186170c86196c3c4878b2145220e05584030ebe2cdc44185a5254e02ac201875f166e1db45a88a8497db2674484c8730159220e055840309fa1d9459c876d150a1d7c59b878f156e242459d8883132e13fc29d878d16052d4614a8a9e932f0a7c7e64883880602ac3af8b370eda2a143b28b3909fa24240628b030a76220a484c8010fe9220e3c78ab7167613fc40c87f5a4ca2a7a27fd091159a265c74f440381561da43af8403163e41ec65284ff0cc21da43af8b1f102a1df69328a988e8b0bdc4d3874526b6099227fc77d09fe144a3bec0ab0ed241ec3af8b1f102a4ae454c44ff81561da483d8ca50ebe2c7c3c68afd102a073c58c87890f16349c59190c91e122b6c5cb84fe8807100c055876519b61d7c59e804b0caa41a42e1d30322e10826104921088071df4055875f0eda2a1c65b86bb01561d7c3b68a870caa17b42e180ab0eda1d7c54386550d7617bc32a86bb102a1dfc201875903da37849a045c381561db43af8a870f1a29ec32a88150d76468c5a885ef0bda1dfc3c087f51212117c5f68883002a170c0a5804d0ae524263fa88150caa1e043bf86bb0bda17bc3c787bb1a8651041d885c30716064c48447f5902a1fd49b14b518eda2a043af8a870f161e2493b8a8b16a2294c65bd33d14e12d4631584fe94bb50844bac1ed04951df6055875f0f121e2c3c683c1167e2cc4582877d0c2e190432b8b2912ea2b8a4e3c15b0452083a3bec0ab0ebe1e3c1e08ab90f1a2c143c58b310f122cfc6838a6b13c6291c35d85ef024e1df43eb881b103a2e2c5898f2f159e3a7c188899b117e2384291852518623a2420d841f083a0adc16288eba09e214c706811c8efb1aec2f6930701561d7c1e08d070efa0bdc3dd845f00a603a49688aa08efb02ac3af878f15721e2459f878d159e16ac9a08311171639645898f2f092a1f0c4d08cd723a616b21e0cd070d76384c40a86550efe4c1c2d594232842092a0a7c24b0ea503be37393ca815702ac006877120fe452c83a814f0c2e49cc574877d15d62d4457c85810fc623ac17682f715562b0474f899d18460f0457986590cae29740778cb6878302ac0068771029e49cc5749075229623ac1768aab16a22be417b8ac106220b043be8aeb0b021f8c74f899b117e0adc4d1884f133a328430b8aef20fe271c51586dd209a17ec2fe8a5d040a046c32f83c115a923ae0558aef029e185c5a88af91ada2bcc36e877d15d600343f1877124e62ba42c087bf133a32842fe85fb1336253c47088bf20fe452c83a875b0ec2271c515878b0f1e2bc45558faf1d123d747f988cb11d62a4c9578a5c9fe710741e586810a56046c8274f5d8d2206dc33e48cb90a6216c6e18835119606e416f82b69aab3ebc2fd8523186211c420f8d549adb1df4575800d16a22be40558771029e49cc574858115de41fc8a5865715aa1e2c50a8af08efb00348a58789015600343b8814f0c2e2bbc83f914b20ea271c5158af904fe1df416082ed05ee2aac56083110fca1f044ce899b1346328445f884f0bfa17ec15b820502360f0456a865f0cae29748268af28efb2a4c0069075029e452c3b8907f07d62b0457c87e501562bbc13f86170f1e2aac62f941513390fae40f829104c6179c0a4877c84ff1e2c93a414f801a1dc483f914b20ea053c56083eb0d761b143c48af904fe35b452e43eb829e0fac006914b01562bbc56090750ee241fc78d8a5d18c21e242d588eb95f21f9414586290ee21e2c3c792751556317c4ce8c2311d516ae40d8d4726821eec25b8f1887d700340558aef20ea1dc483f8f1b14ba18a48a58c61029e2b044e38a2b15e61fec5a88af90dba1e2c3c6878f15e22ba455583eb0622317c56a835f133a266c4cf89a31ab2308c4a78d13109e03347d78233115216ac9254b519eba00320a7c0ab15de00343b8907f229641d40a78b509aab4fd433e4bb5851e130a5a8cb4315d61e243c5878d1e362be45788ae914ba1f8c2c0862919c62a4c0aa8bb496870bdc40f87bb18c2351a0a7c00d229641d417b80ab15de1dc483f86890d6a1aec5f48b5115e615640a7878d103e043c574878915f21f847c7899f1a261cbc1138c6d1525053e006907522961dc483f86c50d6a02ac57786bb0ab22bcc5788b510d122bac5a287f9029e051c2f58a5d051e1dd44bf8977171200cc66083bb1a261cb424a841127bd053e86e8a928157053c579800d20ea452c6aa8ac11fe62d0c52e863b015543de2c08b4e9fe7053c579800d0ee241fc83a940d14ba18ec8a580ab81562bac3fc87890f161e3457c8af115d216045a7899d18461dc48e98c6a9aab00346aa8af91ebb1e248a54ef38cfa19ec7d781b9036e10745b54d55829e2bcc00680ab15d61fe48a5878f0f1a2aac574831117a2) (ReplayFast.packedGroup 6 0x1c7439a80d310aa243404b801307620f8c32284a51652090c2c68ff306bd040e055875f0eda00bc543907920fe3184055875f005e41fc3b68a87029241e417e826904c6040c04385390d8e01341c9809f16621e2459f8f8d012e19141fd801104d6474c2648aa112220a4413c8897159e0c3473441038cbe3e3206dd1d30991027e017878b20f100be017907b0f1600bc055876903662b1c652907b0f1e2ac4201871d01b62c8c9bd91a11106268c427809f102e2c2c0818f7314c640a454c409f805e02ac3b4809f15b6329483d832b005e02ac3b4809f15b632941a78103805e02ac3b48b0b08061c7406d937b20f61e3c5588b1b03662b1c59188831336253c7ae88e1133a32844d191a10fd228dc4e98b19018a2bf47c294351f5e040c7448c310a4a214c20f841d1aaa19f482788350e4e0574107434f8c9e1df2195c98b153106ce0558769005e41ec3c5834f164600bc0558769194a41ec04f8adb132e2c6440c840316363ddc61a86170a222c2c3f392871531027e01780ab0ed2329483d84030e3a0f8c04f87d703662b1c14f82f701b62c8c3f38b0b1eee30d45108a9925a22f3c131831f203e0dfc7bd85c7012e1eec0088fa4836700bc05587690806027c3f481b2813f00bc0558769013e06ce59180db805e0d3a04fc02f20f602ac3b4809f0f1a2bf205ac2b9056e02d443f8881107606cc421409f81561da4017907b0f1e027c8d0840309ce3bdc1f1851b0b163bb44e88b19133a266c4d089a3068623844a78cd71d6e036c58594351e85036e42780ab0ed200bc652907b0f1e468456384030e3a205ca038a63174e4424916802f20f6205c05587690f1e2ac451b89d308061c743c58b1b1c7e3ebc7ae917f0d121eec29c8525186202c4827934702ae083a04fc0ab005e139c3b48ca520f6100c38e829f05ee20643c68afd1dda2c6422e8c35013e2a645e78b9304c60c7c0b8901f1f4a0dfc2e387ba813f0f8c289409d9be63a7a017c02f19b61e2c017832b01561db401780db14fa0ccc2728a83013e00cc2758cdb08062a2c3f38713133a268448a834319ae13841dd878d14f614ec51e8cad0b5e12548d1809d27fe1042199c3330b0a1e4c54540db805e336c3c480da89cb02ac3b6802f09d6100c38e854e81b700bc66d878b01561db454580db01561db401784eb14e2100c38e8e5109ca153e321865b1a791396055876d005e2a2c66d88170f1e29cc04f8a5308061c741a287810efe29d413d85110fd2220c18891a3228e267431e80311e5a016498d409f81561db4017809f081b4cb453840db8b161e3453d409f81561db401784eb19b6100c38e87d71032205c4008a7514fa2a2c082858514e24e5c0628e5314f64f9c3df402f805e02ac3b2840d14da036c32d84030e3a13ac04f8ad109ca2c5462c810520d2499441787930b4224ec4278c3b1ee5139601780db0cb6144426e9068890b0eec6b6409f81b60a7c04f8485104a1702242c02f01b6196c14f927f01561d94201871d162a446c858802f01b6196c14f927f22de0ce405584eb0eca103452589e708061db48349311133a266c4d08343117e253c66b84e10a9e13941dd8fc917ee313c6e9903715761b4c233870916e62cca206c0db0cb600bc150814725de365c979809f081a41a48f0835b17ed10360558765162a138c97787d70542100c38e8ad1105e04143c985a1160e150c49989310afa0d0c47084e10a4641a41dd841923c22fdc8238f8b0f9e1f4482281ad081a124a06dc4030e3a12145bf80db05423d542dfd407006a144c41288ae81b72dfc017848508061c746d58de10f3641a414a84dd0f2e144c2e285bf2782209406d85369bc302ac3b2802f1b561f5c572840314da18f42429069052a137478f8513024e202c4128ad1007e226c44b8c3b1e0136ae017848525512dfe0558765005e121457292a901561d940628b071656139c20187d71dda45bc4058b150a8627ee2be8e54915f0a840a3940d035a07c41584485805e1974321928920d10ac60a38f3a849f18f4a3341038a7616044bd88af0a4502360828abe805f040c14a809f005e190c32e8fc8805f040c14a809f005e100c38e926509ba144c9fb8f1f00660524874804f05fe09940468063090a4532081c2b10f7a00bc3c784030e3a02ac6d58b7f0aba45cc54b8585183e26744d089a30686335c4278a8f09c2139408191c900020eec6f086431ba6184c6308221049e27ec0828d45277927ee321827b13f626a40a38cf9035a10242894de185621e3c0178dab16fe2a5c2c287bd151a2a3c06294449adb1b4c6e94b7f805e0ac43c7829f05ee20643c6878b152e1ef46d483391b56100c38e80ab0eca1db43f38a09133a266c4d08343117e23844a78cd725ba2a3427291c900022a541dd853b1d1228f42d7849b01fa0de47db8dd323322a745b9cf5d11950ac6017840301560ac43218969052a4e5c932802910022c5c962853b1cd50ac615889698f122a92158c0c5005e100c38e82b10cba051c99693f725a620044b48ae70c462cb2158c0ab05621e246f142b1818a00bc3c7840301562dcc4008abd162e29bc584853b05612dce01780c508061c743c592650c2e196c3c489699b523e42017c4030156205c3c4878b260600bc5378b351bc62b4c11a828912d22cb45528625052a262c7a58ae7024e)) (q (ReplayFast.packedGroup 6 0x1b5c44142b195c22b7c8858f56855f350419a85d300d612f2135c0011e0a2cec5738a6f006238a401f849f015a04dc07f9030836736a44bd4183820a0d3c5e8818317d9036e2b3837481570c3c1629026812f08d408286d512de4b944b1896d129e213c33e82af1ee500be055876d0ebe00bc83c8a8701b6025c17b90db0365090e694860c812f036c01780ab0ebe025c589876d150e41e483f84030e3a0e94567878d160a3cbc0d9824305820bf417f8f1917d209ac5358293071217d415883b1875600d21c4c02f01561d7c83f90790eda2a1c0d98403012e1c743c68f2f04862c4c1d28acf160a0b041358a6b05261e2c598827502d6185c32f858284d708d427e81051356237466b88a0848702ac3af876d005e2a1c0d9809708061c7483f90790f1a3cbc56783a501b62c4c4f191e104d2098c535808704f608d45a281050f1e2ae4135835319ca0b141638da1185e16d41c989350486344c3448f4d0e6d09ae055875f005e100c83f90790eda2a1c04b80db04d21e3c55c8b45010e1e347978acf1626236446e891519ae132400b839315c609ac7108b28869f0c447638bd08657213400b426b805e41fc06d80ab0ebe1db4543907904862fa42f88617019a1a2473c8b31159e025c58981b304c604145a2840323c229ac11a827b0e3a1e3479783a513c61b544b792e512ca25ac1628ca119ae40e494d4243805e41fc2f980db805e41e43c480da841f3d044b38d92836702ac3af802f1541036e01780ab0ebe41e42018b3f01b61b5c6e040db805e02ac3af90791b82100c01780ab0ebe025c5898b3f0fce036c55c876d150e41fc0a38a6b024e278c52390790f1a2e2c5828f2f0f7e266c470894f1d12148c61885251eba3ebc20f841d11d504766d085ac81b700bc3c79078812f00bc83c80ab0ebe025c04fc78f1571025e04b840301561d7c017876d150e41e483f8789167e027c59886d713c6291c06d85ed0be6185c1358127028e05245358d470656266c4cf89a3117e253c689884f1eba057456787e919361a3c0d982c710aa1e34582820f0cee107c20e82bd209e2d7c0ab811c841f00bc055875f20f2036c3b68a8720fe025c2f981491a8e17b4135814714d6100c3c48b3f013e2cc4195899b1346213c36b894f02ba2b3c3f481b30f1a2c144708681041e0acc2638528836748ac201415d85ee040e40f87ba81b700bc055875f0eda2a1c83c907f0f122cfc201871d0d121b145f486c71e32033406d814714d6057408187d70fd22b3c0878aa1067a4a2c636415d861a0c445678aa1103e043c19e4103880602ac3af802f20f21e2459f809f16621b5c2d289e3148e3d5c90d899b133e22fc4a78d131eba057464d82350c7a040c399415d805e02ac3af809f16621db483c8789167e278c52387650f1a2c1420e841b1195036e017907920fe2fa43448097080602ac3af876d150e1e2459f809f16621b5c2f8826b01b63d5c90d899b03661e3458240db805e02ac3af907f0eda2a1c83c86c50f122cfc20187e923f5025e055875f005e41fc83c876d150e090c04b8d4708061e2459f809f16621b5c4f18a470eca057458280db118225444ce8f5d1f5e220c3e4832b0b1a2fa406688ca84871e2459f831104d62b3c5508b4305ee0a442f5826281b7036c01780ab0ebe05745829079012e351c1c9876d150e41fc1078acf05ee207c3dd86c50bd647e2107c40301561d7c01790790f122cfc04f8b310dae278c52387e91106486c4cd86910d1e23844a786810372083c29585290b1a1512107c02f01561d7c04f8b31080641e43c48b3f0dae253c34081b90376278c52380b1209e214c1c483c91069036e01780ab0ebe057458284030eda2a1c83c907f0f122cfc04f8b310dae278c523841f083a106c10780db024e051c2f48a6b16862b3c1888883133622fc4a78f5d04860adc15e80cf11d5090e20180ab0ebe00bc83c8789167e027c59886d71106266c4a78f5d133e344c45f823506221fa420d841d083e16944f18a47037619dc827872f0e660ae431e82c71dad036e01780ab0ebe0574582820f013e2cc420d841f122a41e404b8d470726100c3b68a8720fe1e2459f86d713c6291c2f780db00a60eac135832b133622fc4a78f5d048606ec82782b905821eec40f8acf058e2d9a195c6d711063d5c56787d705ee1eea121c02f09d2090a135c789167e0c445678aa105ee0faa121c0ab0ebe1db40178a87056e0af4160851f0a66132206dc20f005e02ac3af809f1662245483c80971a8e0e4c201876d150e1e2459f86d705fe1eec40f8269159e021c1888883133622fc0d98677057a147c06d420f805e02ac3af809f1662100c3b68a8720f241fc3c48b3f0dae1a243628be90bd606cc4cd888323f506ce066802f01561d7c04f8b310836107c20190790f122cfc36b89e3148e253c7ae867d1fd2214a0aec02f21bd040e21e84691dad025e055875f0eda00bc543907920fe1b1c6308097012a2c1204bc0ab0ebe1db40178a8720f20bf483f81490d8e0134028840318c2040c3dd881f159e025c11a8a6b0cbe201400983b0812f00bc055875f013e2cc4201876d150e41e483f8789167e1b5c17e86c702061eec40f8acf1106266c4a78faf1346213c4cf8d1311c22674650814904c609ec18882690fae318430b804d00a2074c2d289e3148e) (ReplayFast.packedGroup 6 0x2b647768b169e9b3cfc7a0cb0316122bfc7c48ad69e7f1d9c5428a8b15023bb453b40c3818647044ce8343239a13d479dc76714ed3bae59c8b4116562c1ca318ae49daf19748894d0d805e37cc68686ad0d6a1adc35c8791005e3bac76b8689256e1e6479d8b2b0e3247dc66393b89e771ab435b86b90f2e1e4401787991a1a1ad47758ed707123cec2c5941a9e774adc797899d19421d9c5408e5310c229da797c7bf1c824582686c6ad0d6a1adc35c87911b8200bc7758ed707121e5c34489b91be64adc6868f0996562c1c38c93cb15c9343695b8d0c9dd71f5c88d903d0aaa39a276bc6b50f220e248b54e69904a15a42868e55821e3baa686c767150a29ec7298a7714fa16046864e37962a04145684e21901a2eca706cc7519362afa6f9c65b2225378616587aa9b830e2435a906e9b5715a48c043898f220e226b7c141024935b63128cce87131e641c44d5586864b721c4c6b9005e509401787970d721ad43568389052a50a423b850d105e1e021c4d03d12721a248b98389105e2d442aa92b718aa43fc54f899f0dba344c99c8a9098ab2c9c5598aff14ca2b245868235069d0e2681e89390a1a17246aa8a8f153645cc62a899d0f821b741c44c55a56e328454f8c5515213556150814728e134f6530858114bd08561bf821506f115362a68b169a674d848114d298e4e2aa2662c6dd162a2b9465392e2996f2af45548f89155d329618a822b1add3216312862314d64ac457140bf817e018a636d2ad18fa099261fd351151530be005870900fd2fb62d28cb696ff111c7ef4215842a407a5b9c06528192d9e2c5920513a12d164cd87c2968703e49bc42e5818a1e143c687931d9a26c417280c50f0a4edc2698e8d0f1a1e4c3c18a5d0caa20bc179814904c52b560a8866a94bb0314766898b104219aa51ec50f071927569ba8aa4931700bc286815112e3198c5c849678cc60a8c4ea88230492143c0bc806d1a6524565878b2519722b7a488d10d0102466492d8cb91af62c9a484cf890c5e2c620d2c4dd1545054601781510a1a1e34364928d012a4eb43c241518f1a439c0d2878d0f260544514802f0ec62c745918b191f12307456d41a58f1a1e4c88d8151221a2d045998b2116722cac30c8909024e439c15090a52162199c67181a522fd24263c681510f2600bc262851b16722c84595861916662d04514910d214a0f8c389899d133624fc650894f0bc61bc49e74151805e1e343c9865102a2143c286803521e64c3c42882a1105e44d4475cc1906ca40b2013c6510536009a468d021152d05463c68fbf21cd009e0138c1903da05420cbc60f032e1d5a465c37f06ee03c47bf48819eae46ba43fc29b1ea90c0607381f304c20c02426cb2f166a2c9456f8df7233216143118ee9198920ee32a8d34902b19744684805a2f62caa3e8ca8314ea2a141f58a7e8efb1df41418e368efb29d41448a528e8b2ce45688b15002e2b92274d25115f100ae25182351b26259402c8d1b0055131e2c08d68874b10747dd427f8f162cbc3f38b0e833b06742748649074a47f43c684c7102a09fc5d9802f0a1a1e246d484e90f1606741d2866109d6192430b87d0876749dc7da43a5898e09fc14c881517661e342748663033a0ecc17b87450f7631dc1d285a11fc51c9e2828aae84ff1e3c0ce872704fe2ac49478815098e171455584e90c922acc3c68617181a14343c4878b1b522af49188fb484ff1c9c2e2878d09d2192430b877d15d22bbc3c4827f1f422be23bec7270f1a06743be88050e7f1cfc53d48058e4e1df42748649033a47f43c4819d09d21924393877d0c2e425c2c5878b0fa33ed4864876b24ed1df640a84c70f1a13a432486630c2e0a5460684e30a1a1e245c98da902aa3f2408f8c7704ce0b04043874314ca2b245868b2d00620a244918105121223623a1c3c724bd1c9e26385c50f1a13a433086490c2e067440a8add15aa2afc2758c0d0a1a1e243c58b9315b236a45738adf02aa1fac67144c789d2192454d84c70f1a13a433086490c2e1e243c58a9112e22a9454e944b242d0ece40a84e90cc2067414f82f711fe0ecc61a43a58b8e0e922e2c4c5005d17066068a908b430144026857324810ece26683b28b1b296c5fd8a6489d72b6c3b58a7689d3067440a84e91fa6349c9b744e98f1a1e2440a877f005e14346d4850f09c61e043c784e9052a0a7c54b8aa522e62a3c5488a8d020a1fac50e884713422a6c66b8f3f0b5d13a640a8781033a163440a877f005e143428784e30f1e1e343c4819d09d2168459144e98b8229fc8d084e91bca13aa2e0cda90ed6294c50b89b314f629f45398a75257629dc8f2834f006218dc4ce899b134208a41178d1b11c2335c42f8e891d3916863c490948b1b0a649b7458380d601a438d454f8ed629d22a2cac306222ab2275cb0b158e1fac60f44e996162ac44368ac689cb299c6428a5a810b021403144c98a1e00ba263c19d26dd11762b3802e87831dac54c419d8caa20543bf83c108ba195435d85ef0bda20543c0819d07f60da43dd84cb005d0f0622e86550d7617bc0f685ed102a14346a387bb07821e040ce836902964d0400a906288bb1aec32a88150efe508c201c50d005d0feea118a5d0bdd0fae3f487428793195c98543a59a8e0be461f438996762adc581858b1d3d0dd65348a5714ce))) (q (q (ReplayFast.packedGroup 6 0x2af42c28ab315520f1c2718593220e2ad43c58abb0f2e32dc5568ab721d2398c67e51079ad22674650889d0c0543a629f8cdca1bf2abc2c9932d0fae49a4271829b15661e4c51290d110022ab455b92071efd43464048fd28b27164c3c490d6a193041466ec57d19ba0022855c7931f8e2ab283fc4f5078e23e448c8b9d230940c63fb87ff2061164e5588593033a4d7283dcca11b5e17fa6a0d1191a8209ca83cc29b25d9164e8e88abb19c2474455d859320f213c45574593a3a22aec2c98aaf20f341ec40b850d20f21e0a2c9cabd1566474455d8ab70dba2ac430c907b0b021f9c3df899f1a26164c40c878b156a1a2c63a8aa90a1e2ecc5464593957a16045598ab70dba1f9c3df899d194241ec5588aa70b263b4c9e4507b8b8a2aaa83cd291052a2a32818d03115753cc655e87e71552169465b84ed15763bb4670c78d155912f619c878d19c22abc40b85670a1a1e0c3bf855509a651642f283af09071eec0738f31068f12f40358483068d33865568ab3156e295c31282350dba338419c9075133e344c39a8dc1092a196c28783ad26bd41d62c08f2e9da73fec5464bff8ece2aea357c8350d3d164e55b86dd19c2295c3188235067226ec3df899d133e26846508d1319ae422c935873502023b4a011c249097219942c987590d5e1aec36189a717fe44ac08784911c6a0dec1118022a0d32dec35d8bc31c4e1eec0a28d46a0c71b9418987c0a0b3191c823cb771c9d41169248ab899c30ce48948ce10fd240c60ce8ab69f9b1ae47f04faf8bde3f840a4809309aa15c4746879c83af075c0174c8587424f32617c10d0bad181603184d8876b019478d41d783ae2ca43028aa083af0ed40eb8b3f166e1e2430b86230c4a2b8c53583ad0be2051c8bc4605876a2cdc0eb8b3f0f121e4430b93c10c0a29ac31e8ae3075a0c9c9a685f1279a4d1426c91790d0b0504031460583ae2cfc3c4900d052642321dac1d7167e1e2486641d783ae00ba1c7c48f0769075e3de8617166e075c57186330c4618f45948a6b1542312c0309031091e375c89d838f0c0a1a0c1dad37704f1075e0eb8b310f162cf430b8b37190a0eb42f88aa10d0a2ca43128a6b028e0ed2342c3270d061ae434283ad0f164f346348a41211a05c461780931de702dc0424c8583ae2cc43c590cc972b410c55041d78f7a185c0eb91e70b16142c5828cd521a1075e59b86d70ce6185c5a7899b15422e541d68327269a17c470884d903ae051c0a0809304be00cc0318053190a50b459441d78d12253c0eb89e3166e291c8bc878d17d22c140668ef2972b2cdc58f8b4b13fa40341498b9483af2a8455c879916622cdc3cd8b050f2a2cfc492899f1a26266c4a788e117be162c017878f167a1a3436b89e3148e3ebc7e68ae3219a412c72d8cd5165214e432f8a070cfa14943d58a6b0836075c3b380cf25f20b6a7e6c3e321421e64598879b160a1e5459f8925133a328441c8b29133e344c1a1858b0f1e13841dd8fcd20632ca430b863d20893ebe55c879916621e6c5828795167e24944d08cd7133a32841a1899b0b161e3c59e84e309c20eec81886171f5e2b8c41c863d1652411603086129f5f138c4a78bdf0d1a1b5c58289e3148e142c5898da70b5e04043d587671f5e0414a05867ca0632ae43cd8b050f2a2cfc2c58799166224944ce834309c613844d08cd7133e344c4cd8bdf0f1e2cf434686d713c6291c8bf872d20622b8c2858b131b4e12842d781010f561d9c08281dd05b540c63cc8b310f362c143ca8b3f124a267c689878f07762674650883916523f367e68a6b16ba43327e6c78f167a1e64598868d0f2a2cfc36b8c9b159e0c6c7e64d618d1a1b5c2c08d6118e9409e58a84a3167140863218df51619407e7fa801714c106ce3de81b29fe70a248ab4fdf8ffe4bfa1d9c3b31501060e3f581829eb71ffc9fc4d538fd2354a662ccc5168137063ff9334869f1fac1a7409d8fd60272158d3590561083e3ff820e9b271ffc7ad4c578c46315a642c62119092f466e0906a95ab2b549394815802a2052434c7eb17a1031e281886881831ffc6c940918ace4f52031c09100c502f605e8062816f02dc03140998182018a041c08300c5004e00980c68023004404c40cb8022032a7edc011018d00fe59c803f14d93eee536887715c93ce61448f389eb70a247ad4fb7967229b4568803f807e2b927aac6b50d5a39a47aa86b515461ad4734879716561adc35c86ad16723edc4bb88971f760c343c88f009f6f2cf427b86211ce641dc1dc8fb715a13eee35a8e69167a1ab459c8b2b0c423eec7398ad11f9b2f3c8464fbb8d6a1e5c5838b2b0d5a2ce44bb8897249e1e445a04fb7a11a024c82c4f558f221c427a6d26915453cfe93490fc9cd3030c0174de1960e15f458a438987122c22473cb7911cd37063eb823718b10e265818aff15f62b5c36e8fda8187343476b865d07121e5c35c86b70d6a1ab46e08e690a1a49a4a30903d1dd6030c61f4dc19a1a3b5c32e83890f2e1ad43568dc1265a49a43eb84e31bc23b747758f4d1e7e2c0a7a6cf4d1ea937866868dc124d2138c99687d70f323b5c1c487970d6a1ab43448f371bc23e868dd8b149bc33e342be8de11efe3e4679d8ae49bc324cc498834317be46c429f8de09f1b506c5834f7f8afa128c7a185b30a7e38da7aacafb161a) (ReplayFast.packedGroup 6 0x354056409981320afa694c79f219a27e46388cfd8ece2ffa670d12d27c1333e3a88d8f0e351a4e58c8693164931c614a859c93db185c9324019904e3c1c4f68018864b0c9481740199e0e0064120875088b7116c25d4af195e22c2a1abd00506ae3bba578c693161d2bb6578869315d9316e56f869315b5303e18f832100152ffe99f8a7e895b0c7c190800b104636fc8a48bdb1fc631dc7a490dd1e960d5c25684cd099e43b42324bdb8b3a01449214abd904e40141bc8377021e091c0294ab5897e1f52555c291189d2aa635f8d0e947316b42d7844918b516de32392728b2722f44e84587804a411225ec6890f7502a640b8e16804b00bc0128a73015206745ff442f8a1a3d7a054c4bd0b26190c0548aaf288e161a054cab70b6e00cc52b84bd0b26190c2178aa7015216942a88aa91a5226ee00b872799ce24d22dbc4bd0b26190c2178587033a2a347fd816b20a20a6c01a8d328b2700949484587804a470a217c02514e644c425e842f1032190c97b442f815212f455d90d70c8610bc55b844b155e1fcc2c382a31b2e3e9c4da84e3157a2aa454684a31e5641442db892e8b0f2aec2178ab7097a435c321844b155e1fcc01280a914ae00cc2a88aa927262a34694803109463b7455e8f2d1e5605c44998e031a360e4c1fa45518c86143c1d68413082e0f5c884444b8a1a2f6a217c59321ad03ae2f78fe1029205046d54025951a12f414a80eb004a133c60689a9156210bc63b87b126b910be25e829501d6009426789a9156230343eb89b50b3a3efc9c98a5709ba0e4c55b80a9085e07d404a8aad0aa2112c55e878926b91546558881726b910be0758025099e12f414a842e88972aa45578d29094616046078e28804b12f414a89b5006a03ac2ce80a904ca099c0f9844b09c6143464a85510ca2501c8168c1911d600922a8caa9156e2abc251812703e60e4c52b9393029a38a41d78901114a40140de8935203e2a9a225c29504ce09940f9842f9f7e26a464a814c81d712f414a89b51552112c2868aaf01d6325426c809300c62e4c5fb84bd02d6295c0b982950b3a2adc054830d085e0cbc1908abd154e42448ee442f897a0a542ce8ab7266610bc1ec8aad072215f49d5843115622ad42ef868b154e3b9c1918abc81d712f414a89b51552167455b850d155e128c27180a9099a099413382c101d607cc7468d49155a2aec2be87f30b5a24c45ef87ab0d1a28e455a86431f99112e25e829513522ac460684d30f5e4d72054c0a90b8a2aac2868a8d0896303440b8abb097a137432191d08897470c25e85c5155602a4286881717364a421c1c0bf010902a60548ab7033a2aec25e802d223902a65578383157a161c05485510a7a112a2c3c5530a82112e6708aba87072abc3c98aad0a7e1e2455d43178c7a333a054c5c5155612f40548aa70b0e2aec40c831706cb143c6d94317815217142c38abb155e1e3455685810f162ad41b28a570fce1c744dd8a1f15524e4c69484a300620c5c71483f307063b9c389868b0d22268466b844a862f1b5c55685810fce26ec50f88f71a36225c4b287c727e2371418b458781522a9c2c3879f0b8a2aac29c84bd136a3a5c8ff458786ca295c5548aaf0a7e2ab423c8797156911e63468ee686cb02a455385c5155612f4151865117ce26d401a8a8d183605ac16ec36504e102a62e28aab01522aa416e8ed314ad0b765578105097a193c4da87e7137605ec11a803309e21614546829514e611e42c384950b660b7449986d306861abe6b984e08b0f12f44da829514e6143c3278417075a44c223cc235020a1f9c4b5896d19ae213c2d989ab1ee60b4492342dd8e6a1ccc31886891a222ac212ac11f029502a62c385c501522abc25183e306721f9c38e84bd006a34a408282550ca216142d98a8d125e0a6c44b93a30e261c2c55a425589460f8c3f3871d1376287c52b93931b82333c01886e504aa24041f986af08f2360212ac289006208d40828879037a213c0568ff5135631c412a87a905b9161e55784a30fce25ac66b8727020a16142d940a9955e161c25183e30fce34a40828bad01511abe31784a3170a3f7c39b86e50d5d339e144803117e2247c6f78ff4897b12f401748a189fa228265bc58119ce41d25d5d03920fd27ee29d89fa8b27398c54644bd8b262acc86f8a57151a12f44dc82991cc62abc4d88ab71e622aa225ec593196e030c25e8b918cb60c9a25ec593097a14343a38ab717222a9c559880b157a437c52b8625196e030c3eb8aa9078e401c5d5930119f92eae1c98127006213d45d58ff4a00f2aa486f8a57097a2e442c98ab30a1a1d1c55b880b157a1b743eb8625251a2ab4803924e99fb518c5564cb79566164c25e850d0e8e2adc5c8880b157a1b7440b8abb0fae2a9c86f8a57046a189455a91c30baa1724933896497232a3425e850d181a2e4455e878923852e4625e85930a1a1dfc7668aad0aaa2aa45598747156e2a9c3f494628e8f19545c844bd954e2a342c98aaf20621d1c65b8295097a195426e9265101233f265bcaa7223212f655b874715522abc54690df14ae164c55990ab157a32dc25e8abaa23306748e14747a1be164c2878555075a196c0198417082612048848747064d442696b83269e6342ac79850df951a164c934829b1ff64cb42868aa90fae437c67ec50d155e)) (q (ReplayFast.packedGroup 6 0x277c37686ef005e131441a886b203e228c5f880591852335c46d8e090202381c4d5801d05a2214a80fcf0f1fc61bbc36b86ed1486275c3c6900723321944534864f26fa00c4144850500b622642c087bd13be190c9bd85f70c2e37f47049195025a1dac0c58c371ca13826499899d1c113f8e7879199005e275c3de864326f63f8c58788170a1a1dac7288c0d15393f8e78791990ca20ce44eb878d0c9e1ef4321937b0b4a3f8a704c5810a0a1fac1178eb302023822803cb030dae2c027f1cb010b024e3a7d5cacd15961b5456445598ab22bba787cf0f0f12275a7accb1916361b5458e4f0f93ae2cec51d864326f62a947879105102e143460690949e1f2a9459d8a3b0c864dec3278ae70ca2275c3c68b091c9636ce2be8b3b14de177c5698819053242546d5c2731dde0c848a249d79b56275c6d987930c864dec3b191149b5736cc3c989d70c8636aa74ec5051e5536ce4eb86431b663c3c4eb86431eb22c847d591149d1f14142be8e8f1d393f7e5908fab8ed649727accf0f1eb2275c3218f9706823eca7acc9d70c863d627afc9b9153d3d2e2868f3c9e1f275c3218f0f014a3d2c88a89d70c863c3c0528f598ec64dea7a5c0a51b5736ac9bd4f0f93ae190c7878db39b662cca787c9d70c863d444eb86431e96194430b86db02622c54661c6430a6904c6098874594da169e3b18a62826331648868cc313ce292c5838b2115ca2b44251831712ca25ac02c8d1b19ae4e347fa87450b4e04c42a0853d1e1e4122661ccc30a7e34ce3b18afc9987487c11a832b06a9275e8cc8f5914761e4c4eb4a3ba1a62cb24ebcfab1e963d647af8f4923323f7c5968b2513ae28ec57f80a50f2a1a3436d89ff004a1fcc29f8cc30f560b3c166857d195a24c44708d329fbf197436a8b0121a602944ff86d514ce3f1c7af4fab9eb23d2482f86d51b653d7e56e86d515bd3d668cc8a9f167627147a58ae11e92466459d80a5162214143c98b030a7e2c9c62c90c915993d2e7a5865b1ea13d2e32d864f1e9236cc32d864f1e921b5482f4f4996562ce436a8b328e331c645954f318c8617b25c1cb8308453c0e36b8fce9ddf0bdc10a82629da737bc8304eb3906a3d3c7814e9389ea403a5fcc26702922fe41324e218eb61d743b08ad1158e11bc53a4c4d8afa16146264def8f3e40f4052907c9bd7493c65480b29b8b0eb432d850f082e104c24091089b7f0a5426e866b0f2e0b924a2ce030be217b408f873912893186562879315862b34251850514b200c46e983bb07e6229449a8f7e850b1b4c39282850c292a9e25194491efd11be237880b9a920bf4405446f88de27965f4877781260bfc7d5446f93ca11bc26985f30bda049c0a3825f04c229643bb87bb0f122b3c3eb8a8f10ee2afca188657106121de44e887688df2794049878f154e26fc5118393075e0eb41d38f1900a62afc031878d0f121eec0a48c6104c604545618ad30fae185c13d8779159e2a3c2848803052625fc4bb8a59114a225c0188e2907e211bc1df8e9313a127963c789bf09aa13642718393075e0eb478c8abf0f1209943c587bb04d22b4c13d877b0fae049c0a385e9159e2964677863f12fe25dc5f888a5112e00c4714887710960fc40aa81ff0776184c564897b13ca0564926480b9a920524405826898970e9c2f9480b9a9205242b88be909a217ca38aca5515220304547404780a21b1402345c197d21eea0d3c145034d029620180a51c423cf4072c78920dd02963c8880b0806312c5cd80a51536202c2018c4b17361e0c14a8a810ece1e2459540a59896100ca30865d0cb6185c4058b9b0e8e02945668abf1596296436a83c7006213d467a817d0af6125454780e500d21c541978ab4814b312c20194610cba202c3c180a514aa0a5452987670f1229b2052cc4b0806518432d880b014a17043c48ae48b831d9c2e08a76814b3714625840328c2185c40587471bd602946df8789151102966e283c71016100c625874728c2185c32d865d1bd637bc41c894b037a252461486d50f1200fc4fb803109ea095c2bd817d014a2eda6f7c40318961d1c3c48b389bd71d9c0a98a85181a2a7a0a9c15310713716201880b0f062a7414a8a830f1237063b38b329b7f1e2490e4c7380a6342c2e8845909a5312e40584031b7e30346398763189536fe3c490e69b571d8c5994d9b8ed6294a67ec10d001531ce6398f970f122c82639c4031016303454c4c5b8c861bf47ac8dd3032644ec2f8496f8d1a25ba625c789154505be7968c4b00da01a40b7939b26ca0e2c7014c4b9bd63cb25ffca4115690936086837906fa0bcc1264bf3a4ca2a725d5c65118952bc664d8aed998e3e3a505cfb313724e1c61386170c92271463949f98062250c5d54787904214343c346938f3e1d6c9da89f90d26316c3b28aed1b36198428784dd1f2d1a4e3cf86932199082e2ff820b0bf5117e02784b708be03ca04ac09525191a4e3cf8d9b0d2612b4839879f09ea33f457887f714162fcc08290e894171e7c67e8af11b5612b483987f70ece2ffc14a8693078e1e4c50591071b671d8c58d4dab8b0a15f47594cfd8ece2ffc4fc882108063032256ccfd0f3e366c3cf8dab276a0a7c4fc88230d123f4c25682729b571e7c8654c41904e092425c8c408d271a4c694c79f1a52366a699c3a50a450c962cc832481ab) (ReplayFast.packedGroup 6 0x6d455280a905a21d9c545840309b902a60da80e5014a0b6416886d31682205ca2380a9154a49945d590971ba63cb4450817107164e62390cc4726cd039616c80e509d221743904ab39dba2b2a42ec85d005d276e14c8d89181e09ca42ec9b502620a547cb472189d2039416c802f02623eca274c0e505b21c842748789005e26d414a90011512371489944e9836a276c39080e510ba0b447258b41066224ac5598af909d24b12559c1b505b203941988033136a0a547288dc51c7d276e3c9878d16811c86551878913b504c6287904a81cb1c84098878915461c840988793152a1b4c42e82d901ca1c84098878918b21e4c5488ab309da0b5c499834325ba50e47d94ab382622a5a16bc4ed1efd04c6390879301ca0b6442e86d317561e2462c813115b22b7c55f89c3144e296c56b8ae50db613c40828235051215f4346853f0b5e24c449d8bdf11c2213c3d585231e2e0b5c1d2413185a21c843c48131162a1d9c53e8a51852a4994516c7cd04e528465308289006218f44b28059195e055430741318da60b643908789175628440728c5910ba039452c863d15961b6c390879305b21b4c63081309423141442e84a30da60b4416c8bab0f261ffc0828a1114be15f42d9893306861e4c52f857d0d5d284642e850509460b6416886d300620a2437049ff851200c431e81050a0a128c61481bf19ae02b471480170e4f021c63146e18c7a1834370860e8e43039416c885d036a0b44569855d15ce392c25184ed0e4229bc4ed810500620a244ff9265105e1e345848da91b6616cc3938b2293ff21740da8ae714de18f427684a305b20b443698e510ed62c8c6e98f2d0dc30eec0aa86e093b706d45524721836a0b643698bab154903960da82d101ca1c8457c89db1bc64d4a4edc1b505a2039439090fb13af24ac5524721901a37b2072c2d9036a0b440728fa7054600a43908a8b00ca3c6c87d4721836a4ad2072c1b50e420a640728aa4914317c408f8e0281cb0a7c14c80e48e430b4416c86d30e42183c6e983bb10ba06d40148fff135249fc88d8b4109c62cd44f58a4f15ce392c53786db0db2128c31e803107e6229468d893512ca4b9c24e8aa502e21d9c1998bf7206e0d6c1ec806304c91c860da82d10e4222844eb8a8b1eee44424ebc53b1dba29c2450cb230a7629fa390c1b505a2094c3b58b231dba4dba38fcacb15be005c58746e187e62ea4657455990021dfa16cc1b510ba28ec16c87891e910b6642e81b514760b4416c8a111dba2a6a16cc85d0daa06d451d8793014a275c16c89ff0dc23eac00b8adf14a22c043f982d10ece28b438f88a10ab11c7e28784dd15391b860da885d14760b4476e8a9c85b321740da8a3b05a20b6429d876714590b6642e81b5147602944ff87930daa24c45ef87631eb224ec42789351a261b843f989d705a23eac5288767145a0b6439089db1a6e1c7c4d5827b1b8e299a4edc85d036a28ec36a8767145a3ff454e42d993b61fcc3d582c105ae0b6485b8a671b4235b2508cfab10ba06d451d80a513fe1fcc3c989d7164a2bfc346810509e215f42d7893117be46e43ca8ab293af27fc508853f0daa2bfa42ec1b5167621743c48f3690bb06d459d87931606029458882d1165e1e2459c853f0a763b4c5668105153e1374271857d0b5e24c45ef88e10a4619d48dc8795156d1fd605780848a770a7c93f41b593ae2a7c4eb87f516721ef43c6900705a224ac71e853b288e392c0da8e5109fe1e3c55b44ffa31a21a20dac9d70fea2ce43c690070f7a4664168853b288e392c2c0892b1c7a2cbc37686ef1486277c3c784dd004a138c287886909fe4df44ce89a30a8214f41a18eb7106a2d7c8148b93106e214c5348155036a04a442e453b85a2275c3fa8b3912561e3480387bd26d22fcc3c7926509ba009440b84e31c9614ec2c084fe97e71ef4728876d26d11fd6017879f13ae466416886d30fea38f45f9829f153e3254a128c791ba63c7c7f081490bd64d1426c80631b830f649194c7993ae42ca5f9c7bd18f11fd64eb87bd0ece394416887f509ba2a7a3fac7bd0ece394419c879f13ae0b44286882f0fe9275e01782d10dae2fcc587850d0f0a1ef44eb8b330ece381c7284d738f3600925f9c7bd0dae275c5998bf318f31d9c7284bf38dae2fcc71e919905a235cc01a8bd5053e31e453388eb153935ce1688bf31c7a0a7c264878498f31b5c4eb8b33147e276c37186e526fa18f40188d73114a346c4b286a5126a161424e46a58c7a08c43528c789ae71b5c6fb937d05a246645f98e3d053e1e1427186d31ae60fca5f9c5a50dae275c3de82d1067220bc6e08bf31ca1370636b8dc113af1b5c8cc86d3153a2eac16886d70f1a275c0179199288e1ef47258a9d200e16040198e090a1e137472885511c7f1dac9bd4e098dae299c3de8e4b1c7a1fa48cc937d264e141471f87272655381e14a8a9c93af1b5c1688819262d0b467879199005e275c1688e3d10321ef4321937b0ca2382436b8a9d053226e47034e099e1e46643de89d70c8600bc1688e3d0ca23d7c9bd8819153e0a64703cdab0ed63942168c02f13ae3c3c8cc87bd0c864dec7f186d705a2205c2868a9f0ed6303472842d19e1e3f8c36b8a9f1e1e3f8c36b87bd1c9604148cc864f26fa14144eb878d200e160419c855d0ca229a414480311486)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x19746e34cbba6a2020241ec1c919762a2c5529375107a2d044178763265a2c8a41ec1c9005e32ec5458aa526ea138c2878ae7165a2c5c56981050f1a2c5c5848da90012334c41e4cbb9b2e2c5c0178ad3020a3184596850f15ce138c5a090e9161232ec5a081c90cc62a9495090b49ae32c5c5848d711e85136e1c984da82fb18ac0be4e0793c62d826d9c6591fa91fbe58287ef15f5364e57d87f316052d0e9c28b429a6f2c343f98b269a1b0f1c8834c999586398c54a4c3b8fe61f6c60cca4f014a28ca0bec3c70dce05f25edd41117b6306464c8c3a99771e5c0404c998f260724950916a98772f6c3c990c698331e4c5ed8c190c86431a60cc79324e630640e44c05981e301260cc65d24e5300626884cb17f12f6e2b0802e979b19049394af98c9a49ca4edc5ed269a1b3a42ec85d218d251e322927290bb2c5c59f89db15ce449c59d8831217a1d745698b230f162f345ed90d30ebe2be440584d9012621745f4894714dd2f6e59184a30a06094c809828b19de25fc6898bf1114a494a5e6c75f15f2202c5b8c3af1e321eec7d6809317d1276e85e8831223e2c8c0178997875a202c26c809317d2301c3dd48859306213c611822d1ec60c3c36d81b9110924e64418b711fe91bce0f980e700a51ac684586f3062632622a6ceff0b1649f21feca291f0a1d8c5bc43578cb60a7c95683571a1a17bc2f6814907560e84802854d00a50d5e32d829f255a26a41ab8da507aa0fe461d942a86af196c14f8f1f029251d44d483572856276c1fe92d70e12374a1abc65b053e4ab41d583a1200a014c63e827c865718944ce899f1942344c81c93f116d507260e4832b06ae1ac4040802f0df7196c4f586b5064d1ac619583570cb63064545802f0a1e0eb44d889391e4e1b2c20b8cbb096a510a1abd09706560d5c358899721f51ac619583570c9e07245528c7124ca02043c5882e86af2a941ab832b03920a546cb8b41147a45b21abcaa506562fdc14f82751f9232ac08f850f18ee0d6c61a432b839229bc6c98a8b065636cc5e68de3154a0d5c60088f686af364c5458a6f15ce07241958db3179a378c5968aa5162e0a7c0179425078e00c427688cd07e60fc459d8495072606744118d3716822fdc5058c0f0d621bec1ab8bdb04fa014c266842908c9378e14f859d01021e2c87d4db3853e2b9c58b8db30096190c4d480811bc6144a6d9cb2d154a398c59d80811f8e1e5c584432b9b262a2c0e48b1715ce13b45378ad3020a365c5a092251b660cac59690e91612031449c8797010237fe32a8ded8d963f82195c04b0c862cec040832b1bc724e47e64db39b2e43ea600cb891801365e0ce878b0101364e9a88c19010134de8a48aa498c331849124c7991423cb2630c19d0ab930ee35b86b9200a153663e9196865708d431e8b170a0a2d042a68d9306562cb434e8b230c8626ea41ecb171676157441e47799352012c68f82a48393072459d88210ef214349108c3a987f12dc6304c3b83922a2c59d8c19833a4ad23bccaf903922cec4108aa50eda2a2c932865526a90726201871d01021e2c5a09169187e34dc4128ad30fae1c740408c7916461e2c60c8ae714de18f46b681410bde1de480c82630582039c6cb8bfd154a072401882891ade05546578bf111b630ec6ff4d97802a3aa43cc9100987f34dc63c8b23187e35b4017893901d62ff43bc814917f236262f983a700c535b638e808118f22c8c35c8939005d30fe38e8c3f010134de38e80810f162d04017850d154a30348b44c798e3a311e0408763267506ae08681aa98333064623881721f5311e2888c4724422a2a631c393251931862b280f2988f4db460ccee50a22205c5a08aa50cb613748b44bf38b9244d2576caed0e69117e2aa802e87c301b403485a2876f12e441086610a2200cc98c84170716117c5f983b7085e0f825f9c5110e8d2ea64128236966b21fc5524331983a00ba040c33121f60cc459190950b8a2be4040850d102e4882198c5c515f2020419888170aaa159c286877f154a45f4a2c84d30bca0ebc3dd80e7068e03ca198cb4122d2171457c80810a1a181419886431237137455246058542365a198c0810b8a2be428685c915ce2cec596862316823cf45698b3502a629ba040c5c515f22c5c198911b123627ac5d48bf315ce2cec537863d094600c428281b5166a2d043468c7512ca346c1f983bb07ea0e4c57c86050c860202302cb3516762d043468081278217c4798934d1b9605049a2860497e72cd459d8b410d1a446c58b865d05421e0404083b5105d2ea62e2833122d527ae2aa89b1105e0a8c4ebc0331b89246e2e290fb0663275c5968af9036a2cec3c68331006629bc5848b171f8e2b9c287891b15161e3c28a8025162e2cec3128b3515a61574552828909ba196c591868b012d246e6e2936c86630cc45738da91235275e57c89d70ca2190c5918ba913d5044e40c829f05ee0ddc1bf80f11ef6044a5d4c8190ed62a2c14f8dab154927ae58b8b3b13ae193c57386431646194453786170f1a2c2452789eb166a06d42ae92d912c625ac4a78cd70f1e2df47e78025036e06e420e8e8e93af06d44eb8ba9066200d4552829b042f2eac60c821727452ea658b8b3b14de2a9442e8ae70a1e412c26e909690bb2b4c31e92d905b327fc4b542d180da44ea0dac0e5014a) (ReplayFast.packedGroup 6 0x1e245254321830a289c31f8089024e00e402b803b00aa00dc1ab934900ee01cc3de832114861b5c770896512c2016444b8e4703123d5c13d8155061a09c450d4321830a289c31f8089024e0d5c320828f1c8e2fc4017875b0ec225fc5258a170eea1aec3c784e31f5d0616044897118322f1c52385c112e205ec0448c19178e19143098c3d0da63c1c380811f0dfa293c64981550dfe291c27d81850fae1f941928a23149604341908c51867a310e938814a830b049c0c2858b145e1e3444f418580ee01cc3df899d00b206143b0827b0516285c9198a2289f728cc3f18585188613ea60cc1271832291c098802e9833290c322863b185a01dc03986130c1a05543698189254a3b824b8c02f12e204c452349719a221a244b88a4307ae0224093807700f218ec60c805912ca1cdc616c7ed0fc210a45254c1980ee01cc723818904f60a2c0aa8a1b1446303c138497192e2291c5e3c19d1c7e292a4b8c5c1005d1fc626c86f981be02122e0d43b113d02262e08a1701120d263b08a46864b12e43eb87d90fe2293c51186fd064a2f6403f40898072015c01d8055006e0d5c9a48bc71496067452180890d121a2c7628a3681130d5c5e38a4b033a06d452185c1142e01dc039807500f22f6c4b88a33102e4e5470b86f9288e138c513827b145618f4044834892e32f1c525819d148625c43ff8cbb14452f6e01c80570076015401b86430ed64d1a4b8cbc71496067452183570f1a28bc2e08a170072015c01d8055006e4d244b8896112d6225c66b876b146e190c492857d149e36c42718558978f170464f496d8fee1f7c60c45c186ae17045238c2d12da099c134827b053e0b0451192d518a2236c5258d131c3e25c4521496d8b82291c6168bc709c631444b6829f1e7a1e145e2864f144d25b61ab8a4b1c3e290c4b8896d109e288c14492d505822f6a628c5c1148e30b41ab819d18a2290c5118971051225b44278e4b17b530b66168a431876292c6288a231cf31fa43ff8c1898a30bdc6284c2d833a19240e78b8f149628cc3fb8a22978f17045238357178e25c4521819d1c3e292a4b8c03900ae00ec02a803726921c740da8970978f021c2e08a470072015c01d8055006e01cc03a896510e602b413d828904c6286c5118bcf05ee0d6c5258fff1c1125c603b80790e663b84344868b0c2e17bc51b45c18b82227e3ad8a4a8b8325c45e387d7113e288c17b875d146e00bc049880b0b812f1e616897109ee00e402b803b00aa00dc5e3898a9c970b0417b92d5144530b613d828b04c60bdc5114bc7810e01cc03a8c2d0eea33bc31d802f144e50ec521497189ee0a3c4b8875b14963d141348a2305820bf417f92d511b2308c3ae877519de28dc30b8d59144d25c644f8a231d52099a44fc7f114961f94214c789149d0d5e3c58a4b02f610a44b8889f178e392c73c807700f20a7c29d8e1f28ea1e1452184e31d6e24cc49a8d1b1a261cdc344869d146e0d5c7988ee587263c1275bc4e31466293c2c291c89c973adc7258a469d6f2f1c21489710c7618d431f8a43146e289c35683c92856389ca07900500a60e840a08c7d04ca3aa61488a1a978f1e2c5258bc71cf31d6c5234bc78f16292c02b8055007600dc01c8e09178e1e2c52589710852387c5218a33144638fc5138bc5137614fc3cb8a2e9c971e2c52589711c3e290c318863d146e289c71fc1311c7b1d945154e1f80ae015401d80370072012c704c763268d2f1e4b88a23039e290c1448bc70c6218f451b8a27005e14442e44bc792e2073c5218a2308521e2c44f8a4b178e4b541648de38f32287a44fca4b113e288c76987f10fee291c0e78a32913f1f5c5ea8a470fb2227a099c13300ee01cc14181849ae31d9c5254c9f8ece285a229c6ad1d2a1bdc3cb868708a6327c70f4bc7885201dc03988d911b60164689818d178e3b8265dc92b1435311e3ae8a46885300e401d805500ae00dc21493470f1630963b18a4a97b731dc50d4971942e1d9c4b84bc58a0a28ca59ac76b142d27565c98a1a86931cc41a480ac93171d749a3489f8f22293a383c761142d10a64ea86430c8a289c32086170e0e417421447078c860a3c52344299486291c03b807300f2262c4bf8d1317e222940c68e4707ea055409383930e0e39e42f98711113d072e0e584290d0d27561dd8645144e19043218a43148e185c039807909e60fcc452897f051e262e67787ed12e31e2c525491b9afe2c1a41ec0531a16309237cc8170f01072601780c38392030c28686f9283e1e1237cc0c30df2205c0e4865d21f51be6061850d0df21e0a385c0c30a1a25c40e446f9a83e0722040c0c30a1a1be459187970e8e020237cc0c3039217740bcc7971315030e0e48179166a00bc3858081167605e458b81c9165a20f4591865d01863b5c2f785ed15ce04ec0a28393074e0ebc3bf862300a61be43eb808f114a135449a8bdb1a9235c241ecc470e17072438589d515151c2e0e48663123605e60e48cbb151627540e4941f02f20724040870b005e143c41e8651006a2f1265dc83d039205e4328802f0a1e00d4150930f01021c2c5e2d3a3154920f60e481790ca200bc41e8a8b076a378a41ec17903920a8c3288029256905e6017850f006a072441e82a31976208c1248bc512ce08840bc4cbb907a02043c581c9054632ec54590fb1b2f)) (q (ReplayFast.packedGroup 6 0x1af41d885f486931af46c243259cba05146a44211904239a49788ddf0f32084203cc7e70f7d01de3258bd880eb3b245744073866629f202bc6651fa90156581819d160900ee5629343162100e662e8c1d24b5006e01b801b16d500de2018a2f00e6291c27d80c5006e14341db403780e6291c27d8403145e03141ab8a4b21ea0c9402a803900ae00dc01d88fd00ee284c03a807914660d2427891c9263e14444978a3f112e261436986dd1486259c51183111bc5100e1ab8a4b064a015401c8057006e00ec27d88fd00e6291c03b8a1300ea100c519853f09e2286c66e8a271ff600ba201c073148e100c0398a47076f0d5c52580550072015c01b803b00ee284c50d92691c110d5e1ab802f064a015401c8057006e00ec27d88fd00e6291c03b8a130b82293c0528801146628142788a27240e0eda2e0c02f00e6291c0ce8a43064a015401c8057006e00ec27d88fd00ee284ca318a271ff6286a192c0550072015c01b803b09f623f40398a470b82292c0ce8a431cf2288c1928a4f0fce28cc3c5934900ee284c92a8a270f1a28bc2c589f6864b0c942e0c073148e01dc509896d1876288c52182a30cc6170451987dd24fe293a2e0c073148e01dc509896d144630ec521866305461e1c017451180ea01e41a48d8b183d13ee03b8a1309f6403450d44fb80ee284c0398a470536286a214c6bb1786036a1f7c80b09b20ebc78c82688047310401186c117850ede519857d239101ce50d80730e0d0d262be858521e901ce03b8a1300ae015401d8037007201cc4c5808985264ac2039c077142640a451384f7011201dc509807300ae015401d8075006e00e447e862724b2240443c80ad0eba021c7b28a36811302243ad8a4b143601dc50987610eba285c51b8189828e0c820c0c6c502b902261468a2280ef01dc523828f00ee291c44f818900ee291c02a803900ae00dc01d808911fa1e3c3c58a1f26921b9c0c08a230fca317c45e83488303062401c80570076015401b8181142e1e2c9a48077148e022447e8a1b0c520a4419081271c8e226c5c4889d18dd0d2602a803900ae00dc01d808911fa01dc523862916b50c8617b90da831301dc27d8a4683030d2403bc0550072015c01b803b011223f40c08a4b033a290c0c48a2700ee28ac0628a2f0642288c73c83b7149e02944fd8a32876f0604525819d14860c845118e790112015401c8057006e00ec47e86250dba3b844b0889711061e3c50f4321876e0c8452743b783020c92190c1811496062451380550072015c01b803b011223f403980790642138c3c5817d26910c860c08a4b22fa286a03bc3211466143403b43218302292c19083578f1a28ba190c189144e015401c8057006e00ec04488fd0302292c0ce8fc7148506260c08a4b0852062451980550072015c01b803b011223f40c08a4b033a290c31287bd0dba1f9c7708961112e0c8451b802f0a1e3ab437d8a2f0b02471a190c0550072015c01b803b011223f40c08a4b033a290c36e86251dc2258444b8965194202cc0aa8a1b166a399478841898a2201de0528a4f0302292c40b80890f1a28bc02a803900ae00dc01d88fd033a290c36e862500ee01e457687e914462ecc50d418180aa00e402b80370076022447e8181148618943b38a1703120c84288802f0ec6172451b432194861e7c5198321145e1e4c062876313d628da190cc3b00ee01d403c853f0afa2664344869d146e2e4471e41898302290c61d80550072015c01b803b011223f43128075144e0c8451981891f1243a487a432180aa00e402b8037007623f41e3807700e601e40528a4f0dba3b845768965145e346c062928d07260fba0c4cbc5144d060664f8a1b0302288c41180550072015c01b803b011223f41a291490c2e19842718a27186e48ec1e3887b11ed06061448767142e25b40c09125061a2fdc50d41818ece285c4b6833900aa00e402b80370076022447e817b11b2237466b81810c2e18ac51383b70312137450d418994661e7c03a807909c63adc28785b50f26150a0c2c2951e3d060602c8a1700ee01cc0c6815513a904ce1cf84d2811300e401d805500ae00dc0c29347188e0d5c01c803b00aa015c01b8185268e02240938133030218c4521819d1849060601c80570076015401b934900ee01e4723805912ca1d8c525819d148606d43458730826700e402b803b00aa00dc1ab9349030a4d1c044812702f601dc03c827b0266185c324864f148606d4513868b17b61cc450b896500b21d8c3b48a4b14561e3451781810f06143460a8a231b56286a0c0c0770fae200440b8a4f146616048bf413384f600e401d805500ae00dc0c293470f021e143eb87d909c628cc09988a319ae47243b18a4b0f1a20045178581149d04ce13d80390076015402b8037030a4d1c0c486310302290c099859d142d0626044812700ee01cc0c4815526c20a0c1448a171436066c51141858112049c1ab807700e601e40c28a270642291c32185c1148606d431e87011c8e062413d81551ffe1e1430987d709c60eec91c8ee08fb30a244128a228e03190c03b8079114601640df89650e6a1cc43eb8689173617b42718ee48b830c84523804b142e06746b84321864230b4521875f1456234c27d8c2d14861f5c3f287e30fb2288c5198a4b0ace1aec81f4321864213ee527875b064b) (ReplayFast.packedGroup 6 0x26744cd899f13460d0c611894f1a26213c33e846d167218e41dc88030e5e051c2db827b1af111b63ad802f0ee242343ae8b21070635d457285090f2e2ccc3c990c70e3a1b2c35e809317c61e6c2f58abb04ce163c0dc81b704d2457413d883505822b4467788b301160d2a21ac79716661e4c20c8435005d0e7620c8207060a0e0c3ad875d16421e5c59987710f26431c846802f19d20e7421ad1150cf21b2c35e809317c617ac8bb826915760b0406e82b70a6e22fc2bd8b44873b1dc43c990c719d21d6c58a83830eba2c843cb8689005e42343e0899d133e268c1a18d13109e0e7436586bd01262f8c3cd85eb1576099c134915d04f60b044918ad0873b1dc43c990c719d21d6c58a802f0eba2c848468b390b822b9472d83ad128e138c26c90b122be13840448c1913b60eec019839d00c50e0e3ad875d16421e5c59986890ee21e4c863802f0aae118c2b18b1519d21b2c59c91151eae267c68985c115ca0eb44a389da860b10d418282070ee21e4c863802f0eb61d74590908d0a6e1e5c9808b33028e05041c185ed09a6185c5e684e30e2244543e088bd07710e0e9db8970860b081c3ad875d16421dc4846802f0af610d42369301028e29b41c185bd01260c122dec7710f26431c017875b0eba2c8484684d509b2138c1d683af15ca014c6cf845115a21f0c1458d5087070504017825f09b20ebc1d3838300a511b621a87710eb61d74590908d009a0c1221ac7710eb61d74590908d005e3a340a49300860b00bc9808fe102924edc5e6894700a6134c23285bd16e9081e3b88793218e1d6c846830d0f364f948cf4201969e11cc7ab8201040e11b2100c689169e11cc36b867d129e258c2e882010e5e1ccc31c84a512160c1421a45d1969e11cc236c33b120e10d64928420873710fc1cd43738dba11b43df899d133632844a785fb08e2281a0f5c835121505b699885d482c307d40f581f700a23b443c98797086a0e9c1348263099e018c1b981250af616542c881550016058495b816d213a35b4863416d9da207ac0fa8435074e07dc13480630f2e04940288263099e0dcc2ca85910016058495b816d02aa15ec8cc91c7133a32842fe8a9a886b4a34939934c86e7155c618843508fe01ac2e885d306e6321a618c55722052bd60da8af4985b024c1f74c258da641448cc4349828e0a4c1a48f228beb1af42fa4c198282251c2f84bf59fca136257acf7d166111165b7899f166e1b742228b13120601e2222c5dd150e2dbc4cf8949037e2cdc36e87bd0bee306458292730f1a2cf438887c117ea287c55088e90eca0a4457a92ad0aae3b446e390a1256e2b8c53583c700623a1c1f98393088a13641cd838100c5306659b86dd0f7a162c92787c90fae1c4418682f715420a44190827106ee051c0a4901097b309d4139815517b1204640883230fa91a6634d869910a5240e58991e70afa1e4c58245538d1a1c740eb89e310a620d40dc85531206128c4b18ae30baa38ec51b8a6b159e1d9c543829d256242fa45cc789167e1e3c55c85a517162c144f188bf129e22e433e8e2f0d022b8c348841d0f7e268466b8cad0a82147c50d82bc9207253c346867c9173253c5be8b1f0b4a1e245c58b3f013e2ca445c86890cf922e6688802e8aa71a34998872c813f1c74589893d03ae35a44d1884f19c605542a98a6b154209d413c8bc104f60a5c1868a87159e041404f4553962624f46b4899d19421b5c38e81d700f61bc47619039006d126e49e86d70e3a075c0aa879b0aa6344c3978953093619f22a9cab9133e45e448187c7159e2a841869260893707fc3cd8ab909362cf436b871d127a075c4f1811b036e30644ce899b134232845ef894f19ae19ec45c838719062ca461285531b4130964f187630f562c7c167905d023930666b48c1582be041c43148b98a36128424d86d7129e19ec210833b120d027e46f82d510da027c59e4259917209625edcff914ed2f661868b6a978f2c740ce8b20978b20d44294b8594f63a4c53b4b6196c2297c5328a6928c6296a5b5d1ab0bf92d8653487db14d900de01b8e068d4f00dc3534b5f806e345a195c03706552d6e01b8b60947300dc51c49f9806e27e259ac0371d65293e01b8e8e949700dc70543a5806e0e92523c03720f5028e01b80a2948700dc63f469f806e1a7a05ac037016904be01b812e947f00dc7f94a31806e28c209ac037026920ce01b8832946f00dc5c242db806e0b6a519c03723090c6601b8318945f00dc8274a2b806e3d3a513c0371a05007e01b801e944700dc790449d806e127250fc0371ce9286e01b8dc2942f00dc6f84a13806e2d7a431c03710c520d601b8834867700dc19d405b806e016a421c0371085216e01b885a808700dc0214857806e215a42ac03710a9214e01b885293f700dc6d749d5806e30c24ccc1ed2579262e6268ac492e30e9c05f8fe092db32a493749678c56218247ed3b31c1e298a44fc06d0e0612c48e5489d8eaa087c125487b8fca2a923eccd0b1afa34523c3cd0b0a16373a398d22f15b11c1e54b8a8f0ffe1fdc54f819d15451c065868e1916511bee1bf81f128d5176671a85d8816f023c05b80ec8b934af43dd82471a91170631c8c748a230924326906889f7091c6a34403926216b21dbc9ff11450ec64d2868686af0a74449829d0cb2051c12481ad200a))) (q (q (ReplayFast.packedGroup 6 0x174c19c881d05ce0d4c0338e7b04f633bc53445d38ee21a143c4878b005e0e743c787d708de0a343b8802f0eea185c2e9439d873a00ba1a9c02f10160b9c1a9827b053a0ffc3ba83ad27dd1a16017880b132e2dc47f742ef86a61eea173c02f05ee23fc3428262850300bc04581b30afa081c6118ca10ec21cac3c48a8b0fc60a0454282e71a2229dc31c877505de1e2c72842ef8fc61efc4d08cd70142031a173c76115022d5472982e685031d8404581b30afa081c1a1872b0f122a2c2d28419005e0bbc1408bc3103a1e2c3dd8a831a1e352453b8247142a374495e42818ec2022c0d9857d040e0d0c611872b0f122a2c3f184e107761d84017878b1506343c53b8a1515020a047378a5316ba29c2177c02f075e15bc23288d3096a2f6c54042df85821d8453a8a8b136606cc1778a7323d60c444cd88bf11c20ae415b851f13aa0b7a3a5c6571cb91cce31c8a768e571d8404586bb150a1fe435a8a8317d2033434489b3036615f4103834309c211c43c48a8b1ca224944cd88bf11c2253c33e86cd0f1e29ca366c41b1eba27542e8c51f0b6d0a063b882810eea2d745a942e78bfa1dd4538815504f609d2103c1b30afa16940458761083200bc4ce82071c421b3417386b50d762a0c54287f9169e1742173c419011616940d9857d133a00bc1038e210d9a24cc46087610e560b041738bc314e60ebc2b784650f12125454587e31e561efc28f86d3057606bc33c868715051cae20c808b0b4a06cc2be899d005e081c71086cd1266249c3958761136606cc017881d0f121e2c3c787bb15162a0c53985391a921f8c3e18e4308363a240e98a1a8e5715f43b08a850ff21e243c58a8b1ca21efa366c771005e202c17b87890f160d4c3dd83ff0fae20741d683af074e146426a806321de504a103c08b083200bc10386cd1e320ebc36283fe8d9b06cc3fe8339133a15f43b087890f1e47aa2e8c78915150b7e3c58a82840f06cc1038541088214e43fe899d126615f42d2808b0ec210643c585d106a62a0c20e810505be16ca2e8c78b06721d843b8802f0f761e3c3c488311a1e47ac1ff8d07074e17444bd86410ba714647d745d1805e343c5738a6f051633bc4bb823909c22fec1dd8b2d2806389c3208f0702823f8421acc7d1de50b7e3c587fd133a23643b086bb06a626cc5418a85124a2a2c3ca82df14e50d4e5f48777005d081e3fe893319a206ca08ec3af08c9022e3ae802f0116159c585811d158e1ff45a381b30a3636b44a085390ba20a344998a99086a081c58e411d805e022c2b3875d168e06cc28d8dad161635240e989410ade14e44e9877106a62c743fc8789164604740338a6313fa31aa08ec9771302225c66b820d020204722e8cb0b168e32ca21ac75d06a62b1c017808b0ace2c2c3c48b230fc606cc28d8f850e3a35240e9853913a61d6c3c5878f16362ac420d84351d3e0b1c4cd8853008623844a7895b13aa1aac515867c86a71d74017808b0ace25046a4856f1e32091c40e88cb05222a62045c1b30a361d743b8808b1dfe0d4a045c78f0ee2022c1a9c78921890b7e1468105146e0d44055835281171ef43ae8ab105be1a244e98941036600bc3c58b1b083e107427b808b0126269c58e937b0fc22d3c4cd894f0b8319f42dec1b9060b06ec5ad408b8eba250416f87b30f162c6c01784d90b7a09a423081f50d9a17043c38b0b060a022a2e0cadb1f26285400a838b16323e943268d2a894f07d400a814c85bf129c16f45bd8eba1e24591878b1636250413288ff058210d22dbc85314360af4260c1b91069129e0d9851b0eba1e245918eff0f162c6c20d841d083e25043c78ab113a600bc0ae8ac7086a13dc3f28e9f0582290c4ce80db11e20d0c6118b1d1afe39cc31c862107a110d63ae8ab1158e1f9474f899b11c222fc8d089d3036611b421a42df8eba06cc3c58b1b083610743c48b2312821e3c55889d30a361d843ad8b0b1f0a2d1c3f1808b06720bdc3dd881d163a4dec5a7899b117e23844a78e891eba210c50d88c905be11ce15c846d856e147c4ea408b8fc606cc20d841d0eba2ac44e98ac723420a340828869133a266c4d089a3184622fc66b884f0eea16bc2d9834d06a2147c1628a430e560af445a890d0372022c31f84a6840f1dc46118775169640a44fe41b3840e1e340d9443595622b1c8d082b911623a7a0d9c435040e1d843ae8419005e29ec57e880b07fe0ebc0d98f190fae1eea1ffc02f1016134c26c80931fc217cc0a4814104c2014c03187bb08ca372c3a583ff0b9a120426041b3840e1d8453d8435005e1d7457e880b0f1e0eb41d78ad71e321e2c3dd8e6b160211b40298fe10292185c131827b100625dc44b81b316063d5c54a82910a8906ce3c78e27103a206c0d9446d8eba2bf4103802f0ec229ec40583af1e321e2c21a8e6b0f760eb456b878f155a03340498c2d09aa09940a384e304f6297c677863f12fe25dc689889708da207440d846f1d822bea236cb0113962c0c8038b4f27e23d5c7458473143510d610387610eba00bc3c68a7b15fa0e7640589e4870717ac26c4305a5a22a62103c75d0eb61dc420c802f211a2c845838793060a0e74103871108a21b2c5f18fc10bd62e1a103c75b005e1dc4846839d0eba2c8420c8207060a0e0c6ba8ae50a1200d43cb8b330d121e4c86384350f82) (ReplayFast.packedGroup 6 0x4dc0e985e79a16136216fc08b0eb61dc4846802f046a0b7a290c97f114a2fc423a8b3914da2b9459089e7098a024c35c8031051e2ccc101841b0daa284c43188e9020e36043928dfc85631d6c3ae8b210ee24234017812702920504685850900620a3c401897f17e2229442587250a4107f6045875b167229b41008ae50eba2c843b8908d083200bc0fe82b1024e05240a08d0b0a1200c4147880312fe2fc4452884b0e5214861fa83f307260eec26c83759b96018a158c6890eb61d740458b21005e17cc1d78771011642343ad82b101161d6c59c8a6d15a20a2c3ae8b21005e1dc410086890be60e9c57285ef0cde0dd482e8cee86eb022c0d9875b0ee225dc44b837516661e447c790c686eb2604614897f17e20a2c221808b0eb60804572875d1642279c3b8908d0ec200bc348867706ea021c031905d022a00c47fa80ad026e03fc208c88f10ad0dd64bc88bf05161d6c04589e70ee242340d9917704d22aec1608885057602c41d242e796de25fc40141fd8eb6022c3ae8b210ee2423401781fd16660b9c1ba85f31c561ae468583ff812613621bac75b0eba2c843b8908d005e0ebc3cc8abb0f22431c1588ad128ca4ee2173c08b0eb607f45998b3904022b943ae8b210ee2423420c802f029205046858509077225fc68993b90e5a125417383af074e4014031837485cf00bc26c80930d72119402941fd81161d6c59c820115ca279c0d9841f083a0b9c09385091f760ee44bc897f129e344c33e872f03fa046c5ad42e78eb6022c10081b3083a107c551875b167229b457289e70ee24234284828f19de25e44bf894f1a2619f49dc872f03fa0a4426f8305157508063ad875d01162c843b8908d005e080434482e707fe142c20086170bce195c322865f16722cac7aa8f4900662ccc27b83b912fe344c5b78aa32772330486e83bb14010ffe17382010d121d6c3ae808b16421dc484681b30a362c541ff84010c2e195c322865f1eaa3d24599921316562ce44bf89771a262dbc44b93b916d2239c55181550615100666a802e87ff022c3ad8b1505ce08043ae8b21005e0eb43b8908d0366146c2718de107fe457c0448a6d080238dc208863b1672136404986ca882300cc34483ad077225fc4bb89811a2608e466b90550b660eec24a84110cae19149dc8f551e9110063ad8a6d0ee242343ae8b21005e0a446cf86b90d962ccc59c863b077225dc44b87130682431a1ffc1b30a36022c3ad802f1bc20b9c10084190a72118c26680450aea037c1ff875b162a1d745908771211a00bc71b8b9912660d0c13490550282081a1ffc75b01161dc484683759fb22a8a173c2010eb61d740458b21005e0eb43b8908d05ce136426b80450a16462c7ec915e85cf423401780930d964184835802f0a1633546ba85e70aca0ac686e8aa284031d6c3ae808b164200bc1d68771211a080415882e705f7024c936805285cf00bc1d684d70a16343c83542b180a200bc1d68d0f20d6142c68584d284031d6c045802f0eba2c846888b2b0ee242341008a6d0c5206cc20c82b1009e0144173814105f6018c1938dcb09ee0eec20083b917fa25dc58a823920a90bee3ad8771211a00bc3ae8b2104020eb428d82e7028234445958a6d0c52136426b85390aca138c58a8de1077225e44bb88e10472149482a80af040d0b9e3ad802f0eba2e7c59042df95460a4471042b18eb61d740458b21005e0eb40d984190be61d6c017875d164234445958771211a08045368629075a05240a08053012627cc26c84e30a16037c58a83b912ee08e482a82078776372c0424201828e197c72e408b8ec21064017808b040e08041d6826b286229f2135c39d07fd08060458419005e08041ce83ff075e3c641a987d7011608040178419073a0ffc40583a7040e09ac0ae82e705222a5a135c201011600bc20c839d07fe0ebc78c87890f160e4c277820708de0ac45738b1701b62cec14686390eea25fc4c08bf1114a2dbc614826b281a2cb451d886084d72b9c59d8639051a3c643b0875d005e29bc0188ff5195e049c08b8c2d04d2014c04381d304d50ac60178201011611bc20c839d07fe0ebc78c878b0f1e13bc10381b30562036c6838b0f155e2b645308311051633bc4bc8977117e225c62f8e9f0cf2148415e42b1805e11bc1ce83ff075e3c64158899d18460bec14682df0eea4f7457042fb828e50348f08b4885bf0a343ba8cef0c7229a2158c02f073a1dc41ff83af1e3211bc3c583a707261e3c1588f8f0da64664a068375051a18fc677897f114a0b7c029814907de3ec40318c3919210b7e1d38c2d024e17a46648dd6840313bc1038761005e29dc53e856705be1e2c3c48a8b04021eec06d878f0fae207c5428e5114e629d431c8c5f051a130a100c1b30ec2022c103878b1506106c20e841f0f122a2c4d9868917d21aec0668a851ca21f843c7820114e6266c2c588bf11c2253c366867c85bf1d8453b87b30ec2081c53e808b03661e24545878b0f1e162c17d8a750fca0b7a17dc02f0f12159c5e182fb075e17b426c86171fca0ecc323804685bf1e246a182de8d0b00bc028804f17f913be3b890a0840f13bc10345d389b20c042f94353805e0bbe40582ee850329bc4348a56840f169404581b30ee21064017857d040e0d0c61184e10776372c1408685073a1f5c1ff83ad075e)) (q (ReplayFast.packedGroup 6 0x1f5c0d982010da6021c0828505006202b4437889706661efa458c6170f0a1dfc45888b314a629dc4a2862b150122ce01789f31bd922c630b802f0be2223412f84d6911b294c53b863d15091de630b84008147185c00b8b3d01462cac3bc888d116229b4315840115c922c65958f4d0ef1223600b8b3d01462cac017850f0a1a2b947cc862b0c4629b459c8aa3110b4d0c58a829b21a22d0491290b1108e467c3cc910716651fe62f393368ef300bc8738b210c32187430f8f5115ca29b4287944e8147005c59e802f0146439c59087790a1e2b9431b862f14da4c3c7a84779a1ce185c0d240a3802e2cf430b80a3091f005c59e848f0e8321fc55141a783e2069a247caa3005e143c3a0803505362eac0b58b5d091e30148114741806a2a8c6228bab0e823f4a0cbd3a710121bf462d94030902065a08ac1652711028e0518617005e29b408a850f0a1a2b94796863d11422ce41d384cf0ef21fe4425d4271b4a40ec7318ef304e61b2c3bd83fa8ef300bc287850d162a138c1dd83db00da1fe40ba8e63199a1f5c3bd8809168242c42708343056326744ee41158146185c0178b9b022a1d1c4698131128a0e9c158852f2806183c6e487250ef21fe60b88aa28ef300bc26a814b0df2359a392c04d280a07b45c0452f805e2e6c4a283a70262234c3a387391c4e375c08f814b09aa0134042852f0ae90ac60178b9b128a0e9c0988ae51a6a347c3a387d714da2a240d982010da6021c5a08b151c6e42c42828bb71a461efa100ce272806183c08f814b03da34fa0d9cb9b005e1b2c39c808f0c1e05c43bc411594da00bc59c863d20962b92051c617005e012c59c808b14da18f48898ae48117051c7df82a119f2133c13340178ee21d6c3ae808b211a2c841008ae5002e18fc31c8a6d1672179c551401781161d6c55182b101161d6c1008ae5022a06cc051872516722b4458a85031c6e0a343ba898119ae005c28e80c68e4b022c3ad81b30402045415880a315a22b9458a85030eba2c843b8908d0bce29b4145877512ee08e4392877795ca2c54281851b1bc246c482a87738dfa0eeca01472581161d6c1008ae5022a2c5428182b10366028c568802f0ee242343ae8b210bce29b414587751302335c6148977112e146c3b084c5218e2de410687bf08ea20d44358b151c6e00c4080801c8bcf1964290c2931b8d028e3b8908d0eb61d74590802f0522367c05182dfa8864372051c75b0ee2423458a8ae508760b7c81383410eb62ce43ae8b210ee20ce428d90c70146416477540a38eb600bc572850313ce1d742628a6d242600c44bf89771a26229444b8e771b0239c45e988e9143e028a16fc0510eb61dc4846802f0eba2c841488d9f0d96359c01e812710ee29b2158c11501161dc4846908123160d04290411581161d6c551811501161dc484682b10ee2022c846875b022a0b7c536877304021d745908419005e1c942f382911b3e014c1d781fc8bcf00bc20c87710eb6022c3ae8b21040204543b982df14da1c9468585e70fae42340d984510f222ccc20f841d0eee1b4c37e8b2b03fe0e4c13741ff83fe00ba3bbc02f1a161ddc0ffc1ff09b11dde53683930e562cac3208ccd28051cae57289e71f323a1c47b8b8913f617fa392d08d0fae2b940178051009a052435f90dd1c4e114459580310be60e4c392872b0eaa4a1426884cf01e51cae572849509620fd447b82390e524bac3ea4729865a23b2392c6d304df2b947cc826e8bcf423401783a70bce07fc26c8d0b1cce49b22f3c2b121190b7e3ad875d01162c843b8908d0a420a4c6e3865905631c441a09060822b022c3ad875d164200bc08a82b1075e0e9c045875b0ee242340178201006a1d74590814705be024c03180530a42478414981a382c6068a290c08b22bd0ac63b8808b211a1d6c3ae8b21022a051c15885f285bf3d9455142b181161d6c3b8908d0eba2c8408a82b1167233e4595820115ca06cc28d8f55166620e45b7897f0eb61dc4846802f1dd639cc55183411c410ac60a386590be1076e02284d8822b022c3ad875d16421dc48468419005e04540ed81ff05621afc2f342b1805e1d6c3b8908d0eba2c8426c926d1a1507f635e856503f907fe01780930d9617cc0a48d0b00a607f625b846483b704543ad808b14da0804572875d16421dc4846802f07260e9c0fe81db0126018c1dc86cb028225fc71388a516563e6474341db822a07f43b8808b211a1d6c3ae8b21005e0ebc1c9871d040229b42d28ae5077200c4147897f13062fc4452884f1c523a1c21e84690952242c48781ff22ee457455d8ad103b61afc713903483b7279c02980cd008620d418781da83ff1d6c5368ae5024e3eec42581ff106907f6045875b040213cc57241158eb6022c1008ae509e61dc4045908d0eb61d74590802f05be0e9c1d78393083208045728a6d167207f4158847513ce148403183b9022a00c4147897f17e222941018e87070e2d6a290c75b0ee24234133917722ba09a413d8abb15a20b04677823512fe260c5f888a5109e41341878863020e00c47438dfd0bf232ba16fc08b0eb6080457284f307721dc43ad875d01162c84100841915ca29b459c81fd056217cc017908d09e606cc4bf8bf10a42099c045827b005e1d6c1008ae508ea2ce4536875d0ec200c410182df1096063408b8a13111a) (ReplayFast.packedGroup 6 0x18c453b8a530a1e4cbc53840b58146005c06189130146030c00b89e3005e1ef42ba8acf016a29ac06885390ac235242b38b0503a62c4c90a89030f1e2ae474f899b1342268c4708cd7109e3a24672846881a3028c0178419002e030c05a89fd166e2c7c535863715c6034478c861f165215d456787bd13c6185c0c183ff0f1a036c3c78b0516264854481878b157221a4598899b133e268c47088f5109e3a2467283a487ff00bc36189a7012609a467d8dcf07f2184a0c1c0c314d627f459b802f03060ffc4d34183805e1e3406d878f160a2c4c55c84d913e2021c144818281a315bc36083a921e102d600b80a3018615d458f8419005e17d416082ed1e320bfc17e8ab9087615bc05a80d10c660ea428584b301e61edc23240d1802e028c017856f0c2e10643608787096e2b8c232861d07462ca4550816b1bad02d600b8acf06221ef44f18b13242a240c4f88105183e26744cd89a1068622fc66b84e1057216bc1c3851f01a202d22fac0170146030c58f85f5002e028c45d8ae30c3a25063858b289177005c20c802f11762a8414991bd04ca352404984cf134e43c402948bb805e2a8414991bd1a92373a2fac0c3117515d60518017005e030c2ba85f513fa2cdc486c9070ace49043c34907805e207417b8aa125a20a4404988ff934e1eec6a48247119517d601780c30aea17d440e88bb96961c2e8148aa08beb0a7417b80c3005e12ec5a588411176008c078914489770bdc25d457585ee2c7c3198ae3103a18dc30e8a6b165212ee03380650ade1eea1f3c3e70c6227a21f3ca690c3e2c9a061c6171eee00bc0ce80c307ce143c51a8ba7006a0a8425d862f164e085c54f44bb95ba085c54843e78186185c0ce8bb109ba2a7c3188a548187185c06184dd1531030e30b8f77158e00bca238b0b0f3e2f1c3ff878f004a0674271850f15b62e9c2518851020a200459185851b163a7a051c0a30ec6030c54c90cd21ce185c01784dd0a1e0f9c5cb8c71174d0f9e3b1802f0c2e13742878adb006a143427192650fae0a5406e8b1d0c462c64475821681bb1d8c585930f26864c4c58c8ac71646041442390e923421e6c57e40c38146185c061907107ce148405180c320e20f9c30b8017005e29ac25d8ae30c7a18ac59b8b2911a64c1c029809306de342c26c83a71bae05c40b98ef327363c1c2589385280644ac1258d3f0bd609a406e808486df00bc469930700a6024c2ba83a70b62389c0a08ef327363c1c0369403203a34fc3a7824b06de3f622d8c02f11a64c1c02980930bd6436489f45758a3222ca25dc0170186028c8388617005e100428584bb01260c9c3658d3103ad12ee00b80c3005e028c83886170802142c48184e3075a0f9c26c84bb0292050474685ed040f14e400b8b1320e21064017804508c63f642ba8acf230e037c08285af12660d0c10384e0897700bc1d684d91cba0114134440da6824af4a2b84ba87cf005c0618aa0846f0ebc2fa40c381864c0c05180c3046e00bc3b38a75081a23c453e87f7020a3cfc271850f14ee0ccc53890d10e1616c42d785b30a7e0f9c53d84e1068626744c286d30f2e414463345b1926624bc1a188971ff2261454086d320a111a62d8843d08d22f12478c50d0e8d103601780c301461d9c11b840d0a1a49a4538440d9da61d9c53a8a7d081a2a2c3c98a7b0a7e13c4425c02f020a0ccc2d78a7112663fec1a18a77001213847998a80881b1ef4417840c846f00bc3b3861705464d0c4d881b314ee2a143118a81208e29c20d9c2a3136200d411b808b24064cda061c0a30ece185c20c802f0366138c287850d01861abc29792b7111a212c29d81c9053e4ab45ea802f0b0a26144ce834309c20eec6e58da500c62f3c1ad8fd8909700bc14f80e51b3e3f32357cb8f270e29c2061c02f0366143428780a30ece030c76988b50fee29f4530804b0401030e01781b30a1a143c27180a30ece212c06188f1111a23fc95b8767111a14bc3c9861714b629a452f88b105ae15f4932893306861f2c35748ff805e143c30b8a510ef123c6017850f0ece185c40488f114a629dc3158a811e5a1bf44509403074e3332478c50f0c2e012c9328a55153618ac54848b5957e29d447f8a58909700bc0d9850d0a1e138c0518767116a23c44258abf14ea23fe315804b1591212e017876709c6143c28688f10c2e23fc53e8a7714e20ccc3158105221e2a040128f2d0f3622840b88a7b074e133c425853f077616bc6698d7e91ff185c02582010b0a23fc8e68343133a283c3cc91e891ff012c8b8420184022b62478ca5914c2294c52d804b020a16145328a55078e43a414a8a5f220e1e5c97d48b58f7a00bc286850f0ece185c446882f24ca22d452a48ed957e18f456648c9805e17b42f783a70282375c12182d1192522d601786170ece143c446850d0f7a20bc93287798ef22a420d9c617080206cc3a3861701461d9c44684dd1522295430b84dd0e8e1de631e8a9e8367185c05187670ef206cc44684dd153e2a44458c63d14a914be56c8a610c7a2c42100c62b161906ce01780a30ece1de445883a7036600bc6ff809309aa436406f8141010906ce017861711620e9c1d78a5314ee18ac54081b30a5e500c3078dc90e4a014c01784d501be29c40b8808483671dfc4118a7514ee29f4529802f1a6a1c2c1d3878504f6)))) (q (q (q (ReplayFast.packedGroup 6 0x3e2423c8a9b153a190c3cc8fcd004a50948878a8e8ba326dc2c2819d0f161e343c78a9f153a06d454a80250fce3bdc20d87131336268445f88e1129e335c7448f5d0ba232b252bd2bf12c62f7c54e8aa30d1a2a3c8dc853f14ad2f56051802f14ca2b7456482d92801104611a899d133e268c02c8ca11a26213c7fa8ec319363c5c09b8443082123ce47988628a6b3d4481384a30a69239e2828e2911ee229444b89352006239a015c50500552eae8428b3291130a540a48f228abb028c01784c50aba26fc55f8acb15862b1401885050b02106c2518b4f133a266c68d88e1129e36047448f5d008623ba2aec0a3002e00bc2628883046a267c4d18d13109e326c39a8ea1111215746fb8b0e8abb110c441899b129e22fc18882351eba19dc15b82c70086273c1a789ca8a9706743c4855d03921e3c012878d0f161e7c00b802f098a277c02a8a69159a2cbc588834f08360414144831109fe08bc4f280431111093e012824f15be296c56d8abf22160faa127c24f158a24e4530424f849e34f45338a5f14b214145a78c3313b9093e251824f1c2a2b2c2828e290d1646442a54ba1986e1d0a5b8cc3716e12e7e2828b86972b14344108c0c970f1f745c0c585108e4a043a14b79908e43a48b9879b15292dd65958ae51bc23ed2442c02f24d214345958ae51f322212425c7670a7e212c53a4b7196562b946f0874296a7196c3db4119823204da5a4d3cb16552d1e5788a7492b31d9c29f8c811ab629d22a7c19d183a4262238c54f158d108e01291a10622153a102c4f12399046e586819d1342268c66b884f1ee6299460e90ad09e201ba020c0a3133a266c65088bf0bfa17ec15b8471070e081408d8a1311c620dc0208422866b3fec9b740d981b20cd2354c85b12b21aa25a2cad70afa2b62596cb191b5a33dc56d4aaf91c23a2252bcaff1602025c52f4a51869e2c3a47ac51511e90e260518da9238e267465090cf23b6267c6898e251336238449f8389244e3dd4397841d1d1228da51dcae10a0a428a50bc99d134632844278cb10306476a4fec715153d27ce0588a17061e0e924f4c41b083e028c51780b1074a1bac967457183720e92192c65f0ae22fa419249e5858e02c473f834c93bb128c8a749db8dba2bc24ccc2891f9525e60368703029d25c632f8b56928f01446f349138a9e385247ad17d26dd000e00184e091db018c26a48bba07a029462c48b189ba44d23dbd113005d1ed641791628f5f01b4034939a8ef700bc09887670a7e1abc53b8a75066613b43fb84e10776374c36986fd1a0a0722334ce63154518de53685f58ece294a2bac1c922361efa236ca850ed62f1a1ffcd9b14c50dbe25191df18e9096654b8a99151e2a7c52a88d10bbe2a4210bca2f0a4904ee13084d8816b1e5455c40a3802e04ec05a80a3005e085c35d8b370f12075ca0b821b28622b8c311863d16522e545354217802e028c05a813b04b20dbc30b802f064e17bc2f683af042e35242b38998842f04ec00b80a30c2e02d412c85ed0f122cfc3c78ab9005e0e9c1d7832715c617bc3c58b310f1a2c1410b87bb03e61bcc5e184d5159e138c188858b15420ffc59486e717422fea1ffd43f1bae05ac0a5436f8c2e00bc2f683af0f12075ca0b821b0ace40fa12cc0a30f1e028c3c5801702762cc400b813b15721f5c10b8a8713c6028c017878d0f121ec40eb8b05167e207406d8acf16262e2c18882c310d2266c45f88e108da43aa10bc017027602d40518617083200bc1ce826b075a0ebc5718f191e360d4c53587d70c56075c59480db06de2a8209dc0b50146185c20c802f02760e74135878f075e0e9c3c587891e323f847d783530ef631b209dc0b50146185c01782590276143c2aa8e5b0f6a0c9209dc0a3016a09646ca802f0c2e511c0ce83ff0aea07246308669004a04ec35a81b518be268c42792c9042e138c93484ed152d085e01780a30c2e511c2ba81c90cd2009405a82591b2a31841ff819d02761ad40da8c5f1346213c96489a119ae266c45f899d06861e346d480350bea2fec14d821700dd04ee33480250c6e00bc0518617288e02d412c8d950aea31840e483ff033a1e2c3c687af0bde17b40da8da9028a04ec1d783a70f7e014c4ce899b1342268c0478343117e335c42784d52592138c3bd85f517f6403403746698f1e028a31bc02f0146185ca2380b504b236542ba8c6103920ffc0ce878d0f164cb46d48a09133626844d188bf19ae213c3c785f598c20724012917314e22a5c54f92c90cd22a5428f8f428aeb1e2405144699f3e16ca1ffcd95033a2b3455f862315924e5c5474259805e028c30b819d016a096419c892b103200a42aa8a9f116237e212cc02f0146185ca23819d016a00cc6e292b70a5e22343c581b50f1a030c0688fff0fae20040e48da90f7e268c427878f030721b401240d1833a1e2c0da802f288e00cc6e2877d054a034479688a102e20e9c267878f0f12021401281c918c202bc96340d1805e511c2ac877f039231843c787ad0f5e00942f784d5024e021c62f82c304b1030e4768a58816b028c00b80b5197a06740688617005e2e9c287877f1032368c2ac81c9018629fca238b0b0f1a2bf427f878f0049034630b80c30f3e2f1c0688adb0c462c6408a8035004e2a62068c02f0a1e4cbc54c40c3805e06743b58a850c5e) (ReplayFast.packedGroup 6 0x106401787bd0362077c14a80d90bee31c49cb811b0c8605cc3c5878d0f1e06d464a89cd010e018c5c9860907220e4c26783a30f0645f478c87d7102e31dc6d481270f7e093c4ce8b1115c229a493d8acc82e706c40ef829504e606c40ef8295005e03649cb811b0c86496c135850d1de232544e682e500c610645c9860907220e8c268817318e222ec3a28f510f7a028c18682af0f361e640da92f5221a1d8c57e8af1158d0b9664380f104e509ae32187bd145216143218a2909da31c429a911b272e1d1414a80a3083200bc64a89cd0062018c5c981550c120e441c984cf074638a43c18901114a20bc0de893521ba16cc09380a10315046e0d880d903be31c414a87bd005e1374932850d023620bc135835b04e509ae64a8295083200bc8cb84cf00c637041c8411b8362077c93287d7005e137428684e301b2325463882950f7a10643c5878d0f6206d46d482650f7e133c031899d07220d0c5c640d98362077c14a87bd0146106401780d909ba4994271850d0fae046c0ce878b0f1a1e3c7bb87b1036a36a40128e4104ca428c4ce89a1099e328466b826b219e32c4995868b0711046e0d881df01b249943eb802f09ba143427182950146046c956930484af2cac5868a65221e2b220cfc57b0a6e36a208dca29234e2e0492d40d98362077c051811b01b2067c32a8a29234e161492d84ed1741067e06c811b0362077c14a87bd0146446c0cf87970f3600140da8ad5214a24542bd857505ca26744cf84e31942344c85191db0d1a31d49438adc833f03643de811b2236077c0d880a3005e13140cf85dd26063bac5b0825708ea06d470e86731e8209bc1bf8ae10dba2b721bfc7bd223614144738b87204109be1c2843f17060e6a12bc7bd01b2046c88d80a3033e3bac6d48575133a26846508cd723b63d0429f825715ba37d474e4257933a32840d881df0146376a0cfc7bd223628a47a891a724b63c2436e8cb881b3046c0d881df052a00bc2868b950f06067c06c8f51234e1b7412b40d983be4c0c06c42578146469c92d854d1f69067e3cb8a5c81b300bc28681df1f8206c45ca8ef102360a543de84190cd636fc5fc8bfd00a222240a490150f3a31dc76f83a703d2018c3438c8d01b209ca08dc1b103be0a54017811b0a1a2eea08dc7bd0f1a36a43c78025033a1e2c0da81b103be028c017811318c239044ce8ca123b632c451d83111bb6046a089c19d052a0c8440c8113033e36aa0efc1b10f7a028c12b819d0f161e343c781df04de120c6d4842706fe104456c8adf15c22b7414c87e71499120e0ce802f0a1a3bc440b856728b21e0c269829b0cd61a142f2848286ff077c12b819d0f1606d43c7878d03621ef40518da9084e1dac208917d09c62cb4851837f1f6a2c321bfd17d09c6206414c819d0f1606d4051802f00f21f9c251899f1342344c66b8c750e6a16cc344822701fa0dfc5e182f9075e2db42f9811f04e9104601281b50f7a318450b8e4084df077c12b878f004a06743c581b50f1a06c43de80a3005e511c4958da9084e3184720899d1346328442791db10da32c20efc2570f1e00943c6878b036209bc9cb81df15b22b5c53b84eb09fe190c4958abe83bf06c412b878b0f1a1e3c137802503be0ffc5298a6114be190c27f892b14b1077e0d882570f161e343c7826f004a06740da879f0f7a077c2ee86431256152c630855c83bf1ef46d481b501464a5423692290e7e01e43f384a31dce10744d08aed03be00041d8ccd70456293a137c5f7004a06740da879f005e14347788817288e21fc5cd891308da0ffc21187d11106379475042578362028c20c802f1f22439c1378643272e18dc796815511420e4c12b86d31ba60eec89d806b270a13d474388f7047213846bf85851f1a3e843cd85570a1a44f212bc39321ce190c9cb8637014600bc1d88a8909ea095c2868ef111e22b4459c88bb19ce236c4cf8ea10f7e00943cd8efa84af13d43de90b104ae398c8138bb90ae9095e14180310f7a38dc63087bf133a21cc02c8bb704ae062a1d8c39321ce190c9cb863701461d9c27a83b11f4226144ce89a31a360d0c4278e2909463cdc731877b14ea3e344b98d72876313d48738643272e18dc018802f0a1a3bc44788a750efa22ec542891f133e220c7c780250f363e32137d0e71f2206c43de80a3005e0ec420887d7265a18dc13787670fbe438c4dc8a7484df1ef40178b2b09ea3ed41378efb18c642c2208c3b11f221ef40518419005e10445958b491f6a3e342bd90b11d7e155c740853688230ec48738f91014610640178767150232e49e58fb51f423e342bd850d11e21e6c3428c308763439c7c881b10f7a106401783b10ece394c93b88f10f2e438c2088f8c87631b4c87387bd0e3244e43568ddf110a0ec2208c6d321ce1ef401787671ca649dc27a88f10d5a377c73186871f42212c4d241b18ba2028c0178a91152e14340d8819d0f161e343c79447153e06d454a80250b163ed454d86430ca24dbc9908f3d14aa354c54741b1805e143427a8aa3226a41bc98188f11f823cf452a8a9f17fa22ec54792bf03a6104454d864319ce3f344cf81b503621e6c8f74411951e1d9c3b189b701461b74208815303621e5c54e45d18f7a2a4427885d1154644d483787dd17b62a7c709804b151e2a6c0828b7897b74c0c52a8585005e)) (q (ReplayFast.packedGroup 6 0x7a600b802b13c611ca0b9c02b002e1e3457c8b3d211a43346e3827b122d036601583391cb2005c58980d9160a1e3459e82c912e604d646b88d5117e225c15b86790f810366015801716261604434899b11c23a244d1884f067239644f1834f19ca08ba015c017005e00ac6f980d9033a1e2c3c6878f0f1200940e4817303d230741078c61026a015458889df14d22cbc566810505120d3c18889e5045208be11783a4826b00ac0178df301b21e2c0b98333026a2b2a199c0d90f1207243c7802506220cca09ac13501b21e24015802f1be61e2c3c78025039205cc1078c61033a1e340da80a3158626fc5638ac50d16160465287bf22fe266c1188aaf0749083e017850f1be61e2c3c78789039205cc0f48567288e083c20284d2866704d4017802b0a1e37cc06c878b0f1e00943c481c902e606743c681e9036a028c3f48883046a267c6898735092a083c19983eb15fa0d3c585433394a22c02107c8170ace08267e080f2826b00ac0178df301b21e2c3c6878f0f1207240f48c1d04a600940b9819d036a0f8c05184c514c6297c5338a59135e1a2c20f841b11060c444ce899b127e22fc4a78f5d16fa06ec51782b9058e04d402185e311de0e620f4c02502e606740da879f005e11c423684231106268c42781e9066a0ffa0f4cea10fa105ce017850f11e90366017802b1be6143c87380d90c9e19840b98d2103d2082489a41e98f2e1e6c0f44209805e00ac6f980d90cc23d4432791a70a1e439c0b98d2103921b747a580a307fa3e542ba41e9805e1e7436480050a5a28320b9c02b005e37cc8739135052a05cc3ca802b005e37cc8738c1d0a1e1e0c3e681e91b9e36344e041e9805e00ac6f980d90cc205cc3c8910d036a02943c988bb0c9e469c8738c1d0a1e028c4a384d309aa0e7c031813d04c60b040f4812502aa17f44a58ca1109e25949ed8763277105ce01580d90cc222ec0178df31ea2193c8d390e7183a1d1428780a303924ebc89a8295071a1e1c0288c370dba17f44a58b6f037a267c79c8c5f024e3c8c01240d9805e00ac6f990e70a1e22c2015c0a301b207243c980a50f121e440158f8d1f423e4487381730a0a08243b3853f0666083c79b81b519020dba107c6550d5d082606c81c90f1200ac0b990e70412398c837420981b207243c4802b02e6439c05287930f22028c0da8b750c863b74837417381b207243c4802b02e618dc3c88bab1f2202947d087931f1a1e5401280a304123cdc0da88bb12b2279c5448ad11bba030410789630a82253c7ae83a4841305cc06c81c90f1200ac8738f91014a3e843c98f8d1076202432a84e30f020fec15286bd06fe0e143b3853f14ea0824540438581b207240b987890056439c32a883b10121e0415280a507f61af41bf879301460e145ba437f8dfa0dfa1c2c02b01b207243c4802f21ce20ec3c98f8d0caa05cc052880907f61af43c082a509c618dc3c88bab083e177420e80a3098a1b4c1bf8b2b0e561bac525839a86ff202405288cf14823724819417381b207243c4802b02e64344837417381b207243c4802b21ce09ac0528fa11f22141432e87931f1a1e440da8bd1109605ca135c2a3144905ce87380a3091e2dd2015c0d903921e443c480a50f26028c0b984e300564c0c9898a2924b63d4488681b504d63c745ba41b190124a7a015c1b1052a05cc27180d903921e240528793014600ac2ce880924ca271432a8a2924b6469c5b8824f8ec627d45638afd04131fdc864402b81b207243ca80250f221e240528793014606d40158de1049e22ec4c582c9041215f45f6810514be2c0411a82890d1a4b92104cb0f15f62984588868d0a3a356a015c0d903921e4c05287890f221e540128173036a0dfc27180a3005608221b7c7f306dd08265368a6914c2297c53387f30a7e077a015c0d903921e440da8793014a1e243ca802502e60dfc271825300562ce45838b33083e093c45d8208849f06c406c83410391082658a80a3002e00bc262938d154e1dbc472839a8057028c06c81c90f2206d43c980a50f121e54012817306fe138c67b81b1052a093c0158a29161e2c443218fff0d1a3b743eb87cb158a284464d402b8ec600c40d8829502e6138c06c81c90f26028c0158b1d1606190c7ff853f1dba06143eb8acd024e0a240828208805703640e48791036a1e240528793014600bc25187f3005609ac396836f0c8625ac29f8edd13fe2b0a015c7f3036a1a24886868d0056190c559437f89c6028c00b802f13862b645a28ae514b62b7c49b8ae10a7e1fcc3468a27125e25840808ea71c7506c654880d9039206c429d817309c61e443c480a50146234489a8e130c8606d467b8a9a84d71d8c3f98dad13ea0dba127cb27161a2bfc5928d370a7e15f40efc68d06dd06c654780d9039202940b987890f26138c5518a91226a1e4454a8a9711a21c1c29f810521d216bc54d89350096344c0da89fc82e705cc54880d9039202940b98a9701b2072469080a50f1205cc3c987950f2206c489a883b11762a7c55181b5004a028c0ef8bd514ae32fc54e41df89da03640e48789014a05cc69087930f2206c489a883b153e22ec0da80a30c862e6c46487cb0d12183463a83bb1aaa25920d8d44f26063efc0da88bb153e469c514925b221a315a0b9c29501b207245168c0c82370e4ca2d40d98146) (ReplayFast.packedGroup 6 0x51645828ab9167e134c2c58103163e32f434590a10f0e0e7c17e8063026b04f45508143064229ac78a8ace820700ac017800320a64282067c02b019d040606c871d0ce600ac00b8af5167e1e24067d05d2199000e06c802b002e00bc08190cd00061b5459480cf09c6412c50140cf802e00ac33980d90e3a000c57a8b3f0f2a2ae40818b3d0f26369c58286db08ea1a34589893d1206278c04f83a5059a1eac4c48993177a335c0f485af020a0c6204fce891d460402001c0d9002e00ac0818b3d0d1a2c4c49e890313c6000c3c98795160a369c55c841d0836289c4c487ab059e0b342a9400381b2005c0158103167a1a34589893d1206278c0518b3f0e2635ec4ce899b133e0d0c650894f1a2619f4396809f0f36126c55c89f116d206ec001409f81b2005c0158103167a1a34589893d01462cfc389899f1a261cb421e8d4b1336253c33e81d5219a00bc6bd8ae3075a23845ef8767211a240c33989e3160a1e746d3809f055a1eac2928b29019e33e416d8af114d5040e06c802b002e2c4c49e890313c61e343c78789160a2ae459f841d0dae24944cd88bf11c2253c45c8e890d9903be5e1810281b3005c01580d9159e2cdc339802f026a074c0ff833b211a07f459488d30c824c1c0298fbd01dd07f6015908d005e07f407782911b3e0b7a0fec017005642342fb8ae301461064017804f0d7a0ebc7f081fd24e6280c481879d0e8605541858aa08677005c01580d9159e074c0ff8ae3166e028c017878d0f12015459f83351652428419943358d7620744698641178610a42e44333878e24b2103c2f706a507fe0158017166e00bc8668cbd103a0bdc0ff80670ade1b043dd41ff802e00ac65e802f219a0bdc483856701b62a8492086c11fb243bc0a6832083a700ac00b80d9159e2cdc01781d3219a243465e41d3802e00ac59b802f2876195c1d6832715524234365878717c6081c55041358056005c06c8acf0f1e42345558aa081df005c0158aa081b3005c0158b3701460ce406c8ab90f1e1e543cd90cd08a22cfc582813515c6074c32080ef1651074e015878f219a423420c802f260e074c68581ff075e0e9c0298d99012609a40a080bd817a02120e9c3390056005c09a879b160a1e543c78451219a423459e882d1b4e00ac501801716264c1c5718339005e146408288b319ba2a841d78b290bce16c4206413580561e3c866908d0f3600bc32b83ad064e0f2419985f10d96366410381470126462206cc01700562cdc01780d9061e0c4459f8789211a433409a81d306672aa43c341d38056005c57190a1002e00ac06c8311167e1e4c582841d061e20d4485841b166e04d42d284a9101e00bc262841f0f122cf43b18a1311d20e6c18680a303a615ec3ea86d30dfa322c59441d3802e00ac06c8311167e1e4c582841d061e20d4485841b166e04d42d284a9005e131420f8789167a1d8c50988e90736423455090cd0bce29ac051945b002e00ac59b80d906222cfc3c4908d154243342f38a6b061e1e4c582841d14262cf4164841b13c62304493895103a60ccc2a4851f10aa06dc15d4333802e00ac59f8793160a107419d895f083e278c05189d50cfa1bd44fd874283a7230416480170056278c34d86770f4627cc15d4135802e00ac3c98b05083a1e2459e8aa10672278c5898e591b4e15f41038ae31406074c48c834317be24cc09a869b1471081e00b802b160a2c4c2be90cd211a2cf40178657075a0c9c66a85f10d96138c0a08093040e13620e9c02b0f12433400b8793160a15f47fc84ed16521dcc2704135867239646d391b881b3005c0158b3701b22cfc09a8789167a42348668793160a0b240f488bf11ae0ccc58988c11942016455085e714d60a241b7802b002e2c4c59f8793160a10743c4908d014600bc19d834f12be074c37a878706690dbe01580a3002e00bc81c8203165200c48298ae2869f005c0158b3f0f262c1420e8789219a2cdc4f180a3005e0e9419d80cd12be1b2c37a8d0f066b27e457141358056005c3c48b3d0f262c1416481e9117e235c46189530836107c20e89e3026a1e842e04333922e0a2455085e714d504d60158789219a423400b8135167908be32b8400826b0b2400b802b13c62a842f38a6b0512156c51f40d98672005c0158b3713c6106401787bd01b2169409a878d0aae2cf484690cd08a20b240ff8bcd1da24c1c1d7839315c6428402980cd045e317c4ce899b06862f7c45f858f056e06e433b81b7142646e42208854845f005c0158b3701461b4c23a86e70cf228ac59482b71216500c46083bb1a36488c1f6413581b21ef4156801700562cdc3398b050f3a04d40f488c1117e016468d83431336162c3e4801700562cdc33987bd055a1e741178a6b0dce2ca4369802f0ace206c582841b0b4a0ce4051828906662b8c85080311afe28ac1dd890b280618547b08b1f02aa17840c543339f52192c25c83e1206508be01580170da61b9c594859f154107a600b802b13c60ae415b80b1037205ce0db83a4826b00bc015801705820b0c06d8a870d761b0c36089a70fb2024c00a8269029a486455040d9802e00ac59b89e3162603645358135160a1604434899d1336328445f88e11d1207a416282c3150e15c400b802b13c60af44f48940826b005c01580d914d60ce472c8b130f1a05cc59e82c90269))) (q (q (ReplayFast.packedGroup 6 0x2c1c02a845f15ae18f406c8ac30fd20f1c0b9854506be071e3c58b0082e704f43c78b06827b2a54996813d0232117ca0d8295181a3ffc7a08afb0a1a482209ec79f0caa49947c64119827a06745838119152904f654a80a515f6036456181050f7a34e43c48b0705922c0c3c88b010d1a1ffc0da932d14be08d4144813d25ca27b453d416d8eda2ba209ec789026b1d9c58341198362506a06cc0d9138a2a5206cc33901b2326458140d981b22a54080c9b9005d036638e810103921dc457d80d9160e2a541a2865b1e81036606c8afa82032a5414c8ffe81b30154582878b1602365452f802f0aaa2b5c28284a301b22bfc321892b152903662aa8ad7006205f206ac4a3019f4e7c7fc40a38e024a5c0ce8b26808350ec19a402ba87a17ba00bc64108a5000e01780170056278c0018b310f161e443cc8797167a42348668b3f15722c143b1876701462b3c2288311059201040678e9f13362f7c45f82b9056e02c428f91b90d12110c0ec8d11281a215c3538ae314d6223c08c8c02819f2cc43cb8b050f22162c59f4041802e00ac0018b310f322ae43c88b3f01462b3c188878b08a21e5c5828b2913a2005c015800316621e6455c878b167a028c56782c90f222cfc18890cd0832266c02088bf0da61b7415b8b37035e514205ac5cd0b9e0852051c01700562a84015801700062cc43c58799219a423420c802f0522367c7e686b905be01441d7920b0be6050413a80498f8a1a1c3038f708007033c015801701b21c7433980a300921e343c48b05167e02d4535800315c60ccc59480d5197a2a848288061071e2d7206ac0170056028c024878d160a1e2459f80cf00062b8c1998b29016a1c2c5354003802e00ac05a8a6b005e000c02485670a1650c426984d5197a0e7c1d480630f0e3c6409e9150816b0364015801700921e2459f86d70f1a2c142c5878f157200bc0018567154202d4571850b2862134c26a8b1f197a0e7c1d480630d163c548778ace816b005c01580b5197a0124001802f0ace036438e878901aa086c0bd80d701de2fa40668689150e0a0c0188b3f0dae1e34582858b0836107c20e878f1572278c05185bd0cfa25444a9812f00b2267c0c787c90462286a06bc02f008f013c1d78bf5008d035600b802b016a2a1c141803101b201243c48b3f0dae1e34582858b083610743c78ab9019e278c0518925133a266c4398059117e23844a78f5d020214942db80d701a9040620d841f016228bc75783a4816b005c01580490f122cfc3c78ab90f1a2c14550817b01b21b5c20d841f083a1e7c4f1802f098a094c05a8925133622fc4a78f5d02021dbc455883f1086287c0dd80b10579040606c8017005601243c68b050f122cfc492899b129e1b5c20f841d0f1e2ae44f180a30d162df46528304816b005c01580a30f1a2c143c48b3f019e0ccc59483e3005e000c2b380d90e3a1f5c10d815d040e0c8433881f5287e0532024c0170056036438e8b3d211a433405a8ae302022ae4024813520c2005c015920e826b005c0158793160a107c20e80d90d1a278c051802f026a2ca40b98acf16e629ac0b681c70a921e9c28f83a5036e08c415d88c310ce04a45ad41d391c224620e3c0a301b2005c0158a6b02da1e4c582841b083a278c0e38a13059e0b3442a416d8d1a1b6c11581b902d9071e00b802b0f262c1420e80d90d1a000c38e87ab13122ef40f4830d159e204c3de8aa106320a4418581fb049a360a0b9c01700562ca420e80d90d1a028c16481732372263c4c48059177a07a4550830d061e40b44318a6b020e00c411a82891bf905ce164841b083a036434680cf0056005c4f180a30a3a152428f8aa102e6230446180590686344c2708a370776175439b8b5d07d229ac144828482e7005c01589e303d20aec1878172826b005c0158793160a036434680cf01461b5467b88390a3a250c5ef8aa123720d045674049802e00ac0808ab9016a2b8c59e8767219a036438e8b3f0e2201245948839078e11148c78d4c809300bc3398017005604043ce851b01b21c7438880b515c6033c59f8ef70dae2ae459e868d219a42340518135159e2dcc5358ca51542071c802843b03a626740248f5683a7346c50988e31e8e10841c38e86838f00ac866908d083200bc86d82911fb205040318dc11b9504d606c80170056040455c90cd211a2cf4051895d14d62a84081c6470a41040600b802b016a2b8c06c8b3d0d1a4234067871d01461e543cd8b3f0e222c1436b833316522a848148aab14d62bc456740b581b2005c0158b3d0d1a433484680030e3a028c017850b20a6040c3c38cd51aea3f045948b0500a2197c29c86d514d62a8416f8acf1a5e2bc46ad80b5167d033e001802b002e036438e80a3083200bc27180cf16521b540808ab90f1e1e543cd908d219a1c4459f8b051f823e3c850858b17fa26741d68ce30292328426b81551982071c1dd83748203036400b802b019e2ca436a84e30006028c01790a102062c140808789167a4234866868d1f821e1c6ba83ad00a214e44b88a6b1542356c16f8ace820700ac017878d1da24332080c02b002e2cfc85082ad01b2033c59486d509c6000c339802f0a36162c3ce856728b250c42698b1f197a0e7c1d4868b0f0e018c78c8134819f138c001802b002e03640178101019e1e343c787890ace) (ReplayFast.packedGroup 6 0x14146f08469044e311455142bd8ece294c4ac8a7c81d3014c80280e904c90ade0b58b7704ed05d601782b7050a0c640ba8e13141505d618c82b7050a1e7c2bd82bd1b52072485789eb0f360a7c1678785255a06cca128fe1060a018c26684cf269a4d5c6b5853721c201ac034923307be05d46c84305853e465c133804507050b3e321879b00090af618c82850f26348429d850f0c2e0af415b82cf06761a340da80030cf6254465082cd23b50ade3c887971b510a1619a8da90f220adc19a8da910120cec182828486772fb45884305866a01741a7853f0a3a084c4c582b7066a36a4404833b060a06d4167868d0cf62d4c4a7852f12c6326a1a7c2cf0d1a262c19d8305046a0adc19a8da9101206d410980030ece19ec0398953129e2d4c4c889630f5617540d4877881b30eb428780d886770cd419d87631b5a1974017876700e614849d041a9859206a209ac1470ca22ec445785f10116102409a433b856e0cd46d488d10ca2202414d923d0e4200d49d1433591a20cd43c981c90f3615ec19d80050ece1d8c039917121050cee3c982b70f3e20bc6388318866b0adc3cf8793105e198c3c981c90ece1d8c03992a121050c663b38072861f0b345864305859a298216dc31105ab000c90d42b7856e0b34468926523750b3e58782cd8b0a15f40e4879300b90ade15b82cd0b0a0722166c2b70f2615f402e42b7856e1e543cd8da8856f15ec15b8da91986001215bc2cd056e2c32166c793057b190c14242b78f3e0adc588800314522d4c56c90570f222c3a15bc7930caa0a163b18dac84271e7c109828513163b4c3fb82b70caa28a215bc7f70f3e3e843eb92650e0d0a1610982850fae0d14468428584260a143cf911b1b52192432a80c50f2e282a142c213050a3044468428586462342109c75b1205081e7068c7514b507f62518c7523220fd20fdcabf0fca2b9a0f4c77113e107563c4941682db021c26d41198a8e152442a407987ae12bc20a40778c961bf403b903280bb05b402ac07915fa1dc402a805d15f607ec0178f4b03aa072408c8a5f00f22bf4561854507d60a1458041aba1f212c425b81ab0015075603c8afd0f1e49f202ec07915fa1dc402e805580aa49f202ec07915fa49f402e8ae90392046452f807915fa1dc40ea88190f162c0434581fb186a3b9c49b41d58f1e07242a28ac30232297c03c8afd07d6071a08cc11900ba2ba208cc07915fa07540fe8a0515ae046457f81fb1a4e2c0c0f481c9040e084c0da82858f1649f2109cb030b4a315c6c981ac840f01e457e869d035907fe3c881b483fb07f408c8afe83fb01e457e81fd160607a40e4880124f907a60ea807915fa25f40f441fd80f22bf40ce927c83ab01e457e8afb03aa14343c1829b152907ee03c873e83d32b5c7fd8a9483ab205c93e416d82da06b63c48b0683533ff4012416d80f234ca02ec05d00f301e401740d19cee331c18a407981a201e4561882515f62064583880d104627ac0b686431e8105b6068807915862064411880d104a27ac56b8afb16062c1c0e4816d0366297c23c8b011f9a0bd4049827d152905b60688079158620647c640d9a69a17b420b80d9182e1b3a06cc5ed082e104c35b8e9a80f301e45a98ad680f3036453d930301a201e40e48809160605b457f862310022c1c52f81530f222c020c2c185024e0edc7fa416d80f207240528afb01b229ec28283e3006a03444048b0309460ce432188af14be00c414486e10f9e33c209ac815006a04f206cc0d100f20724400813480f3036452f8079160e03443eb89cb051205b44108b03046a06a457f86250dba06b483187bf03aa2fc402c88db12ca3c5c97c87351d4e1a8c42a880683ab036452f80d102da06a45a98ad7006220845818aff0dba01e43eb81ad0f820c341448a950c4a2c1c65781551e22506a0d6c0d10fae01e406c8a5f051205b44108b0303522a5457f86dd0c4a08d458389cb133a267c4d180591942344c4278ec325f23a9c78b86a310b622443b380d110422c0c2ee8a7b026e0a547fa92f315ad06a60178a9502da14344d48079160e0a54a0d416d81b201e43de833901a220bc32a802f02da012c4a28a95074e026435686cb0e721e74307817102e7023c05e40998caa04c40258e27134a005c3ce802b0096389c4d2814b03e607b40b98329013105ce32a8d3f284d05b603c8f8d0672034403c87bd105e195406c91711529036606c802e827b051c32e82a1035206b410988af1f1631dc88b40d996a62b5c32e8079160e1ef419c80d10fae2a5414d92690a42143453d8afb1b520b546da830d0a8a1e645808d571a1a2bfa03cc33901a21f5c40b8afb00f21e3c2a28c1f133a328406c865d0542051c09e92c3112504f632e814725a62c04302819d0ee2015456b883915fe022c2df40d981a21f5c19c878f0a8a205c57d8c1f1346213c3b880551ee6297a03cc19d00f21e2c0da407980f22bfc06c8119a72e2a5206cc7bd01a2205c6d48afb033a1dc402a87d714be1efc4cf8d130182036203cc0d1102e29ec57d819d0ee201543eb86dd00f2297c11a862516c6036656b89d7005d01e63b880550dba1ef406888171b522bec54a926901b2267403c40d9a55624dc0b640d1952a4cb409e8b0701b22b0c08c8aff0c863ffc93280d114f5046608c81c9152a4cb452f8771027a)) (q (ReplayFast.packedGroup 6 0x4d44178365271904d604b90b116821dc409a8af50f2e046c3b88097168242c409a8af516721b8c37286d302f62c54278802d1642279c02a859b15460a644da8ae5204e07fc48d83bb1922439c897923300c60846218902522c907fe318891d0686344c4998a4f0d423b2a09acaa3167200b45908631162a025c5a0811b13ce0a644da8ae5204e04d43df8b39164218c458a899f1a2631d43cb910c826b13c402a8f8f15da3bdc4d082310761046e59c802d1642025c5a089e716561c6430c813500aa046c536924f1bd626740ad815919421bc403d8b5a839f1294021890e8237046c09a80971dd506962878f28826b00b48738797012e2d040168b2116722cac30c8b33250e2a8a08dcffb15450116873802d834a00b408d850d008a23c445d8b390c862b4409a8ae5012e2d0427a81cf14da339c46d899f154613745448ea115761e6c3cc8055036a3e3a0e7c1a5005a046c28681ff1351046e0d28643008a2b4404b8b41026a2b9457b84e7039e2ce445d811b04222a8c3cb81b50f82267c673939714d90846551813515ca2bdc273809716823bec02281cf1176046c780899d068613841dd899f167206943218ad116ba339c536411b808a073c45d8b39026a2b9457b84e7034a190c568809716820c348cf8aa326ce1e6c53680551df6339c48e899f023613820e7c02d034a073c66d41a5954604d45958f99005a011404b8b4115ca06948cf821111e22ce445d8d4c84230b4c04b8b41008a06948cf813516563e640168ae515ee0314273805512362d9c1a1903d133a195410886d31b990b4e04b8b41008a06948cf8b2b005a04d45728b3322720b4c41088f1265a03145368efb27390b4e09a8f99008a2b9404b8b41167222ec9a741a5826a2b9427a8097005a1e6c5a08efb008a06943eb903d0caa23c49328cda834b2cac04b8b41034a26746b48318834b2cac09a8ae5017b0d0c5fd402d808a04d4572809716822c548589225154600b45958f99017a1e645999139220e4b3414d899d14da18ac77440bd805a025c0228aa3244a0b4c8588ad1168200948cf8e9f1346213c2e1919a805b02f40228e37012e04d45728b1509da48948588ad116821e6c012919f1d3e26844d18cd7109e16bc2d9919b005a409a05ec0451c6e04d45728b1509da025c91290b11682015405e8cdd0b5e09f459540bd812e011455182d30a7202f429087b5052a4ab40168fc8817b025c02a81a5008a2a8c09a8ae5162a13b491282d315a22d0454484ff15760c1419a827d272e3cb416b817111422ce426783a7013202f43654335812e01545a0804515a22c5454484ff157604d457284ed244a42c459591b10686267496683198f322cca182c09700aa2d040228ad1162a2a2427f8abb034a2a8c09a8ae509da0b4c3bf9269105e29b41828b2b0f3218ac1998b32860b395c9348f2d013213540b8808f0d95069655182d3026a2bdc28984dd22b1011609a8097008a2cac18281a515ee0ade4dc8aa2834b011404b81a50caa1c6409a8ae516562ea4536862b1f320c645a08efb236624741a18b6f133a1f24300830d02aa4b7a022c045154509f6499892f0686225c6bf811b890a3e3a022c64306320a641a28e630fae209415b809700aa2ce409a8ae514da18f458a86430f0a138c81380971682144c018811b008a09f41c983f513c223da13ec6431e62136435c809318f1011632184cb099a3cc4022827d18f10c6609a8ae5012e2d0401782cf162a0b4c18c8b2b0cd2409c551939714da1e5c08dcb390c7a13b459987131dce267408d9390863300bc1678135012e0c163348cc516710b4e09a80970caa190c59c8cc516550b3e766844a834b2094711413589922a8c32d84dd151233547264097826a069404b87b6834b04d426481a483ff0a6c55141a5812e069487240979546271404b419792c6253c0018a0682ef047c0bb4097826a193c59580a5162a2b443338a6d0512198459c88bb0cb6185c3c887951666443404b8024826b029458a879315ca04d46f084ed032e07fc53680a5162a2b94276879300ba378409a88090efe1e0413d8aa31dba144c71b803105062cac8d88f990c56246448e892111c2229443c80031d0e02b4393852285073b7440480a50dfa233c5208ebd04d70f6466641ff85a604d20cbc6170caa19245908b2b0e860554551876b17262a220c2c1ff1f6904d659c8ae5026a2c8431780a5162a1414813879300ba3f7c56888bb0f222ccc0da910d0e5a258c4b5894f19ae27747e74135814a2c54572813514da2ce43c9805d030a3f1c5954185826a29b45728b390c7a029481381851512190c58a8f2d09da0554450839300620a0c7148901037a32bc5518edd15a10616321813514da2b940528b150a76012c5688b39032e0614551419780962ce4321853b15a204d45368ae5014a2c543c9854315ee13e44dd41358f260b3c57b8ae5014a2c5427c854304d62b446f0813523620d0c4998f2516724c4c8ad4135859e2bdc135865d032e04d48ac42cf84d6197405283050632065c3c89391167213a416743198f2602946f08b1515ca14141358318860b1e4c0528de1162a2b94282826b074e0c1418cd1b1068624cc18c932d15450c660528b150f2601743eb880905ae2ce2182c65d1bae05ac55142cf814a2c5457284a30e3a22ec3c980351c6e) (ReplayFast.packedGroup 6 0xeec1f988f7114a346c44b8bad126a259410686a50939035604580d501b22a440168a9f0236190c7d9411b89ea02940168aa50f3e00a452a8a8f02362a54482899f19ce44d208dc029005a1d945498a5500621e7c0528a8f046a4afc94683930f36247c7eb917311b60d2a06cc02d0eca2a4c286879f005226d45f982a481ab022c54f802914aa2a3c11a8a9701aa2a8c08d8a9301b2193c2878559154a1e3c54691731d8e287206cc08b0052036412c411b81b2022c06a8aa3151e022c3c58a9f0052295454c8631152e1e340da93211796326c4b58cd711a232d206cc08b005e00a454f80330aa2190c5478a97020a00a452a8a910a0a128c673893511a216ca06aca9700524afc5478a9f006629543cf876515263ecc32180d9152200c428284a30dc21b4c16c8714811706745519455033a41ba014c02901162a7c0ce930f20dd022e0458a91005e00a460e8a710a1e412c1e0408b8052022c551937301aa234454b84f10236128c54781050b6624bc44b871d0f1a1e2c54a81b50f1224a2045c79f226a1d945498029011643f208dc0d500521f5c5f3870681ab00a40168765152614347df90fc805300a406a8a97005a14343cf91350c0a43f206ac029153616940bf80d505464d0c0d28a9f11a22a44102811b1545081629f8f892822017206ac17f0052035460e8a710a723a5c1e040d589e216944688a8f020a0d3c54d8a91040a067406a8a9e840b2a6c548803502fe2a8c29f805d0f262a947c48a9f0cc641bc150908f226905fe1028a8f020a0d3c0bf8aa30b4a00a446884f10b5e24cc1a191cd183a43f2102c17f1546169401482a32686069454f88d1152208143f98de882ff00a427885a511a2067454f8a9b02362a3c1a7817f020a307406a8a90823700a40ce8a9f05461e2c0d2811a82ff29c401484f10b4a2344547834f020a16bc4998343239a3b5c1e0402995263ee454980c5152a1d940168bcb00522a3c0bf8a97020a0d3c27e8aa3033a21443c78801196e2a920bfc65d02fd00a65498765005a2a8c1518bbf1e6a00a21a7ca8f0e0e00b405287df15490d1e35d8e910c8205242d54335a02e4e2c0054319851a502211eca61152e29f49fd8b0a80bf12c425b882722ce401442080f1021e017c11e4305851e38c216bc76700590ade5648789014a2c343c98aff165614fc0528b0d165613c40528b0d020a0adc0ba85ae856f2c9c3b28aef126624c449a80591a36253c689876715020adc59281b50d1a0b4e001867a856f02945868e6917224bf456e8a650946494a158c57d173108c632b83ad0a1612e41078417028a00ca107c50b1a16396a0ffc291096e12c46078abc8383448c6a341a98ed6433a0b7c051086504063218101104a0d120b6c1a9243d04d63df879918cd04ae4498cf907564012073c8231c71011614d8a96805b007c0ce8817005a011419c802f0ace143426984d5012f342422c834680fb225c4e840559dda2c62022c01f0f1e007c016804500fa025c0738a99014a1e3402a819d0f160724080858b153e046e54e8a9113ee2a6a080cba90c86112c0b740e7803e00b40808044812f02943c680550f16072440b819d1e7a51d414f84e30c2e039c56d8b1b15320ccc5108321012e2c62073c29f1e7a205c0ce8ba91dde171c0878be902b901f603e8f4b005d025e7778c950b8e3e940ae407d805e26e499140458f1a2afc0528817033a0154022878b159601f45638b5108de030c5608501151e02940e492650666385203ec5dd00fa205c2868c0d151d011653a80450ed62b1c0178817288e159c28687bb0bca134a022c8171a860114563909b1582511c286864309063d4a022c5dd0ed22b044e4850d09aa039c3dc89bc805b083c00f40278ed62c6200fc02f154600b4013801f162a2e54873401f89e216940228b2b012e009c0168b211682279c00f87d7244a3f4c9c38c27053229b430b8ae51f3242c4018889511ee0e5424b811b123a2dbc84585ff02b22d6a08dc0971682279c53680451656246c13989fb061a2dac3cb9138803f00b459080451656025c0138b4113ce161408d850f15ca3e6430e8cf3003e2b449a1829914da00c444a88f7072a291c158401f808a2cac0168b210236143c572861d012e2d042c28cf31f32279c00f8a6d179205540228b2b005a2c8408d850f15ca187404b8b410b0a1d0a00fc1050c3a16141448031112a24bc44d886f11ee111c05683951d6a27ec00f818a8237025c5a085850b4a00b459080451656009c4f3914915a241e4536861f0d620a2408d8933125e01646508897112a1bc49668c1f0f7e3e642fc8a130cc23b6445384dd1512467c15681c10256288a08dc02722922b442d2809720f229b41448045165600b4590861f1c6e2d042c285af0a72046c5728f990062225443788f7015a05b4743411b804e00b433093b0808b2a8c0138c710089009e04b802722360adc81e4027804e0adc59c802d026a3ae453680971682046c59089e70ee22b441448aa3008a325414a89cd136a021c5728b93006213d40aa8caf1136228c02c8897175a30a44b29063015a20d407f869f04e64ee41868af50f2e3c0209ac0270a1a1d0408d4027823600b409a8a6d0ca207fc5f382a3034a00d408a8aa305461944475802683ff025c4178fd1154504d604b90b102362ce40168b2102f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bfc3698641008218341dd8074870f082c57d805d160a1f8c735438591e60f42137caff00ba2c141378621160509be02e8b0515fe186c314826f15f90d1e1058afb00ba2c1428381310eea1d84583875d051e29ec1c7832084331f8c966420b80ba2c143af8219041606b6584805d160a1d6c0d642a398123662105c2a31586017458287e5071a0d1c1c2820b12fd0e1656b805d160a18e41c2420b97e20e1c2fb82a315860d1c1058235071a2b5c02e8b050c721c743f28977112e418c1d8854507361e64803439b854601745828ac3071a2b5c3f283470c72082c11a83870bee2fc44bb889720c6344c454849907350ec6391839b90c6041c8f94387868e0a8c561805d160a1f941c68aff0dba0e6c4bf8977112e1efc5b783870f810e6e56b805d160a18e43f28384870f0d1c57f86dd04160174582838d15ae18e476182a315860c4c4e58d131152201c03d883684170e3456b805d160a0d1c31c820b15fa2a541518ac30fca297c0b08a7b0a42191c57f8b6510050d1e581820b15fa2a541a38a5f0bce0e1a1a3cb0304162bf41518ac300ba2c143f2838d15ae05ec31f816114f6200c4bb889706fe0a8c561805d160a1f943c783470f16151457f8ba316010e662848bae872b09a4132814705510e3e57e814714bd0e3602e8b051eda2ba41c6838f0d8e0e0a1c7c20f15d10e3610783ad0be60174582814903b501de25c880f00ed0aae03182aa826704cc47643898006253c340438782c229ea1c2c4ef0ee90e0e0988b0684330a8c10c437f8eb62c1a151c05d160a0a8c0ed43758e761cf441386c1134e2f0c2b6810f06f6175c11180f90922002a1b7c8270d6603ba1a9c4b90cae1d3a1a7c827069e2f0c2b584b70d82175c1b68754869f209c1a78353134e1d246bb4353896e209c5d280ef0e9a43521a7c82703821eec89589a685d70174582863f0c5218d456b8aff00e22bf2152c249053a0dda095c71d00ba2c14095862c854704c4151412b80ba2c1431d863914be2b5c14e812a85472c1c151820b15f90a8e40f82f7054605240a38d470302057408786bb042a0a4454a42a386422a520c0c0531a8e0602137c35714bd09661e98c1284872fac476421980ba2c141468ac2841701743ae8b04840b197c66a41fd80ba13dc58241db8ec229ea0b0c05d0ec22c12098c05d0eb62c12084c02f00e3191419380df00e21ad41d68cf919aa143c846407181be191419383ad27a604c470880711f8a05840279309011e1e3408493cc82c3191466a83ad01be33e49e9850f1ab24232098c0df075a33e432281308213121c21b40df81be191419381fd0d76335428791ce81bf191419381fd0d960eb40b080df02121bf44638e0328063b8c005809307aa3bca06fc645064e07f435686cb0d760eb49e981610212380c0498be309b21e7406f81db05d609b41948f0718f5076e10c81cc8213191419381fd0d96335428783ad0be205040b88c0b055631ec786800b181e042439c873d1f06076c1bd41fd8c8a3354019850f075a4f4c2f88327041607f436286b517d2352426c8093011e1bcc0708789040a05847cd82ab0f5a4e0c18f837a840b191466a850f064e07f45f483ad27a6352426c809327ad07f6322803304160eb42f881fd028208147e680930fe1082e82983ad0c8a0c9ca1793cd08fe4b5a102c645075a17c40a093d3064e384498484d926ae4f3403141fd8c8a0eb49e985f1064e095470181fd1c224c245fa41fd8c8a0c9c341860e82630c9c35d8131211905fe956806319fd058613a83ad27a619142f8832702d605c412a803319fe024c031942d00a5046e14e8dc681d70ed47f840d987de133c2f9408b841628c2014c08b005244d2045c969005200bc0458aa3005a067454f80eb0a1e0362075c08b154600a4075851526dd03ae0458aa3033a2a7c0168a970f7a03aca2587e70f1e046a075c08b0f1a2a8a045cfb3005300a4538817f20d900a60fe8aa502fe2a8c0178029069e1f747a58a96805300a4045802f1be62a4427a8a9b078e2954315803101d62a7c32a88f1171e2a5c4688a8f257e041444a892f10de23dc2d792790e4e3a1a075c08b005e05fc0fe8df3152213d45528aa315361c747768f8900ba2a5c2868ecd0f363f04075816117f907f601781fd1be62a420fec17f1546029454b8793152a14fc2ee802f098a022c54d802914aa26dc018862b0a0a23441e380091232247447088a50a46217c743826f0c5600c41e3850500122474452885f16de1d0c1058159083e2d6a0bfc02f01162a6c014803314aa1e7c0ce802d153e2a5c0fe8a9102fe1e4c7e38a9483fb1e7c016819d1b8905fe3cf802d152e2a44282819d153e2a943f3808b15362344680411b951e2a940148a5522e6429c50740d98e3a2a5c0148a5515221e2c54e93211dcd03564b48aa28117022c54f80d501b22a8c0168a970fce25a206cc7db0fe62a940528a9681ab00bc06a80d9136a0d9414f881920dd036606a808b15220364538876714e22a7c0148a55152218f40188aa3005a20643c58a97036a14143b58a990c862e6c79688a10726132c1d781fd178612f206cc0d501162a7c0148a551e962a5c06c8aa31eee1e2c3218a9d26421e247738aa481b3022c54f80d51e96234454b84a30a0a0a7c0148a550c7a00c44db8fb30c864ab429d8243154a) (ReplayFast.packedGroup 6 0x84c54b8743186e0ed2059c7891175011604a83c10166067400f876515d601140d283d1006a1fe48dd4045812a01121e8c09501660a6e0ce8a28816702541e880b3050a0a6c3b3876314fa365c58540b387a20a6c04a80b3145220bc6b140b381660f4e3c6805c81670f0401c802503920254562831118c243fc4ce8ca107a20a6c5888b0d28c62b643338ffb25b6416c5c9815501662c2c449814725850f4604a8a96878302549cb8a96876b02541cd8b0d15b229f41da8b11078205d414243c193ee2c3c1dbc7670f16007a1cdc09507360c3c5328add15020e7459383b5833a0ec63b3801e873b1c743ff85df056e2c621cdc39b073a1e4c02e8009123a2dbc08283b1003e067495b878b036a21821d8c4ed0fee43a21cecae1033a3e421cdc79300ba15f43ff8789003e14fc9068f90871f0414067438d8f26017404a8ac514b22b2455f8a750ece002400f891d033a22944668acc870f00e40128095036a0af21c1c235007200943b88f7313560c44164837f83b60a163c4801e84a32b1c5858a631f0a443a04ac02d0eca02543eb8285158214343b38783068e29d204ac095005d05e61e384aa812b02540bc8b95005105e604a802d11e23e5a04ac0950a1a0944302817900720094016879f014a0724286809504a218147df93af183a496c02e84f505470c444e8899d06861e7c92d900f20bd094612882a286c34e5c0144251812a14349348028812b1434016879f014a072401c802504a202541b0876706fe3cdc2fa888d12ba2a0c3cb8235014a072401c8025005a0b24188805d13a2268c427834b04f626a48a3437f8072009405281c906c20c4404a82510a1a0e0c1bf8ae109ea00a426e86431d9a4264255805c870714341c1802d0f3e02940e486431d9a2d821bfc0a5039200e4012802d05920c44286823500521374766805d133227421b0c0950bba0944286802d014a072455f8acd06c201743b38a7528c638541c14361812a14340168ecd0ece0e0c53a4095805a487c1bf836104a22e9c01c8025005a1e7c05281c90622025402e802921ce2e4c0aa89d1133a1d1492d805920110256016850d0f3e1e5c3648767012a4d2c1c1c4dd00510dfe859802c86c300b490f836100590946016879f16a609449d783618512169a175c28914d10946016879f014a07245a982eb136a4ebc01c80251ea20b2418885a70ec608d458c834b04a247d2175c2eb068f0a5401442eb96a60a8e7cb802c807300e401441e793162b2c5648acd13ee2afa090c12103cd0a16052802d0fbe0722140c58104323762137c689095a190c7f041df81862afc5658acd0a0a077a046c5ad0b5e128c046424f88c6103a01cc79b0071037600f80dd24b5039651491a7049e496a01cc79500721e3c00f4099803e06741f38bc7163218945314039a62a026401c80e48433238410c40e58f3e017414280e51336238451482198a7e04d6001852281cb0a143cf81c906c21f0c1868bf71f2d02663cc879f007207241b0809900ba00bc07289eb105e4cb495b813502e62c9c5928d6115b905ce0e4805d256e04d42c0853f0f3e0d848e389a119ae05cc38f8b2e82e71e7c0e4836100ba4adc09a8581238e26746508c83133e344c5b08cb112de426209ac79f06c22c445628b0f161a298434689da81cb1e7c01c81c906c2026402e802f0caa04d40728b0f15b22c340b984e3050a495c6b4417389ba46ea09ac655222503960e4805d0b021e7c01c8361013204d42f380e4826b195404c91710132072402e85810f3e00e41b080e58ece2a0409a85a91709026601c879f005e08640388643272e1e6498a80e518e23cb40b888a1074e02640b986ca81cb1e7c0e4836100ba20bc072926504dd08667cb821900721e7c0e4802f052a31c44da9093155620bca0382850f3203945fb830d0f8e267c68987630ca500e63cf81c900ba00bc3b8850d13721d8c01c887f085e22ec1408ac70432298c58e8f87052a3a94578879915e90a0601789b90f3e10bc45d850d10fe0724038864309ba1e640da826f9e6e09bc3b3888c84df17d43cf826f0d1a2eaa137c767168d00e601789b90a1a1e7c0e4805d0ece00e4934874716a622ec95b826f1ca62a14529879919022d1a137c02f0a1a49a43a389b916a64adc45d805d03920a543cc81b504de342c8c0814104c60a8c3448b9316c205542c5909d15e24ca2137c051111100e601789b90ece1d8c286879f0392017453f8ac716322e5426e87df163a185c01c8a630432276a01cca7f172a2c7458c81c928c600e210cc7990d25082e304827883fb13b43118cf683f34aac4ce41dd804a2ae20edc1c9167d071e1408a58835b19642f64161848a07e2095c1dd025504c613a8cab1f9104ae42a8fec80eb28dc397405d80ba04c4583878f1559017602e8b0500ea2b0c1468131160e01d4561805d160a082c57d87fd02c229ec0d6831103fa04ac432877482570174582875d15fa0e74017861705d63c6c52f407580ba2c1403a81da81d31284755407580ba2c141bf81c700ea0e0c54a826f02562c0c40e82f70416017458282912052297c31f82eb0c6a2b5c2d08afd0d760f2407487ba80eb01745828f6d0416017403a87ef070e2c1a03aca9500ea0d04584407580ba2c141bf820b15f6161454a805d160a0d1c4bb889704721c4c10c87bf1606)) (q (ReplayFast.packedGroup 6 0x82025c7ff1bf5008600781b50f2601740028045012a00e400f8f3711760b2c0ba853f03be023449d8767109e37ec529400f805e003c0108feb005243440984021800a067400f809500420d84007c19d005e003c025802900df025463081c9000a00e400f8025008a3fec3b38a751502454c53b404b812a003c0ce801f000a00863b3863702ea001453a81c9008a00e48878024801f00bc7f58809001e3f4c014400f800a01141cd838c800b00140b6803500420254051800f033a513c27187f901b9003e051804b004205cc01c81c9000a061c4bd89a119ae267c689899d19420d0c0b68045012a06d465881b100ba04f4017806f15ba2b8456d925b001e28d436f84f100e901be276900f00dd04f600282a102da00d432e92ad027906c61508d9702a1061e2c2804482e7028c002816d0096008402280950f26017498981e70f12007c0ba853f043224c466f412da75231d203ac039004a0b3467a854f078e270c56f8adb020a027c0018fcf12aa253c66b8963088e01d2051c00502da012c0108045012a1f5c6938851036a22ec398861703ce028c3ff833b1f6902ce3c9805c800b00a4010816d000a071c00f812d0f26202404a81b101663032096c1c7003e0254010816d000a05d40258253008a00e401281c918c200a44bd834704ae268c4279175025a2e5c45a9107078e25cc52d412d8042012c0e3801f039202546308029007205d44bd899d1942268c4279175004a095c3738dda800b061c04a81c7025a20bc0108039003e012c0b68029052a05cc9328d410009061e09681c90096008404a8039164e3da4854412d82da008404a812d061e061a096c79300ba071c00f8045117605b4278812c838f00a43c6819d0042025401c81c70fae20040e48c550f1a01740e388010fae05b4010819d256e07e20e3c04b0f1a05b4010819d256e06d402280950072009460684e303ce1e240e48c61109a317c1888c5506be26744d190991942213c1c184e482db2d4c0b6833100422c648d3802114ca012c5928ac9008a02540ce80a3036a2c9c0e3932482db081c0b6805c840f008404a87930da21e341a38a3c82db012c022809500520cc4017850f181a13743eb86170cc207e4400801f221a14fc0b687ab132a213c3b193da83f3012c0da8021008a00e40e485811f2a3cba0e3cd19070506360828ac6809700bc014804b012a0a543c8878b1479062e36e81f91e5d012e3c5809500961e44630404b8f22012a0c3c0451592299456e839d164d04b6022853f012a05d40728ae1157e296c0468ebb07050396022853f241a43a40828acc8167138c072404b803e02540598039004a00840e4804b05422d4497693af09c60a8c060c79700b902ce3eb879100420254417803500961fe41a392ed09c60372025c01f012a05d401081c900720094022825700521e5c02e804b10d2071c55f862b173d012e00f804500ba00840e48039004a02540ba825709e2268c427899d068600242c68973157d0086017802105061672010c04b00421e5c04a879318c20724022803902a21e3488681b5105e46d41b2899f174e344c1038f50809700843c980950096190c3c6882f24ca00a2010c029004200e404a8025052a31c49cb87910f16072400f882f1ffe1d8c1284021808a13c40598029272e0a546388c95136a2734043806307022e4c0aa81b5008a00845638a63163a2b6c16c80c080432e9c0da8045059a025401c8025030e4c9c082802105d629a44ef8ae1006202b443a8bf1114a062c0c6885f025a08a45ad4021820a1a2c3ff820712ca258c4b5893f0686253c66b80211a8a16f45be4187808a1dc452c8acb159a2afc345921f1dce0dfa059c05d016600a205ec78903b502ce025864324ca2fdc3eb8039061a1f340e4929909560eec9b5404581660d1c04a80bd162201145308ac50072009453e829b039231847d081871da90a6e04a8045017a2c44019879300ba4a5482d8dc50a5e1e2400f8791070d0a0e0ce801f052a5152098c649050502f604a819d01662a5c14a8fa08167025405e80b305362c42059c095016631840e48039004a2b1418881310f86084e0ba801f030f1e346d44131808a02f404a8edb158a298401c80250166072411a8b0b06223184144899d13460164427876b152e0d2c53e82c118ee049c61b8186817b02cc0e4809500720094562831118c201145308289139e17740988b0d017a2c4470d90ff046a18944ce899f13463284689884f25f21cd41a580d303c2112416486a90de20caa05ec09502622c3405981c918c22b1401c8025033a195400f87850eca05d42718aeb1d3e28f44ce80bd15b104c604a8131162206742ce8fa0826326a42718fff0c8602cc0e4809500720094562831118c20114530871d105e13243c58ad91102339c4cf40b3826202cc04a8ac5008a29841448213274e26d4588852f15b208d4018839702aa32bc02c896507823ffc400801f0f222c3c0da85d487832c2c3b18284872f09d40144213812a04c40228a61158a2c3410989b115b2080401883c700520ed40d88b11186e0a241cb4213812a1e245144131812a01145758765003e20043c081310f0502ce3eb809501661e0c3c080450263144c32d864f161600a43b5813114f902ce3eb8045012a2b143c087830c2e138c2878ad901660674324801f161a) (ReplayFast.packedGroup 6 0x1d601d802d164e0014012802f1e962c3400387930f1a020400f80a500ea299423c87971649029601d802d0f2600143c68805003e00bc00383e301022c9c0128f4b161a24243cb8910808b0014012802f1e9605d41428044814700bc01280051032026617b82ee80eb19740d94045800a00940178f4b042500ee0028025053e01140e4803b061a09cc014406f800a00940178f4b02263dda022c005004a00bc7a58789003e05d429d8617000e00b40c2403b800e13d42fb802d000a00940178f4b008a2c4401d806f28c6340402e81750f1a007a037c7bd005a0014012802f1e96001c88d827f0f1a0ccc02e40458f7a00b40028025005e3d2c00382cd1ff2211c1a1911b04fe26741ae402d800a009414f859d033a384c8d38005004a34742718b8f0c2e00bc7a5819d003e05d414f8007005209d40aa8742804b00bc02290e71f2e0674016846d004a01d4037408d8f161e4488d40758ee21fcc3f3837e80df011494a402580de0d840378025000a19249c38028804b01149c08045004a3e5c00f402580ea023428684e3008a001c1f18ba7007200943c6878b00ba06d400192952452128c16680990ed6027c05186910d1e1e240e48ef701a24d1a051d3c3000d02660038a7f250604b204ac8cb0f75023602283fe80e7086429f807280eb01147cb8005003e45f40144045800a01d440c806f000e0f8c0808fa100de001400383e300ea1f5c40c801f101a072401482991352138c41180450bea1d9c79b847909462a0c3cb805d04fa400a03ac00500de190c1a2802880df001403a806f1cc600a2037d0f300dd01d603a879700dd01d60378075018a001c1f18005059e2b54225407580de01d43c691bb003d01d6037878d003e1e4c00383e30b4a4102037c77100de076c01489c5000901be014805d00de16043de800707c6001403a819d0f1624ac30b808d0fce28ea046c00500ea24ac30b800707c601bc2d287bd033a1e2c213805d0b02471c4ce8ca1011a36540d4408d800a01d43c5819d00ba01bc2c091c7133e344c4cd88e11256185c3cf80a910321ef400383e30cd6000c51d852318ea14e434487bb01ae2f0a03ac0050532007c03a80e721cd01d6037800711f63e248df407392623d0a037c5c500ba001c002806f00e602940e482d714f2162c2258617076501ce02e806f000e1dc45868b0f078e13d401d892d03b61e247d0403b961a001c1f1800506720804311803b14c101be2e2800500de0b5c0398a7880df0edc53e4007805e0014003806f15b201ce4dc802880df143c002806f053200a2037c005135a1e0c5df88251451001e0148007000a143c8be8299135a06944da8bb321ce3f241398275023e0d6c63b4007800a00a414c82cd0b4a00e401289c3000e1e7c0ce878b1baa24ac27484f10c2e044c0378add0f1233d40e483cf079a4dc44cd85bd071101be00288191ffe13aa022c00505321944a19816b006a0b7460d4007800e007c014876714ee0d54013c0050532367c32182df1fc20ebc22b817f001f372c1ec819a800f496c0028029053221f400f80050052398c57087f3000e4adc52d8add1386072436e8767130a29dc4ce899b133e32844708d1300f63b0c0748ea7001e01743cb928715bd003e1668039004a14fc10b4007803e0014014829924b6365c79d4005805200bc00280071ff6009c0378a77008a00140078a85094613b404a807325260e3c53a406f800e003c002804500de1f5c6f7932d00ea1ffc2384075801e0014236406f804e001c7fd800f000a011404a8039004a1dc40378acd24c62b8419d84f100ea076c3c9805d1e6e0394400932d08d901d61888db480df009c0038ffb000a0114278806f00ea4cb404684eb0946033c3b5818c811b0b34022406f804e001c9cb8ffb00de0f4c01c80250392003c0228581031613fc55f4027800e4e5c0078005012a2c9c5409297000e003c3b89397011a076c15b8026811b00e4012804515923da46db407590020ec2010ca2f0a55001e0108005000e01d41c68df308e101d60078acd1592011416681c900ea1b746f981fd157d001e010800f000a025401c8025011a4a4c00381c900ea0c446f99146800f0114002808d09e204140078a8514a600845408625012a4a4c4d982cd0efa00e4012879300ba0ed404f8df314fe026446c88dd00b20d0c6508cd7173a001c22383cd106627ec76c4099846a011401c802513560b24142408d808a0b34002802101320ed40468df307fd02660078045012a00e401281c918c239046f28182811b00143be8021001e1e4c02e83b51be64dfc02287ff0072009416182cd000a0414278804b10e2027c46c88dd00b20d0c3b38cd723fa2e740038099088e0f3409789fb1e7100860028021011a028c3218f2d11420e4c02284f10072072404a8c61001e001406e8a75157e29640618acd0ece128c714801f11ee1e2c3c68897235e249402e40dd808a0b340078005012a00e40128e9f133a268c68d884f03064b24529888d1d322a12051c02100eb001403a90e6811b0084007809506ca037c41780758f3e00e40e4809518c2003c0028045059a0ffc211846d08e2429c3e14021800a00841b280df2749008601087910c2e1e2400781b5007200943c9805d000a025400f82bd1e6d0086022807510021e44278802080eb1e443bf84e30f12))) (q (q (ReplayFast.packedGroup 6 0x23842c086ed0dde055c2a08bc4841f253c470814f03b604bc188813d0b020a1408f86970d2a1a2c09887c71346213c00186810a4606e42a0852b10b60acc45b8923020a0a2496541578dda1bbc33a852701622f120a7c5dd0f120802069c21d20aa15f40528f5916362c6403d86910d1e0f3c5af40738f121e4434483b101a640b4116814f00d601b4386808d05e2055c0398231041e18543ad8b390f122b94536815504220ee4147803112fe2fc465783410051083e035806d0e1a0bc43448157205a1a241a0827902aa1824702824482af1c340ab9402829f1e240a7808c8417203c55a414f8d120ec4105870f0016053c322942b07420eac2f78141041d053e1d880d304161a24816814f0f221e241168279205a1a240aa86070bde049c1a0824583fa1d6c16e4231a7de29a431f8ae084170ec434480d3205a053c3c88789045a082c74286150c1a01cc0aa86170c8a081c1dc897f17e20d043ad8ad1167229b457282350599082e1058f6f0015082e344902d029e08c489d820b272108c6322942b18d20f541d585ef02e2083e0a4820e829f1bf4a018641148217b4983913b07ee0d040a7422d8d12039410081610dfa0a8ca018641148205c42f693070716055c1ed800b0792083e21a805282af1234240902f041d034e3c487910d120ec41918729065a1f343e9832f01a603941008161281a0bc411840d38e52119c19787d30f9a0cb4191830d0f2a1e243c88689076208b42ee940d05e208c4122875b03fa4fbc59989e715762b445368ae50d221a3c145823509e61dd44bf898317e2213c82680d31486216c4488ae514da284c01f82cd02ae04da122c789213d08c6a01864104d508b63499066843b047c080868b0185083ea068641260e25e20e8c75b02c3047c3468100828b001c498413f8cb2091409f875103a205140b041d1843a0742063c231041e1afc3a5401b8946140c3fd872d0e6a006c1e281050b6a21242a08a368037128c3fd8735045a475c28183f307da113408280c70b6a15fc2a0801a86fb0a5c1248a4519fa0df21d8c78903390e76381881082e71cbc2248734805705cc01543558c4a0d52140c7dd050103ae32380ea81af035c13e439b8a36168a1ccc51b0f390e5e28d8576872b146c2b940cb8a36032a1c7c51b1fb5004e28d8012871b146c21c40c98a3610da05fc51b0191017605f805c8713157c02e43878ac6017205dc0bb00b90e0e2b0805c86ff10ac02e43658b2a01721b0c59100b90d762ab805c86b71e6c02e42518c5627e2015c78d04a1005600a802a86ab1fa44ed43498fd636d21a3c7e915e10936034824c868b33341ee433b83fa4ee2075c52101d5035e06b819c866300042de432b8fd23b5218ed21301c90c3e407889e860b013c61f41538c56054a175c04f1ca90b767dd80e485b307f48fb42d78a1620f2167c65927d90b3631f830485970a3c1cc42bd8cae0d2215bc00116b50aae83b80e480f3192c03c41d583aa0612011c81f00450aa62858a00854f191c5bb42a38dfa31ea0fdc1fb01bd0a861f18ce0853f4eec072429b96aa034214cc0f121710a5629b805c800b001472f4285800a3962141c005055509fe002839484fb001469d426f800a3bd20eac00503a9095e002890284a3001445c4229800a0c7210dc00510b900de0028036842f001410d41d7800a075a109c0050c65084600290a0840f001482e4201800a4ed20fec00520c107e60028fee83cf001490a41df800a421a0e4c0050e21071e0029064836b001484041b3800a505a0d8c005218906a60029120834b0014838419d800a42320c5c005218d061e00290c0830b00148354061800a01820c1c00508a105fe0028a0282eb00145c54173800a24f20b6c005055105460028a6a827b00145894131800a278a097c005159d04b60028830823f00145984113800a0a9a080c005166d03a6002882881cf001441640e5800a2cf206fc00515c50376002851881a3001454340cf800a19ba062c0051651030e0028b1e8153001433640a5800a2d2a01dc03b1545028e00289f0812f00147f88aa0811b00148664081800a2a8203ac0050f2601744818b3d1b4e148a039c0050fae2ad4835406f901e175a022cb151c6e2dfa01dc005167a00e6002908d0bce432a016c6fd0b3d00a60028acf1c4200ba013c76118a5007e002882b012d0016014807300ba00e43c5801f00ea14fc0228005004b2464003c8e102690016012802f0076001c1f1807509e201bc3698c95000a0a7c01c93971e96009c4e6806300e61e442cd81c900ba00b46bf83bb042248ca03ac039007600bc01280051e96009c3c58a2880df00bc012803b000a00e47a580270f1628a4039805d000a00bc01c878b003e00943c881c9005a3d2c0468280807300a403980250072001403783410f3901ce012802f0076011401680051e961e4c3c680812236007c03a8b110f2e06d43df899f1a2600a4013876300e501d603a8025005e00ec05180270051028e016878d1ea101d6002878d003e1e4c017800707c60204012803b005a00a43cb9425036a09bc9cb8027174e35ea039c0050f1a007c0168025005e3d2c3c9911b000e0f8c040803b02a234a4741403b807601d402e403b8076007c0378028807700ec82f803b000a00940178f4b161a001c0168b27008a028c00f8d3700e5) (ReplayFast.packedGroup 6 0x20434480190176080206bcc0f06f502ee3c483d3104e02ec607839b021a0cf413e40bb904e12c48c9849104920704077815d01ad006600380810d12006405d8123904e12e432b83c90eb213ec07740bb904e0f4c09a87890af6084407b8ba5035217b42f78c0f06fa0e6c89d810d0b06323c62840198102039400c83410349006607280190c2e195c32080c50cb2048c0a881db01be001c040831f0062047c4138689042205f424a80b9017609da091c11f01be001c25f81db0246002c07d8360824703ec1b2401981021a2400388270352039400c8123001609043ac81ff034906a625884910e9d048e08f80c5104e16641b2858303b636cc1a981510243037c31580fb84220cca00cc82700322d0c0868bcf193a393c62185ee81ef185c3208657018a33dc06f4075904e1eec072807501ee303a03ac075104e1eec07280fb001603de258912b05be069205fc15112ce037a03ac07501ee002c05f84b1225503de41387bb01ca04341bc80bb8522069203ac82700ea043405d8efc80eb209c00584b12256014c80582471df20ddc37f82971ed500461ad868903520394040879503b6053c100800700ea004205cc24104421d5203ac2e3096e1e540ed88270b1601d412091a916f6031430b8657002501d617184b70f2a209c03a85d706d6313a03ac2e3104e01d41b48c4e8107190400c4075896e2dec3aa91930c821c6a009cfb501bd004600380810d1206a4100831b104e00441bd810f021a004c1c78123057d004e18d882706ee0a5c0a8837b021a043c009807521f212dc02981c5044a05543a884950c82195c062898d01bd01d60368e3280270c6c41381ab00161bfc7b54011800e020434481a90402004c072879503b6053c18d8249048e090404180f7021e0904009831b0376002c05c82bf01da048400885ef0be6133c03a41bb904e12c4895857b1c92124406283530e9e037c30b8fb481ef004c1248241048e0c6c4138053096e020c09182bf071e03dc61740838296389c7b540138636209c14882e117c2137c1bc837704ca05240a0810d0482073415f835b0026020a0a7c161000e209c349811f02621a2436980050c821d443a78247096e28ac02980cd0d3104d63c481db0da600143208ba480eb209c123874d1a16359c08785da800f001c0ed81bb005e053c00381db026a031406186890f12000c68780df016604f403a81d30011075e29f8257027a000c051810502af148c75185ae826b053c061800703b61a240ab81d70c82389c15186fd0bda500c0ec8481026907663928753032209520ebc00703b606ee0b0878901c906b6828816b0e1a1ca413c4157800e076c1298073010104d61fb8e0081cf05ac6c84007805e053c061813d0d12039c00380e502c204d40028d0f02ae037a0d2c76701a1055e0628cb90c561d9c0a8835701a104d671381350282067209ac6410056234c0ce8063200a3f64040402b874e17b2003c78f01ce047c3de814f018604f40ee8007026a03140208071020206cc57a80df09460f4c2c081d703760e4c0ec81a502a200ac47c81e280571a3c348802b0cee055a0d2c1d9029e030c344811f01ce001c09a80c500822bd408081bb075e07743de81b307a604f42c09059034a2824029899b019a06b20ecc14f01861a2408f80e7000e04d4062804115ea04040dd83af07261ef40d981dd07a6075c09e858100e2037c098841f03b208a40a89059034a2824029899d13360334443802b04d60ef42604229827a01c406f84a303c7028c71441d9883e160447c88f711c200ac44b852b056a1f1a0ddc0c300e207e20abc13111c2055c01541ad826200ac7f4826a827f185c1994135823e001c0ee879f01ce053c06187bd027a04c4344813507a60086010899b098d04d63eb81b304521eec5e183af035a035a010c58100061b9c470894f026a14ac7448681089e06e40ec81bb056a010c42a8da100421f2450989a1079611f2003c0e7029e030c08f87bd027a1a2429c880b1a920e0c17c858103c6031400282dd0fae06cc09f824702a2232c687811301be001c3158943133631bc62487c885bb04f41c185810a7235a4003899a83c704f41c185810a720104038810103aa037c0a28cac834b191c98e415783760082073c0e701ca0a140a780c30f7a04f408f868902ae03443c7880b04520774051812d034a0314038864101ba3eba0d2c0c3051604bc188810511be2e8c16389a1034a335c424415781ce03940ab812f027a0a146dc41a58e3a04c40d281e3008508a617789971e320ebc6038228834b04bc18880c302621c7414580431246076473e40e78f46047c0b0814f01861a2405181a505161e94073428b825e025c14485e702a1039e3de879f01ce0a2c062812f027a041414282dd11bd0a2e038940d05150b76097813d020a0a1418881dd04ae16bc49888e1026a0d6a145ce2711a619040a4840c84d71a4434788528087010c4ad86aa848b134c68780dc82770ebc09d8d668353207428b4037837600da0a7c5dd0352177410e814f001a080440e8689048a1eec6a482470ed6034404a8291010109162ee82f704f9053e2ee8201029e0f4a116c11f018a00144b692cc841f04f408280a30b5d053e2ee8201029e055e3c781dc829f04f40a781db025e055c4cd886882af053c0ed813d0262047c34a8697041e)) (q (ReplayFast.packedGroup 6 0x4400a8013018a01d42bd8083001a031c06f83c70152076c4078597097e1ca438280b902a218ac5f7810b129102e632c823f0ea102a606280c701be0f1c2bd809101ca047c09780050fbe35a44ce83431942259c0a880a904220774807835a8107001c008801501ae004a03ac015023e001c040801100260244062812f01061f5c40781db000a02e40a88075005e077406380df078e18ac108816e80eb031462f899d1942259c03a40b98bce0672054cc5f133a32843b3860301a205545e04083802a1a24003801100260244041803d0339020e00380810d12004405c80150026024407280f502d607740cc81db033a054405980c5025e1c742d2811f0152037c108814f010601ac258830f02ee175a0a7c289006218ac1e3814e8333031409787bd000a1f7c62f899d19421d9c06892af02a2259c06f84b90cae0d4c2eb93410b0605de026811082d7024407280c50f2a076c0c1800501f6037c1e3816b023905be496835a81eb024406280f503ba1e540ed8183000a05bc1e380df09720d4c2eb8583205505be0ee802f02d7031c1ad858b1f1e2684085c211115a138207ac091023e0314097871d0b4a0ab418180d7001a031c2f380df02a208441e3862b051600c407a80b302161f54369814f92ce33d44a4894b0b1206fc0de8a3303723ac44e3410b8e520a64258806e81eb04bc0ed818306220d7a06bc0910eca0392054c03d0972195c983934081231e240ed800507a600bc3c481db025e1e3c0ee8311018a031c034c0df0b16035c3e440138d12001c040801101720054100801304fa12c4036881b0f761e243c78f1905fa4a645ee816f049602a48c981a50ea9004e34480b90402001c40d87bb01021e2400a801100261c6c13e8f1905fa12dc3aa874f049606645e0401380d200bc00382010f12030c00a80c507a60e6c00980910c3a037a009c00704021e240ed83d3002a0014062839b0b16024400940b79f1e32a44b3407581f6037a00ac0150402190403a9307033901d60bb8689000e02040088015040219040d4814f017201d437e8ceb005e234c02980f50216323c05b40f580d6325c305816b07320d9414a80f504f102de01580b680eb19040d4806900d6167c1258753097201d20d4cf070b3e290400584b112ea1d4a0bbc01504021a24713416b865209e20a7c689000e020400880150402052c017407f8c823c1c2cf9403148201fc89d83d92035052e32080c711a600ac71381f30de6014ca1f8dd70f5e3bcc0b5824b00163c1c2588752802b020405c8011000e1a243c4881b0f7602ec2e2800d0f1e0f4c00a8f1905fa1e1c25b830511a603dc09d825d09b20e8c89d813f052604940b7413f80163c1c74241258c9a01a47ee824b0eaa181c092945304f104ee13382e50bae29241cd40f785fa096c07b864d026b33ec13a40f7a01a16aa00ac0070d1217140068081002202e440d87bb017609f43208e91018e005467540bb80da12c437f87550e9e07bc326824a8173001c22e8007017212c400880810d12080405d806d0dfe190482887530e4a092a05dc007002202ec10080c503b6001407b411d8eca003207dc0c7005d03de0c181db005e0d7406380df1f1e035e2c5899d068608445fd40bb800e02e4258806d00221a24059880f0f1212fc3818201156a1d543a783530c82196444e8051017607b462583dd071a124a05cc011000e1a2405c85bb0b7200bc1ae85671a16080406380df01ee035c11d84be81af15ec1cd818301ad03de32092a31c4d035e0ed811f018a00142c18d690e9e267430b8ee8817701440268396817300bc0088081000e1a241ae85670ad215946858201018e020c06f80e5042202e40ed81830b161efc4ce8343201e1d9c06280d10292389a05cc72900321bf416780c502a20f1c01889670c561d9c4a480d1037e052472283f081071b4c03a800503b61ca400c407599d644eca014019901e1f52008c081000e171400680110ace039400c80bb029e076a00cc019000e171400680111a16091c04085670402031c1ae8689042202ec0ed858b01ee02e406b4019800e171400680111a16091c04085670402031c06f835d0032209c08f8689073a052c6c781db018a185c07d40118b8a003400c800701021a2400881a901060c7c607835906c612c406d90f90402122c08e80748107001c0d4810d021e209c2e2800d00323ea406f811f0d12020c3c480ef24821eec1a781db07a612dc1b68f0718e61d6406284e3027d020e09d80070352043441380810106002c1208377026a0a44068408382761a240038201035204340728083104e0204036813501a20a4486d82a502ee09da09dc007040206a4072810f0b8a00343b380d1200a0bcc09d41a98032001c413801101021a242eb836f0962080405c88270bae12c460784b706f6090403a40d7904e1d646c785cb01ad06968d2848b08c905f63b680d08297001c25888270d121bfc0e0874f0c82080205cc5c5000e003405c82f7200a0bd417982010aca04ea05cc00d000e034405c8567026902e6068800d02fa1a240038081003202ec05c80ef0269005600a913b03e62d740a540b9981e209c25b83090bae0d3c05c810d1e0d05f600382e30aca004205ccc0f104e0ce41a78bc313921c6c25b836f01720dac13841358ece039205dc789068206940724019800e) (ReplayFast.packedGroup 6 0x6c2041c0831a92202c1c185670a7202b4027817f0262050c47e87751302335c0cc82b103321d740c64131815a020c405836681b3274455240838f161e2404140cb86ce02b2043c8fd225a0a4c814817915b9020e1e9878f026202b402782110106037426a8087012603644d380cb162e2b9c56981050eba2c8c9578a6f19de30ac16540cb8422036406e84d5012607e40b58e57075e3ebc031838d0c2e19040658775033e06444bb416b842205ac4ce8c230eea051481488fc82d746b44e840d9843606a426181a0810704c410883d30f1e02b4027817503521dd44bf897713022fc444b8c2903422b9c5698b3b03624abc1778a6f0f5a00c47fa8caf024e05541f78c4b0be603640b58083075e03f415782788353185c1098521046106860d08acb124a2b320d0c58b13a23a7c8ce8925156d064e22b838c82632a94098821107a602b4027819305de09fc40d87ad01263f8430b81a8832704c4108878f22e60f4c056804f0356036c4d386c10d86024c3ec826509b209a41c5816d032606843098593028906ae10981a98eea25dc44b858b141104c6056813106cd05169f18774826305fc056804f0f1e0bbc8b9812d0d760f4c13f80931fc2185c3ba8aa512ee225c5e98a96815b1e2c0568567027a04bc082811f070614e43c481db0b0204c41f180a30b5e055c499892f083e10741a188971afe131c1068384826304f40bf81450b5d02b609780ad0261069678c82ed0d8a0ebc2e9419582724782098c78903b62bd40038131023d02b60568007023e0204097804f0f12206c3c783d303b60774188817505823c6417e87b3096e0c143c384e301be2744255899b13460f0c1df894f109e0cc41a5867d044e33b20bac81b01b60bbc36189a70d82024c3ec82692432129a056c0ad0f12001c08f812f03b62bd4098c78f05b60772095c311253a248a056c0ad07c61e240ed871d027a04bc0828131009e1e3c0ee83d302ea0c440518c1f133a26844d1809f0686335c42784471a8a16cc491812b06a102b60bf80df015a030c06e878903b604f4116812f020a0204027878f07a6077443484d5133a021c8148873175e0542056c17f01be1e240ed813d025e0414040804f0f1e179c35d815102ea00c40bb8087012602b47f0886f0c82064644b897a82f34034150404f809e0a3401440a7851a1d7456340a18f12079a027c09704f604bc1448151034a029c3c4809704f604bc0d580a1050a0a240a881a5009e0b5c0bc816704ce159c3eb821707a612dc360830505ca133c2eb813b091211920bcc5670fae1eec3c489a7042d059e142856701be1e2c06182ed060213642308789042e076c1e980f7000a162c062861d1f690286097809704f60a240a881a50142029e78c805301260992050c27b012e04bc1448151034a3524050826503520bb405340a1809e09ec04b812f051205440d28d49035640a405082630f1605e416b8257035a1e3c3dd878904e609d4096929902ce06540c884b51fcd06b6027878b023e03144d380a50f12040436a8bd903b505e63c780a78f1205e40ee40a1812e04bc1448151034a352413d87b30142133c0b1824281430bb40ee804f04f6025c097828902a206946a480a1014e1e240ed817906220b5c09e8257183e26744cd89a10686253c66b85b3092a119420c9029018a058c031878b07a60e0408f8007173a0cc433f4179825e076c18881db01be025c097828902a240a406280a702f20f4a0d5c28902a23d940a392af012634b478c41a984ca13641d48f1882c7058c13a41a786fe018a0d2c2fd028503fe07f8a3683331d7458541858a62307a0bbc0dd09a905be22a838c82cb024ca06864719f20ebc1d3805300c605940d3416b8a6602b2088cfc300c5042e40e835923060cdc3dd845b043d03d607280df020204f40c2825702fe128c29f82190805035e9ec808081ab02043f687e101a902e6312862102a101ee3b0807a81530d746ba407b84a600440a88071018a001c08f807b2862067203dc1010c4a1b540ed81b3027a095c1b992cd19c626740ac815b00df328403d82b6802301c4008943113de1a24054806f00220eb432f8b5700e250c40518761076200560d9801480df01c4008865f075a2d5c4f786c50d1250c40bd85dd01721e240d9828724ee2a045418a8b00de08f205cc071002227bc34494310153047c0628101027a1b543c481b303b601be966806b933601a64a782d2802b0a6c5408a83151629f49f587748023067432f8b58800f1a240038081002208740b080e50b8a00343c481db15ea159c080878f07a60774034858b00d601b400a815100de134ca2c8e57075e03bc09792990656034464e806280df0544a1880df0f12076c2b380b901a20cac097804701dd01ae3c4943101be076c57a8567020201bc0a880a901720344195812f01de013c02883af00d617ca05cc78903b6159c0ae80d9025e049c49c40a9a86201bc0a8878903b6159c08084d328b2395c1d7913b01de04bc19580d100c605c464887170107018c7e08d6f03862ff2034d43101be1e3c0ee83d30f12076c57a811f0ace0404062862300ea134c1d780ef025e0c44034407589c60cca037cb5d0c8e44ec2f6406b981e060412a8278802b06b432380e68027203c035806d09621c0c03787550e9e044432c804d0495004634480070102)))) (q (q (q (ReplayFast.packedGroup 6 0x2bcc40580630042395a047d089002b00bc03d80af0086009c00a818906420a444058d9f02820b7c12180219f9201c406e401587a61e2c0578043004239b400a80211cda1e2c02181b302fe027c4bb88970ec2023a010c0910b021e2c03d80af0bba010c0d980270f3e004461280350f7e26744cd8c23129e032c3c7858701461d8405089b31506008454040a3852e191c0b480e68123010c8ec407b805e02ec6ce80af008606cc03d809901461e2c1e987ad0122267461187750c2e0c9c11840918366024203dc0bb1b3a02bc02181b30f1607a400a809f117a029200ac1e900e201ec00a40a58f160292065c17f013d02ee0578087005e1e2c02181e901ae02bc0d98011013e25dc44b80a4815f4efc3c58043036602ec137875d03be2c6c531828f0eea25dc44b80ae81771e2c1b3827d008606cc3ae89d31616077c9bd8b1b2052420c5a7899d1336268400183431942253c66b867b01a60f4a057d083169d029602181b311a22822048c0911411013e013881f0ace50c426982eb075e013a021c4f7008600ba02ac055010f009c17b8be480ab009c40f82f706420a440a48215021e0602021c02700aa207c04c943100860f4c3c5808720b20382043c02700aa207c04c943107a61e2c118908921761f843b08a53176a02ea02ac27d00860f4c013878b103e159c0ae832103ea1e1c04380a5015e430c3f0875d00aa2b6a057cb3b165e2b841998b26814b009c1488321097627640a6404f97d203ba021c3d3004e207c3c580af009e50c404c8a9f2832035c04f90bb12ee4664021404f84fa009c3c580af014a0f4c40f85670f1e0bdc0ae8689153e013c13d8d9d237a099403381110f0e4b04230839107be460c1bb8227154a1f843ae8b1b154a162c8bf404f953e2a7402787e1036102be1e980270f16207c057943101322a7c54e80d501ae027c4bb8897154a1b5c49440998132009a057c27d07a6009c3c5881f097609bc6ce8a9f153a0354027caa50eea1b5c02740ad800e3d9c08f40918b022a5a047ca8321ee29f2041c37f08c9013e4bb8043912e24a2013c027005d00ae0b981cf0e6900a631e8346804f1e2c3c48027042e020c0f340278f12009c0ed812f0f1e077402180cb01a1009e02183b100521d84027808f0d7600ac0218091004e2a2c53e8a811b761e3c53983d310d2267461187750c4e343c53b408f80860244027821b015e1e2c3c780110ec229f45428a7314a60c44610402b8ec2013c03880af0c821aec01588d3008602440138a8b14ee29f46dd878f14e60c441e98bd3133a308c6778a531a4a0b3c04780ad0b3e3bcc78340af8086024410d878f23da0c443b080430122009c53b8a7d0a0602bc0b540cb85860c440488349027902b60218a7081231e24065878b0107020c02180ad009e1aec06d814b07a60244070d0bb0ec203665418a771502162c50a40ad9036159c28580ac8197032ca18804e8197010c06581db025e020c3c7804f03ba0c44068810101be08441e9858b28c612ac19580c507762d740a840cb8f1e010c1e990bb008608440658977112e1e2c0d040cb804e027a05dca8b1506249454240af917a027a056c4b901e6176c07084d48107020c04040a180061d845418e510cf5027e3b087750e662a12041c04323e1013e13e80438f12010c050809f0106013c3eb878b042e07ec1e981751e320c14056811f03b6030c05780c50c3a01d2057c09f0106013c02180a1042e05d478c80ad02ce1f5c18284b70f660bf41e9878f0ace1e2c05d813b04ba0a4c26c85ab074644ec092813e815b010c02780290fca06c204fc043013e1e2410b409f8086028428585670fae12e410440838f12010c547887b0101013e02180a10ace1f5c0d282ee80871e2404180431e3215bc0d282ed058202b402780290eba06c4585812b1561020e02182ff05fa0b5c04180431e3215bc0d282ed058202b4027809f0f16206c1e986c1096e0c1427180cb12ee260c44b884f238a02bc06c40cb9e3212dc36083d3103605143ba80f7017623f4149813a815f0d2c1a6822701fa1d643aa85d709220e6c2c180f918c9027e0218f190ade069417680ad238a010c78c856f034a084c21d82c1015a013c108877512ee260c44b884f00020f4c04f80af019603664e88ad281970d2c07f834c815f1dd44bb88970e4606c204fc9d11675020e0218f190ade069406540438f161e240578d49070614e404180430262027c05680cb0286036405180030eba2c2c841818d02ad02be0418043025a04c404f80ad009e0f4c3c784d509b20fe4203839f06ce486486180af030a22f408240af991e30f43698085015e3e3c4cd88e100061d74841852a825b04c404f812d0f76353c26c826907525072098c5670a161352082cf790eea1d740ef40438262020c04f804281b32c5c5698b2314de15f450c409f85de50ec096404382621e3c06c80a3015a013c3cf81790e3a0f4c001875d005206c44e98b0b1636420c55891a10256041404f8c1f058a055c4cd853d129e214c0218a2b0cf506164bd89d123c6262a0bcc21b07a606844ce8c230eea09bc81480a481b304c40518093015a013c06c87750c2e0d9c5f48fe081b325dc44b878f22e603641e9416b830a086a098c083015a013c2b3850b02661e3c1e9943109ee032c0ba819504de1dd44bb88970342) (ReplayFast.packedGroup 6 0x213c9fe85fb00560814061402b80ae18840308087004e035c454904d046a056c0f0846b07ca0b1c7ad802a81171d6c0088095005e1d6c02380bb013201840118055011a00542f380270c52022c05e807918be0d7c4ce8c230eea138c11780f08117025402a85e7004e18a438e8f551a1e010c0788211108e33bc66c897f114a2dbc045401f812a051c0448f650be6133c00f40c39006010a05dc75b008e02ec06180af00aa015c310924f09ee130a086c04f0b021efc4ce8c2301b21dd2061c02f0eb6005406180ed80160042061c75b002202543ad80470176013c2c080a300aa00541ab80270c52036407687751946028205dc02f0eb6015405d80570c4202bc0238015018602a4021880312fe2dbc00880e301fd030e3ad80bb002a004404a806b00aa015c31080e9015e011c02682df075e0e2426984e30eea25dc44b80c30f7d02ee00a875b0176021400840e3812a0a446cf810d05bd02160718084821b0ebc02886b705ae033e04a8fe10be6051c0674083812a0ebc1c484d909a60c9c9e8840b0106018a005c095104e0a440ff8d9f0d960b7c1d7856527a213642328063084a17cc607826106f20ddc086800a81db02541488d9f0d96343a03dc07b02561b2c076810f812a0ebc1d385e9024903b604a835d0be6136417d8063096e0dfc785407b812a0d7408782f5012603b426c8ff700f504ae6f6809481c702540ff82911b3e0d7436582df075e4f4423281a709b1021604a82911b3e1b2c16f83af0712091202ec05d0109013604a8291009a0bd407192af28d50496031915c8247025428581328227094c04a401b81ce006a088c977112e493a085c50b040904161a2938b0e51017e3af805e81ff015402180bd278903d60518055018635a403c400d801a03d207ec00d073100ee006803a808b00340224039801a00e200fc00d003d03e60068fb681ef00343bb40f3801a0c72078c00d1f3103be006911481d3003438c40e7801a3d2201fc00d007d03960068e3681c30034a2640db801a216206cc00d1b79035e006833a81ab003414f40d3801a4c22068c00d05b1032e00681fc8193003491a40c3801a42c205ec00d227102ee00682aa815f00340e440a5801a071a051c00d0369028600691b0813f00348a0409b801a432a04cc00d233d0256006819c812300340c5408f801a061a046c00d0305021e00689e680f30034599406b801a03a2033c00d01c901860068ad080bf003457b4057801a2ce202ac00d1655013e0068b14808f00345a04043801a2b92020c00d060d009e0068a6c8047003455d40218a16192c25c80210046342c0fb81f10eae3c1c08685d88047209c32580210972398468540218c96142c7ce80331e0e01e46af800b8482002a00ac00d01190046551800d804200440068023002a01540404023804e003417b801100421aec0918d8702b90036013801100420f4c40f878b0f120034017856700862f0c21480ef002a1a243638be9023e076c0878af50b16010408982d312a6267c0114043802200840178567001a011a020c0270022207c00687b30df5008e3e4830d04f240441bd4021802209f4010802f0102009c2b3815d001a0c8414881f502690086008827d002a008c3ae8a990042009c920800d06420a4409a4023804e0bdc006856701b649044d386c101261f642538268804315b4013800d00824b4414881ff181e48fc0e086ff1f910046010802f0022009c0118099103a021a011c02300220d9a011c0810023009c00880210522008c0174041804e0a4419082f7103a00349308377048e33ea011c02705ee20746cf88fe80430044006802704fa0f4c3c58021023e054401787890082076c062943b02fe037c31583328043004413e878b004e0f4c3b083b1151600bc020943b01b100463c4801503b61e2c08f800715ea04f4080806b0e250036006801100461e240104023809e009c00680110d7619647d18d25103a1e2c1248d8f07a6015c0118bd7178603243c487bb00860c941ca809b190a1be2027c027001a004435d86591f4620741248d8f052e303c1bb8c171785008e3c4804e802300443c481b0802300440068061004e008c01a827d004e207417b8841054a3dec02f810d134e087c7c04061801a1ef4008827d009f009c40e82f7053a21041528f7b0f1e03c44d3810b004e092440e866517ae2f0c04a4011805e0034008827d004e0bdc0ba4011804e003414b827d004e092440e82f700ce1b0404a400d802a02f400a8081011e009c0088015001a06240be4011811e00543c58011023e037c0278081002a03140bd8027052e01841538276809f005408088390c46329c09e83d300ea013a047c015017a021c00a808f018a030c08080270dba00bc3c5811f000609f478182f70642050c033895112a604e46a48ca1133e090c937871301be142c09e408f804e410c043c0150101015e013881d0d76363c7004021804e207432c878b0d7636cc28880208087009c1248665103a2f5c5e18057199e1eec2c18223236d00860138249103a0dd46678fa3044612dc5e190d501dd00563c4802f011e009c0108043002a06cc0438a6f154a4b4419082910126049c0a0887705be018c57382590335023e00a81b080231e2c008407b874e0172010d0bb002b0054057802700f6023c0c4832102824b4414880430ebe)) (q (ReplayFast.packedGroup 6 0x5400e80090eb6015431086290c4e015c013804301ba0042019c063025500760048795005e1d6c008875b002a00cc0388043040e011c2ee8009012a0d6c07c8027007201e4018810300c202343ba897f12ee344c5f88897016a2cd4445801d00ae03bc01f8233195e045c02d401d820602343ad803301f201e400a80950072081c3ba8977112e00241ad804700c202d459a886b130230a44bf8bf100e2010c0138031098a1904469802b012e014c0668063003a0104093818f067e2742019c03300be1d6c02b8061011a0154023806d022239ca036c0f900be1d6c0198061051a023400a806d0152010c173809e80db1d6c07c803300c20a34046804701b21dd44bb889701e9017e0048015006602343ad8061008e1e64739897f12ee2dbc44b80ff018e03d2019c75b008e0054019808f01da02ba019c75b002200543ad8047017a03a4004806d00720414086803300aa024c07180e500f213dc02f8333008502f63ad8011020a1d6c00a800900da00e4023800b021a1e6405e410586b6002201ec0230cb200f411b86cb00c6028205ac3130169040e00480fb80ca313a07cc79900110256081809481ef4f4404a403d807a0252079c165012903c6422809481d7498404a40e7a78e0252072c2df012903867ec809481bb0af404a40db8bce0252044c0890129035e1ab809481a7300404a40d19f9a0252067cd6f012903267e08094803b044c00e40c3a81a025205dcf65012902ae1748094814f11dc04a40a3a4160252050d177012902668028094812f366404a409397c20252048d2ad012901de789809480e7367c04a406d9aba0252034ccf901290196148809480c7024c04a405b822604da020c2690129008e0a38094802f0a4c04a40098eb6005c0118008802f016c04a83410012005c18c802f012a002400b809704f601940a38f6501124abc0648c4b012600d403181a30081019600480a7002f005c004875b0071003e04a89d91b3e0b7c1d784d900c60dfc007405f812a1594285807109660aa40918e57169a05041b890da809f01b438481ca802f00bc04a8017001203ac00a401780b600bc04a8015255e401417a804f002e042c07183af019e1a2404891990eb603fc03c80691285013e02780a10029013e027805b8eb60042027c095002e01ac0278015255e013480280dd005e0ebc12780ce809f0254044801480730a3c0134023851a018200bc0090eb60a3c0138039002100263ad8023002e002405d80ca804332240274009802e1d6c00480230fae1bf401080bb050a0054151864128060044016c6fd005a2ffc1a2832f04da0cd2010c0bb050a01dc0098010802f00240108023015e1d6c0468015002e03f402f4021804602bc04680a30fae0024010802e80471d6c0048023002a030c02d80110226025402184f300ae18e43ba8977047225fc5f88d130bee040c039808b01ae010c279847b004e015c03082350c7203e401882cd022e080c60a405b8eb6030c0118009002a004404a86fd2806190402184f30166040c0458a41004e33bc4bb823901ee203c082820a808b0254a0680650155008e3ad8011012a00543ad80d100ae030c0218639008e008c00485f70206009c02280d300c2026402d821119dd016e11a863912ee225c18a872300b622644bf8bf123e5034e04a80470422162c3ba8977112e332a022c75b01a2015c06180430c72011c022809904221dd44bb889701a501163ad80d100ae030c0218639008e08443ba8977112e011418680d39eae030403c40d180120054061801701fa1d6c0088009002a030c017807b812a005c320802b11a6014c049838709b20e9c02e81711fee302c7ee8d6e80bf01ec02f40c38eb60054004807100bd02d637787c081570254081940d19f2034c230803500a605940fb827e81430254323811a809f0254409804e810f02549e885ed0be64f1c68584d909a6018c17d825f04c210b405a8f0a80f7025446990050c8200ac02980931fee01ec1c38176802f190401586f7002e38b474a87c50af20b44308404f85220c8c185824d1b0501165e7809480771e44057402ba60e0252010c095004201946204013a0520252004c75b00aa004c021802b0012015c31080bb0196200c4bf8b6f0f22027a009c75b00560024009802f0176018402b80550c4213dc065877512fe2dbc689850b002a08141d6802700661e4407380db1aca22a200dc095028e3d9400d80c91b11006e04a829302c5004e3ad802b0012008c06c80bb00c2015402b862103aa1dd44c1884f1302335c4bf88a51a26013c04d8011012a015402b8621010e02cc00980270112010c3c8801a8027021c0258f7301560384454400980561d6c01180c3001200ec013801501f6004402180310a12015431485a500c21e4403c871d016603c40a786d30dd61ba400988f71465004e059805501e2010c28486290f222e2411c85ff014205540ac857b056e09e41c0872907ba12c4249816f0326004a004c75b018600ac3c8807900aa02cc142804f0076009c31480f312fe25dc4c08b6f0472335c81c80450012010a022c0d901ca013c142871d07c615f46a281eb008900ee3ad803a81871d6c01580bb812a0d04008408b86820252015c015017602343ad80550046011c04c808b01d2015c0688621130e26744cf89a3005e138c6508c231a26) (ReplayFast.packedGroup 5 0x39c06482d6804b001c0088009027a03140ed86dd002a002c097808902a202e411a8d4b000a0024003801102a204f409780cb130a26844d18cd7109e00943d4804a80170024040808b000a002400380270016037c06281db0dba02bca2e402b80ca01cc06840278012030400580df018a00240088007023e000c82b40199f1204f2005c0090102002400580a5005e019403980e500a20b5a005c0070022002406281db0dba04f4140800901020014004806b014a0134072802f002200240028007014a04f406281db0dba02bc044808302a202e434486b704ae352c08f91c704560dcc671899d02b201ba003c00500120402002c02f0012001400a864100e2001c00c800b0dfa0a8c4079403005a0202005c0090102002c00a80050c8200ac00c8d0b000e234c029803300e213641d38dd702e23bcc03f86ad0bd6028407e400b802a0014320802b0032342c00388d300a600cc038800b09b20e9c02e8091022a05b200cc009000e04bc14280190166002400881d7027900660048081002200240ed8007050a04f40978015000a002c29f8581043224c41038cb28017001400a807106b601ea003c009000a00544698641006602640708080800b00bc0048081001200440628027002a031c06f83c7000a02cc2d2800b025e1e4408f80070e3a1e5406d821103ba05440a782c90c56094436986e90dd622fc4a780030cfe06bc51888f7171208e42ff8bfb02aa15ec19880cf003209d41c0830d05061fd415c402780120044005812f000a02cc09e828503ad00960048257041d008e00080090046107c1d280b1006e0aea011c529056a19fa005c009000a022c0404005805e00440048025004600540ed80c5007a0544005808d004e0014140813d018e02dc06f40278f320092005c0110012009400a803d02a2008c0ed80c50016047c0028026804b00bc00481dd002a076c0628025007e04bc0468c5f133a328401a80398012076c1888038807f00440048025004600540ed80c501ae002c0a8811f004f0a0409e80c70241009600481dd004600540ed80c5000a1ab468780df001604bc0468311078e0844255400b801200543568d0f0046076c06280250012002c0404025801200442c580df027a14fc0128ff880470d6c017800903b60774011812f0622023400a80c5004e317c4ce8ca1006a00e608f800705a900d600486ad01e2343c05f40278012076c0608004804700bc0048015010a020200ec009010100460338009803a1d6c004805701aa18ec0138023005d002604d802f0eb6004400e800900e200f4021863f004d008e00480230022030c0348461014201c401a80f28023))) (q (q (ReplayFast.packedGroup 4 0x3941c4800e803f004c004811e8037004c008800503a1004e3cc8791001202040088009000a077400d81db025e0c4416480c10026054401d802700fa235200dc01b005e002c0028065002a004c01589d9014e043c043401b800a00240ee806b0032006c09780070012004409e801901be128c0ed80c10a7e16040bf809c8037001400a804d005e005407280510d72004c06883af01ee006c60781f901d61154024401b8016014402740198016042400a401380120204009800a802f17dc005c0090102005c3ca80110012047400880070012009406f8015001604bc0628019023e006c00f40198f22005e0178011000e0024062802501be002c097801903ba1e6408f8017003f054c0a840178022001c0048015018a009406f81db003207743cc811f1d9e04f43118017017602ac0318bfd00ea0d6a00cc0050022001c00480c503b61b7400a800b025e032c1648311110600e44d1884f0032009c0a8801700ee007a013c0050012001c09780cb2455007e0028017003e034c0514019800e002400881db018a009400c80de804b00140038009004a0054005812f019603140448151017208d40138791023e065c056402780120014008879102c1009601780070012009406281db002a002c097810b015205441aa8009000a00441d6850b02c2) (ReplayFast.packedGroup 3 0x254c5de88c5093e008a000c0250022000408c4017802200140058013003e006c0048017000e006400a804502a208d416480df036e19fc4a8895700b2079409482890062057c6574021801e0024005800500420202014c011004a007c00d8bdf11c2253c3d58529056619fa011c00700020044012801b003e1b6436d8a13059221542a480b100460ae2013c08b001d0096059800f801202040088009023a004c0058009000a006c0038025025e003c00a809502a2076c57a80710052037a007c35b001d009607d800f802603f400481dd002a00bc00280130012007c00d81db15ea02bc00782db025d003e005806500e6)) (q (ReplayFast.packedGroup 2 0x1c008800b0012006406f80150c7a0544022811c80030094009800b000a002400d801f0022001c0ee8019002a00340178003008a0544010812f046a0004169894d0ba90006002800b0026007c008801b000e00241648019002a01140a880df0db21b6c4318a13020e005c00080290f56258c4c88989062e) (ReplayFast.packedGroup 0 0x3a009c00080050195000600780030f2a0002001c013000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477974 : (runProg 6 (evenMask 217) (s2477974,get4 s2477974 0) p2477974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h11 h12 h43 h58 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2477974 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3291,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1118 7),Z3962,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1833,(R Z2619 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3446,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1388,Z4057,Z1388,Z1388⟩,(R u71 Z1991 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u12 Z752 12),Z3660,(R u12 Z752 12),(R u12 Z752 12)⟩,⟨Z1528,Z4135,Z1528,Z1528⟩,(R u12 Z2238 12),Z2839⟩,⟨⟨Z960,Z3863,Z960,Z960⟩,Z1640,Z2385,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3307,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1155 71),Z3988,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1874 u5 5),Z2652⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3512,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨Z1416,(R Z4074 u27 27),Z1416,Z1416⟩,Z2025,Z2766⟩,⟨⟨(R u65 Z824 65),Z3724,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1566,Z4151,Z1566,Z1566⟩,Z2291,Z2863⟩,⟨⟨Z992,Z3885,Z992,Z992⟩,Z1722,(R Z2433 u107 107),(R u58 Z3169 58)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3324,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1198,Z4006,Z1198,Z1198⟩,(R u6 Z1914 6),Z2674⟩,⟨⟨Z618,Z3593,Z618,Z618⟩,⟨Z1481,Z4091,Z1481,Z1481⟩,Z2062,Z2793⟩,⟨⟨Z880,Z3784,Z880,Z880⟩,⟨Z1597,Z4167,Z1597,Z1597⟩,Z2333,Z2894⟩,⟨⟨(R Z1028 u5 5),Z3914,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1749,Z2468,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3384,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1312,Z4040,Z1312,Z1312⟩,(R u70 Z1950 70),Z2690⟩,⟨⟨(R u70 Z670 70),Z3620,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1508,Z4109,Z1508,Z1508⟩,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z2813⟩,⟨⟨Z925,Z3826,Z925,Z925⟩,Z1620,Z2361,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u6 Z1074 6),Z3932,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1798 u107 107),(R u58 Z2561 58),Z3269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3295,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1127 7),Z3970,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1840,Z2630⟩,⟨⟨(R u12 Z437 12),Z3486,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨(R u12 Z1392 12),Z4061,(R u12 Z1392 12),(R u12 Z1392 12)⟩,(R u71 Z1999 71),Z2753⟩,⟨⟨Z768,Z3686,Z768,Z768⟩,⟨Z1532,Z4139,Z1532,Z1532⟩,(R u12 Z2243 12),Z2844⟩,⟨⟨Z974,Z3873,Z974,Z974⟩,(R (R Z1661 u41 41) u49 49),(R u43 Z2393 43),(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3311,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1168,Z3992,Z1168,Z1168⟩,Z1881,Z2656⟩,⟨⟨(R u12 Z544 12),Z3522,(R u12 Z544 12),(R u12 Z544 12)⟩,⟨(R Z1426 u76 76),Z4078,(R Z1426 u76 76),(R Z1426 u76 76)⟩,Z2035,Z2778⟩,⟨⟨Z846,Z3739,Z846,Z846⟩,⟨Z1572,Z4155,Z1572,Z1572⟩,(R (R Z2301 u41 41) u61 61),Z2875⟩,⟨⟨Z1001,Z3900,Z1001,Z1001⟩,Z1730,Z2451,Z3178⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3333,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1207,Z4010,Z1207,Z1207⟩,(R u6 Z1921 6),Z2678⟩,⟨⟨(R Z630 u69 69),Z3602,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1485,Z4096,Z1485,Z1485⟩,(R Z2139 u41 41),Z2800⟩,⟨⟨Z889,Z3791,Z889,Z889⟩,Z1607,Z2339,Z2901⟩,⟨⟨Z1037,Z3918,Z1037,Z1037⟩,(R u43 Z1757 43),Z2475,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3390,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4044,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1962 7),Z2694⟩,⟨⟨(R u70 Z677 70),Z3633,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1512,Z4114,Z1512,Z1512⟩,(R u43 Z2226 43),Z2818⟩,⟨⟨Z931,Z3830,Z931,Z931⟩,Z1624,Z2368,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u70 Z1091 70),Z3936,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1806,Z2583,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3299,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1139 71),Z3978,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1848,(R Z2643 u113 113)⟩,⟨⟨Z457,Z3495,Z457,Z457⟩,⟨Z1402,(R Z4065 u27 27),Z1402,Z1402⟩,(R u71 Z2004 71),Z2757⟩,⟨⟨(R Z786 u76 76),Z3707,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1538,Z4143,Z1538,Z1538⟩,Z2266,Z2853⟩,⟨⟨Z978,Z3877,Z978,Z978⟩,(R (R Z1687 u105 105) u113 113),Z2410,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3315,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1176,Z3998,Z1176,Z1176⟩,Z1890,Z2660⟩,⟨⟨Z590,Z3543,Z590,Z590⟩,⟨Z1431,Z4083,Z1431,Z1431⟩,Z2045,Z2782⟩,⟨⟨Z858,Z3759,Z858,Z858⟩,⟨Z1582,Z4159,Z1582,Z1582⟩,(R u125 Z2316 125),Z2882⟩,⟨⟨Z1008,Z3906,Z1008,Z1008⟩,Z1741,Z2459,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3341,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1214,Z4014,Z1214,Z1214⟩,(R u70 Z1935 70),Z2682⟩,⟨⟨(R u6 Z642 6),Z3611,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1492,Z4100,Z1492,Z1492⟩,Z2161,Z2804⟩,⟨⟨Z896,Z3805,Z896,Z896⟩,Z1612,Z2343,Z2907⟩,⟨⟨(R Z1056 u69 69),Z3924,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1769 u3 3),Z2482,Z3247⟩⟩,⟨⟨⟨Z315,Z3433,Z315,Z315⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4048 u27 27),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1971 7),Z2699⟩,⟨⟨(R u71 Z720 71),Z3644,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1517,Z4118,Z1517,Z1517⟩,(R u43 (R u12 Z2230 12) 43),Z2823⟩,⟨⟨Z939,Z3847,Z939,Z939⟩,Z1629,Z2374,Z3052⟩,⟨⟨(R u70 Z1099 70),Z3942,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1823,(R (R Z2591 u113 113) u122 122),Z3277⟩⟩⟩,⟨⟨⟨⟨Z35,Z3303,Z35,Z35⟩,⟨(R u71 Z1148 71),Z3984,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,Z2648⟩,⟨⟨(R Z471 u76 76),Z3505,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1408,(R Z4070 u27 27),Z1408,Z1408⟩,Z2017,Z2761⟩,⟨⟨(R u1 Z798 1),Z3718,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1559 u15 15) u27 27),Z4147,(R (R Z1559 u15 15) u27 27),(R (R Z1559 u15 15) u27 27)⟩,(R (R Z2274 u76 76) u107 107),Z2857⟩,⟨⟨Z984,Z3881,Z984,Z984⟩,Z1715,Z2418,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3320,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1187,Z4002,Z1187,Z1187⟩,(R Z1903 u69 69),Z2664⟩,⟨⟨Z609,Z3563,Z609,Z609⟩,⟨(R (R Z1451 u25 25) u61 61),Z4087,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2054,Z2786⟩,⟨⟨Z873,Z3763,Z873,Z873⟩,⟨Z1587,Z4163,Z1587,Z1587⟩,Z2329,Z2887⟩,⟨⟨Z1019,(R Z3910 u27 27),Z1019,Z1019⟩,Z1745,Z2463,Z3200⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3376,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1290 u25 25),Z4035,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u70 Z1944 70),Z2686⟩,⟨⟨(R u70 Z661 70),Z3616,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1497,Z4105,Z1497,Z1497⟩,(R (R Z2168 u105 105) u122 122),Z2809⟩,⟨⟨Z902,Z3816,Z902,Z902⟩,Z1616,Z2357,Z2911⟩,⟨⟨(R u6 Z1067 6),Z3928,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1784,Z2486,Z3265⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3439,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R (R Z1374 u75 75) u89 89) u123 123),Z4052,(R (R (R Z1374 u75 75) u89 89) u123 123),(R (R (R Z1374 u75 75) u89 89) u123 123)⟩,(R u7 Z1977 7),Z2716⟩,⟨⟨(R u71 Z732 71),Z3653,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1522,Z4122,Z1522,Z1522⟩,Z2234,Z2834⟩,⟨⟨Z950,Z3859,Z950,Z950⟩,Z1636,Z2381,Z3096⟩,⟨⟨Z1105,Z3952,Z1105,Z1105⟩,Z1827,Z2613,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3292,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u7 Z1120 7),Z3964,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1836,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u12 Z1389 12),Z4058,(R u12 Z1389 12),(R u12 Z1389 12)⟩,(R u71 Z1993 71),(R u125 Z2728 125)⟩,⟨⟨Z755,Z3661,Z755,Z755⟩,⟨Z1529,Z4136,Z1529,Z1529⟩,Z2240,Z2840⟩,⟨⟨Z970,Z3864,Z970,Z970⟩,(R u1 Z1644 1),(R u43 Z2387 43),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3308,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1156 71),Z3989,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1875 u5 5),Z2653⟩,⟨⟨(R u12 (R u11 Z534 11) 12),Z3514,(R u12 (R u11 Z534 11) 12),(R u12 (R u11 Z534 11) 12)⟩,⟨Z1419,(R Z4075 u27 27),Z1419,Z1419⟩,Z2028,Z2767⟩,⟨⟨(R u65 Z830 65),Z3733,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1567,Z4152,Z1567,Z1567⟩,(R (R Z2297 u41 41) u61 61),Z2866⟩,⟨⟨Z998,Z3886,Z998,Z998⟩,Z1724,(R Z2434 u107 107),(R u58 Z3175 58)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3327,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1200,Z4007,Z1200,Z1200⟩,(R u6 Z1915 6),Z2675⟩,⟨⟨Z619,Z3594,Z619,Z619⟩,⟨Z1482,Z4093,Z1482,Z1482⟩,Z2063,Z2794⟩,⟨⟨Z882,Z3786,Z882,Z882⟩,Z1601,Z2335,Z2897⟩,⟨⟨Z1031,Z3915,Z1031,Z1031⟩,(R u43 Z1751 43),Z2472,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3385,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4041,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1951 70),Z2691⟩,⟨⟨(R u70 Z673 70),Z3623,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1509,Z4110,Z1509,Z1509⟩,Z2223,Z2814⟩,⟨⟨Z926,Z3827,Z926,Z926⟩,Z1621,Z2362,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u6 Z1077 6),Z3933,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1799,(R Z2564 u49 49),Z3270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3296,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1129 7),Z3972,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1842,Z2639⟩,⟨⟨(R Z446 u9 9),Z3488,(R Z446 u9 9),(R Z446 u9 9)⟩,⟨Z1393,Z4062,Z1393,Z1393⟩,(R u71 Z2000 71),Z2754⟩,⟨⟨Z769,Z3689,Z769,Z769⟩,⟨Z1533,Z4140,Z1533,Z1533⟩,Z2260,Z2845⟩,⟨⟨Z975,Z3874,Z975,Z975⟩,(R u65 Z1670 65),(R u43 Z2394 43),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3312,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1170,Z3993,Z1170,Z1170⟩,Z1883,Z2657⟩,⟨⟨(R u12 Z545 12),Z3531,(R u12 Z545 12),(R u12 Z545 12)⟩,⟨(R Z1427 u76 76),Z4079,(R Z1427 u76 76),(R Z1427 u76 76)⟩,Z2039,Z2779⟩,⟨⟨Z847,Z3742,Z847,Z847⟩,⟨Z1573,Z4156,Z1573,Z1573⟩,(R (R Z2302 u41 41) u61 61),Z2878⟩,⟨⟨Z1002,Z3901,Z1002,Z1002⟩,Z1731,Z2453,(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3335,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1210,Z4011,Z1210,Z1210⟩,(R u6 Z1923 6),Z2679⟩,⟨⟨(R Z631 u69 69),Z3603,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1488,Z4097,Z1488,Z1488⟩,Z2154,Z2801⟩,⟨⟨Z892,Z3792,Z892,Z892⟩,Z1609,Z2340,Z2902⟩,⟨⟨(R Z1051 u69 69),Z3921,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1758,Z2476,(R u125 Z3239 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3412,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1321 u122 122),Z4045,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1965 7),Z2696⟩,⟨⟨(R u70 Z679 70),Z3635,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1513,Z4115,Z1513,Z1513⟩,(R u43 (R u12 Z2227 12) 43),Z2819⟩,⟨⟨Z933,Z3831,Z933,Z933⟩,Z1625,Z2369,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u70 Z1093 70),Z3937,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1817,Z2586,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3300,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1142 71),Z3981,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1849,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z466,Z3498,Z466,Z466⟩,⟨Z1403,(R Z4066 u27 27),Z1403,Z1403⟩,Z2005,Z2758⟩,⟨⟨(R Z787 u76 76),Z3708,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1543,Z4144,Z1543,Z1543⟩,(R (R Z2271 u76 76) u107 107),Z2854⟩,⟨⟨Z979,Z3878,Z979,Z979⟩,Z1693,Z2411,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3317,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1178,Z3999,Z1178,Z1178⟩,(R Z1900 u69 69),Z2661⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3545,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨Z1436,Z4084,Z1436,Z1436⟩,Z2048,Z2783⟩,⟨⟨Z860,Z3760,Z860,Z860⟩,⟨Z1583,Z4160,Z1583,Z1583⟩,(R u125 Z2318 125),Z2883⟩,⟨⟨Z1009,Z3907,Z1009,Z1009⟩,Z1742,Z2460,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3372,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1269,Z4032,Z1269,Z1269⟩,(R u70 Z1938 70),Z2683⟩,⟨⟨(R u6 Z647 6),Z3613,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1493,Z4101,Z1493,Z1493⟩,(R (R Z2164 u105 105) u122 122),Z2806⟩,⟨⟨Z897,Z3806,Z897,Z897⟩,Z1613,Z2345,Z2908⟩,⟨⟨Z1057,Z3925,Z1057,Z1057⟩,Z1773,Z2483,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3434,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R (R Z1371 u75 75) u89 89) u123 123),Z4049,(R (R (R Z1371 u75 75) u89 89) u123 123),(R (R (R Z1371 u75 75) u89 89) u123 123)⟩,(R u7 Z1973 7),Z2700⟩,⟨⟨(R u71 Z721 71),Z3645,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1518,Z4119,Z1518,Z1518⟩,(R u43 Z2231 43),Z2824⟩,⟨⟨Z942,Z3849,Z942,Z942⟩,Z1632,Z2377,(R u58 Z3064 58)⟩,⟨⟨(R u70 Z1100 70),Z3946,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1824,(R (R Z2592 u113 113) u122 122),Z3278⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3304,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u71 Z1150 71),(R Z3985 u27 27),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1860,Z2649⟩,⟨⟨(R Z473 u76 76),Z3508,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1410,(R Z4071 u27 27),Z1410,Z1410⟩,Z2019,Z2762⟩,⟨⟨(R u1 Z804 1),Z3719,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1561,Z4148,Z1561,Z1561⟩,Z2276,Z2858⟩,⟨⟨Z986,Z3882,Z986,Z986⟩,Z1718,(R Z2429 u107 107),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3321,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1193,Z4003,Z1193,Z1193⟩,Z1905,Z2665⟩,⟨⟨Z610,Z3564,Z610,Z610⟩,⟨(R (R Z1453 u25 25) u61 61),Z4088,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2059,Z2790⟩,⟨⟨Z875,Z3764,Z875,Z875⟩,⟨Z1589,Z4164,Z1589,Z1589⟩,Z2330,Z2888⟩,⟨⟨Z1022,Z3911,Z1022,Z1022⟩,Z1746,Z2464,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3378,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨Z1306,Z4036,Z1306,Z1306⟩,(R u70 Z1946 70),Z2687⟩,⟨⟨(R u70 Z664 70),Z3617,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1502,Z4106,Z1502,Z1502⟩,(R Z2169 u122 122),Z2810⟩,⟨⟨Z905,Z3817,Z905,Z905⟩,Z1617,Z2358,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u6 Z1069 6),Z3929,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1794 u107 107),Z2487,Z3266⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3441,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1375,Z4054,Z1375,Z1375⟩,(R u7 Z1978 7),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R Z735 u75 75),Z3654,(R Z735 u75 75),(R Z735 u75 75)⟩,⟨Z1523,Z4132,Z1523,Z1523⟩,Z2235,Z2835⟩,⟨⟨Z951,Z3860,Z951,Z951⟩,Z1637,Z2382,Z3097⟩,⟨⟨Z1110,Z3954,Z1110,Z1110⟩,Z1828,(R (R Z2615 u49 49) u59 59),Z3282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3293,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1122 7),Z3966,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1837,Z2626⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3477,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,⟨Z1390,Z4059,Z1390,Z1390⟩,(R u71 Z1994 71),(R u125 Z2734 125)⟩,⟨⟨(R u12 Z758 12),Z3663,(R u12 Z758 12),(R u12 Z758 12)⟩,⟨Z1530,Z4137,Z1530,Z1530⟩,(R u12 Z2241 12),Z2841⟩,⟨⟨Z972,Z3866,Z972,Z972⟩,(R u1 Z1647 1),(R u43 Z2388 43),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3309,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1158,Z3990,Z1158,Z1158⟩,Z1879,Z2654⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z3515,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,⟨(R Z1422 u76 76),(R Z4076 u27 27),(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2033,Z2768⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3735,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1570,Z4153,Z1570,Z1570⟩,(R (R Z2299 u41 41) u61 61),Z2869⟩,⟨⟨Z999,Z3896,Z999,Z999⟩,Z1725,Z2435,(R u58 Z3176 58)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3328,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1202,Z4008,Z1202,Z1202⟩,(R u6 Z1918 6),Z2676⟩,⟨⟨(R Z627 u69 69),Z3596,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1483,Z4094,Z1483,Z1483⟩,Z2117,Z2796⟩,⟨⟨Z884,Z3787,Z884,Z884⟩,Z1603,Z2336,Z2898⟩,⟨⟨Z1032,Z3916,Z1032,Z1032⟩,Z1752,Z2473,(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3386,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4042,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1952,Z2692⟩,⟨⟨(R u70 Z674 70),Z3625,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1510,Z4111,Z1510,Z1510⟩,(R u43 Z2224 43),Z2815⟩,⟨⟨Z928,Z3828,Z928,Z928⟩,Z1622,Z2366,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z1079,Z3934,Z1079,Z1079⟩,Z1804,Z2579,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3297,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1130 7),Z3974,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1843,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z453,Z3489,Z453,Z453⟩,⟨(R u12 Z1394 12),(R Z4063 u27 27),(R u12 Z1394 12),(R u12 Z1394 12)⟩,(R u71 Z2002 71),Z2755⟩,⟨⟨Z775,Z3690,Z775,Z775⟩,⟨Z1534,Z4141,Z1534,Z1534⟩,Z2261,Z2849⟩,⟨⟨Z976,Z3875,Z976,Z976⟩,(R u65 Z1673 65),Z2396,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3313,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1172,Z3994,Z1172,Z1172⟩,Z1884,Z2658⟩,⟨⟨(R u12 Z553 12),Z3534,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1428,Z4081,Z1428,Z1428⟩,Z2040,Z2780⟩,⟨⟨Z849,Z3756,Z849,Z849⟩,⟨Z1578,Z4157,Z1578,Z1578⟩,(R u125 Z2305 125),Z2880⟩,⟨⟨Z1003,Z3902,Z1003,Z1003⟩,Z1733,Z2456,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3337,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1212,Z4012,Z1212,Z1212⟩,(R u6 Z1924 6),Z2680⟩,⟨⟨Z633,Z3606,Z633,Z633⟩,⟨Z1490,Z4098,Z1490,Z1490⟩,Z2156,Z2802⟩,⟨⟨Z894,Z3801,Z894,Z894⟩,Z1610,Z2341,Z2904⟩,⟨⟨(R Z1053 u69 69),Z3922,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u43 Z1760 43),Z2478,(R u125 Z3241 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1353,Z4046,Z1353,Z1353⟩,(R u7 Z1967 7),Z2697⟩,⟨⟨Z682,Z3637,Z682,Z682⟩,⟨Z1514,Z4116,Z1514,Z1514⟩,(R u43 Z2228 43),Z2820⟩,⟨⟨Z935,Z3832,Z935,Z935⟩,Z1627,Z2371,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u70 Z1095 70),Z3938,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1820,(R (R Z2588 u113 113) u122 122),Z3275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3301,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1144 71),Z3982,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1850,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z468 u76 76),Z3500,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1405,(R Z4068 u27 27),Z1405,Z1405⟩,Z2011,Z2759⟩,⟨⟨Z792,Z3710,Z792,Z792⟩,⟨Z1549,Z4145,Z1549,Z1549⟩,(R (R Z2272 u76 76) u107 107),Z2855⟩,⟨⟨Z981,Z3879,Z981,Z981⟩,Z1696,Z2412,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3318,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1181,Z4000,Z1181,Z1181⟩,(R Z1901 u69 69),Z2662⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3546,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨Z1442,Z4085,Z1442,Z1442⟩,Z2049,Z2784⟩,⟨⟨Z866,Z3761,Z866,Z866⟩,⟨Z1584,Z4161,Z1584,Z1584⟩,(R u125 Z2322 125),Z2884⟩,⟨⟨Z1011,Z3908,Z1011,Z1011⟩,Z1743,Z2461,Z3198⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3373,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1286,(R Z4033 u27 27),Z1286,Z1286⟩,(R u70 Z1940 70),Z2684⟩,⟨⟨(R u6 Z648 6),Z3614,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1494,Z4102,Z1494,Z1494⟩,(R (R Z2166 u105 105) u122 122),Z2807⟩,⟨⟨Z898,Z3808,Z898,Z898⟩,Z1614,Z2355,Z2909⟩,⟨⟨(R u6 Z1060 6),Z3926,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1775,Z2484,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3436,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R (R Z1372 u75 75) u89 89) u123 123),Z4050,(R (R (R Z1372 u75 75) u89 89) u123 123),(R (R (R Z1372 u75 75) u89 89) u123 123)⟩,(R u7 Z1974 7),Z2703⟩,⟨⟨(R u71 Z726 71),Z3651,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1519,Z4120,Z1519,Z1519⟩,(R u43 (R u12 Z2232 12) 43),Z2831⟩,⟨⟨Z945,Z3854,Z945,Z945⟩,Z1634,Z2379,(R Z3077 u59 59)⟩,⟨⟨(R u70 Z1102 70),Z3948,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1825,(R Z2593 u122 122),Z3279⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3305,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u71 Z1152 71),(R Z3986 u27 27),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1866,Z2650⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3509,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨Z1412,(R Z4072 u27 27),Z1412,Z1412⟩,Z2022,Z2764⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3721,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1563,Z4149,Z1563,Z1563⟩,Z2278,Z2859⟩,⟨⟨Z988,Z3883,Z988,Z988⟩,Z1720,(R Z2430 u107 107),(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3322,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1194,Z4004,Z1194,Z1194⟩,(R u6 Z1909 6),Z2666⟩,⟨⟨Z612,Z3589,Z612,Z612⟩,⟨(R (R Z1454 u25 25) u61 61),Z4089,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2060,Z2791⟩,⟨⟨Z876,Z3775,Z876,Z876⟩,⟨Z1590,Z4165,Z1590,Z1590⟩,Z2331,Z2889⟩,⟨⟨(R Z1025 u5 5),Z3912,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1747,Z2466,Z3211⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3380,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1307,Z4037,Z1307,Z1307⟩,(R u70 Z1947 70),Z2688⟩,⟨⟨(R u70 Z667 70),Z3618,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1506,Z4107,Z1506,Z1506⟩,(R u43 (R u11 Z2177 11) 43),Z2811⟩,⟨⟨Z911,Z3823,Z911,Z911⟩,Z1618,Z2359,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u6 Z1071 6),Z3930,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1796 u107 107),Z2541,Z3267⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3443,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1386,Z4055,Z1386,Z1386⟩,Z1979,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z739,Z3656,Z739,Z739⟩,⟨Z1525,Z4133,Z1525,Z1525⟩,(R u12 Z2236 12),Z2837⟩,⟨⟨Z958,Z3861,Z958,Z958⟩,Z1638,(R u43 Z2383 43),Z3098⟩,⟨⟨(R u7 Z1113 7),Z3956,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1830,(R (R Z2616 u49 49) u59 59),Z3283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3294,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1124 7),Z3968,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1839,Z2627⟩,⟨⟨Z421,Z3479,Z421,Z421⟩,⟨(R u12 Z1391 12),Z4060,(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u71 Z1997 71),(R Z2749 u113 113)⟩,⟨⟨(R Z763 u15 15),Z3670,(R Z763 u15 15),(R Z763 u15 15)⟩,⟨Z1531,Z4138,Z1531,Z1531⟩,(R u12 Z2242 12),Z2843⟩,⟨⟨Z973,Z3868,Z973,Z973⟩,(R u1 Z1653 1),Z2390,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3310,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1163,Z3991,Z1163,Z1163⟩,Z1880,Z2655⟩,⟨⟨(R u12 (R u11 Z537 11) 12),Z3519,(R u12 (R u11 Z537 11) 12),(R u12 (R u11 Z537 11) 12)⟩,⟨(R Z1425 u76 76),Z4077,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2034,Z2776⟩,⟨⟨Z845,Z3737,Z845,Z845⟩,⟨Z1571,Z4154,Z1571,Z1571⟩,(R Z2300 u61 61),Z2872⟩,⟨⟨Z1000,Z3899,Z1000,Z1000⟩,Z1727,Z2436,(R u58 Z3177 58)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3331,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1204,Z4009,Z1204,Z1204⟩,(R u6 Z1920 6),Z2677⟩,⟨⟨(R Z628 u69 69),Z3598,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1484,Z4095,Z1484,Z1484⟩,(R u58 Z2134 58),Z2797⟩,⟨⟨Z886,Z3789,Z886,Z886⟩,Z1604,Z2337,Z2899⟩,⟨⟨Z1035,Z3917,Z1035,Z1035⟩,(R u43 Z1754 43),Z2474,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3388,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4043,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1958,Z2693⟩,⟨⟨(R u70 Z676 70),Z3632,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1511,Z4112,Z1511,Z1511⟩,(R u43 Z2225 43),Z2817⟩,⟨⟨Z929,Z3829,Z929,Z929⟩,Z1623,Z2367,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u70 Z1089 70),Z3935,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1805,Z2580,Z3272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3298,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1132,Z3976,Z1132,Z1132⟩,Z1847,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z454,Z3491,Z454,Z454⟩,⟨(R u12 Z1395 12),(R Z4064 u27 27),(R u12 Z1395 12),(R u12 Z1395 12)⟩,(R u71 Z2003 71),Z2756⟩,⟨⟨Z781,Z3696,Z781,Z781⟩,⟨Z1536,Z4142,Z1536,Z1536⟩,Z2263,Z2850⟩,⟨⟨Z977,Z3876,Z977,Z977⟩,(R u65 Z1679 65),(R u43 Z2399 43),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3314,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1174,Z3997,Z1174,Z1174⟩,Z1889,Z2659⟩,⟨⟨Z580,Z3539,Z580,Z580⟩,⟨Z1430,Z4082,Z1430,Z1430⟩,Z2043,Z2781⟩,⟨⟨Z856,Z3758,Z856,Z856⟩,⟨Z1579,Z4158,Z1579,Z1579⟩,(R u125 Z2312 125),Z2881⟩,⟨⟨Z1004,Z3905,Z1004,Z1004⟩,Z1736,Z2458,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3339,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1213,Z4013,Z1213,Z1213⟩,(R u6 Z1925 6),Z2681⟩,⟨⟨(R u6 Z641 6),Z3610,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1491,Z4099,Z1491,Z1491⟩,Z2158,Z2803⟩,⟨⟨Z895,Z3803,Z895,Z895⟩,Z1611,Z2342,Z2906⟩,⟨⟨(R Z1054 u69 69),Z3923,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u43 Z1763 43),Z2479,Z3246⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3432,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1369 u75 75) u89 89),Z4047,(R (R Z1369 u75 75) u89 89),(R (R Z1369 u75 75) u89 89)⟩,(R u7 Z1968 7),Z2698⟩,⟨⟨(R u71 Z714 71),Z3641,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1516,Z4117,Z1516,Z1516⟩,(R u43 Z2229 43),Z2821⟩,⟨⟨Z937,Z3843,Z937,Z937⟩,Z1628,Z2372,(R u58 Z2972 58)⟩,⟨⟨(R u70 Z1097 70),Z3941,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1822,(R (R Z2589 u113 113) u122 122),Z3276⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3302,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1146 71),Z3983,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1851,Z2647⟩,⟨⟨(R Z469 u76 76),Z3501,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1406,(R Z4069 u27 27),Z1406,Z1406⟩,Z2016,Z2760⟩,⟨⟨(R u1 Z795 1),Z3716,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1555 u15 15) u27 27),Z4146,(R (R Z1555 u15 15) u27 27),(R (R Z1555 u15 15) u27 27)⟩,(R (R Z2273 u76 76) u107 107),Z2856⟩,⟨⟨Z982,Z3880,Z982,Z982⟩,Z1705,Z2416,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3319,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1186,Z4001,Z1186,Z1186⟩,(R Z1902 u69 69),Z2663⟩,⟨⟨Z607,Z3550,Z607,Z607⟩,⟨(R (R Z1450 u25 25) u61 61),Z4086,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2051,Z2785⟩,⟨⟨Z870,Z3762,Z870,Z870⟩,⟨Z1586,Z4162,Z1586,Z1586⟩,(R Z2324 u105 105),Z2885⟩,⟨⟨Z1013,(R Z3909 u27 27),Z1013,Z1013⟩,Z1744,Z2462,Z3199⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3375,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u58 Z1289 58),Z4034,(R u58 Z1289 58),(R u58 Z1289 58)⟩,(R u70 Z1941 70),Z2685⟩,⟨⟨(R u6 Z651 6),Z3615,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1496,Z4104,Z1496,Z1496⟩,(R (R Z2167 u105 105) u122 122),Z2808⟩,⟨⟨Z899,Z3809,Z899,Z899⟩,Z1615,Z2356,Z2910⟩,⟨⟨(R u6 Z1065 6),Z3927,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1778,Z2485,Z3264⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3437,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1373 u75 75) u123 123),Z4051,(R (R Z1373 u75 75) u123 123),(R (R Z1373 u75 75) u123 123)⟩,(R u7 Z1976 7),Z2710⟩,⟨⟨(R u71 Z727 71),Z3652,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1520,Z4121,Z1520,Z1520⟩,(R u43 (R u12 Z2233 12) 43),Z2833⟩,⟨⟨Z947,Z3858,Z947,Z947⟩,Z1635,Z2380,Z3095⟩,⟨⟨(R u70 Z1103 70),(R Z3950 u27 27),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1826,Z2594,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3306,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z1153 71),Z3987,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1869,Z2651⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3510,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨Z1414,(R Z4073 u27 27),Z1414,Z1414⟩,Z2023,Z2765⟩,⟨⟨(R u65 Z821 65),Z3722,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1565,Z4150,Z1565,Z1565⟩,Z2285,Z2861⟩,⟨⟨Z990,Z3884,Z990,Z990⟩,Z1721,(R Z2431 u107 107),Z3158⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3323,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1196,Z4005,Z1196,Z1196⟩,(R u6 Z1912 6),Z2667⟩,⟨⟨Z613,Z3591,Z613,Z613⟩,⟨(R Z1475 u89 89),Z4090,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2061,Z2792⟩,⟨⟨Z878,Z3778,Z878,Z878⟩,⟨Z1595,Z4166,Z1595,Z1595⟩,Z2332,Z2891⟩,⟨⟨(R Z1027 u5 5),Z3913,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u43 Z1748 43),Z2467,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3382,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1309,Z4039,Z1309,Z1309⟩,(R u70 Z1949 70),Z2689⟩,⟨⟨(R u70 Z668 70),Z3619,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1507,Z4108,Z1507,Z1507⟩,(R u43 (R u11 Z2188 11) 43),Z2812⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3825,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1619,Z2360,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u6 Z1073 6),Z3931,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1797 u107 107),Z2560,Z3268⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3445,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u12 Z1387 12),Z4056,(R u12 Z1387 12),(R u12 Z1387 12)⟩,(R u71 Z1988 71),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u12 Z751 12),Z3658,(R u12 Z751 12),(R u12 Z751 12)⟩,⟨Z1526,Z4134,Z1526,Z1526⟩,Z2237,Z2838⟩,⟨⟨Z959,Z3862,Z959,Z959⟩,Z1639,Z2384,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z1116 7),Z3958,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1831,(R (R Z2618 u49 49) u59 59),Z3284⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477974 ok2477974)
