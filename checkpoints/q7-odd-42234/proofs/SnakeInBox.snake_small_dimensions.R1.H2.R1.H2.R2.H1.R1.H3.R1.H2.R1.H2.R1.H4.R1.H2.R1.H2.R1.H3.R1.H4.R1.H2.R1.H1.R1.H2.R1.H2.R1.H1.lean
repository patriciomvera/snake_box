import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2307655 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1139548161054572732) (lf 155653) (lf 155653)) (node (lf 65425170161687) (lf 425989) (lf 65425170161687) (lf 65425170161687)) (lf 16040714439) (lf 7181492323)) (node (node (lf 46732801187861) (lf 3260685) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451705688218) (lf 16912449553) (lf 137451705688218) (lf 137451705688218)) (lf 47834326425623) (lf 61030076801099)) (node (node (lf 1286173) (lf 3506487) (lf 1286173) (lf 1286173)) (node (lf 96716463925156082222497824) (lf 116560715481146) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 8265118743802991411352) (lf 131407411994799)) (node (node (lf 10847144912193109417990) (lf 3375457) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99135754527527676485861384) (lf 138553901154406) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139103053717661) (lf 2007253))) (node (node (node (lf 237585) (lf 1148555359906676926) (lf 237585) (lf 237585)) (node (lf 31339772813353) (lf 1187847) (lf 31339772813353) (lf 31339772813353)) (lf 123709085556937) (lf 65427989127207)) (node (node (lf 84022336846697872777953286) (lf 3227927) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 139101174472891) (lf 131951596797976) (lf 139101174472891) (lf 139101174472891)) (lf 122609976533143) (lf 1941613)) (node (node (lf 14832607389) (lf 3490115) (lf 14832607389) (lf 14832607389)) (node (lf 869298094524989600) (lf 128655746220096) (lf 869298094524989600) (lf 869298094524989600)) (lf 104576584825608357357895706) (lf 7583965233)) (node (node (lf 7315365933) (lf 3441003) (lf 7315365933) (lf 7315365933)) (lf 58829979623499) (lf 69825364451407) (lf 8121131097))) (node (node (node (lf 647215) (lf 8389533793) (lf 647215) (lf 647215)) (node (lf 66524816023593) (lf 16912449543) (lf 66524816023593) (lf 66524816023593)) (lf 6107586579) (lf 130857454854342)) (node (node (lf 84628054252200188107210772) (lf 3211553) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 69823216705583) (lf 16643981352) (lf 69823216705583) (lf 69823216705583)) (lf 66526426882073) (lf 16980517101)) (node (node (lf 14966595743) (lf 3162443) (lf 14966595743) (lf 14966595743)) (node (lf 13758963909) (lf 119860995244116) (lf 13758963909) (lf 13758963909)) (lf 9224371956382669815962) (lf 1007733)) (node (node (lf 16040583343) (lf 3277173) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 140202699612375) (lf 8389615723))) (node (node (node (lf 1450129) (lf 3260675) (lf 1450129) (lf 1450129)) (node (lf 34638576115739) (lf 14227767313) (lf 34638576115739) (lf 34638576115739)) (lf 119311307530389) (lf 15638257865)) (node (node (lf 7969822190145161560200) (lf 3309867) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 140200551866551) (lf 17046683700) (lf 140200551866551) (lf 140200551866551)) (lf 136904298930391) (lf 69826438324303)) (node (node (lf 123705863954589) (lf 3359063) (lf 123705863954589) (lf 123705863954589)) (node (lf 118211393167559) (lf 123159932829786) (lf 118211393167559) (lf 118211393167559)) (lf 105181121531399715324264476) (lf 2007251)) (node (node (lf 11289668611578937106450) (lf 3506557) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 5436465223) (lf 6510223393) (lf 16846250203)))) (node (node (node (node (lf 73733) (lf 2089087) (lf 73733) (lf 73733)) (node (lf 93696104703966975552176150) (lf 13422362629) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 53331750412361) (lf 16443613417)) (node (node (lf 14228324501) (lf 3211535) (lf 14228324501) (lf 14228324501)) (node (lf 33539064504365) (lf 10200875032) (lf 33539064504365) (lf 33539064504365)) (lf 103367511432038939215151126) (lf 109412288176133265261609002)) (node (node (lf 4093878293) (lf 3440955) (lf 4093878293) (lf 4093878293)) (node (lf 106115691389105) (lf 126456320278586) (lf 106115691389105) (lf 106115691389105)) (lf 1794139) (lf 140203773452463)) (node (node (lf 10920724719606218145800) (lf 3514795) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 128107132035271) (lf 138554169589866) (lf 128107132035271) (lf 128107132035271)) (lf 9298167940976408625308) (lf 8121147447))) (node (node (node (lf 368645) (lf 8523849841) (lf 368645) (lf 368645)) (node (lf 35737953558553) (lf 12214255623) (lf 35737953558553) (lf 35737953558553)) (lf 8265082710607389065360) (lf 65427854647335)) (node (node (lf 118208171548823) (lf 3408153) (lf 118208171548823) (lf 118208171548823)) (node (lf 138551150198940) (lf 426024) (lf 138551150198940) (lf 138551150198940)) (lf 999917878962077846) (lf 68726792478797)) (node (node (lf 4228128799) (lf 3260741) (lf 4228128799) (lf 4228128799)) (node (lf 6644342851) (lf 139650862661696) (lf 6644342851) (lf 6644342851)) (lf 122610379350219) (lf 132507192074449)) (node (node (lf 3288719399) (lf 3342701) (lf 3288719399) (lf 3288719399)) (lf 12175328513094859710530) (lf 105784551419033653416149022) (lf 113643491687329514818043960))) (node (node (node (lf 1695889) (lf 8121098305) (lf 1695889) (lf 1695889)) (node (lf 136902151184567) (lf 327697) (lf 136902151184567) (lf 136902151184567)) (lf 119861130461395) (lf 62129454243913)) (node (node (lf 88520954929301) (lf 3211559) (lf 88520954929301) (lf 88520954929301)) (node (lf 96114251527134608856825886) (lf 12482723892) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 66526426865737) (lf 1135039063399416012)) (node (node (lf 12819095703) (lf 3359055) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (lf 68725987057755) (lf 1007735)) (node (node (lf 62125695672361) (lf 3408249) (lf 62125695672361) (lf 62125695672361)) (lf 13758980293) (lf 140202699579599) (lf 8523833435))) (node (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (node (lf 67623924883483) (lf 14630469649) (lf 67623924883483) (lf 67623924883483)) (lf 134705007239381) (lf 16712081641)) (node (node (lf 50029859659795) (lf 3309873) (lf 50029859659795) (lf 50029859659795)) (node (lf 140200551833759) (lf 116560447045686) (lf 140200551833759) (lf 140200551833759)) (lf 136903762043033) (lf 110621361578709332299202606)) (node (node (lf 106113677893785) (lf 3490135) (lf 106113677893785) (lf 106113677893785)) (node (lf 117661570236615) (lf 136354072559706) (lf 117661570236615) (lf 117661570236615)) (lf 123709890977949) (lf 8389599349)) (node (node (lf 93091568025198314593337364) (lf 3408255) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6375989319) (lf 123710025212065) (lf 2072701)))) (node (node (node (node (lf 188423) (lf 115457101795695841518534718) (lf 188423) (lf 188423)) (node (lf 104465954168982) (lf 15033171973) (lf 104465954168982) (lf 104465954168982)) (lf 62128917192777) (lf 2007273)) (node (node (lf 30238247673875) (lf 3326223) (lf 30238247673875) (lf 30238247673875)) (node (lf 68723570860061) (lf 105563317338136) (lf 68723570860061) (lf 68723570860061)) (lf 122610110882003) (lf 109412288176132714901618730)) (node (node (lf 10537361557) (lf 3195197) (lf 10537361557) (lf 10537361557)) (node (lf 106115557171361) (lf 138550948364346) (lf 106115557171361) (lf 106115557171361)) (lf 51133398278219) (lf 9372026984762365821102)) (node (node (lf 10920940896786848227336) (lf 3424615) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 8560262142083443769540) (lf 139654083887216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69825498701915) (lf 7986798679))) (node (node (node (lf 1679505) (lf 8523817057) (lf 1679505) (lf 1679505)) (node (lf 66524279136281) (lf 14227767303) (lf 66524279136281) (lf 66524279136281)) (lf 5839167571) (lf 108203214755541699262988326)) (node (node (lf 117658348617879) (lf 3522841) (lf 117658348617879) (lf 117658348617879)) (node (lf 35738356244511) (lf 13422362664) (lf 35738356244511) (lf 35738356244511)) (lf 48934106603593) (lf 13429734148749316948012)) (node (node (lf 6375596059) (lf 3260743) (lf 6375596059) (lf 6375596059)) (node (lf 97322144410151951708749891) (lf 123158724870216) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 122610245066955) (lf 132507057660081)) (node (node (lf 4228243499) (lf 3441009) (lf 4228243499) (lf 4228243499)) (lf 129207314784459) (lf 140202833862875) (lf 136905574121688))) (node (node (node (lf 113261375897744) (lf 14167666970339222224960) (lf 113261375897744) (lf 113261375897744)) (node (lf 136351858475160) (lf 12214255633) (lf 136351858475160) (lf 136351858475160)) (lf 102762974726248130400632900) (lf 57731273269289)) (node (node (lf 88520954912905) (lf 3408169) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200686117051) (lf 14362001460) (lf 140200686117051) (lf 140200686117051)) (lf 53332287234073) (lf 62129856929871)) (node (node (lf 1318945) (lf 3178833) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 119861129461846) (lf 47834058006599) (lf 47834058006599)) (lf 51133398294557) (lf 1007715)) (node (node (lf 105564995960976) (lf 3539321) (lf 105564995960976) (lf 105564995960976)) (lf 14832771277) (lf 9371954918370892693662) (lf 8255135803))) (node (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 94905178115550791936065562) (lf 15435874321) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 9003002018649834406036) (lf 1117024664621465800)) (node (node (lf 10404368998033204142098) (lf 3424565) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9371806279240076607646) (lf 126456051843126) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 136903762026697) (lf 132507192090799)) (node (node (lf 7084274890716363292816) (lf 3440987) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 44535120453701) (lf 128657893703776) (lf 44535120453701) (lf 44535120453701)) (lf 139103053766861) (lf 8389566517)) (node (node (lf 1499191) (lf 3178881) (lf 1499191) (lf 1499191)) (lf 14027448523) (lf 123709890961569) (lf 8389369917)))) (node (node (node (node (lf 79791760533807327459983364) (lf 140203773386943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 104465954168982) (lf 16643981317) (lf 104465954168982) (lf 104465954168982)) (lf 132505178595533) (lf 1892455)) (node (node (lf 47832447000599) (lf 3178773) (lf 47832447000599) (lf 47832447000599)) (node (lf 68723570810925) (lf 119856968712216) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881943) (lf 137454927315179)) (node (node (lf 12684894365) (lf 3408193) (lf 12684894365) (lf 12684894365)) (node (lf 869299194305118384) (lf 117660629778496) (lf 869299194305118384) (lf 869299194305118384)) (lf 52232909840411) (lf 62129856913457)) (node (node (lf 1342104577880981547) (lf 3228009) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 8560262142083443769480) (lf 53332690001951) (lf 2039929))) (node (node (node (lf 385041) (lf 8523620417) (lf 385041) (lf 385041)) (node (lf 31339638497305) (lf 15435874311) (lf 31339638497305) (lf 31339638497305)) (lf 6107619411) (lf 130857454854342)) (node (node (lf 31338296188951) (lf 3277083) (lf 31338296188951) (lf 31338296188951)) (node (lf 69823350956087) (lf 15033172008) (lf 69823350956087) (lf 69823350956087)) (lf 66526963769431) (lf 132507057873101)) (node (node (lf 86441664369572614550798358) (lf 3424585) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 46734412161093) (lf 136352864600136) (lf 46734412161093) (lf 46734412161093)) (lf 8191345281055680184474) (lf 1085498367919390896)) (node (node (lf 7449600047) (lf 3424627) (lf 7449600047) (lf 7449600047)) (lf 128657491869899) (lf 123710025162911) (lf 136904768684216))) (node (node (node (lf 401425) (lf 3195139) (lf 401425) (lf 401425)) (node (lf 34638710399003) (lf 12885426193) (lf 34638710399003) (lf 34638710399003)) (lf 102762974726246480931749908) (lf 66527500509225)) (node (node (lf 7969714099905612644488) (lf 3522857) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200686117039) (lf 15704342580) (lf 140200686117039) (lf 140200686117039)) (lf 119311441764553) (lf 62129856897071)) (node (node (lf 53328528777241) (lf 3424597) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687948871) (lf 131955757547606) (lf 56630687948871) (lf 56630687948871)) (lf 53332555767837) (lf 811059)) (node (node (lf 3557187603) (lf 3391869) (lf 3557187603) (lf 3557187603)) (lf 15906611405) (lf 6510338137) (lf 16980598971))) (node (node (node (lf 46732801122323) (lf 3227913) (lf 46732801122323) (lf 46732801122323)) (node (lf 137451705696443) (lf 16107044881) (lf 137451705696443) (lf 137451705696443)) (lf 1761367) (lf 61030211084331)) (node (node (lf 120409073901723) (lf 3359031) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592289) (lf 138550679928886) (lf 4362592289) (lf 4362592289)) (lf 123709622395033) (lf 140203907735759)) (node (node (lf 56628003282983) (lf 3277149) (lf 56628003282983) (lf 56628003282983)) (node (lf 99135164195684672269221896) (lf 139653010145376) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 123709890928797) (lf 2040053)) (node (node (lf 65424767508503) (lf 139269) (lf 65424767508503) (lf 65424767508503)) (lf 13893198023) (lf 1013431976714764448) (lf 139105067049149))))) (node (node (node (node (node (lf 548869) (lf 1139548160517701820) (lf 548869) (lf 548869)) (node (lf 65424633159703) (lf 12214255621) (lf 65424633159703) (lf 65424633159703)) (lf 16040845519) (lf 6913024067)) (node (node (lf 83417800140907063963435012) (lf 3293453) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 16912621692) (lf 1548349) (lf 1548349)) (lf 52232641372183) (lf 61030076801067)) (node (node (lf 2214830107) (lf 3522871) (lf 2214830107) (lf 2214830107)) (node (lf 106115691421881) (lf 117660227125306) (lf 106115691421881) (lf 106115691421881)) (lf 9150593986187843240088) (lf 140203773485263)) (node (node (lf 57727649128487) (lf 3408225) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455614661) (lf 139653412798566) (lf 114912455614661) (lf 114912455614661)) (lf 8265136760400524181660) (lf 8523817079))) (node (node (node (lf 368657) (lf 140203706269886) (lf 368657) (lf 368657)) (node (lf 31339772813337) (lf 10200743943) (lf 31339772813337) (lf 31339772813337)) (lf 132505178579145) (lf 57731273252903)) (node (node (lf 84023517438318590189256710) (lf 3277079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 139100906021021) (lf 136349643374616) (lf 139100906021021) (lf 139100906021021)) (lf 999917878962176198) (lf 68727060930667)) (node (node (lf 8117414157133615939732) (lf 3178821) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4765294659) (lf 131954281152576) (lf 4765294659) (lf 4765294659)) (lf 104576584816600607743361050) (lf 111225344864161882050265136)) (node (node (lf 11068532865974057410602) (lf 3457387) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 58829979639883) (lf 69825364451359) (lf 8121032793))) (node (node (node (lf 9961593105864873607174) (lf 8389533761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 66524816023577) (lf 17046683655) (lf 66524816023577) (lf 66524816023577)) (lf 14430150867) (lf 15973802182)) (node (node (lf 84628054252196339615170568) (lf 3244321) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823216705567) (lf 16912449576) (lf 69823216705567) (lf 69823216705567)) (lf 53332287332425) (lf 16175177933)) (node (node (lf 10671579287) (lf 3244363) (lf 10671579287) (lf 10671579287)) (node (lf 14295834821) (lf 123159530176596) (lf 14295834821) (lf 14295834821)) (lf 1810525) (lf 958563)) (node (node (lf 1450033) (lf 3252619) (lf 1450033) (lf 1450033)) (lf 6241787981) (lf 122610245099679) (lf 8389615707))) (node (node (node (lf 1712273) (lf 3285391) (lf 1712273) (lf 1712273)) (node (lf 34638576050203) (lf 14228267092) (lf 34638576050203) (lf 34638576050203)) (lf 121510330785989) (lf 136905372803303)) (node (node (lf 1269787) (lf 3440941) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 102266795671606) (lf 140200551866543) (lf 140200551866543)) (lf 123709622509721) (lf 69826438324271)) (node (node (lf 106113677910169) (lf 3408215) (lf 106113677910169) (lf 106113677910169)) (node (lf 127007486189767) (lf 126458467762266) (lf 127007486189767) (lf 127007486189767)) (lf 123709890978005) (lf 2056403)) (node (node (lf 33538661834773) (lf 3539325) (lf 33538661834773) (lf 33538661834773)) (lf 6376005711) (lf 106389051217826615441096736) (lf 16846250171)))) (node (node (node (node (lf 172037) (lf 8523735135) (lf 172037) (lf 172037)) (node (lf 93696104730989123407757334) (lf 14227767301) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 62127843434569) (lf 15906709701)) (node (node (lf 14228357269) (lf 3244303) (lf 14228357269) (lf 14228357269)) (node (lf 33539064504349) (lf 10200973336) (lf 33539064504349) (lf 33539064504349)) (lf 103367511405016791359471638) (lf 109411845445267746617638954)) (node (node (lf 6241361941) (lf 3506491) (lf 6241361941) (lf 6241361941)) (node (lf 106115691389089) (lf 128655343566906) (lf 106115691389089) (lf 106115691389089)) (lf 52233044189259) (lf 9372026984762366017742)) (node (node (lf 10920940896786848227366) (lf 3342691) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128107668906183) (lf 139653681234026) (lf 128107668906183) (lf 128107668906183)) (lf 1826911) (lf 8523800679))) (node (node (node (lf 630789) (lf 8523849825) (lf 630789) (lf 630789)) (node (lf 66524816023607) (lf 12482723847) (lf 66524816023607) (lf 66524816023607)) (lf 8855378520966094717072) (lf 108203214782563847118798918)) (node (node (lf 118209782161559) (lf 3424537) (lf 118209782161559) (lf 118209782161559)) (node (lf 138551351550108) (lf 12214255656) (lf 138551351550108) (lf 138551351550108)) (lf 999917328870719638) (lf 68726792478765)) (node (node (lf 6375612447) (lf 3342661) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 116561655005256) (lf 5033746499) (lf 5033746499)) (lf 138003676373211) (lf 132507192074417)) (node (node (lf 4228259887) (lf 3285391) (lf 4228259887) (lf 4228259887)) (lf 12175328519691929477186) (lf 105785658228184424664121374) (lf 136905641238745))) (node (node (node (lf 1433759) (lf 8120967233) (lf 1433759) (lf 1433759)) (node (lf 136901614297241) (lf 1187880) (lf 136901614297241) (lf 136901614297241)) (lf 1744981) (lf 62129454243881)) (node (node (lf 101715094462613) (lf 3227943) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691405495) (lf 12885426228) (lf 106115691405495) (lf 106115691405495)) (lf 48933972287513) (lf 1957999)) (node (node (lf 14966579351) (lf 3440975) (lf 14966579351) (lf 14966579351)) (node (lf 43435608825923) (lf 136353669906516) (lf 43435608825923) (lf 43435608825923)) (lf 53332555816989) (lf 974947)) (node (node (lf 62126769446953) (lf 3449251) (lf 62126769446953) (lf 62126769446953)) (lf 14832738507) (lf 140202699579551) (lf 8523833403))) (node (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665770) (lf 14630920282) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 119311307415701) (lf 16175145161)) (node (node (lf 50031738740763) (lf 3309875) (lf 50031738740763) (lf 50031738740763)) (node (lf 7084410014100092207262) (lf 117659958689846) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123709622493385) (lf 132507192090855)) (node (node (lf 123705863938201) (lf 3539287) (lf 123705863938201) (lf 123705863938201)) (node (lf 126457663258823) (lf 138553095848026) (lf 126457663258823) (lf 126457663258823)) (lf 121510733455565) (lf 8121131093)) (node (node (lf 11363716797751741530132) (lf 3441023) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 7449731143) (lf 123710025179345) (lf 8389566573)))) (node (node (node (node (lf 319495) (lf 140204578824415) (lf 319495) (lf 319495)) (node (lf 12752191671) (lf 15435874309) (lf 12752191671) (lf 12752191671)) (lf 101553901283135817486237712) (lf 1908933)) (node (node (lf 47830433718291) (lf 3358995) (lf 47830433718291) (lf 47830433718291)) (node (lf 35738221977645) (lf 109961363914776) (lf 35738221977645) (lf 35738221977645)) (lf 119311441748167) (lf 138004750246123)) (node (node (lf 12684861595) (lf 3244351) (lf 12684861595) (lf 12684861595)) (node (lf 106115557105825) (lf 139650460008506) (lf 106115557105825) (lf 106115557105825)) (lf 51133398278171) (lf 9372026984762097385646)) (node (node (lf 58827026571307) (lf 3457383) (lf 58827026571307) (lf 58827026571307)) (node (lf 7969930299079227113608) (lf 138555109113976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 53332690034719) (lf 7986798647))) (node (node (node (lf 1679517) (lf 8523817025) (lf 1679517) (lf 1679517)) (node (lf 35737953542185) (lf 14362001415) (lf 35737953542185) (lf 35737953542185)) (lf 6107603027) (lf 108203214782563847118569510)) (node (node (lf 963870386419859607) (lf 3162395) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 69823350956091) (lf 14227767336) (lf 69823350956091) (lf 69823350956091)) (lf 66526426882133) (lf 13429788193594314162220)) (node (node (lf 4228112407) (lf 3342663) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 126457259802696) (lf 1613893) (lf 1613893)) (lf 122610245066907) (lf 132506789224625)) (node (node (lf 7449468971) (lf 3482023) (lf 7449468971) (lf 7449468971)) (lf 129207314800843) (lf 123710025195679) (lf 136905574121656))) (node (node (node (lf 1187857) (lf 14167666968140198969408) (lf 1187857) (lf 1187857)) (node (lf 136352328261784) (lf 12215001142) (lf 136352328261784) (lf 136352328261784)) (lf 102762089264516544363790356) (lf 66528037642313)) (node (node (lf 101715631349909) (lf 3424553) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691372719) (lf 14630469684) (lf 106115691372719) (lf 106115691372719)) (lf 66526963769369) (lf 62129856929839)) (node (node (lf 35736342749209) (lf 3342673) (lf 35736342749209) (lf 35736342749209)) (node (lf 56630151028807) (lf 123159664394326) (lf 56630151028807) (lf 56630151028807)) (lf 68725718605901) (lf 1007699)) (node (node (lf 131953275027600) (lf 3187075) (lf 131953275027600) (lf 131953275027600)) (lf 15906513101) (lf 9371950412022486253726) (lf 17114833147))) (node (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 15436226662) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 9002984002601856041108) (lf 1925227)) (node (node (lf 102815008792731) (lf 3473717) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 128655075131446) (lf 1581121) (lf 1581121)) (lf 119311307448473) (lf 140203907735783)) (node (node (lf 8264866511433774596240) (lf 3490139) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 40136939708425) (lf 131956428636256) (lf 40136939708425) (lf 40136939708425)) (lf 139103053766813) (lf 7852433461)) (node (node (lf 31339772796951) (lf 3211649) (lf 31339772796951) (lf 31339772796951)) (lf 14027448519) (lf 123709890896033) (lf 114852565098911132447113276)))) (node (node (node (node (lf 79791760605864921497911300) (lf 140204511707358) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12752183446) (lf 16912449541) (lf 12752183446) (lf 12752183446)) (lf 123709085573321) (lf 57731273482311)) (node (node (lf 30238650327059) (lf 3277077) (lf 30238650327059) (lf 30238650327059)) (node (lf 68723570810909) (lf 123155503644696) (lf 68723570810909) (lf 68723570810909)) (lf 119311441649815) (lf 130857723322570)) (node (node (lf 14832378013) (lf 3522881) (lf 14832378013) (lf 14832378013)) (node (lf 869299194305118368) (lf 119859653066816) (lf 869299194305118368) (lf 869299194305118368)) (lf 50033349713947) (lf 7584194665)) (node (node (lf 1342130966160048171) (lf 3309929) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 8560262142083443753096) (lf 52232909938767) (lf 8121147497))) (node (node (node (lf 647185) (lf 8389599345) (lf 647185) (lf 647185)) (node (lf 66524279119913) (lf 15704342535) (lf 66524279119913) (lf 66524279119913)) (lf 5839151171) (lf 15973810407)) (node (node (lf 48930482233367) (lf 3408159) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576148527) (lf 15435874344) (lf 34638576148527) (lf 34638576148527)) (lf 53332287348761) (lf 16980484331)) (node (node (lf 10805829787) (lf 3457353) (lf 10805829787) (lf 10805829787)) (node (lf 11953832472922519257092) (lf 138551887888456) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 9224371956933029675162) (lf 1085498367650955440)) (node (node (lf 91277957943850287122169894) (lf 3473779) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1679437) (lf 140202833862863) (lf 1121530463204868280))) (node (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (node (lf 33539064487979) (lf 12886089792) (lf 33539064487979) (lf 33539064487979)) (lf 102762974726248130400518164) (lf 13282196226605860044872)) (node (node (lf 7969822190145161576596) (lf 3195179) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140200686117023) (lf 16107044916) (lf 140200686117023) (lf 140200686117023)) (lf 136903762043093) (lf 69826438324327)) (node (node (lf 53330676293657) (lf 3473749) (lf 53330676293657) (lf 53330676293657)) (node (lf 98530627489893313900199942) (lf 136353804124246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 68725718556749) (lf 679987)) (node (node (lf 3959873587) (lf 3416479) (lf 3959873587) (lf 3959873587)) (lf 8707854109071898132676) (lf 6510338081) (lf 17114816747))) (node (node (node (lf 29139004497941) (lf 3178765) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004373065261210) (lf 16107315312) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 52232775720983) (lf 59930565173323)) (node (node (lf 102265185861787) (lf 3408183) (lf 102265185861787) (lf 102265185861787)) (node (lf 35738221944865) (lf 139650191573046) (lf 35738221944865) (lf 35738221944865)) (lf 136904298930329) (lf 140203907735727)) (node (node (lf 56628540153895) (lf 3342685) (lf 56628540153895) (lf 56628540153895)) (node (lf 99135754491495030974873608) (lf 128658296356966) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 139103322218701) (lf 16712114389)) (node (node (lf 34638307680279) (lf 1187845) (lf 34638307680279) (lf 34638307680279)) (lf 14966972619) (lf 1013431976714698912) (lf 139104127525053))))) (node (node (node (node (node (lf 548883) (lf 9335178535360133824700) (lf 548883) (lf 548883)) (node (lf 93696104730989123407855654) (lf 12482723845) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8781650092566125297862) (lf 7181459523)) (node (node (lf 117108525703317) (lf 3326221) (lf 117108525703317) (lf 117108525703317)) (node (lf 35738222026805) (lf 17046683665) (lf 35738222026805) (lf 35738222026805)) (lf 103367511432038939215151174) (lf 58830516477995)) (node (node (lf 1946378261) (lf 3359035) (lf 1946378261) (lf 1946378261)) (node (lf 106115691421873) (lf 119859250413626) (lf 106115691421873) (lf 106115691421873)) (lf 9150562459341049888920) (lf 140203773485231)) (node (node (lf 31338833174537) (lf 3440993) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502125765) (lf 131957099724906) (lf 119310502125765) (lf 119310502125765)) (lf 9298167940976811278492) (lf 8121147495))) (node (node (node (lf 630801) (lf 1148555359906676926) (lf 630801) (lf 630801)) (node (lf 66524279136309) (lf 327687) (lf 66524279136309) (lf 66524279136309)) (lf 132506252353741) (lf 61029808365607)) (node (node (lf 84023517546408279781031942) (lf 3293463) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 139101174472861) (lf 138548666662936) (lf 139101174472861) (lf 139101174472861)) (lf 999917878962176150) (lf 62129722712141)) (node (node (lf 1302559) (lf 3195205) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 136352327729216) (lf 5033730115) (lf 5033730115)) (lf 104576584825607806998102042) (lf 132507192107217)) (node (node (lf 1433647) (lf 3244397) (lf 1433647) (lf 1433647)) (lf 58829979607107) (lf 69825364418639) (lf 8121032761))) (node (node (node (lf 1302673) (lf 8389402689) (lf 1302673) (lf 1302673)) (node (lf 66524279021593) (lf 10200743953) (lf 66524279021593) (lf 66524279021593)) (lf 14698586323) (lf 1908841)) (node (node (lf 84628054252200188107210760) (lf 3277089) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 69823216672815) (lf 17046683688) (lf 69823216672815) (lf 69823216672815)) (lf 66526963769429) (lf 139104396091597)) (node (node (lf 12819095707) (lf 3260747) (lf 12819095707) (lf 12819095707)) (node (lf 14295867589) (lf 126458065109076) (lf 14295867589) (lf 14295867589)) (lf 53332555817045) (lf 958547)) (node (node (lf 35737416622121) (lf 3309943) (lf 35737416622121) (lf 35737416622121)) (lf 6241755205) (lf 140202699612367) (lf 8389615675))) (node (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (node (lf 67624193450011) (lf 14362001425) (lf 67624193450011) (lf 67624193450011)) (lf 121510330785941) (lf 132506789404873)) (node (node (lf 50029725442067) (lf 3457327) (lf 50029725442067) (lf 50029725442067)) (node (lf 140200551866527) (lf 105565330604086) (lf 140200551866527) (lf 140200551866527)) (lf 136903762043081) (lf 69826438291535)) (node (node (lf 123705863954585) (lf 3424599) (lf 123705863954585) (lf 123705863954585)) (node (lf 127008023060679) (lf 128657491050586) (lf 127008023060679) (lf 127008023060679)) (lf 123709890977997) (lf 16779215058)) (node (node (lf 11363464596172608782356) (lf 3359103) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5302214727) (lf 123710025212121) (lf 16846119099)))) (node (node (node (node (lf 565253) (lf 8523735103) (lf 565253) (lf 565253)) (node (lf 93696104730988573316399126) (lf 14362001413) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 62128917192783) (lf 1941737)) (node (node (lf 1237015) (lf 3260687) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 100065759117336) (lf 68723570860085) (lf 68723570860085)) (lf 103367511432038939215052822) (lf 109412288176133265261412394)) (node (node (lf 6241624093) (lf 3522875) (lf 6241624093) (lf 6241624093)) (node (lf 106115691323553) (lf 131953878499386) (lf 106115691323553) (lf 106115691323553)) (lf 67626341212251) (lf 9372026984762366017710)) (node (node (lf 10920940896786378440712) (lf 3359079) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 119311039013061) (lf 136355548954736) (lf 119311039013061) (lf 119311039013061)) (lf 53332690034775) (lf 8523800663))) (node (node (node (lf 9887797121271134814212) (lf 8523849793) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31339772715033) (lf 12885426183) (lf 31339772715033) (lf 31339772715033)) (lf 8855446076609906966672) (lf 108203214782563847118798886)) (node (node (lf 118209782210711) (lf 3473689) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 12482723880) (lf 1564735) (lf 1564735)) (lf 1777753) (lf 68727060930637)) (node (node (lf 2080595991) (lf 3162439) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 117661166649416) (lf 6644359235) (lf 6644359235)) (lf 121510733439179) (lf 132507191877809)) (node (node (lf 7449485359) (lf 3309935) (lf 7449485359) (lf 7449485359)) (lf 120410416455883) (lf 123710025195735) (lf 136905641107641))) (node (node (node (lf 1695903) (lf 7584096321) (lf 1695903) (lf 1695903)) (node (lf 136902151184537) (lf 426001) (lf 136902151184537) (lf 136902151184537)) (lf 51133264076821) (lf 66527500755017)) (node (node (lf 101715631349911) (lf 3260711) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691405487) (lf 13422362676) (lf 106115691405487) (lf 106115691405487)) (lf 66526426865689) (lf 62129856929895)) (node (node (lf 14966841503) (lf 3490127) (lf 14966841503) (lf 14966841503)) (node (lf 47833655337027) (lf 138552693194836) (lf 47833655337027) (lf 47833655337027)) (lf 51133398294605) (lf 974931)) (node (node (lf 91882494649641645491191824) (lf 3473785) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15906480331) (lf 8265145767599913156766) (lf 8255266907))) (node (node (node (lf 3422740499) (lf 3449251) (lf 3422740499) (lf 3422740499)) (node (lf 94905178124558541550665754) (lf 15033171985) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9003002018649834406084) (lf 16712016073)) (node (node (lf 50031738707987) (lf 3375413) (lf 50031738707987) (lf 50031738707987)) (node (lf 9371810785588751483038) (lf 119858981978166) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136904298930389) (lf 140203907735787)) (node (node (lf 123708011454621) (lf 3359067) (lf 123708011454621) (lf 123708011454621)) (node (lf 126458200178887) (lf 139652607492186) (lf 126458200178887) (lf 126458200178887)) (lf 139103053766869) (lf 8121131061)) (node (node (lf 11363716799950764785684) (lf 3473791) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 7449862223) (lf 123710025179297) (lf 8389501021)))) (node (node (node (node (lf 581639) (lf 140204578824383) (lf 581639) (lf 581639)) (node (lf 104465954168982) (lf 15704342533) (lf 104465954168982) (lf 104465954168982)) (lf 101553901350691461298487312) (lf 1941701)) (node (node (lf 30238650343447) (lf 3391763) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738221977629) (lf 116558433779736) (lf 35738221977629) (lf 35738221977629)) (lf 119311441748119) (lf 131407546245323)) (node (node (lf 14832345243) (lf 3277119) (lf 14832345243) (lf 14832345243)) (node (lf 106115288670369) (lf 109964048269376) (lf 106115288670369) (lf 106115288670369)) (lf 51133398212635) (lf 9372022478413690945710)) (node (node (lf 58827831877675) (lf 3506535) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560226109437932765320) (lf 139654620758136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 53332690001999) (lf 7986667575))) (node (node (node (lf 13691486352) (lf 8523751521) (lf 13691486352) (lf 13691486352)) (node (lf 35737953542169) (lf 14630469639) (lf 35737953542169) (lf 35737953542169)) (lf 5704933443) (lf 108203214782563297027211302)) (node (node (lf 117659959279767) (lf 3195163) (lf 117659959279767) (lf 117659959279767)) (node (lf 35738356211759) (lf 14362001448) (lf 35738356211759) (lf 35738356211759)) (lf 48934106603545) (lf 16175177963)) (node (node (lf 6375596055) (lf 3375433) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692867) (lf 128656283091016) (lf 46734143692867) (lf 46734143692867)) (lf 120410684874907) (lf 1085498367919587536)) (node (node (lf 4228243495) (lf 3359091) (lf 4228243495) (lf 4228243495)) (lf 119860593524939) (lf 123710025162959) (lf 136905573990584))) (node (node (node (lf 139273) (lf 3162371) (lf 139273) (lf 139273)) (node (lf 1531963) (lf 12482723857) (lf 1531963) (lf 1531963)) (lf 102762974726248130400632852) (lf 66528037642281)) (node (node (lf 101715094446217) (lf 3457321) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691372703) (lf 15033172020) (lf 106115691372703) (lf 106115691372703)) (lf 66526426767385) (lf 69826572574823)) (node (node (lf 53328528793625) (lf 3375445) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687899719) (lf 126458199326806) (lf 56630687899719) (lf 56630687899719)) (lf 68725718605853) (lf 1007667)) (node (node (lf 3691421747) (lf 3219847) (lf 3691421747) (lf 3691421747)) (lf 14832738501) (lf 1843297) (lf 16980599019))) (node (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (node (lf 105016045559963) (lf 15704342545) (lf 105016045559963) (lf 105016045559963)) (lf 9003002017000365523092) (lf 61030211084387)) (node (node (lf 120407194837147) (lf 3506485) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592317) (lf 131953610063926) (lf 4362592317) (lf 4362592317)) (lf 136903762026649) (lf 132507192058063)) (node (node (lf 8265006124671624773776) (lf 3539291) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729259986953) (lf 136354475212896) (lf 57729259986953) (lf 57729259986953)) (lf 123709890928845) (lf 13724936103172250435636)) (node (node (lf 34638441930775) (lf 3277185) (lf 34638441930775) (lf 34638441930775)) (lf 14966989007) (lf 1013431976714764496) (lf 139105067180253)))) (node (node (node (node (lf 10201727113) (lf 140204511707326) (lf 10201727113) (lf 10201727113)) (node (lf 1515577) (lf 17046683653) (lf 1515577) (lf 1515577)) (lf 132505178595529) (lf 57731273482279)) (node (node (lf 47832446984211) (lf 3162391) (lf 47832446984211) (lf 47832446984211)) (node (lf 95509714830349899919622172) (lf 126454038577176) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 122609976631447) (lf 137454793089226)) (node (node (lf 12684861589) (lf 3547567) (lf 12684861589) (lf 12684861589)) (node (lf 869299194305052832) (lf 123158187999296) (lf 869299194305052832) (lf 869299194305052832)) (lf 104576584825608357357961290) (lf 7584194641)) (node (node (lf 4094009387) (lf 3359083) (lf 4094009387) (lf 4094009387)) (lf 1663051) (lf 69825364451415) (lf 8121147481))) (node (node (node (lf 385055) (lf 8389599329) (lf 385055) (lf 385055)) (node (lf 66524279119897) (lf 16107044871) (lf 66524279119897) (lf 66524279119897)) (lf 5839151123) (lf 130857454854342)) (node (node (lf 48932092846103) (lf 3440927) (lf 48932092846103) (lf 48932092846103)) (node (lf 34638576148511) (lf 15704342568) (lf 34638576148511) (lf 34638576148511)) (lf 66526426882121) (lf 15906726093)) (node (node (lf 10805829783) (lf 3490121) (lf 10805829783) (lf 10805829783)) (node (lf 11953868503918561476612) (lf 139651399532616) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9224371956933029609626) (lf 1085497268139327664)) (node (node (lf 12819243183) (lf 3506547) (lf 12819243183) (lf 12819243183)) (lf 5167996997) (lf 140202833862815) (lf 2056315))) (node (node (node (lf 1187977) (lf 3227907) (lf 1187977) (lf 1187977)) (node (lf 33539064487963) (lf 13422362641) (lf 33539064487963) (lf 33539064487963)) (lf 121510599237843) (lf 16175145191)) (node (node (lf 7969822186296669536392) (lf 3244331) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911309487) (lf 16643981364) (lf 105015911309487) (lf 105015911309487)) (lf 119311441764505) (lf 61030076833871)) (node (node (lf 87045020344130017658339344) (lf 3490133) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217785703672605851654) (lf 138552827412566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 68725718556701) (lf 111830139851395718072385586)) (node (node (lf 3691405331) (lf 3441021) (lf 3691405331) (lf 3691405331)) (lf 1695823) (lf 6510321745) (lf 17114816731))) (node (node (node (lf 46731190542357) (lf 3195149) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004373065261210) (lf 16643981329) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 48934106488855) (lf 59930565173291)) (node (node (lf 119857371906203) (lf 3424567) (lf 119857371906203) (lf 119857371906203)) (node (lf 4362575905) (lf 105565599039546) (lf 4362575905) (lf 4362575905)) (lf 136903761928345) (lf 140203773485287)) (node (node (lf 56628540203047) (lf 3318163) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135754527523827993837576) (lf 131956831289446) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 139103322218653) (lf 2072821)) (node (node (lf 30239992635415) (lf 10200743941) (lf 30239992635415) (lf 30239992635415)) (lf 16040714443) (lf 1013431976446263456) (lf 1139548161054703836))))) (node (node (node (node (node (lf 1161964988953313284) (lf 1139544861982818492) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 93696104730989123407855638) (lf 12885426181) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1712209) (lf 1594332549051342914)) (node (node (lf 10470228117) (lf 3162383) (lf 10470228117) (lf 10470228117)) (node (lf 68723839311931) (lf 17046839422) (lf 68723839311931) (lf 68723839311931)) (lf 103366625961301253300994070) (lf 109412288176133265261609034)) (node (node (lf 6241361947) (lf 3391803) (lf 6241361947) (lf 6241361947)) (node (lf 106115691421857) (lf 123157785346106) (lf 106115691421857) (lf 106115691421857)) (lf 9150593986187708924056) (lf 140203773452495)) (node (node (lf 57727112241161) (lf 3490145) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013063) (lf 136355146301546) (lf 119311039013063) (lf 119311039013063)) (lf 9298154428528259072156) (lf 8121147479))) (node (node (node (lf 237573) (lf 8523849849) (lf 237573) (lf 237573)) (node (lf 35737953558569) (lf 425991) (lf 35737953558569) (lf 35737953558569)) (lf 132506252353737) (lf 56631493189671)) (node (node (lf 100615985504407) (lf 3375385) (lf 100615985504407) (lf 100615985504407)) (node (lf 105565801365660) (lf 139648178307096) (lf 105565801365660) (lf 105565801365660)) (lf 972895731106496662) (lf 62129722712109)) (node (node (lf 2214846487) (lf 3227973) (lf 2214846487) (lf 2214846487)) (node (lf 5570601027) (lf 138551351017536) (lf 5570601027) (lf 5570601027)) (lf 122610379350227) (lf 132507192107185)) (node (node (lf 3288719403) (lf 3309933) (lf 3288719403) (lf 3288719403)) (lf 12175256455500821782594) (lf 69825364418591) (lf 8120901689))) (node (node (node (lf 1433745) (lf 8121098337) (lf 1433745) (lf 1433745)) (node (lf 106115288719513) (lf 10201735192) (lf 106115288719513) (lf 106115288719513)) (lf 14698602707) (lf 66528037642343)) (node (node (lf 84628054252200188107194376) (lf 3162407) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 69823216672799) (lf 12214255668) (lf 69823216672799) (lf 69823216672799)) (lf 53332287332377) (lf 16980484301)) (node (node (lf 14966579355) (lf 3293515) (lf 14966579355) (lf 14966579355)) (node (lf 116561924391109) (lf 128657088397396) (lf 116561924391109) (lf 116561924391109)) (lf 53332555817037) (lf 958515)) (node (node (lf 62125695688745) (lf 3375481) (lf 62125695688745) (lf 62125695688745)) (lf 14027432139) (lf 140202699612319) (lf 8523833451))) (node (node (node (lf 1812111379) (lf 3326211) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 14362484822) (lf 32439015923739) (lf 32439015923739)) (lf 121510599237829) (lf 136904835915977)) (node (node (lf 50031738724379) (lf 3178801) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551833775) (lf 109963377180726) (lf 140200551833775) (lf 140200551833775)) (lf 119311441666201) (lf 69826438291503)) (node (node (lf 123708011454623) (lf 3473751) (lf 123708011454623) (lf 123708011454623)) (node (lf 127008023109831) (lf 131956025983066) (lf 127008023109831) (lf 127008023109831)) (lf 139103322218715) (lf 2007157)) (node (node (lf 11363716799950966136882) (lf 3383707) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 6375989323) (lf 123710025212113) (lf 9372081034554964132026)))) (node (node (node (node (lf 73735) (lf 8523604031) (lf 73735) (lf 73735)) (node (lf 105015777091735) (lf 14630469637) (lf 105015777091735) (lf 105015777091735)) (lf 62127843418185) (lf 16443580613)) (node (node (lf 17044108140563) (lf 3293455) (lf 17044108140563) (lf 17044108140563)) (node (lf 68723570860077) (lf 102264782405656) (lf 68723570860077) (lf 68723570860077)) (lf 103367511432038389123694614) (lf 109412288167125515646877738)) (node (node (lf 10805813403) (lf 3178813) (lf 10805813403) (lf 10805813403)) (node (lf 106115557171377) (lf 136351925076026) (lf 106115557171377) (lf 106115557171377)) (lf 52233044189211) (lf 8855513644349823500462)) (node (node (lf 89464347826477860678582280) (lf 3408231) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 138554572243056) (lf 128107132035269) (lf 128107132035269)) (lf 53332690034767) (lf 8523800631))) (node (node (node (lf 1286289) (lf 8523817073) (lf 1286289) (lf 1286289)) (node (lf 66524279136297) (lf 13422362631) (lf 66524279136297) (lf 66524279136297)) (lf 1728595) (lf 108202919607636519910162470)) (node (node (lf 100066162573463) (lf 3490073) (lf 100066162573463) (lf 100066162573463)) (node (lf 35738356244535) (lf 12885426216) (lf 35738356244535) (lf 35738356244535)) (lf 53332287348821) (lf 68727060930605)) (node (node (lf 4228112411) (lf 3227975) (lf 4228112411) (lf 4228112411)) (node (lf 6644392003) (lf 119860189937736) (lf 6644392003) (lf 6644392003)) (lf 121510733439131) (lf 132507057856721)) (node (node (lf 3154468903) (lf 3408241) (lf 3154468903) (lf 3154468903)) (lf 129206509478091) (lf 123710025195727) (lf 136904835801273))) (node (node (node (lf 1695919) (lf 14167666970339759226944) (lf 1695919) (lf 1695919)) (node (lf 105565532897432) (lf 1187892) (lf 105565532897432) (lf 105565532897432)) (lf 64327135043605) (lf 66527500754985)) (node (node (lf 119307817394327) (lf 3375401) (lf 119307817394327) (lf 119307817394327)) (node (lf 106115691405471) (lf 14227767348) (lf 106115691405471) (lf 106115691405471)) (lf 66526963769417) (lf 69826572574827)) (node (node (lf 8191210140627843104918) (lf 3539279) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56629748359235) (lf 139652204838996) (lf 56629748359235) (lf 56629748359235)) (lf 68725718605909) (lf 974899)) (node (node (lf 132504104607919) (lf 3506553) (lf 132504104607919) (lf 132504104607919)) (lf 14027432133) (lf 9371954918371161129118) (lf 8255266875))) (node (node (node (lf 3422773267) (lf 3482023) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550600218) (lf 15033573472) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8117540287063797563540) (lf 136905372803273)) (node (node (lf 10404224882845128286226) (lf 3391797) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9371810785588483047582) (lf 123157516910646) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 123709622493337) (lf 132507192090831)) (node (node (lf 123708011454617) (lf 3391835) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646665) (lf 126458870415456) (lf 1646665) (lf 1646665)) (lf 121510733455517) (lf 8389566549)) (node (node (lf 11363716799950966136852) (lf 3506559) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 100949364644900102929465414) (lf 123710025113761) (lf 8389500989)))) (node (node (node (node (lf 40134926082057) (lf 140204578693311) (lf 40134926082057) (lf 40134926082057)) (node (lf 12349530262) (lf 16107044869) (lf 12349530262) (lf 12349530262)) (lf 123709085573325) (lf 134156258181316)) (node (node (lf 47830836387863) (lf 3490067) (lf 47830836387863) (lf 47830836387863)) (node (lf 68723839311925) (lf 117657945423896) (lf 68723839311925) (lf 68723839311925)) (lf 122610110881991) (lf 1126030764565946570)) (node (node (lf 10805813397) (lf 3350935) (lf 10805813397) (lf 10805813397)) (node (lf 7121298999747529801888) (lf 116561118134336) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 52232909905995) (lf 1974385)) (node (node (lf 58827831894059) (lf 3539303) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560262138234951729288) (lf 139654889193596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 69825498701911) (lf 113039213253971785714155574))) (node (node (node (lf 253969) (lf 8523751489) (lf 253969) (lf 253969)) (node (lf 66524816023605) (lf 15033171975) (lf 66524816023605) (lf 66524816023605)) (lf 5704933395) (lf 131407277777095)) (node (node (lf 1253401) (lf 3244315) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 14630469672) (lf 35738356211743) (lf 35738356211743)) (lf 53332287348809) (lf 139104396091627)) (node (node (lf 6375858207) (lf 3408201) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 131954818023496) (lf 46734412128323) (lf 46734412128323)) (lf 9224371956933029675210) (lf 1085498367919587504)) (node (node (lf 7449468967) (lf 3391859) (lf 7449468967) (lf 7449468967)) (lf 128656686547147) (lf 140202833862871) (lf 1121530463204868280))) (node (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (node (lf 34638710399019) (lf 12483436602) (lf 34638710399019) (lf 34638710399019)) (lf 102762974708232082422267924) (lf 62129453998121)) (node (node (lf 6789122479188201341064) (lf 3506473) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200686117047) (lf 15435874356) (lf 140200686117047) (lf 140200686117047)) (lf 123709622509781) (lf 62129856897103)) (node (node (lf 35736342732825) (lf 3391829) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687883331) (lf 128657222615126) (lf 56630687883331) (lf 56630687883331)) (lf 68725987057749) (lf 811091)) (node (node (lf 3959857203) (lf 3375485) (lf 3959857203) (lf 3959857203)) (lf 15906480325) (lf 6510338141) (lf 16980599003))) (node (node (node (lf 46730922074131) (lf 3178761) (lf 46730922074131) (lf 46730922074131)) (node (lf 104466222637210) (lf 15704662122) (lf 104466222637210) (lf 104466222637210)) (lf 9003002018649834291348) (lf 61030211084363)) (node (node (lf 120409073885339) (lf 3522869) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356162593) (lf 136351656640566) (lf 35738356162593) (lf 35738356162593)) (lf 136904298930377) (lf 132507192058031)) (node (node (lf 30239724216359) (lf 3195229) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877828) (lf 138553498501216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 139103322218709) (lf 16980582645)) (node (node (lf 31339772698647) (lf 57349) (lf 31339772698647) (lf 31339772698647)) (lf 16040730831) (lf 8302034753247350751392) (lf 139105067180221)))) (node (node (node (node (lf 13422952585) (lf 140204511576254) (lf 13422952585) (lf 13422952585)) (node (lf 35737953558581) (lf 139271) (lf 35737953558581) (lf 35737953558581)) (lf 132506252353743) (lf 61029942616103)) (node (node (lf 47832447049751) (lf 3211543) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115557187741) (lf 128653061865496) (lf 106115557187741) (lf 106115557187741)) (lf 118211661586583) (lf 137454927306954)) (node (node (lf 14832345237) (lf 3457347) (lf 14832345237) (lf 14832345237)) (node (lf 869299194036617376) (lf 126456722931776) (lf 869299194036617376) (lf 869299194036617376)) (lf 104576584825608357357961242) (lf 7584194609)) (node (node (lf 7315234859) (lf 3391851) (lf 7315234859) (lf 7315234859)) (lf 58829174317131) (lf 52232909938719) (lf 8121147449))) (node (node (node (lf 647199) (lf 8389599297) (lf 647199) (lf 647199)) (node (lf 35737953443865) (lf 16643981319) (lf 35737953443865) (lf 35737953443865)) (lf 6107586627) (lf 15571148998)) (node (node (lf 84626873552489231146975240) (lf 3178785) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 69823216705591) (lf 16107044904) (lf 69823216705591) (lf 69823216705591)) (lf 48934106505241) (lf 139104127639757)) (node (node (lf 12819112095) (lf 3539273) (lf 12819112095) (lf 12819112095)) (node (lf 117111747322053) (lf 117661971955796) (lf 117111747322053) (lf 117111747322053)) (lf 9224362949183415074970) (lf 974965)) (node (node (lf 16040468655) (lf 3539315) (lf 16040468655) (lf 16040468655)) (lf 7315497035) (lf 122610245099727) (lf 8523849851))) (node (node (node (lf 1319057) (lf 3252619) (lf 1319057) (lf 1319057)) (node (lf 33539064422427) (lf 13422960712) (lf 33539064422427) (lf 33539064422427)) (lf 119311307530437) (lf 16712016103)) (node (node (lf 7969822190145161576584) (lf 3260715) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911309471) (lf 16912449588) (lf 105015911309471) (lf 105015911309471)) (lf 123709622509769) (lf 61030076833839)) (node (node (lf 87046201075363972919820304) (lf 3539285) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821735768159698950) (lf 139652339056726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 105181121531399715726917660) (lf 2056437)) (node (node (lf 3959840787) (lf 3473789) (lf 3959840787) (lf 3959840787)) (lf 5436465227) (lf 6510321697) (lf 17114816699))) (node (node (node (lf 46732801155093) (lf 3244301) (lf 46732801155093) (lf 46732801155093)) (node (lf 137451571470490) (lf 16644186232) (lf 137451571470490) (lf 137451571470490)) (lf 52232641470487) (lf 59930564976683)) (node (node (lf 981886983952629915) (lf 3473719) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362477601) (lf 109963645616186) (lf 4362477601) (lf 4362477601)) (lf 9150593986187843240136) (lf 131407411994831)) (node (node (lf 10846928735012546469894) (lf 3342687) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 99135754527527676485877768) (lf 136354877866086) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 139103053717709) (lf 16980549845)) (node (node (lf 34638307581975) (lf 327685) (lf 34638307581975) (lf 34638307581975)) (lf 14966972615) (lf 1013430876934635680) (lf 1139548161054703804))))))
set_option maxRecDepth 524288 in
private def p2307655 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x19143c38655142e18ec31f86cb0de60d2450e8485189320444b289cb13d5309e00580090322309c4684c1f942602ec05c808d001602641018a0d1852191461c8a19183a282432b8a170ef218ec36586f3143a311c4f28875183d311e40885db0f6213845084c398c8a19645048c3386ca18fa614ca0d142627e40068009000627dc0c888d511ae21bc43889cd127a30a450483e106fa010c1af888b1857270c4974c2986ca307461a8a191416237e3b587a8830704b40d78c1704d2097c13380bb017200a401389f9001a002c004800113ee060c46f80f1185230cc506843918721e4461d887512c226d462080431112216c46d819b0c021d743b38c2b143228040f2877311de282c4358937188a28241aa837c988b13c4621c66d0f6131063c884390b360d642424c3b8016307e4768c1e987310e40d7802913f2002c4fb8a1303022324465885b10be236c445819b00860e8c2cd8c39143228040f288ed11de23d443a886b10e225844ce893712ba30ec006800b0cce30fc39f874b08ae282c3bc83430c76185c36586a10d0d30fe2428c3d869218fa61cc787185530ce0d7808d005227e4005800113ee11e4052889f1142228c42d885f10c6236c44588cd0336010c0c083a30c021b7461c8a191402079447688ef11ea21d4435887112da263449b895d186630ee1f08a089867003400584e518760d24315873f0e9a115c50587790686110c619846d0a86147261dc00d001630d42538a0b085e1dcc22b4c398f0a30aa614c12d035e305c133825f030602ec05c8099040605ec6148a19185730ac5004c378866115a61ac44309b2129a619c4430b16163c25284d7142130c6330863e985f1bcc39d4c2d89be16dc2fe4c2b8016079460d8bf397e623ba614ca0d1426305c12f826713f200340058009000627dc60e8a091856010c445885f125e0d7c614837c9857002c1f08c29926e309e43588ef183f079450043e1801a00241f048df830606bc01489f913ee22d445c885b10c6222444f88c911be010c0cd8c1f140130960ad81cb1422285c2708c238cc61ec2610c8e7117e00a401389f905fe057c42381cc983f02ec05c800d001600240f288ed11de21d4435898d126e272460c8099040605ec5068a131836286460e8a0907c30df41f08380983b0d94333863e98371db43d44ba586ca199c2728ba4983300044fb80a503021e441ac86010dba18aa60bc029004e00040778199117226ac46f4c1583ae0a340f34c1383aa08840bd81eb0c6230464768c0f93ce2632606c1210b0a0f2c1ec869c980713ec3da4c018f9a10cc3ae4bff879630025fec44309b612925e9c325077a0e9c19d8bcb9282274c4914821880220825ddc709080201425dbc9e7133920860e08050875b1ef45e58b710f9a2d845fe83ad10422edc5e58b710f9a2d8441080f70f822ddc3de8bfd075a1d845dd880490431ef413f83ad97a62ffc5fe8bcb16e21f1c5bc87c116ee1f345b087bd14de0a8c01a88210a7a0eb45fc882490432f2c5b88bd317fe1f1c5bc87bd04ea20825e9cbcb16e21f345b08bd301ee29bc5fe87c116ee1ef46014bd397962dc43e38b7914de1ef43e68b6117a62f62605c6cd16dd2ffe5e58b710f8e2de45378bff0f822ddc3de8bfd103209e41518c03806a300c604c6c70ff9301e0c58c05931a279c4674c0397962dc43e0877d16ed2ffe5fe8bcb16e21f1c5bc87c116ee1f345b087bd14de2ffc5fc83fd0a6e14f43b08275100130061e687fc97ff2f2c5b887c716f21ef440f4bfd97962dc43e08b770f9a2d845378bfb8ae215cc01a4bf985ca0b8c0284bf78efa1d925fac6f910352fce4ed89c897e3027c04e8be697df2a6c03f8ad497db08143168beb91fe2fa64d9899297cf05f45f2cbab000d2f8e03981ea97c302641034bdf843a2f760bd820497b7122422a8bcd979a25825ecc5c70b8a01425e8c86b12ae11525e6c87512a92f2e5e587bd04fe1ef45378bcd16f22f445e4869f0d322f2c5e78b770f862d841d9805117a70b8c1404bd1979a2de45e587bd05ca0a025e7c2a30d7d2f365e587bd14de1efc5bb8bcf04fe1efc5bb82a317992f3e34e86bf054609fa5e5c7bd14de2f440898bcf01f22ed45e48b790f7e2f345bb86bf17952ed634c8bb50d3d2f3e5e78bd18f7a29bc5ec80f901ee09e45e886990d3e1afc1d98b7700a21efc5e94bd98f7a2d843e18b7704f22f445ebc6bb0d312f5627384a697a70b8c5bc4bd1828a29bc0e080510e060ff45bc8bcb0f7e1f245bb8b6101ee1afa5e7cb610f922de43de8275022603f40a3881e979b29bc3e48b61076200d25e5c7bd0d392f26382870300a12f1e4ea88c0978b222443ec02d10b621f25e1c6cd0c59215642a80069783001c016885513a621ea5dfc9d310a92ef64f388f8977729bc5dcc6c700692ede3e38b7901ee03e45378bb700a2171429b83ad00692ede3e38b7905c609e25dac3cd00691afe35f803497670ecc2e2853697631db40f34baf86ca128a5d6c7910c552eae021885913aa22225d4c88900852e9e43689dc974b0e641cb83cf0859165605584a6881b0d642ca840d07dd2e8e56b864715b52e8611b8ae4973f2e7c5a984cf16592e7e25c84bd16612e765cd8ae5046e2b1a5cdc22504562b2a5cccb9917362cfc25c8b42973713142598b5297332d2c5ad84af16e9) (ReplayFast.packedGroup 6 0x28720c1c009031a1ea40c188d4994b27ec006800b0012233c4aa818d0c8a19543278659142e284c5048365186a18e450586f70dea1dac22b843300a210bc5078ca38b8612aa650c15b1422322c64fc5b7193b20fc4248a1b142e326e3e98c94991b19345048647191a285a020c04113fd325e2228c9699330df45044c978ac614ea47bc87311ed3256379881a9927172c648c6fb00a1323e360873c991b05440ad8a1109be109c2fe85b7191720cc50e4c8993b623bc0f54c8790e22572642ca0b1907136c3da4c818692129a63fc1eb18fb257463dc98911e931e649b8c7793b6255a63ac44309ae12942db85ad143a1f245074c738ed6282c22184d718e31294637c4a718db16d41b54c6b8fa61ffa634c4df0ece1dac3b48a0b1436110c633c3430aee11b262ec9e713c930ee60789c6982f170425543ab86a618aa134c93b030726cc4e64041817602e4096808d001a002c0c182690c8a010404c8a031876286450083ab182e1d043a9875503d623d4438895d08ae282c3bd8621140e056c62c8a10982f0f74500815101c6009c4fc800b000227dc60b8a0501de22d410b821b10b6092415682e11112281c50e804302b606dc5088c5d13ca21d447681e505060a5c50d8c658fb209fa62ec78d1022162c2ce8837105a283c50b8a1b0ace107c2fd4c179402305c0eb88ed10ea24143108a07050a311c13543ab9402003400583ab128a281c502815b050a305c0eb8a1111da23d443a8871120a2574623826b0e821d4c3e284571436282c62dc77718b313b43d84c47855a086a61dca030c8a27ec32a864f0cb2285c5098a090c7e18ec1b186f30dee014450e821b05aa20cc50348cd89d617fa0c0c9f913ee010c0c0888b1197270c465404184d219140c180b9025a009c4fc800113ee283417d8a190406280c052889f1142228c500885b10be218c45a888b119a03bc07881d718c61f444768875120a010402181b504d60a341428a1b140e30e63bb8c2184921eca020c2fb143219144fb80410302194450487791899080e17d8a190c8a02e400581fd040607fc0bd8a13183a282432b8a170ef218ec36586eb0de6285450e87c7188e279443a88ed18331ec426d835f9402282c17ec77303d50bee3278c39142509a60c180bb017204b4046800b00120d7c04c8a0304d2286450082fb0322234443588ef042e092450381ef85fa07960f2874703dd305e500800b03ae079414288c9940e1886124821685f7280c01389f9000227dc0d488c90e9218840c082fb0086222442d88b5129303bc3e880f09193280c62d81a91402009c005800113ee252439f874f0f2207ac0c088ed119221d442d8905116a03bc610826a9293280c62d81a91402009c4fc800113ee18840c082fb0086222442d88b501de075c6108c3b04d6231e43a890485f728041ee83ab140e0bec4a28a0503ae231c61d87510ea621d44b0898d183d2516206821a918f0f741d58a0705f60bdc50081d71876279c62c4621804e0004464885b116a03bc07887d118b90eae4fd824904320b54169805084d30d7c05d80b900121e1c1d58268881b27ec16f82dd00a10eae0d4835f013202ec05c812d13f227dc60b812d0c420bfc3c383ab10ea271c13343ab835204b40158029004e27e40018001129225844c68c4101e222cc45a88b910ae216c43188bf11ce227c464894502be073460c86d707561032310c1a913ee060431088c68c831bcc320447f85ae086a1afc183017602e4096808d004e002400089f7141a11fc50180a5113a227c451885710b6218c45a88cd126203bc07887d106be28645008c6311de21ac4688c5d0321318e0eb800b03d607943b38773050a282c5038c6189b6317e12487b498bb28040eb8c21187621d462c8c5b855a0bdc10c8249140d30860e18151184131660e18151120a09ac610c28305f6281c124832086bf2834006800b0012000c4fb8c210e7e1d343c28a13030201040d4835f0322234446b886b10e2255c49e845706fa315e5058a0918a70d9461a4c218012314c0bc8c2104d3064413488d498ab0d0c1cd4c53941a0034004800313ee284c0c0825f008206a4504835f032231461be892f8c3a235a23fca0d017602e409681fd02f605dc509847f143230744978a08989f23bc614c1eb140124be5068a1313f200340058009000627dc62780431116217c497835f06fa24dc43588ef1851313e1f0893710d623bc0058c29940207ac3b387731416136c613c65f0f6111fe046812d017202ec0bb820302f630a45098a0d04be282423f89f913ee305e02188870c43215c610461d90e224f223fc203017602e41f0893b04d321bc4e6826798362802131c6bb0faa1ffa12fc3651861060e05d80b9025a002c0d78c1704ce097c134818304c6309c322861d0ca2193c3118621141228643bc8a0103ca23b443a8961136a31345068c5108fe1d743b98c4e98a312142188c4f941613c43d84c4d89ca1ec2613c12d182e097c13380b9184d312e16b8a1c983f0d6424283ed0c55098e0c1812d035e305c134825f04ce098c05d80b9004e27e4006800b000227dc5098c1f1406060446488cb119a216c42f8863116a222c45180f1008602942cd8439184e19146258a191402079447688f510ea21c44b0895d187e1cfc22b8a0b0ef61ecc3d8824909da281c0ad8a109897)) (q (ReplayFast.packedGroup 6 0x1ff2673c003011a0264672c21b1405338e3ec827a831306244ff4ce18862115a0c4c8ef10d6234400482ff0311337e22b8a0a99bb286c3b88a0099b723cc0c68cd390de2352657c75d11da279c4da4c858fbe2812132cc151401000e0a880e3011a283400187bd190a0ab41328a0519b6281c6578a1d0f7e334a66dc2f9190b000c3de8a0d008202ec05c815101c602344fd8c851422056c5038cdb19ba28743e587c90f8e28145078a15059e0b3422380510b7e0ecc2a04cdd8f7a27ec16882d905b6281402887cf0b9228545e4881a99b71ef46578a1d0f961efc66d4caf8f7a32bc50787d10f86336e5028cd3943632ce150827c990b1d543a987490e82283409680e3011a009c006800b000227dc6538a1d18963214505845712aa21d447c820514060294170889f140a216c3e888b501e1329e3de87bf0f92286c50784470ace16b429d4c858f7a060e2db881e80072834046800303061d9c6698a19194e281c66c8a1d1966281415f8a03049228043b98c8499671d9c4fd8a010ee21dcc50d8a0b0fb20a846594cd98ece28043b98a0b17fa136c22185c90f62129c336865f06d5334e6548182999327ec3e98cb390022e962bf85810069060e00182ad141a02340c18ca7140e2e945018c4d849208525d2c2ad008202ec05c812d01c602dc04689fb0052009c4fc800b001200044fb81fb189a284c6598a1d057e0b1407788b3116a280442b885b03d622fc473888911de057c021886b0baa0f7446889ff003a06240c681cd0e2e195c5d28a08996f0034005877b0eee282c50d855708b532ce0a8800b001232bc50789ff140207ac47788f510d621c4468895d031a30dc65b4c4d855a038c014802713f2002c0048001189a287415f82c501de22cc42b88bf11ce057c4ff8a0103d623bc43588d1031220d40e64c4d82a2002c0048caf141e27fc50081eb11de23d4435887111a225740c68c3719923132653ca0d02a202344fd815b1422098450e8cb3071109860968027000227dc15982b901de029445a89d5113d060e00182ad141a010405d80b902a204b4071808d004e27e4005800113ee28646698a1305f2060c052889d113e280442b885b117e22d40af80ef04c207ac47a887112ba3364653418394320ab40a880e3011a27ec3c489ff0306191432a8659142e28241b286390dee1bd43798051143a053c2dc8831142133666578a0f186e282c6258a11107a211c50d8a1719af1f4c66ac6f31039334e50c8041017602e44ff8cc78f0a193c0c14cb98afe1ff2657c9fb088e17043ee853b0a8212ac0a7882507960fe45e483b6984b276c4ec471983ca2802001ca0d008202e40968027000227dc0018a190e321cfc3a387671972284c4ff8cc7040a280c052889f10b622d40778c25140e09245008773195d30960048c2503122344667ca0110d623bc6314cc791f221d4467876713fe00240c686450f62280426d87731415330e27087b099731c643b387470e861cfc0018a19141a010405c812d011a009c00089f70c3232e450180a51986227c4508a1d10b6217c45a888b01de03c44ff8ccf1422056c2c88a070492331c50086e518c633464088c5d11d9333e3b3800909c2280463188ef10d623443d886450319332e6318a00998f27e44fb80430dce20444f5886d132218b432287b29973002410288f910ea233c4ff8c4d03191c6650680031432010405d80b9025a0234013800b001200044fb8cb91406029444e889f10ae216c45f88e7116a03bc07887190e9e331c50989ff1996281c1248a0103d623bc47a886b10e223444ae818d186e19145058ccd8ef6136c3db4cc78c321e2c6618a1c8e3300a401389f9001600244ff8cc71426332c503815f197e28742c88a0103ae07ac47688ef10ea21ac4f288d1102206240c68719035a0732665c00b001228040eb81eb11de23d4435887111a225740c48c37184a33263bd8a0a998f27fc01489f90016002430c8cc3143a331c508815b0b2228040eb81eb11da23bc43a886b13ca234440881890daa1b9c0e64cc7801600242708a0103ae07ac47788f510d621c4468895d031a30dc3228a0b198b1dec3d84cc382a20e24508815b1983281c65fc249197b0b5c10a438989c216dc2fe84a509521d841f987b107120daa61bc00d001630da65dc1d703d532e6006800b001232c43a6874f13fe28040f588ef11ea21ac43888d112ba063422b8cb78c8a282c65ac77b09b61ec2659c4e10b6e17f425284a90bf20fcc3b0836507a21ec4331842a996332845004caf9416136c656c65f0f6d32ae22184a6989b19143288c4d1411328600581d503d6081462bcbbd11d924c63eb853a90c721ac4c74003941a010405d80b9025a023400089f71942029445188631262000c5098c5719531db45004c738b16129262bc00b13fe31cc3a68a0118ae1d3c0f54c57801a002c00488ef11ea21ac43888d112ba063422b865918ad329650b8a0909be109c2fe4c7385f6060a625c44309ae0d6e2db84a48433312c10c4003941a0034004800313ee18643c289ff194a193c43a818d0306263446b87430ed618b4318887114160d241f5893d186a0d6c63983810bc22842650c9ff0f12009c4fc8001194a21d447c82050e8e076c07788b310ae22fc0c186450caa193c32c8a1714262824650836502be18e43798ca79062) (q (ReplayFast.packedGroup 6 0x7ac0f2877104b222ce0148027000203bc4598857121e0a72694c4ad1a4f348c692c7790f61348e0048cf099cb1dec62147a193b623ba17dc003011a002c00481f90f4207dc0fe8ce3018e229c45488ad115e21d4435886f10e2279447789571276273c17d8a1d19ca2864684cca91a0f002c6144ce5801a00246728a091832191467f837d14220d242db84e10951306667e800b183133fe00680090c8a33fc1c085d78822285a17dc5d7143232a43d482fb13fd337622b8c37085e283c30fc5ad0949175e006800b00123394504835f09c2136c5088a0b106a114c50b85dd0bae33fc1c083791022187c1a486cb19b90d7e0058cf706bd33f600587671851338e67e8a19099a13545058ce3141133f62568d0919ef1dec3d889ff02f6197c50941f9811a002c004873f0e9e1e4c0fc878f14262874658840d818e10344544cb1895a33f425684431896129c50883651a0d1e8600187a119e6002c00480c7114e21d447c8cf68f4302f42568d0d14321e846584d218aea15e401a4d0d801234343d88645140227fc0ea818d040a347e5de88ce99c730d41b28ce29a3b273c680c989115d33ce11689fe8173280c50680e3011a02e46808cf3055a09841578a1d140a346e3ef82809a33110c688c77b0ec933ce2568a03141a33cc3c9878f142628740208cfd9416131c2658a11141216dc6884cf3895a08a44fd8cf319fa287422d80411432282c68684c709961ec45088a090cce16dc1c484a5095204fc3b18821103534363b38cb099e712b467e8a1d0082282c2638a110b6e33ca020c45b143212b43bd8c4b0f6228442688a090cde010267ec22905e6345450c8cfd1a1934562568d151416132c504882d106e286c50b87771a2f19bc3d84d158ef62ff422187b1094e0ffc689c837142e19bc331836a9a230d942544d0f8db618d2686ca1b0ed232c2685c5751a0b0cfc2364d01941a02e4501808d191628646808a1b1a0a3262684ca0b099633ea683c4d1141134066808a1d1a0b339450484d109960992645c45b1915340e4e988b29a0312b41798cfd14321ddc3d88cff106e285a67fc66319c533f625680b713f6133426984d51416284450484430efe15dc2368471088630d425283830b7217fc08b817099f72824672cc1d19c7284c0bd89fe98cf1dfc6334719868611b222dc4cd09a609965058c4b142102e65018229000602340058009018e229c45488ad10ea21ac43788f911de255c49d80b904ca1c6450d883f1432116c64cc82d1439116e156800b08b6081439f8c2888b727ec006800b0e8e1d6c0ed845a8e330ab450180e30e3228743c78cf68e33003400580090e321cfc3a687930f12115c5098a1914161ddc26d8443094e1ec41a483650c8a326238cc2ad13f6003400582050e321d1c3ad81db1432116e22b8a0514162fe42e48bfc84cb023422d8a1b107e20b44228a19143a28442db84e104ca32ce3b084a488b7038c65988a910d6255c006800b0fa61c6450c877704ca138426d8a111416114c2a18545141e111c2e0853a88a7114c3a2845a8e331f4c006800b109628442db8ca91896282c61b845708b6283c21785430a7502e6453887511f2338c05c8a1b115221ac477800b19ca1c6267cc7df04f502e605c8a1d0f1e0ae467bc20519eb07545004ce3811a338c50d883f105a211450c8a1d142216dc2708cf3903e339e3b184a499cb0a5c5004ce3817232ce50e883314321ddc13284e110722842627c9d511690996456886f11aa1ec44ff81898c8a00240bd81911426072c3318a16817327ec3e9881d103e16dc2e585c91422014437d8041909a285a001c12d01c6023405c80bb0082000c04c8a030312281c1328c4d989a0b5c1658a1d0f962812626c7bd189a286c3e28281140931363de89fb196628143e587cf0fa2287450a8a0f103a207c3828bd89293009c000894884cb281c50182651422313416b82cb143a28144188a19189e20ac50d4c4f8492003400580090eee1ecc3da86451402075c62781eb0ee6282c2788669141227fc50b8411031a24bc1c04c4f8c8a0024477886b11a233ba626ca07140631345088a07189e20f450d4c4f9952038c5008c4f03ae28141508ce2989f1e1c4fd800b03d623b443a89b51062211c50e8a170fa6207440f86ed0de61bec5ec8a151426283c30084390eb909965038a03004e27e400085d502be22fc42b88b301de03c421c8ce505ae28742ce8ce7143209246278a1b04ca1d9c3b787b509da282a132ccf304c9313e124800b0eee1ed450084ed03ae282c3b98c4e99cf32a416b8a1d0f1a0ab46734c4d989a2862675c8271439339e0058a0103ae07ac47688ef10ea21ac4b089b513ca2724242875d10221ea41a4861b0d96191466ec6391425313e67981ea881b21ac627418982b6284417980030132280c0a88ce7031232a450c8cdd0ece27ec5008773141613b42bb87b10bf217fc336866907ea10ac20680330d8e0a9c403418982b628440018041017602e4071800b19d628640c48a1b140233cc14b81e499e7002447788f510d621c4468895d19da282c3bd84ed0f6233c63228cef831a27fa676c00d001633820c4c00b031228040f581e503ae0a0c6328a0499d7339c0ad8a110006026450189fb1066287417382e900a233ac41f8a1a99d716ec3e98bf51092285a674c46d0ec6) (ReplayFast.packedGroup 6 0x234e006800b0012031c454886b12ae114c2a185570a8a286c50787d718022002310c00d001600240ad80c7107222a44568a1d10d621bc4ab893b08a615142ee8a0f06f2111c2e0885e86bf283405c808d0016234c50386211402280c0ea85df143a0d7c0ff894514161dcc0f588ef10d623446934945801a0024221877b19ca129c3d88a09069219144ff8c510319177e500862114060754006800b0bbe282c3b981eb11ea21c44ae8c3708ae283c21785c10949177e500862114060754020886f11e63364683435f9402188450181d5001a002c004878f1a1a33dc1af8a0b11de23d43b9886b10e222a44ae80c704ba114c2ef8a1091a7023405c8a0d11a6282c006800b0012251450e83891422056c0638845109a22a44568a1b142e21ac437877712ae24ec3d884530c8a19bc2ee838114110e264fd85b7094a12a43b087630f62207c40d88210c6e04fc1c44945905a20dc50d8a170eee0bea487c773140123664ae829710e223d40f248d3801600242218bfd094e0ffc020886f115a031c0ad8a111896234c50e40418ef61ec43228443094e0d24006800912760df402048d38ef6344c3d848b58fca1d9242fc34909550976006800b19b902e642f80b883f3111c3b240b9941a02e450c81f904ba281a22dc6c300691036335873a84bb023422d8a1d09a6284426a8a09099a282c256825c84cf02f44e8425d888627ec4178827142e286c213877f0aee17fc236816d067e00d20fcc0b9143202346458a0c817b063405dc87311b102e650680bd017612b4046800b0172281c5008621140607e40ea825d03fe34a446788d110ea21ac4c688ef19fa30640f28d0705061d0c3b887731436282c221865f0cd233242538a13142e28741a486d50c690976256808d017a02ec0fc8ce31a1902e6506808d0172345450e40b9817228442568cb10b6e32cc12e42619396234a12ec0b9142212b46218a090996282c2218c6f17f902e625684d1098e02e2100c945140901066218a088007000c020825d0132280c13380e3189a281c100826084cf217c12ec25d025a01044a488b510b6227c4fb8001014a000c67982618eaa1d04005800908190976506804101c6023412e8a1909a6116c5088ca71439097605e812d0082252445a885b113e27dc00080a5141a1d540468a0104ba07fc4878041011a04b44a488b510b6283444f89f70002029405e8a0104ba1d543a0800b03d623bc43588d103fe348c15688ed10ea26341338a13095a1ef43a8874904c2287440e87b10d961d84640863484bb1d043a48ca104ba33ea133c25d141212b46588365143a129c3e48447141d097626884cb142231d45054041800604b402080991406217c12e8267143133ae1a1861684cf246413348b38d861cf2133c26701c6002c00480c7115221ac4778a01186a219450282831166333c6754d318d821ffa697c6c50069099e3c3800b0012090c06388af10e2273c4198a1d04ce27fc322864f0caa284c50b8d2d8de618ea5d3cba711e134ae5d3895884bb023400180410132280c42f825d1a13280467cc23913fd33066768a0a99271dec27888a58cda1eda12eca0110ca097450e88a519810976004800b018e280443288a910d623bc6498a07049233c4502825d19fa07ac3d987b50ee6282c2768669142220d450b4cf185960852452c0e30506333c4528a04999f0b8467c4c9381c620b450d8c93140a2804142886499273194600c2831801217e25684c1097e12d450c80b9941233945054041800604b4013800113ee02e40f880a5113e216c45a80ef0082217c48c8c929977100439d4c938016002406388a910d623bc61a8a0098d31724631c707103530d6005876d197530064328a00938b0d9431c4919848a27fa452c2851401217e0208001004e04b44fb80b903e2029444f885b116a03bc450885f1116283404689fb13f212b405e84cd09a6135422d8a0b1422282450e8443186a0d9425283ff142616e402881a500861b9462384ad099a282c22184a509aa28242698a110b16116c50e878318d2002c40889e510ea23b465d8a0090cb002c00480c703ca1e5e3d088a88083023405c8c470081069e40e8c93103d010650c8027025a00044fb80b903e2029444f885b116a03bc5068003011a01040d3871f843a085a100c2351401069e0058009018e333c45440419432009c096800113ee02e40f880a5113e216c45a80f101de229443289c51142217c44588db0006023405e8621095a286450681f1005227e44fb8a071402318c0eb828511da23bc43a886b120a26744da89e5123209ac18081a70086066c1d180410e9608043cb86dd0d0e1c7c50b87a38ef20bee33487b0840320b441b878b1436285c50981fb8eee308a020c1f5143a32c4509860103f6010450541fb8ee630020fac5a10dc2204205cca0d000604b4046800b0012280c05c82fb03ea07fc10081fb19e228643d180c7115221ac4778d089923222450885b71952312c40f8a0b0fba30dc507488993f620f44238a1b142e1f4c40f881d0b96172464847a3804e27e400089f7099a134c26a845b141628445048a1d058a0afc07788b510b622240218c69001630d41a4836514261b9450081eb11da21d44c687a30c6533c60058009121e031c45488ad10d621bc47788d519e23062487c00b140234a4468886b11de)))) (q (q (ReplayFast.packedGroup 6 0x2c125824d1406281c4ff81d503d623bc47a886b10e223444ae80410ef21ec42ebc4ad09ea330220bc6ed10350de600189fd09d20de41c4c7790f690de600189fd09d22804046800b049609345018a0713fe07540f588ef10d6234402087b10eee286c14e8a110712326214ec777108a286a020c0090c8a0102101c08d042d080633485d683df05ec328818c8313272c4b24181979a121205cc9e712c101060c4818c8057072c0c840038082286448c81810132280c0208a19017202344fd800b00061d043aa87bd0056287450081eb11ea21c44ae8ced141607bc5038c4d05ae207c40e814708062f2450a87cf040107be424883f1096285c50d8865142100ae4198203140d009e44689ab1229000e0c080990082286404b80b9000602340f780271406281c23f8a1c804f32a40134029882e0f6a013c029004e27e40058009105e20c44138a17140200ac5058ced12ae25744358871115223d406381e5186a057c14e88c113aa2442015ca1b142200ac01389f90016002422588650fae1f645078a050872167461a88ed11de21d4435896d1152147c063856102be2f1c4bb41ef8082286465481810082286405c800b00120de450e883f1092212c50d8a1714221f4c5008865141633b44ab895d10d621c445488f503de031a432c77f0aee1b043fe485b86aa18aa1bcc041106628621afc4450ec9080e3de87cb0f7e1f243e3882f1062281450d8a0f142a285c50882a10d6e159c4014181941a010450c80b9011a280411e820314060604503835f143a0b5c648888912ba284443885b711ea207c61a8c8486bf023405c804114322834500820314060604503823d004e27e40058009000227dc1af886b1152031c093883111910d7e4778c35140a0996165821a830308f43b6800b001220cc50e82651122031c4258151142216dc0c08869193a284a132c00d001600243a6874f03d623bc47a886b10e222a44ae80c708ae056c13242038082286411e876d0172002c004878903aa07ac47688ef11ea21d4435887111f222a449b89c912ba031c60d80b9008228643c48095011a234c1af8a1d19220ab4102820313fd0d7e0a8802b004e27e4006800b104e20c450d8a1102be230442d897710ca284c1bc835f14150de600680090886135c2bb8c53094e17fc1bc8a0890cb21944ff48d382b620cc5088c8d143a327c50948c9814a057c437c89d13a622fa434c7850f5221243268ca48303312c50585b7001a002c00489c9139a21ac4378957127621a40c048af86ca0e62448c8a9115e21ac4388957139e1ea44258a110302327c26f8a130c9a2822434c4df08ae114c504842f0a8612ac2fd83798692101c1bc486582f6331a1afc453186e157a12ec97f0433010c43488908303312c12e8a0a808302e404680410132025c1af8a0119f2280c50087550e82002c00481eb030223bc47a886b10e222a44ae80c719da282c2768a1102b6281c1248cf1140a1f2c10c435f9a120d7a3d6c28d04d918864c689e712690d7e02080991406025c05c8003011a0604464800b06be056c50884ed141628043b98ced12ba21c447a81e505060a5c1428a1b140a1ddc3ec89fb18ca1ffc40081150c3f0f6401a435f801a002c00480c7114e22a443a886b12da255c500886506be0a0c1428a1b140a1ddc3ec88010a86114c50584ed0ada284450781c58872163428f4181940628040c081c5140e092467887b5140a1d9c3bd81d7141633f463e8cec838b2804005815b142207143b3877b0eee282c50d88d919d90f864af88f703c907160a88a01001a002c00487b11886191450489ff038a064446888d710d621c44778957127a07941c08297080e286c2ff85430aee114c50541c5839619a450b4181940628040058009018e22a443588ef0302281c1248cf10f6a28140eb8cfc8303002400580c7115a21bc49d88d5140200341af8a1b0eee1ec46218645141227fc1f0837d031a06440e2835503010d7e14b8864808302e40468a0d06be34240208a1109c20e2450e87c9141e177e223861e80831d543a98741001a002c02084db1416115c4ae887111ea30a2020c7550ea61d0400580090c42031c0ad8a070bbe341c50e88f311ea1efc4378871143601044ae8777128a282a310c00d001622a4456886b10de255c0208cde86bf02341af821d042e33cc501435f941a02e4001808d06be138426d84e51422282c5048621055a1eb44a488d3140d1eb600587670f5a32dc500821512ba280c43881d511ea07aa4a4c94512ae2574435887111ea3004501824919e2332c502494593f6003400584530a86155c2a28a1b141e1f5c40087fd054a2ee2469c00d001600240ad80c7115221ac50088ef12ae1dcc0f5875b08ad18862728a0909b6282c2708a11001600243108a0711a628744a287670eee1eb465b8a011436255c4ae886b10e222a447a80c719fa25240f249458c42281c006800b128a114c4ab895d10d621c447a8c01197e280a600cc0119ea3062600c93711a200243228cff19dd234e2708a1109b6282c2728a090c42281c006800b001220ac50d877711a625142f0845312ae25744358871126e23d41c086450f6630641248cf51405252660a815105060754502831b0596280a4a2c00b0a86155c2a28a1b141e1f5c40082830542280450281e503ae23c4136886d1211) (ReplayFast.packedGroup 6 0x3306030805f043a08c46604ccb9ada356a5edcbdb14ce298c2c5854300be01740178d75199535de218866d0cbe297c53984b106aa06060c08d5a9aeb293c3b98431096a01fc6ad895510ea25843bc87b11aea12143c88d769aeb35d46bbc65f14e535d61aa8d738cda297a6b4c7951ad135960e5818e9997291c04580d897b702345318a670862162c2a1806300be017452787731aca29fc3c384b309122f6c4b0807300fe21d45238955138e0384228821d0666306c322839b1995359602280b100be01740178d65049635c604580e09acb011405a4bdb88621dac3c38bda8a4f012402285271aca174a6b7c0b9138d35b603f8a4e9ad71dcc6714d69813212226b3c9550f2a026443a89610911337666e81e89acb149c018802f0b0616dc2244d638fb61a626b0c5430bf5357e2d885fa9abb10c42284cdd817223b24b2c43100c601744f289eb10ea21b44aa896519b9356e21884549ab3216c5394d578fae159c4004d558ba617ea48dc7d30ff921ce439891a9aa71b6c3154d2b9a561fca6a8c7df1039353e04c8a469a9b02646a5c1db040d35261aa86309a8f0ab415f831d0542295a6a2c6db0c59350e21d88549a830abc1034d3f8fae174a69ec543066611d269dc17b0c6134e633187b29a6f031469ac8f913ce229a699c84314f534c651089fb00a601dc03e8bc09a531f3c0ed875c9a4f1f6413c437389160dcc061485993aa21625e2cbc50085348e04c82089a2b07541034d1380c2017c11b82251982296a686c07b03d1338603f8ce09a131e143d44cff846e075c1428bb0985f018c0308c2e90af1df442b487b90f600b267ec58b0bf5215e42b8a6f19f72a0c67cc77919ef20f453f4cf585a20c72679c65d14e533b611d8a4a99cb12b427284fd14ce291c671c431198f01fc22a485790ae1de453f485790ae331c53384df1997332c52f4cc78f02298c5418431198e332266ec48508ae0d241998394998f215c3c08a630c8a3394031805f0bf62a0c25680610b6229ac2a78cdd148e13e452f86530c9a29ec6178a7290af331c3c08a6290ab215c42a4cc799ca018c02f85fb14ee2a0c663854f14d616c4664c827150d331e2c58767095a331c53385b70b5a138c5438a6b148e1e0c2198ce2998f1f04256806300c210c43c38ced148e13e452f8cc9149e1a843518cc714f6271c39e88750cba25845398cef86aa1212676c78708621d9c6714ce595061d9c2568031005e150c2348a630b1217943bc8a7f0c12297c26f84f914ce291c218878719ba338e6718a4e998333045294ce3998e01fc66cccd9139d337653b8a830f821d9c03180610c8a293c66e8cdf8d421a8c39e8a7a99bb1eac03f89e119b3321c22a46098c12332e32c8a4a8c1329dc3e0860919931d9c256877914fe293c3d589d913ba21ac43689c912b2331c3a6878708aa299c03f84e3148d331e030805f1836087411b8225104e296c5298a8719830b5c18f47ab80c2017c41f8a5b0fe6209c141828d150e0c741688a568c1329dc03180610d421a8c53d873d0ece1d7c2568a7700c6018402480470f5629fc32e860914e6293c39c8a4b0f0a180436587150476207c60d89c7139221d4435898d11de18b4315817b06aa294c53382d705c2138c52d8a57148e0a1c0eb8c9f80fe07a2296c765193e14b43fe4cb9832a147c28e80e701da0e941d08bc097ab1d8c0558bd49283274c4a04cb7888a14ea659c77f196625243628cb899671dfc40087ff0b0234ba459c425116532c61e983cf0c2d32ae22384430b0d32a637b863a994f00d4604c57b181132960b6857d0bf132862be8034993f2ffc1da4c9d9036207c16d882091930d9c4644c9987aa0d1a648cc91166213845964c9189ca13dc5a94c8d8dee1cea645c05f00c6299c53784e10bf925164a28abf1562014432487071575251664586570ca225145be4c8b966e01443258707166532163798a7298a330d43638c5098eb29ec637c835150d319661a86c518a32fec01a8c4d854a200261acbfb0ff930a611c8c19802e031a600cb5f09b62d3a5e4c1d503ae2b8c3ef8afa933b210441a8b930fa62e5228bc7f313ae21d44ce89b50d0e145c3ae4bc785b21bec4114a0585ae27fe3e9881e93ef13e42fe497786c618e24a4c2a5006925163838050927b091c10b491989ba32aa48ac6f30e6924463bf8d30921f16d42fa48d98cca18ea46ac73d037e1cd2469c9b31275232637a863891231a8430b488981be037408b808a8baf0d24321420198ee2722020ca19008208043b3821d000627f42eb87b490d321d44f288108403000c4fe886904020e2610e8388840319140068009095a13d427e84fb09d2282c5048a11141a08046764869843a21963bc87b28baf13d44878a0a86f31de43db429d93ce275a020ca19000627f4500829d0e7e1d0c3b38773141613d43da800313fa13d4046824b049a280c50389ff0bae28343d886450cda197c0208a091426233c1aa83788baf110c3d884a70c8a197c02083491426233c1bcc17b10ea2634318429d800627f45008379141a21940068009053a281c434800313fa023400587b30f721ddc2eb8a1b12ba21c447a81eb182a07545028cf114050a76432800d00120a74434c6450ef21ed425684fd09f6175c5048a110403255c435893704020e0214ec7b30f720a7427d8a1090cb)) (q (ReplayFast.packedGroup 6 0x206a059ca6f016611a414e8a471b7a29fc27884db14be299c21c858d12762a1c3e48c751b522a1c3c684ad14e60d542428969131227bc6e786691b4d373e543806300c2017c02380490d961c5440886b710720ab439e8a5b0f5e0c7a6d4c06300c236a26c1c7d50ec924ee26d8a6709e2297c25687d31036207c6478a7b0822373c6c18dd114e61e441aa848512ce26cc49d837f002e292a6e8c65f0f65360e15684db14ce12b44268a5b0f560b445298a571ad2076c4b48d8310d9373e2788a5f0cae292a647c6cb00c60184379890514e61e441aa848512ce26cc4c98c8f0c5536f6523845d14de12b414e8d33150e212c4238a5b14f633046cf8dcb1b7a27344e389b313ce264c47c87d3140a206c40f8a530d961bcc48282ad05a229cc52b862b03b60d2410384ab1b9b02645334dcb8f1228145294dbd9836293a6ddc6c118d5367e0318061191f19146474d33906229ba059cd33150e02cc6b9c4f51ae502ce6998a870f92164404684ad00c6018402f80451b3e299c05984390f1a12244b4898913de20c453f883918ea296c124831f06420ab43fd88110d961ce26cfca8709b635ce4188a7e9a9f36541034d3388ba11a46dd4c2f8c8a19343298a73185e29ea637c84b14fd261e4c48986977f110c5d7498d8726297a43ac35f0b1121b63ca821d049a353c103486b90da23c40f347ab80c2017c16b8249063d149e6a58a56865f05ec104429d9a662a0c6de8c6f14ce149c2c5854300c2017c017829d14fe1e1c41f8769107a20ec52d8a6f14f6158c53584390f860cbc3d5887512da147c071886b14a60b5c18e8d1b055121ae3e184390ed21e1c435898c8f5708743b4878700c601844e389d7149e1eac350873d0c8a1ea425e866b14bd26364da875d03aa293a435c86b120b1bcc3768a730c0229da435c21d0ed21e1c03180610e761ce432286a10cd6297c25e87a9139221ac4ec87ab149d0cbe3e1858b00c6018402f831f06420ab440c881705a20b5c141873914ae294c35081db0fe6275c43a890512da26d4135851d0eba1a141ce8d9e853b34cc54185270ef60a743da87b309da2efa14ecdbd1a662a0c6378a670a4e150c031806100be0124022821d065e13c427687af14be29bc2e6884510821f7452d8a7b04921cf439d8a531496293c35088190de61bb43ca877103aa0c745398a77050619440bd87c10c021fcc14e898c9a6731bc2938049008a15b42bb85cc865f149c3bd87b118de299c19787950f22294c53982490cc634cc52d432f8a4e1dec3d8832f177f29bc438c84110e10cbe293877b0f6231bc533858b0a8617542b18a6b065e294c1248bbe865f0cbc5dfca5b108621c63348a7a865f1f0c10e82f3049a292c5278a470ee235cc04c81d5087228844fd8053097e005c244896112c625a443a886b10e2229c4b789b71202030c062851d0eba081c03a807b02520cbc0af8007177e22fa6decc6f0a4e012402285d10ac6174a637c52718de2a1c6de8a831056209c4148a6f14fe29ec6e4c4ed0ef60bea641c77b1905278e4f188f703cd371e3b88a4e9b8b0b2c52b4dc38fc61d926e0c05f00ba02ac6dfc24b01bd36f62938049008a15b42bb85ce91df21ac47781e69b771f4c3b24db98d9a36de300862a990302346404db583ae0a140f34db383aa079a6d8c3491b5f030c6d6c08d094d263647c898d040a18b46d5c2ad0d9620726d1c0ab123131be01780310b6e17042c287d30a4e1dfc5edc4430ec914ae36087388a4f00c401785270a5616dc2e085828a5714ac5ed8a6f18de368c53d4da98cc6323a6d1ca8700c601844188da314fd369e03180610e753696331873a9b4719a46474c6f97b631bc5374da18d761a726cfc69f14ed36761b2866709ca0e626cdc07f03d5363e0bd862c97b72a1c295852714c6162c2a185e50b5a29ac5ed8a7f0eee1ed43d88d7d14e6363c5274d9983aa01fc529824b148d365e0ea886382f61d743168863136d363e322866d0cd2297c5258a7b1b1e294c124883714b5363e36a87730f161f24219817b106e296c1268a4700fe132c22a895510ea25b44c689e50a3a18b41ce8d8e9b2b27ac47ec9cb11f9364e4f58d8d939626426bec777184d2f6e54385270b5a29ac3e48a6308661794295858b0a86018c030876b0f06293c4198a5b17b6294c0ea8d8d138e21d44b689b513ca14743ae839d1b1e29cc4178d7d0cba36464178a7a9b1f180453b877d0faa1aec3ff869705421b2c52b82bf10213636531852b150e149c2d68a6b08661f24527858b0bca20cc52d8bdb14a608943b58d890992297c4178a7b0cd6018c030805d0092011c1cc873d0e760d9435b87149b17193c5254d898f06018c03087a90c8a20bc6be4bdb8f061dac2a1806300c2017c5ed8d89148e133403f8cd908aa19144aa887513ca20bc53d873d0e761fec365831d055a20426c4c05f00ba361e055824701bd33663b584cd00fe33643d44bdb80be017410e823d148e02ac06f452b8a4e00c401785890b5a161a293c049008a149c54385d10ba617942b38bdb1506209c53f4527806200bc29385890b62161a293c77d0a56149c3b24d8592d2360e4c489009b03258c4ed89b69aff05ec525452b80920114018802f0a56161c3e985d29afb323c53d4d7b904e2a0a6bcc23d149d35d6259876b1392332e43589571995) (q (ReplayFast.packedGroup 6 0x25744c488f5016607ac0eb876514ae14bc13f4df1809213f46ccc3690c7d322e10e8527016615b453184310a860a0c3fd8617066611444ae898911ea07946cc81e69157272c45545278166299c2938a7f1916264e2238777132535ee1a386169917299c2938a7f0166111c14e806300be01140178031150635ec2528c8b0bfa20ac4228589150e296c3bd87ab0f6a09340574d7b8a4e29fc533802f0062136c27085889273272c49c452794ce149c5438df11af52efe26c8bbe9bf70b2c13c4df194ce149c54380b30ace34ca481c91d120535b6199861693271f5c3b246099ada1152293cdf114f602cc223829d0fba18242b3856d1b3e326c5378a63103629cc3b584c5120a149c47cc84b14b5149e3c2881b0d96207c16b8a531ae634244e689c71366279c4c988f90c56149c6fcc349011a12aa304ca831bf202cc3ee8df114f6111c14e806300be150c2b18a630bfa206c26f86ed14be18243b24df9805e00c42c48781016637de3ee81f89beb20f45414df38d961a626f8cdf110762a0a6f8c0b30ace372a293c81f1ae60ab416885269bdf12143158d4797d2259a647c36d07311616030805f1a8d02ce059829d00c6017c0178031191e17f42c24deb8cbe18ea6efc23b149d31563368c549b9f1a6453b4c8f9bd629fc64780b3053a373c6ef8a7a98ab018c02e8c549bdb0d242424deb991e02cc14e806300be35d42fe8a6f18ea37a63e9881a9bcb31d45374d7f8c8a35fc3164de18faa2f5a647c0b3191e378453f8de71bca1f546d3452d8faa0124296869c9bcb1df402380491bc9379e3be804700921aec6f2cc270e1d378e3308cea9bc3323c53d80b3053a377e031805f0bfa372e4238a6e9b4f012401883b50d39323e059829d00c6017c64786ed150e35d453f85fd1a6535d6360806300c23536334873c991f1b0403180611b4e29dc36086cb01660a74031806100be011c0178049006229cc38a86010bfa1cf453785830c8a19a43358a7f14be292c3c284cf149e08ec60d89cd1366264c6ac862b14ce0d24234c443094502ce535829d005e00c42a180b30baa11a45338c8b09ae137c2718a7f14c6161c52f8a47086635e46478d75185e372c3798a730f0a35326e5c54309ae298c26f8a5f09c6291c14e84331af235d46178a7b149e33646e58ddd9092296a63dc95d18f607a26bacd7908662a1c3c18d7514f6194c6a64d758f0635e46ba4da78cba1cf2647ca7f148e35e42198a5f0a86369c64787d3150e1e0c6a64c8f94fe297c6478da78c8a194c6d38a7a991f291c2198a7f0a8635e414e8d4d0f06206c543446988d229fc05984ed14c6323c6edc773149d35de6c28206991f11a453f8031005e02cc27685870eee13dc52f84fb148e298c5358439095a150c6478a870f9216744f2ca4f0f1a01fc6ad8d7712aa255c4f389db12c227944548d69090a294c1a4835514e61ecc12486391496296c3658c2905f22042647c0b308d229fc27d8a47006200bc276858714c612b414e85430fa6207c1568c8f0f56294c5278dd78446375a647c0b3006200bc2348a7f09da161c3e9829d103e0ab427d8a4714c612b42a18a5b191e295c1708a53045237665278dd781321e5403f81d51ab6081c6c4cbbd12a9323e52d84ad0a8635b46ad895d131223d45278235050a24ee0eb81e888d329ac059829d005e00c42a18469127616742cd859f150e323c6c485869bab19ac39e41ff83fe18ca6c4c7d31b12206a6e9c20717e208126e7c06300c214aa6c4ca63087212b46c484f91ae6297c61787d30f0e288402989fb0f5227244e689c713b626cc4f38957132623e46ad8451066a356453d884914b6207c50282ad05a2294c52b81db040e0814032800710ba292c4e181771117222c0214d8994c610e45238d8914f636a46bc87871a9936266bc87871aeb367c6a6ccd9149d323e535893b0b3a2a1c0598469095a0a74031806109d613bc2bb8a5f148e2a0c647883b107e29ec52d8d4d190b19146424d4d8f0e1ea44e689c71366279c4c988f91a9a208c6acc6cb0de624146ac4d4d855a0b5c1688a531a9a295a4b2c355091524ee0598a6b087224ec54387c919da11a43c384ad0a8620bc419882714f6296c541857714c6362427c8a4712ca19146ba87a892cb018c030805f0e7a369c3fd86cb063a0ab44088d6d12c936265318787095a150c52f8d891392271c4ed89e712ae2584228848506660d54539877d0d8236f632e861699db33b4527493b8166018c030802f006235cc49d86451b7a2a0c2c3883b09d629ec52f8c858e7619346424dbd9b3e29ec6d4c655149535ce10e8d13149d323e059802f00622a0c2c3883f09de296c6608a46927702cc234878714d610e4256829d005e00c43d489c713ce2584242893b1506161c41d883f09d613bc53d8a5b14be291c1aa8d6914e6294c3798bab85ae208a49dc439095a1e1c23487a9138e279c4b08489090a23e44e489db12de255c14e85430aee298c6ad845100ca0c8c49d8a5f09f235d4523493b8fa61e1c21c84ad1442014c4fd835506a229cc40d881f191e1bf41568a7b14ee21243e68a5b0a3e28140968a4f1496294c0ea8205000e05dc5d544698ed21dac541857714c502ce2568a6b053a00bc0188a6f0b06161405984dd09e613d45338a5f14fe10e42c68d73150e1f4c4238a7b191e) (ReplayFast.packedGroup 6 0x219e440802c800f219c003486190c2001a42ec85d000d39c63f1869e9ba71e4c6e945178f82145a65cc7cf1971304e3c98c12804f1b540134bb58fc62ed2717c7911c5d307e3c88c1e97e300445f84be780262f9a68dc2e11a35336611e8cd89cdf1f8c13c4e198f2a3862687c6011a1d386e3308e1a9c23091c7084d13843a344a60ac7711829028e00880a2839b01640e6415d80ae05720afc05702bd029600880a481430044050417f802605fa1aec01506b90cee006833a97a700345e9433d801a0cf2736c7d317e92ece3f08bb28033002400c441580b61052209c05b0825006e004801a8107002c04143798cda0de2705c0631c1537062748dc09cd71f6c20b4dc78ef6371a4cec847133910a60318428885b018c216442b80c610aa0e9c06103a5074603081d082e3017c0b8417380be05ca0bac05f02e9383e1e483b69c1b383c7064e69898235a2733c121055539961b386429cc705bc2ff4e618bf617d40b785049cbf0ecc34b4e5d8e6e0fdc39e4e5b8fb21ddc71c4e598de635424d1c9b3134523c64e588f0933f276c4cf4e57821e0c6a72ac14704f5394e21c8b3e9ca310942fd46b98d7200d2443c88700850ebe1d786969b6f0d546db4e4f86fe0e04191833c837306e40db82048217042c0f44883805a25f44414e4d8b3a392e21c84849c9315245a04e4783aa1e5404c8223041236142464e45811a0822721c16d063939063be8c5090b3216400349279386249a71fc1ab03520812653c77d194d38f61418e3b80e607a2492c9d5124938e615087fe9c6f026454a4e35884217da013c6d70db2010c01382c89c670a0c5d8437989ca0de2717ce2f0c5538c621c8b409c5f1d5c2454e2d884e1cea715c3410c2d38a60468210976b0a0413c81131769120e2418208925b274c4964e278fc21a62712c1db057e09b2711ce230f1e1e545af4e2395d61e3457d4e218f0e1e245754e1f97061e345aa4e1d888a15b44008cb70a6e044c5ff80349c370d8c31f4e19813212fc2454ca18af6328270bc033054d385612580ab042d384e2578d5c9c230b5405382149c1f1f743f28b129c1b2db43ef8b049c170f4c2144e09844e381e0ed82af040926de4db875c9c071e4c0bd8bed8c022fb26c0c24f0f6531e663c837c97f31e4c0bd8d310c55069e7018d750fa6069c7018d7517f23602702c6fb05c62072701c7d31bff17245fa4d818eee36046dd4dfd89ca345a6c0cdfd0242360437d86f91aea0a9c6ff8e018b9601426ffc7d31aea1be437d881f05b601426fec7771be31b0448d4def85d2207a6f3c121054d36066ba87770fa6206c40e85c90b96360433487b30f6213a41278ddb85ce01426ebc1d703aa2b8a6e3c44309b611c26c0c2d900a135fe17485cb103d35ee1b584aa9ab30edc29e4d298f2a34a46c08d68910f274c4434991823a34ba4b0c75d1b021212451c043014222344d588a292af075c0f3486d811a122a2c4c7911bdd14be6a384848a5b21b405985890ace29bc63a895710da16243bc852f053a011c0248de90e1e379c296495790da29ec29380b30b1215b4531856714de12bc3eb852f14e61e4414e854312c2207c4ab82ad1322296c3d582d1149e294c52b877303ae375c52384fd14be0d543248a4b02f608843198d3197d608124c8c86d14f602cc2c48567109a29ba4c6c2e1054d25862c480b30ace29bc63a886d9aea16263bc85270a5e29cc3c880b3053a150c54185890ac629bc4c68a7b105621145438a5b0fba206c482881f0f56105c36582d114a6295c4b087b110da2fac6bf49619b8e13c452f8a770f82018c03086690e7a1a844b08a4f13960a344ee87f292c31e444c889611ab127660ea8be090db1eac40f87b514a60ab452781d510d926362c48a830166158c43ac84114dd1826031805d06920d544c645899506149c2978a730f220a74031805f005e00c42a18a630b1210c42fe84ad09f613dc5238a5f06aa21d453d860913b6258c245882913b22a1a304c76f0c11339614187f293b3026452987ab1086296a4abc6cb0d9a1b5453b8a870fc2206a304c9570c1121d6539879108620d5403180610cd21cf439d86a10d6a1b2c53b860110ea276c4c7862b12c3194452548758f821dbc4ab89d9133e114422a87f30d120ce419a819d1a6114be32f852f0ef221d44b08ce51b8e2a0a672c0b3006215b435d8d7a92c321d462a8ddb14c521d6297865f0ef2339453780b30a4e150c43a8a830ada1aec5318617086212bc199845112aa279c4b0863b0dfa2a1c3c68597187d21d6297877919ca02cc3f0802f00621fa443a4c5589e23152672c29d00c6017c6728a5f09ee17f2672c527053a14bc05987e119ca2a1c2b38a830cbe11e4024836f1bb21bac4148a7a92b3272c4ac4dd986d218e2672c6fd103514be32f852f19160a74031805f005e00c42fe87b10ef61622645c7770f6114be32f852e92bb1b2430b452f8a5e215c018895d0d9200bc0188c8b0b1213dc6bd4c8b88ce185a4f2c4f706d1257642b87b314ee2a0c3e084ad0a4e02cc03180610a861cec3798a8712ba29bc2b184fb09ee298c5238a5f13ca1dbc10e882d101e296c1248dd914a527963b7843113c925764158a828a5f02cc2b68a631bb6150c29380b30fae159c2b68a630cbe215c3d9821d095a11e45278c8b1be2291c280807f19ca))))) (q (q (q (ReplayFast.packedGroup 6 0xe5c1e98fad87e610b27d5c4f10e313ea61fc83b69f4f1ad430b4fa5888a1c627d1c9dd1f4323c460a4f9f93d623c46cd4f9d8a96039c28f4f9b848e084a7ccc01706f93e5e35b86989f2b057444088c49f2702340614ead802a003c7568a2e9f230444043410b83ae042a4e2c6611389042e145810a9f1f0d241bf4f8d833609ca686c1d7051634327c5c6bb1c4d3e265f486329ed30a2c7b44f8785860b045d44f8588123e0e1a8837e9d8f076c7634f81815a086a675c78119d53dfe1e384289efb293c0284f7b8ef23c3a724c5571c913ade3bd8eb69ef304b403580f0825304cc09480c49eef1de43348c209eeb1b6c5bf4f7380e607b27b8c2490ef61ed27b7c8f51a02030a38cc7810e313db621e806b09113dae03c81ec9ed302040f64f67886e01e422a4f6597d222ea7b1c66d0a010fae1f584849ec301fc0f64f5f93923d763d089569ea7221c7a98ba89eb72b6c36a8ad69eb301f40634f578a860a0c4004f2f8fae3cba7aac66513893d4e43d833710b13d462cb8f229e9f1b6c5b84f4d886a10dc42c40a580d60292639c08d18e53d2e03c8bc09e933ccc35f8c349e8f13f46214f4588622d7a7a1cb29055e2bea7a0cc7b1ab53cfe2748eb49e7b02ac79dc4e706ca129a79cc05500b2064279bc32912950cde21a833708a13a4610381b91d22028a6e0ca53148e37045334c358fae30d279ac24d04922a32799c7d70ae63132787c24d1e1d3cc614489569c831f5c7204f2f97f62002796c28312ad3cae27e8ea89e5313941cd4f278cd21eca792c4350c0a238a791c43109113c8621888e29e3f075c1458f1d810207a278dc14106393c6632e863a9e2f005c1c04f158d7e1ffa70ec7770fae15b440087fd088a387435d86c7006a044c08e853f08ea0fec7074e339c66098a789c0ab04213c4637586389e1f13a43da42638efa098a773c23b03ae3b9a786cc7d08a531fe03f8c7f1e053c2e3ea8da09e1310d421b88549e0f197c58f4f058156036a781c4c7198d3c06220885c9d4f1dfc7534eff94e228e45e24efd80e611ca77dc44309ba3be605584a49def181477ac43f12953bce0bc8be49de313742364eef8d821cd2776ccb108513bae0558ee9848e0842773c289176124b649689229dcb05ec4e14ee3888210fc0758be49dc32c541248ae69dbf2e142088b349dbb002c0f54edb921225c465c826a9db31df43ea86bb0ffa1ffc30b83d51daf04842c14ed59da62d0c2588b309da712bc25b8b2a9da31e043ea86bb174a1ff2767c6011d9b0d542c44ecb857e2f72764c65f0cda2cca3ddc24d0f753b1e15f82069d8b27ac761c8f112ad3b0620083689d7f35a457a4ebd966a297c7534ebb8cbe18e275cc2c305822f1275bc4f51d6b092c3da4eb381da2f02758c77b09ea3a82757ca8717163a9c5944ead88220dfa755c23912ad3aa633387b09d4f1f5474b85810afe1afc4a487fe94d729ac0284ea592060812751c1d712953a8612687b49d3f24745db8cb90d113a76093806b020603ba74dc24b0f653a663e587d116d93a5e3ea87fd10023a5615286be9d270cec42a89229d232284445486f824e039c076815d10de0282747c01507ca0d7400389329d1b21744a14e8b8fa62d72744cad30b1a2b42743cb431682163459f4e8592b225c2741c439091109067418241046e2aa2741caaf04762b2a740ce81045e08ec5634e81955208945554e7f9cfe3a045b0859d16a53a062c8859716a139fe5bc8b5f0b1a2db273ec1db040939ee5ba854916d139e61fa83ff073139de5858b21055e09b273ac099091939ce7398aab048a2a32739c231045e2a226a2cab9099e2ac2687c14701f9319635c86989817199431c49e78f8a1f0458549db90822a824eac3fb0771274e1ff836c93971f0c3e08b64938718043c58d4493830acc15f8ae4937f2e2c5c88b83137b1b3434349bb8822005c1bf49b9809617424dbc7c50f7e2c4a4dac14b01611d4e3a98755091236141044989931226d426784d5153526d659884d3152526265ba8aa309a22ce21c9c33f072525f64c4897c9367302c5b8401f80ba007a4d5ca7f0069266654c809915d926264c48b5309822a6a2b7c473023e11b22b5c56b0add262e3e187c51609262625c84d3152d25f65ba8b5b09762a8a4b9cad515a212e456e496f929618c4240c481041115be2b7803492db1dec27889698cce1eda4a7c7d718c9245e3c58d0e8033015400c401b80aa006a00cc00f0031006e007801a805b245c0164007922e001a021c97d0085251e4be8946910326ac44048679356219a430c9ab10c124a64d5892890bb270c42e494d93862662450c9c3114121e64e1887891b7275446d489d93a62272471c9cb11c5252e4ed89b680e3276c038492193b625ba483c9db120d22f64f388bc910b279c442491d93ce25b2486c91d121922c648e88b0912f262444b48939312224a446c9891119247e4c4897291d726244b4433193660cc20ddc9b303751dd64e087748ebb26fc3ae48e5937a1d72471c9b90eb922f64da875c917726ec3ae46079316181a1f7c94f07dd225e4a683ee912b252c1f74331923e0cc2449c9210661078647581e0837723940dd41a391c6068a09cc8bb0271223e45e813880e32254038488d912e01c2442c89300e1010e447804291032234021402d910a00b243fc87f0059) (ReplayFast.packedGroup 6 0x25c244812b018133f62448cfd0181453604c80c0a29719bc8a4c4f70f61451e27b8ea8a28b080422b5143815a08528a0c2d7030544fe3f187010d3144f637e881ca277050c0585139828603f289bc7250bf544d63bf8764a26710e42c68484a263025c2cf8f22a25f158c23a512d88721674244512b883e1cd2894c15b0181449e3658e26a24b0b846a851238ef613b43da512188721634244511f8eee1eca88ec75f103d3d463c68f50a23710c42455119848e02ac67851178156138c2ef50bd8ebe42f288ac1710bf9444e02580b0a22301d4061510f85ae2072886cd850915442e0ee84371295442619a8bc099fb054467e51078a8617d2882c7c11fe5440e25a8d68a1f710cc2a78454913f023487d42938526079a051c89f01453a960bd8ea4a2030704177486b90d627aa78ec79503aa087c15b809f040d0a563b982951e3943fe2d28351090943f614187d9100943ee0a880d881bb0374070813d016943e63e6860111c90dce21884b500fe1dcc84281e911da23d405c8d0106e531ee03f84b518f6338a87bc24f0f6943d63ec88009acf10cc3b984b519c616746b350f3818634d4104507d82f641f2878c17b06aa391a877c66f0f7143b63708886a1d7019c07750e98f1e0b1c04a8206a1cf111423a50e581c609ea871c20721c3315c0f4505b89f6416a86fc9030411433e21990cea1bb093460150db8ec6206a86cc09f0911435e5de8208a1ab03e414050d386aa3862868c5bd103d433e03f9066a19b2fac73e50cb8d9a43263008862a18f06fc0e950c588661152861c76b1ab50f0e1e083c31ab9043608681091ab5406e0b785f90bf613e480d50c18b62207a85fc2b9040942f616b8cd49cab053472a50bb8b7639b2813d027018542e61aa80170c8a01fc25a843111e623b447a88d30172321c680837f19de115461484070b16150c0a885fa9edf3dbc0f550b791ca42d64758e18a1670d545d6c601175933763b98431096a01fc66e8d68a1631e545f050af872e3eb41cd50ad8cce0da2855c2d1103d42a631880971de5429e25784311ad22f3478150a58c021622851c3fb0a7d42860a282ea99df1e446774bad8d9a2eb27ffc4d71ffd427e35e8034a13b05ec3018209013a217284dc791091642666a38630a12f18841bf42f782f602643c883550ca2005c70c896712d6334c4588903031e031417b820a9f770d5425f80171c323eec1bf509587e60db2849c35706b22f92848c7ff0ffa423e0908034a1170a8c845508d92061d72845cba5006a0f5c3fe4fe5886212d47f250898d6a1a62843c07308e1421621884b500fe420e63d8456a103109c2ff507f82260aaa83ec98f0c5941ee08a827ea0f305ec56250778ef611da0ccc1af033141d63ac81e6871f15dc3bd87fd10020e3c01a83d30bea17fc1889073828205c21c7c119023a0e3a838c7df05c209e2837c3ad0fa22c1a836c7c520d70eb4583506994de0142833c773051a153c832c1e920c731f422a5061828602ba0dac207036a082282fc43b069a122a82ec07503b207a25e1c6011785416e0b780e0a0b311c482bc11d010d4156375863aa0a71e8460a490f883e243a828c4a7209f0ffc1b5504d89aa12fc5ad504b88020daa824c4ed1ee1411e18788b2a08b0ccc6de5043868a36f21c0c05b00aa0e0452e50418aee15ec2b380b312922c5a81fc5670166328281ec4250bfd40ee0b7824701c140e6219851ea06f0c4410950358ec620025f9cbf303d140ce2598f22a06327744788bb0a05f23b460a502d80fe030a815c1b317510026005800900823b747b789fca0530314813c8b112d53c160b78f04814310c403c844d014140960eb81eca047247428e4f05848e3c12810cc8711c9407e0b785f8993f08d464f438f8eee15dc23b85ff0bf20fd41e787b1071e10aa80ec4311565406e1f8842a8b5311142b1847084bb09742d450198afa200280bc5f90bfe0fd4215501598fa115a809c8c102bd40463bb87d51fd61aec29687fca01f13dc3bb8c42a01b017c03185270bf5402e0b78247063540260b784ef0aee17e2803cfeb1c822d92802c0c31182049c0af5003822e17fa7f7c4331fdd0dde19c83769ff73fec02f8063053a17fa800c77f0aee3ffe22184709b0f05bc2718d869d2f328474b4ffd8866075c03c80ed11193fee02f80630bf93c563ea8f149ff31d842514ff7802a00442454ff590ee00620d4c191031a06a40e64ff38c02252a7f8c5670b5a17e27f7c5250a3a03b4073854d17813fb620385fe9ed3075c7b44f4b83ae3cc478f8f4b03d53fae3ea8263054a329a7f4c76308e13e36055821a91c323840358f8c9fcf08ec1198b249fcb01fc22b4fa589d6158c7d24baf89be2eba7f1c6610c753f861fc836a9fbf18ac3ab84849fbb092410941ad835a06dc0c74fdb8cca30ca7ecc66b19d5028605084889faf05ec73e4fd5828603ea7e9c60510b93f461a68fbe9f9f01940514fcd89ba11c20d5c1ab031d2f8e5f184729f97267c49085250eae1a427e4c4311bd93f1e61288fa9f8b08e464f4ba7974e07a27e1c4fd11493f061a184729f7f10ec2424fbd891a3eee05c89349f73197c5784fb78cbe2df2452c77911493ed621884849f670e74785496989fa25a26dfc0ab09d236fa196c32d06b93ec611c8d0d1e6221f27d7c77b09e219b41a1839b0c2e)) (q (ReplayFast.packedGroup 6 0x2f4e3ec8764944312bc7a849478d6e1ff242bc7df0ec911fe1198a4a83c310e42ce8cee81670d5471740538166014c531847f1506018c02f8047008a01247fd84ad09da13bc26b84eb14fe291c5338a5f0ed2209c41f878710762a1c52d8a7b198207843d489c70172357c2fd8a6b0b1610e442b40b380a6298c2b180b290af018402f802f1ad233bc5298a7305ae1bcc6a882a90639078603180611909014e23f8a8300a6078454388271ff613ec53f48078ede156c19c84508c13017c02e802f1ae10e9e12587b684b708ac10541f3938e02e44e48c770f0a017c02e84b30c12356c2458073011a03620f0c05308fe2a0c7fd84fb14fe078441d8a7a83c3078467981e103e60184031860d0e7107ce0298ffb09f2297c806835503c2191427d8a7f0f0e10c4256847f15061dbc031805f00ba1b2c48285890c56162c4c7899517d217ec63b88eb139a150c2458d0908aa023410e807301ad078680680531ff613ec53f878709f2297c21884ad08fe2a0c3b7806300c2017c39e873b0d421b2c37986ed120a29cc53b83550c9a1f042c4862b0b16263c4ca8be90bf631dc612899f220a23ac4e685430166114434486870916342422a87f30a120ce419a825b07ce0e9c0328d1303e6251c0f04053889611fc5418061100e11e47fd885714fe141441d882714f62a1c0298a730cca1bcc716405388fe2a0c42b8a7f107629ec403844b1ff611e4282866b148e11fc541885714fe209c543883f14b6330441d8a7b08963fec40384790a0a0dbc21884b50ede018c030805f1c5a1cf436586ed120a1a8453b87c100a617ec2a180b30a121f744fd8a5314422f4c4e48d8b1a112f4e63b899f08a21a1c1f38bd294431f046b48d2912c6295c6128ce519e927ee16b881e80a711fc541885714fe20ec53d8827150e01842258ffb100e11e4282883f14b638b43768a770f82018c39e86a1120a1b2c2188a47096a1dbc510805f00a6011c02289fb0092162c2d89199103229ac18e82830fe627744eb8189123a3a7c6b4903914ae294c0718d1a90af3fec4038a4708fe2a0c031806100be011c024852d09ee17ec52f858b19922a1c414882d14f6296c334873d0e76215c35a871490af0184031873b086212d4023804500921bac42b8f770f66294c525821d013235a400b8f7d12d601fc45880c29993162c21884b50ede46646658a53199235a2665c431096a1dbc3d58a5b108629ec4bf8a7319de3326665896292ff018c03086f31b4916ae10c897f0b550fb604b85a709110fae1f683ea985f195c015c017047e00aa403ca67100e464c53f49ab86662242403c47f15064034664447fa34229fc23f8a87100e1b046c8447fa33a1f4c8b08807201a01140238049233a357c5358439234229fc3c3806300be17ec2c58ffb095a1b0453d89ab09de13ac5238a5f1af230bc4248a5b1efa306c4e380b91ad21224529808d08fd26ae40386c114f6468453f900d233a357c031805f0bf63fec2568a63135613e452f8d73185e1dac1418787008e011402487a913921e847be895714ae0a846ee49ab94c626ac52751a1a33a3fec27084ed2342357c3e9844917ed46867fd84ed14c61384533843109f6291c27b880700c6017c8ce85fb0b162a1c52f8a67008e01246ba86bb14f61c4453b86cf234234fc31d8a729a7f192469f51a18c8a197c5398d3f8c02462a403c06300be46742fd8ffb008a01244038a7f0eee13843fe891b1a7d201e8ce806300c2011c0248807150e20bc53d87390e7a1df432e87fd0faa1c52403d19d0efa246a401c8070ebe200a8cfc3690c8546762b380b2a33715b40595199808e011402485570a9e29bc2d88a6aa32f12f4766519588623b3267ac06100be33d28c9c4e11ff5403653385b720192f864a588fb17c1464618f82d1055137160ea81d71b8a294a89ec0b501bd34ee3ed913c89031e543ad84808e931d443a48d3aa31f1f8c34e50a9981e02e47ef8485091a1b943ab843b087a42a27efcc0f01723f7a8c6cf35158e35ae25a8d6a9a1f044c687518b897e3b328c4c4430ef6136c236508f87b2423a780c43f1e01461e08780fca30b32848c1c7d910021ff41518d2ea30310cc264894b1392306a8bfc7430e821a941d08686a2fb065c348517b884e13ac2fa517989ae11a28b8c7d318d245d48b885cb22ef0b6c40f51758fa645ce38482d910393a7e3e68e9ea2e3294c028516fa2da2c9c4198b96a2db209c41f8b28a2d727f45228882a14711148518cb6a2d3075410f8204a2cf084c10b8149016142561cd9095072d41d63a19074a2cb2b3456d8ad10c920d542c491638d9a2b628afcfbf0f2a0814103817b01322a727ebcadb1596213456a4fbf96aa2c0c3c98fd6931b00bc16b898c9b530c8c7df4d9f8f0e1ea44238d9f14f5357e031805f1abd26ae2258031005e26ac8af8049008a011c5358439053a344c25687870eda11e4031805d0a0a291c03f9163072a0ccc22b8c77139236a28b1c07f1a261f4c3c3876d0c8a1ea44e487a103ca0a0c8b0c77d1001457e0248045008e29ac21c858b1a2612b43c3876d0692121447589cf1b5336a43d4427d8242045413e515d87920ed28adc11301f545662bb87fca2af252c4e487a885e31f4c1785155822e0c72178c7d905e1454e08a80fca2a3109c3328394a29f122c1f484888183) (q (ReplayFast.packedGroup 6 0x18c53f87790cda017c0308a4704463084529406180be08740178a5f00c63f0c53f405f8092011c0228f7d005e297c0318a7f18aa298c3b9866d0ef2296c0298a6f10e209241268a53148e0754263807f00be2a0c23f85570d42185c1998f0d1b35017e0248047008a3df40318a7f14b621c41248a5303aa0934523802f14be3154531866d0ef235d402f8283060616143e9881f0f62162c2728cdd14cd017e0318a7f14b61de4296806100be011c022880105e20c7247cc2a121e921c60178a5f00c629fc432c66d10c907ce33687791841018e438805314de07cc0318061190a1cf2438c02f14be014c537866b03e51eae0ed82088a4f0afc73e44ff8ee20a5c02ec21f1b6500be02e8a8300a629bc0178cf480bb01740178a5b00a629bc6ba8c6e88bf110c1a3429d8fb61d9202ec05314de00bc52d8031909a29ea017c02f006232142c2403180ba018c0308d4d0b0a00be017803106de0d1c02e877900c6018414e87b108be1d943e987db150629dc66f847e853b01743d58a530092011c022802f00620dbc1a38f7d03aa292c7588a47045a014c53784d10ef214b419986450c1619a432f891b14f629cc54184110f2605ec23f8f170d4624d453b8bbd0fb608245ed8dcc80bb293c0298a6f14fe1db402e8a83053a20c4543429d8efa014c53784cf005e0ccc6b984ff053a246a27fc05314de150c293919b1b3e298c4e48c771c250a760298a6f190a07ca02ecd7914fd00be27f802f0c2e321453d805d10e229fa02ec05314de00bc30b8c8500620174364829d14ce011c02488f90e1e31d43e98de90f6212443b248f9853a299c01780310c2e321402e86c9008e012431f863b0e221f4c3b2887589261ec2304c017047e064214ec36f005e11e414e887514e516160298de489ff1df4541805319f229ba14ec05314de0a743be8cfa853b1864017805314de011c02480310c2e321402e8a7b0d921c3c423884d18ea29fc52d87d30a5a1ecc40e8303100100be0178a7f0cd229ec14e8a870c1a14b4679429d80a620d4537402f80a629bc017865d03e7211c53d402f8f320dbc017867080bb1a8435d8dca805f00bc5338a7306aa014c53784b70c8a07cc529805d150e292c117817b190a299c3c38047008a01247be876d183627345f487490c6224144bf86011b9d07ce642802f14ce29cc3c3805314de12dc322836f008e01140248ced00ba2a1c7be8c1b03e635e454187d3123631ac14e898d103d07ce4e48c770eda1e64533805314de1df43c08a8314c613fc2ab843119c607cc523405d80a634ca017c60914f619a453f8a4b1bbe293c3048a7b190a19a453f865d00a629bc26786450b0a294c6ee8a6300a629bc53f84cf14e61e1460d89cf1a02271c3b68a4b06de011c022802f0092022c1b5805d085e1d8c2238a6b1b4e151453b8cd90c021f3452388bd19ca23e202eca7f00a629bc02f805d1b5e02ac06b824711f136be531805314de29fc267836f148e141c03f80171b5d377623c8527005e1e042218a5788da11d426e80868b0b29ec3348a7f0cba29cc3c286451836271c5de8a4b02f6075410284790a4e295c52d858500a629bc6fa8a7e8b0b32143be891b0b0a2a1a642c6a10d82372a52bca7b0cd229fc322865d14e61e1460d89c7177a292c0bd81d5040a0ab44e68be9217e0abc5438a571aa2241636589050c59182623c85270c8a014c5378047008a01244388a7f0cbe46245258f7d190a3774304884d14b51826539817b0092011c0228f7d03aa07c40248047008a3df45318cdb148e09343044cdb8ee6005c66d8d9a9bbb014c537871714a6213452d87ab18e932161108c849b9711fc5414d718efa1ff2438c0531b9511fe0298a6f19f2011c02280491efa21c423f821d0fd2014c537882b1ae22a1a23fc47f14b521c66bc8a7f1c5e295c4388ddc99eb211452d48718092011c0228f7d10e2298c3b7805314de1fa44af88f7108a20ac52d8a87201a294c5258cf51ae20754141824d1f8a291a6eece2f14ae35e453f8049008e01147be887114c61dbc0298a6f0aae1fa44228a5b1bba20ac54387651ae210bc1268f03148d40360298a6f0f563ddc63a4ffb85c2084a7a8c4490ec937760298a6f0fbe3772717c049008e01147be887114c61dbc0298a6f0aae36463e2828d1f461fca6bcc053107a29ba67bc07f044607a2304c02f0116017c02e80450c1235e406b497f8f22014c5378047008a01243ee87df0fb629ac52b8a77087216340eb860112c121c60298a6f10e233da43ac0491b3121c60298a6f149621c443a8a7318aa297c32b897e90eb193c3288a7f18aa297a438c05314de21c467b4481890235a2438ca4b10e23644539805314de21d44bfca7b12fe37764158a869b23364443a8a7a9b23315452f84db14ce0d543c88d91148e1e040318061008e011402486691b82296c7bb87b30e76294c10e86cb02f602647be863303aa371686f89969b83014c4228a6e9b4b19a43dc487180a629bc4388cc49b231e0427a887505f629ea43ac05310e9362e3bb87fc9af313a405a4c17888e305a6b8c06100be00bc8c883209a970abc6a54d5f8dda1f6c68dc2d11039344e0ea820899e7014c5378847108229fc54187771235236637988d899cb37140ea8eeb14a5332e1048cc99a3e0632660cc5f1e1e02ba642c2391b81) (ReplayFast.packedGroup 6 0x2c944268b74a0e717fc83985f4a3ff1f3c3e68b04a3fb1dfc5dc860b023a11da8fdc4f11a2d47e6053814e84df09cc13781df05220a3c5e051f383ae2b428f6c65f0c2d479e1788b549d8318ec760863ea373110c8f391b916bd479e22191e716ba47cc8f651f785ae084a8fac6f9009147ce41e883b16a62d648f8c76323c21bec37c91ef8092434616d90d0a3db110c8f38b5d107e2c628f5c5771235479e22191b916be1d8c3b091e716b232cc58c884b16a647a62bb8df0a3cf110c8dc8b5f0ec61d84423884916a62c642bb91e5923620048f1c2a5177147863b190db103a477e0a685bb05b201228eec7631039476e32191d98c7619841b451d78e1220728eac5bd0091474e0a280fca3a30a7c01a51cf8cc2017a8e6c2a30069472e40087fd05462ee28e4c3a11789471e4768bb0a38b09e48e1c281022644e28e0c7630e0e20948dfc3ff0c8546f6575822515a146ee1658212a373110c3b18827105e20cc5ae8b5919662c628dbc3550b3a2cba74acb750a8a2da2017c02f1d29423e017908ea30b00bc8c25183805e460a74bc02f1d2d422e017908a977300bc5dc5007805e401a84fc02f213d3c560178f149d4f00bc7534feb805e3faa848c02f21210e3e017838e9e5f00bc7974e1d805e38727a4c02f1e9130d60178c349da300bc7684c65805e31925d2c02f1749116e017845a9c8300bc72046b9805e1ae24c8c02f132134be0178d2e928b00bc4a24cb3805e32ca628c02f18a1329e0178ca6993b00bc64e4949805e25224a7c02f129d2eee0178bba904300bc4104035805e00d235fc02f0d7d2f3e0178bcea36b1df43bc8b92a3671de456e456b805e15aa8d8c4390b1a33ba8d7c44309ba11ca4b2c4bd12c946b63e987d716d946ae08980fca3530ffc2018642a34f1f8434b4bd9805e2f628d2c58b103d014601785cb0b9201428d1c02f174a1b228d0c793181e2ef485c919d8eb208228cdcaef02f62dba8ccc5f90bfa0f4421551978f2636e45f58206a32700bc2db87df0306206c1728821015e12a26edc02f103a206c634814d1bb52fee01787d9054609d401a8bfb076214f26cdc02f042e18fc6cd863aa3230b9c024518185ce086a8b1c3fd088e150460b853722c304547ea5131a26220ec41e8b72a2632dd44208b8ca25b20ec41f8b22a2530d4c204837e86b713841ad4d21805e348287fc4b719dd43ee87d8b970f862db287dc7bf0f922daa87acb8f0f7e2e42875cb0d0fa22d9a870cb2110662e1a867d16f1725432e57e8833161d430e0178eaf1062209c56a8e9715bd42fe01786c11c56424230fc02f06861c6430b856f0c3d42e60bd86510c61429e1aa84bf0f22293c849cd47091942161fc83b4a0cf00bc1d880350ad203d429d5043809e0da2819c709104940362fc85fb09be10aa800c11702e124c60a689309ff31d7c34c4931828a24c27f7c02f17f53f7e1b084a29f971b6c56c4fc58caa2aa27cec2e905ce3df27cac16f0bf93d9e291851d026243aa757c77915ba1d7c7b38ae10efa2b7c41f883b107a2b2c56d8ad51d5e0b6c16c8f7d1f0b16ec5fa4eaf9ece2b843af881f1d5e20727bfc2db05b23df27b3c77915ba209c3be8ade840308043d44ca1805e1cd42128ca11292200a7a3c9591ab90076017801c9e3f0fc47bf4f0d857e076c1064f03885617d277fc14b029a0852037c06f01dd31e600b8c789def13842514ef392963af64f488109d5f100c2de86fb1ef93a3e56481db158d39d61e583b69a83087c6a04e4982920baa717c7610ebe150429b811501f53896017881f1b36206a702cadb22c62b5a700ce491686153c5b04df5815212926f2c7cd1bc73d946dc4ddf80fe08d48944bb5805e2ed26eec11d0555374e21884af12c21d741ac83571206374a6e7c2e71b8137362e48dcb8e06206a6e0c705103936ce0e0870e9b5f0754218809900fe12d411190b111f6240463b8d0111d611542a18cfc9b4f43848584d9f8ebe060c01787610ebe13842db84a510363fe46cdc149104135e601782e91bb535d605684a49ae700bc7004d538fa23fba699c64b1a650bde25f82f699f310cc67c4c8583aa32124ecc22313b129ee3c08a7a94bf1e2c52f470d805e044401a470b8e16013c3864d4d8ee64602050c07f014134fe3b990b89a671e4c86542f7844e0bda67dc015212533e60eb906698ff1dcc63f4cf580263bca679c64d232d33b63668d3e99cb1e447ef4ce383ae433a63dc77318f5337e3b9908499bb1dcc8534c858446337263ac0571f2931be3e68fca8ea71e543a94c5594263bfa1f6c78d07d9309e3b98d9a950f1e3c85f49d98f2a2762541c78d21fd29fe25a9130852708cc1494a7b8d86410a53bc7731e0529ce3e88f9c94df12dc7c24a6b8ee63f12195c32b1d1d299e3e68ef694c71e5473a4a5f8c02354a52dc77f1d79294e3bf8eae949f19248594a4b8966430a523c76f21f526363c6912c92ff1e1c81949778ef23d1a482c7731ecd21c63b98f1e8b0b1f2c712452d8fbe381223fc6fd0c850c0e3c08de285e31de461340a589ae4002031c12d01490186199839080bf25dc0244053805e2eec31f4049805e0142018caf90eee2bda017c02f00a629bc0188c6e808f22c44af403180a629bc0178047150635d401840479b8200ba022c24b1f8500be0248047008a3df40178a5f14b6)))) (q (q (ReplayFast.packedGroup 6 0x18046f1528785a60c7a942c319063a091c0b9448192c623ec24050a3888a428c707853ea50715b422287811e5e35c435d8bb902260474851853f1c1e11d2940c84910762ca47208b96a4ff1bbc3788048a2db45b493dcb25105a2e5293bcd5d08a210cc5a85203879e10aa4fbc42713ed45c621c858d0972121230fc4eb0c3d388638386428f1302a402447838b6e208a038c78900e249dc57a8e210f062bec901927b15ca45c493ec83b15f149ee3c4807124ee212457a4eb381ce3aca93bc78900e2480c3c18afb1d171bcc78c478787fe1e1632e863880e31e1c038878524ee3a2c90f527985d216f4412461f8f02198430f522b8296086a90fd21f0e0e1c24379804916b20ba4423881f0b7a2d4a90fc81d10360b9c16b82e92456410e2dd80489d1749dc3c280710f0e1f4c5ae921f102e204c745883b16a62d642dd85bd0092190c46c9042a43f49dc3c380710fa62d743c2921f0de620ec5ac521fa43e208c038521f8f0e49dc03882d7102a487c58c52778f0a01c493acddb24e21e74732ce65104549c640b881324b949a655c865516e5497610d84a10c85376e6ed925d0b921c246b9525d8f3a2094732d21d04351e7617382e91cc91e16934878515ae2aec11d878716aa01c49388b6f0f3a49cc54e9275170220fc41d8b1f16fa0b5c8a08bc71046497437c8b45009202b46255275a40a28141738b1f24de21245be52738156138c67384a90306206c1748820a4e349a43c28071107a212c5c08a05163d49be4ff8e6d24db0ba402452698f0a1e1c5aa80710b6e2dbc934926b907a2e02934c0710f0a1e1c5aa85c90b96012417385b716de49944238b7ca4cf151453b52658fa6498e37d881c9fbf13647ef526188e615bc043525f8b7637a289ac7d3226949763ef87dd1612338c5b1525b80fe2bf467c8b26a43b02b490e5255899a1324549523d85d23e02283c3351aa501c63c1878716be1e145c18071247a086c283924f165249543b18761109245bc5c886c12122385c3ff45078f061e145c1878716be48f410b821b0c8648fc2548507154e091c27192579652212c5bc45078f3202dc3c3878316be48f43c28b8300e2086c321923f0952110c92b850715c22d3c25681c1042e08742238b6d0ec6094c92882cb0616012458983f719c617ec5cb92598afa329a92bc7870f062d7c91e87851706086c321923f095218fc26f866516f2211c5c8523d8f061e145c1878716be02b4038849f247a2e4424a849d0ec6211c424883b16f22ca45cb8ca5194d49561b3925385ba0b7c0245251815a0b5410d524f86ce48b616a82d300913cf64e4893d8f42309a3cdc0ab127901c63c1878517061e1c5af80710f3648b45c8884710922de45948089011602ac79e84e302de00cc08f84a5249317fc2da842aa45b1e6c03887830f0a2e0c3c38b5f245a2e5c8b7883d16f24924044524d859609ea916c79b00e248b408f808aa45b1e6c03886c110060474045479b80e21e0c3cd8b2922de2124425877f17222de42bb91850d82200c82bc11d054d1e6e03887830f0a2e0c3c38b5f0f362de4423883d17222e5c9168247249a1b0482b8802a49b047c043522d842e084c05682d3245a48f23cdc7830f0a2e0c3c38b5f0f36492679e8c89803e361a3cfc42b0bfd1e6e3c1878716be1e145c180710f3e1e743cd924d0cba2b149248b3d154e135c570863f069232243c08d2108d9322600b80730e9e1cfc199837d191224da926c783154e1e1c5af8785170601c49248b3d158a005c26b80730f3e1e743cd8b9110762e5c753877f0aee11b4199924d0c7e18ec1a4836706fa1c4449f82d31f2722c47c9821aa49b182c1a2924b9292200a924c36518a62efc05685b50092415c04382d30c7e190c08b831d0cca431a038c78300e22b12920c83b172101c63c1878716be49043c28b83015a01c45c89247a4723c62038c7830f0e2d7c92080ab154e0234423884910762de45948b97014a2d3c3c18a43150a2b843c28b83143a1e1c5af877d1c822f4c5b68b1300e2097c59e407180fe1e7c3ce874f0e9a1cfc00b80c3115231dc3d0845508ae3434798854d066a21ec42a80ed00e149063cc92472482094c10b52418f061e145c1878716be086c16a82d300920d9c92084aaa48f1e0c3c28b830f0e2d7c79e801f127a2ca48b7884910962e445bc84e3094a03642da85b902d617bc697821b009248fc922c1bd0e71490e1ce851ca483190c91fc403029a3d660e0804882af055c7ac523da472190a91dc7010dfe012291cc6f50dee012291bcb2910922e4291ac1d10e7548ce26b8b4ea4631bcc4114e6580921c1c732522f823205c2916c367009148ae58c884b16a548a641f8b8090ef47d4411401b90ee006a8fac6fb23e9489e00e8398a44b00d41a2846c9a3b3474061522387e60da2910c4ef1a4211c290fc83f1bd22d7290ec7070e120122745c83d1d16207290dc3610951486617087df1049419e2d99066a42f1e0430f521588621e344b050ed823600d23fac3d90fea09f401a48df8cb2237a1e1c6e321d90dde1e18376a4270b6c40e52118db61804679520f8a5a47d440e520d8a9e148a1ebcdc7231204741eb8034a417021401a520989b611a2903c5770efe1f4c40052058fa6060a901c7850f122bc2121c243152208ac5464243848608c45725201971a) (ReplayFast.packedGroup 6 0x2b840eb823b220a272446f53e384d23c5a9f0c16d1faa14ea9efd0010bf13d0e7a18b129947111c65153dd96222c1c2ab8b00a54b4a945ca4f459e8a2d3a9ecc5b327b214e29edcb950ed22e5a9ecc13b0bf548860429220a7af2b8411b8b28a7ab1f841d985af0a6d4f4e5b7885b16614f465aa8d6915394f3e6998a88a79b2dcc4248b1ca7972cdc5508af525623862670cb4316a62b546708a9aa6db06c45ad8b4b096a2a8a0d8d36d167e130454a419b84e209b40d8819aa7531f149d453c9852e2bf29e3c6ed10454f1667289c69caf044c72b53c3939a2fa485c53c186aa42e29dfcb0315d62c641578fbea77b2b9c6778af0a2ab04748aa432f968a2ba41978ab2a65b4b849968b92a7772d4c2ab8b3ea7732c8c1578af4a7674ecc57453b783b62bda9dac09d19f54ece1578b16a7632d745a68adf19c22a929d7c04b0e25383e1fe8e0ea75b2bf415c8ae2a7571bb440e53a9851a09c29d3cb5d170233bc59d4e8f9bae3a3a9d2c2bf15d14e8e54b84bd15254e8637b9398a73f2dd455184c716952e6e5cd8ba1158d4e7658882bf15f14e6e58882b3164d4e660e78738a72f4e5c36a86cf16f54e5e5be86db17094e565c78849164d4e3e2e0938f1042206a9c9d39116ee2e4c4258b26a7234e44592884516e94e4641e883f16394e3e2e092c48a5314a48d384030e254e369c4938b16e620dc58e538b906a20e4591538996f22e444268b28a70f2b145708a6b154d4e165c6883516e94e0e419882f16454e062b48034a6ff2d342188b5ca5eb4ccc97a537d96962d6c59c84b116962c3c5c38b5b16fe2b742188d5d0c02075c810534f904e2c4c5c18aa715c22cf45a7807f047a4d3c946537b960602645475379a59e2b6a9bbcb8916762d745c08a4f171d4dd604c9196a6e7070440d53718eda1dac567536f861617f29b6c4cd09662a5a9b5c7dd18a14da65a493679686213458b53658ed608046ae5361a6c24d8e8968b8d10862c929b0cb27172621245c7535f83b634ca9aec28d050e2b2a922c1c124894d6e9ab8b7726b320e45935357905a20ac58e5355909a2e3a9a9cb7709722d729a8c77f0ff94d3e0eb8bf2a69b1f940fc534b86aa36e29a4cb8915f22e047728ac2a68f2c4c5c58b4f17222b145708b8316be2bec0eb92f8a68b4d145a6877315bd4d163b8876f159d4d069a08ad0a6872c2c9608ae316122ab46998b0ca6832b6c5648ac715b22b3c55492fb15ad4cfe4138b89169a2d745c08b3b0862484299ec07125d22e5299dc4bd09662caa998d331169d4ce69208b97172620bc5c7533787920d1a7dfcaeb1f7e2ad299acb0f15ba075c1365333a5564aec4218b28a6632cf42588b5ea65f2e2c59e8b9116be2e0c1aa84310c021b342c4532d8ed61da45a6532b97161a8c5c852ef968e2cfc5748b2b168a2a549778b48a6532c6458a8b1f149e2c8a993c1d7050a09b2992cb970f162e02991c04f05d54c8636d88109f973f2c56b531f97122be456f8b5d17022a9436d931d93b23654408531b95f60894570531997121b6c5c052a3a5464c5e591884516e54c5656d931390862b2a988c4310b114c3e2618b52a61b05ec5e14ba197422bdc10f8b2497432e6c5d0530b90622dca984cb9116f2211c5ca530783ae0d5490a5305a60a1f2c3e38b0aa60b2c4c3e78b8aa60301c49808b94a60701c45bf878b172949069208b9510522e32980c78d16b54bfe5c78b27109a2dda97ec9e716221f3c5c452fb83b64be62188d32a5ef2cd42648b46a5eb2e5c5c78837164d4bce96f8afb0f262e0a978cb3b17122e045ae8b8f154a4bbc57c50f196fa2afc59b8af5154243c45ac5241904e4902977c099214d4bae97592ed8ed21dc456e52eb97261db456f52e980e21e3c57b52e785c60b9402452bb90524aaa6c9cd931dc94aa695492baa5cb26dc3e58b10a5c7070434c52e18ed21dbc5a552bba5762e5a96fc78b0f1e2bc296ec14d028a14e629c87630a794b6e08880faa5b319a4959d2ad25654b5e57092d5906a2b6a969cb9f16722d6c25b8b74a57f4ae45ca92bf172d352670f8b5f1706352459e52d195aa20ac57047ad83ae1eb2967cad715a22b645278acca59b180431652cb80e24af45ad52c9969210c45ac52c7968e18045a2519ba3362ae2962c44709454b0e3eb894910094b06581843116014afe41e8b78a57b01c43c88b7ea54f1f742e2853c9c3f4a9c70f8b5ea5771efc3e38b88a5734aec95c8b92a577209c4188b76a19f45b48674f759eea2e1a95cc82b16e94ace9598b8ea56f2e5c5ae859716ed4ad65c88b590b2e2dca959cb97106a2dda852cb5917222df45c292b10db64292958cb7d06aa2cda70fc78b1c3d4ab69568b9110562dca956c82925594abe5bc8b4f095e2d7a956c84116f14aae5c8882d16454aa63df87c117154a9e3c88e1e8e171c2c20252a596b6165c5ba52a39086210458e529fa53e4a8454a84bb16854a8625784b515354a7e5a98b3f098e2a5a94ed29d0f2a1e4c5aa529d95d61e44578529ba2622e3c5c9884716ed4a660388af70f2a2d6a94bc38d252b0f3c1a35293a3721c620a1cbe7040902d60a180b49e1b1e3c78652919702153c5b146418cc61902947c033055131963f18c64a0330aec15e8ba8994f4064653528d80e208f432687a8a51705e436f862ca5130f3c1ea85fe9bc7)) (q (ReplayFast.packedGroup 6 0x4f9ca33853b1fc22a9c83084d50952135c9a74d31a5d64bf4698931b17262c445c48ac316762b7c0eb823b28c6306c26a84bd154a445c5ae54639702180436d8b3b139227344a58be9085e297c6db834916ba16b488b84ab0946023425684d728dd4c6e413931b16fe2e1c5608b3915ba2c3c222878108da13bc36d81d7051a11d426b8aa300e62d6c11c8db7182207a2752d2eb2606150c75292bf0ac6518c5ca8b13172e2cf45708b4f27ca0a342649117269d518e97592fd2636286c5208a8117022e4c5888b8915862cec56f8b4d03ae1b6c300823b0992237c4e489cd138e31dc4a58be918ba241421a843114be4a2c42c8b5d06a63e1c5d49117102204d4a37531b904e2dfc5c38ac116722b745878b4b0db60a340eb931b1152263ca318db706922d6c22385ad222e128c2558aa3095a023400b807f28db08e4061531b8f42441453584311546445c5ad4ea5a5d64c0c95f85631a622e545898b97158a2cf4570931b169e0a342648f5f11bd34c67478d311d0251b4413899717022b0c57c939d1d4934c67478b7f170e2b0456e8af7161e0884772817b057e34c2679c60d19e552568e8924ca9272fa45e142b985722e529e0c1d5159a4f045544bf58b8a2fd2a48cb3b06aa2d72a47c6f90e71523637c88228833106439c548b806a52261d8918e99e733cc3be93f4a90f159c6b8548582f63b940ea8beb150d33ce6799338a9070d246dc5481971236e45c74cf399e63474a3c804901f20a0416790cea8ff0534140547d88622592a3dd3810a75435686a8048a8f31bc4713547389c63e5299fc2cf0091469e7f084aa9a3b0ecc37791a699e719ac30986451a3a162c99f8b8317162e5456293db0c024afc86785af0b5a16cc02493c305ba073c679842f1e8a1e042b1846d08ea13bc7c8828099e72e0c59e8b5f06aa12f46778cf312ce23ac36588d317d2273c39c8d491a12101c0c2837e9dd30b2c77453c5859a50da99fd4731a3a162c954866b2606184c32292eb267e11143c093c516fe2b0459c8b93170e2b745ad86db0c020d546db898f0f42267c95f856308da11d425684ef00e616247c88aa30eb614fc11c81e9073a1fbc34353c58c8a4c0c2c5933f0c2651dc4138b8117122b0c59d8adf16ba1b6c11d8355278a306aa3bc445095a2e7ca3ac56308d93b362588ecca8e734742d692be9a3b347495f5471910e239c0e64d1d9a3a1e0422286130ac6325c236847509de3e42a16c6db0b11509ea1684c5284d51ae55c8b711dca2bba68ed2bf0cd64e04867946b219e4e0499692a90cd60954322844727ce519c1ce8fe10956128c04684ad269a3abca388b83169e2e545628b3d1a3a2a9aa38d32d28de286451f8b7f16962b0459c8b93170e2a8c36d86010472005c03f80c3115222b463b899f17d21a1c348946313861fb43558199069e241442e88dca8df209c5a68b8115862cec5528d1d8476005c946807f1a3951b64139348a8d73984212841f282a3562a34c22103aa05ec66d546789c6407aa32c82d17114e062b29380a8c72dfc52f8b86a8c32c9414b8adc938327047a1545f9c220122a2ecab516aa2d5c575817b2599516e0388b7f0f262bdaa2ccb4308222caa97ccb4315722dc497c8aeea8af17cc18e5455956605ec5745453a59a18cc1aa8b34a8a31804318544f966a133c5b850938f22424aa26cb71289721345905449a5e62e0c5628b8b16522bec589930d288f2fac7045445a2ca2b5a849cdb706aa424a61ac777186931463bb8c50a8872bfc5588b3315ce382458a530b905e4c2a9e6d201279a212ca20c847164550fe76a8b1116762e045ae8b7715f22d341aa859703b64852a1ed0c710394ca69948b20a8772bbc2ab8ae8a8732d245ac8af5190a2a82a1bc1cf063950d69ad8b9716f221145945433a8622cb42658a96a86312c425a8a92a67f4cfc5c38b7f16722d2c5ad86010db64c42a17cb4b08622d6aa16cb2b099e2d0a691cae91a462a52a15d237172a4e0e5c68837164948de9c19236a853495c5ca8b2510722dd292bd257106620c458e531186aa12c49885425a84a2cd215ccaf705722c92a13c4c9166150965a38b7b16ae4bdca11c43119dd50861fa84030e714fbe56d8b7316b22d249f78af519ba2a82997d331265d183e3078764a83f2bcc5ab8c85153d50763768d50a8374ce42d8929aa8332aec36d8abca82f1bec9cc541581ee00d2845c77f2115504e5c88ac515f650460ea8d32a81f2df44148b82a81b07546f150c1a1824a6a7e9cfd311154fbe9f78b48a81703e42d98538a8132ccc25e8b54a80f16c42fa49b9809e26e2997d32f169d501636a8632a8071dc456d884115a943c659b8b5915b62a8425f90f0a7ff4ffc5af54019552363c56353ffa5e62e0c5628b3d15c22bec553817b002e088404c84bf21e54ff64218afca7f71f8434e53f99a7e0a3453553f7849641ca9facfef0ff94fce3828048a7e32c7c1578af0a61f4a8c97f4ed59daa2cb49878b3ea7774eec5ae53ef971e155c5b953ed8fba43029f5c4a30692297a9f4c36b095138260bd8e08a793058c1285395a6ba4f24564512da25a4e529f3c4470b5a14da9e1d303172a2e2c5c18ac5167a2bec5af93db0c0208bc25e93a386aa4f0c684504da74641342608b2ca7cb4cb49818b13172a2e2c5cb8b83169e2b1459e93311e8a) (q (ReplayFast.packedGroup 6 0x15ac41149bd8c0226f2a6ecb59170a2bd4a6e8abea9e7043c9f25279903e07049365191a4f24642a67d2c9299e2bd2a78c2d9080b0b6c024438b883601343ee8405254e4f941c5810f0bed53be5888b4d16ba2be421881db117953b65a68b5d1ad62b7aa75c7dd17e953a616c8822a9cf0d54a6f54e5a9c2538e936881ea9c30b9c40f54df9c122fac85c54b7810a0aa418d53c98fba530296dc77d0d8252da873c28300920c749e48318992f158c64b90e70bf604ec96d54dd8c0225baa6dc7dd2702398429b8425083e0edaa6cc13f05d5535e58094551cfa2ba273ac53b1cea1502a6acb4528aa348aa60c6ed211152663ee94c0996f1f14a4c456b8ad62ece65b90e7028a4b6a35cccb725b6439a0fbc1f70c6107fe3ee83b30d7207fc5d954d38d6e4b8aa68c6ed1bd11ae635c8d1ca9671f74a5954758f9e51d2a67c1db1295533637d804892df271c5de89cd17d22724038822f02f6076c4b754cb8d96208aa64cb4d09662d72961ca7125862972907c2e1241d07f631881fd1179531e5848b0315fe4b0467754c5809a013c37c82eb104552c63ee84470b8252c45fa881f0df6238402454c197ea5302a61c2e71039530640d881f297f1bec93648e18b821f740a481450a8223848d354bd8b6215a4a5dc16d0bf552e63ee881aa96f3fbc48d54b58fba2074a59cbf51af152c63ee85c1103552be16d85c7104552b614182a103d2075c58950a39f22428aa55c4d3099a2d0aa54c75b184d529e56a84d315153a8e3e58ea292f702142d4455f805a25ec2af54a5844a3452a51c565084217d24c8c9910ff952863d0805ca9370b0c40854878de21a6278dc14d1e3551d60eb88bca8df075c63d546792aa35aa9f2c0fb0a794f6e481820aa70723ec102534fa3a20b3418e52c5888a4b128f9d1f316054cfe58381d715a94b163bf846ca587016c02a8a6506aa0dfa4a8d1d112a14a0668e9479009149563f0918f04f20ec48e85233859a4cfa211c42307b525463f0827888272544209506b8f9641aa8fcc015002618c2897c16f13ed3a9615088029a63043c0b84bf3884e137c2fa412b82561f5c99c812b0fae433c95f8d31158a19ac9ed8b97172a142470687e50fc21d8c3af8613260619145708ea5051a075c11d912f27ca51dc87387a900e62fca897cb3d0b5a519c55384d5269e135c2364d3182561f5c3f287e10c26191499c866b257e4c0c7528d30a24f495454a84d51655445e57f84c91601430e58486db161504ae09590c3172a4a047208b911ee650a2888c3b12585430e0958e4128523dcc91b93829f4301342d98d589ee71b04a434cf38c0618aa095c12b26712386255838b094907fe08a8540816712f41aa81ff016504ae679923302562e5c589866b167a1ad49818ae1257e075c1468b95158a2b8411d8d1d0c8a2ec471387a10e521bc44e48049183616cc25684d5219e3e54553412b99e64b9491986b50cd6007c30993030c8a4bac0958b7f17262b0459c8add161e0a3495f81d7219e430c88888e116b644bc88b88f1031236347d08239154605bc893821d016602347b980d6a22f347448489eb266a038c71386cb0e521bc440880490b160b540b3814f192e17f4053850491c32b7458781d716722b0422385ad222e23840fc8aa311da23d43c0801704724b144638d0116964cd403f80e30186150404691a6a2232b745878b93051a2b0497586b51a3a0ab4407880d22222d6c897946f043a08e4551816f063e0c6c0e782a90092044c2d991f8a25f12b42588b4b088a44baa37c35519ca40ba888cadd03ae2b0453e8a3f14321ad468e84470b5a445c4708aa311e623d400b823911a6340488892c506fe101c928804924fe4e62a31c21912a6518a962c4ad09962d2c897c78128e94446223834906a60d3c96284ab1f0e12b4046911110b1430e9818b0f15ba2e4c5608b7f15ee05ec15f82211cfa328e82988fa91c3111c88b8aa3047229ac0f48b4b00e61e04897412ba5d633cc97292330d6a3474339866b0e2e4c0c32292bf219e430c4188833104e286c5208a8117022c445618b3b03ae08eca4d8c1b139227344e387a1120e2fa45de8f31293a04ac5ae912706aa02e4672885b016618cc40785a70b4a180c0bc804311c233d2095cb3b1702445c5529127002e11e411d8c1b139e34044e38c5d139a2fa44698a811482286c284946f1022328c095825d06a60f8e1f1837e825704d40954ca3834a05e40248633015a0d24651546f8476306c4e68be913921e8468680171e62273c68088d305820b0ca37835306fa0dfc31583c10c063ec443f885d118201d40af80c6a8df005c11d8c1b139e34044e68cd30432010c443895311d222fca3781cd02be0d3c0c78c29293f01d467a549d95f24e745ee549b89aa12f42648aa516ba2d342d6856328cd526614681d704d5525e11d8245151506ae0bc81aa825704ac062546f848a005c3d489cd11a6518e1be837f078210529e1c5a710214c6e556822f15c548ce309864519e619ac95f8ea5260634c45ca8ac5167a2b8411d931b2466272460d84d5097a2a9c88b8b5ea4672e545708ac504762e5c589828d03ae2e2c5c192eb26061e8488281e9085e01cc91993e50f0211d2919c5ad27ce445c7f0938724664b1298dcb9715c22c4c1468b3d172a191486792bf1d4a4bac9e184470b5a) (ReplayFast.packedGroup 6 0x1384ab8cc5f25e94fe60fb87790c264fe4a9792d8a7f3387c0fb866d003e5524322934527f22c445c78b4d16762b0c5cb8b5d15be075c1aa92e508624acc97a8de3171255a457c939d2af605ec9ed8aa4aad31f8456f8ac30cda2cec3bc954104922a94ab49543213e0a0cab953f983ee19b400f954925664fe4ab8957b25e955c67478e1f0c8a55bcabb957d051a20a45a7957116bd55f65898aff0daa351aabdc4fb02de09348cc804d22794fe6aa493f9256555e63008f64aaef20a4570556faade2b6a9fcc1f70ef219b4aa0956d2ade20a45898b4f16be2cf456293f9154d55d611c81eaaae705b418d832105a6074aab8d387167a2b1469f8aa6aadf2c345ac8b49157e2cdc9fc8aa0aadb2b84ab5c82915b555a634e8e2707661c4cab3c2d304253d967b2885a91c3111c3ee88e0aacb02641b95563931e558661287f2aabf210c58a555d971e1b545cb53af809a4ebaaadd4ed154955665a78b5f18f62a9aaabcb59169231ec5505555903e206c9918db2aaa74e5c3668b8aaa5f11142b184ed08d9425e94e92fd0fba07dc33695490c8a206c3658f59212e1dbc4208b0729732dc459886012a5d511e94e8645161a2d6455f92b115ea52e40bd8633288e2c8aaa8d4b9261d425e4208b42a0fb425c3154f59961a2e145a486010ede41f26a3cb0325822ab45718a8f06aa05ec70c8d470c65238640f8c97103623846e68f58a99f210c58b507d957e2bd4a67907caa9f2d0c4208b48aa9b076c5734417903e105c40d554b8e060122aa4c66903ed551e11c8cdeaa8b2e0c4158b6ea7f3075c9fc55439a7e29aa9edce19013208b49ed896aaa8313ec75a50b783b642daa9fc8eb11c954f625884bf152954ee0b784fb01be44f40a4831aaa5f2ae45a98b4315de0d54218952ea03b407455a53a5a74a2c028b0c4e1088e177c2518fe122c154e65af86db16ad54ae7e58ae0aa472d1c36d8b4ea9cf2c4459d8ac3164e539c57c438b91761d745f4890310b6510a0fbc12b0fba07dc1c592f70ace510635d8d70a5ef534497b8b8d16ea2134a5c8b24a5ef5344a2092f7297352e4a9184178e0a1c0c202438b882e4d8494d81f702561f74a95838b218353c4860552b882e19c2a6dc4b31691105e0fb812b0fba105aa3bc82329e24e4a100c4b30402292a0fbc12b03ee51dca878e41279952c6583884b15f951de09592db03ed5106424884b16e54bdea208b1c992f1f7440d952b103d1ae636385711ae115ae4258b1e83ef1ae433581f7025615ac35c949929624bf432286130f0251dc64b94dd26364bac9d192f724d54e8e5ae883d16a54c6e57c883d15dd4bde97b883d27462e2297bcab926362dc264bc7dd29721ca464b41f78d7219ac2b5864502561ae4a589499265a536c41e92fd25ee2dc45838b6f16a607dc57754dba5fa2c445ae8b811712532457c93a395864c6e300822f12de342297bc12b0ad61ae4a58883f25ee54e458f52f78ad620fc09586b929324cb4a5880710c8a4c6c5ab92f715e62af4590822f02f6536c68486cb139a2fa4a29531ba65a04ac2b586b9293252c403886450c0254ec5818aad26362bfc88b93a315c554ee2b5883f265a04ac35c949929624bf4322953b163207dc572553b82561ae4a589539a9b61ca49c08e60a9b7436ca6d41f78c0201c40ed9539086212cc45d88bd220a2fa44e389630f5208bc0fb8ab0aa732acc595822f12de12f468454dd96224bee41e8b06a4d749ac5b74bb3884a159473041f786aa07dc4b246b98ad64bf409587dd0c8a4a6c9b086b9176627ec99695012a6a54dca6e883b16ba2d3457c92fb158553760388b5915ea53745a48abf096608bc3d45537961a20ec5885535970a20ec5c45531a9fe52baa80cb7d10762e02a72c3551bc5439e0fb8d088ad74bf45bf8b870c025404a988ac1025652c45ad92cb16fe2c3c3ee86450c261e043358b390ad61b2c39586fb0e521be442d8049192e53944c7939315ee1e8416d81db25d62b74873822103cd15ae3c087dd0ad554ce1108adcaa632b0409594b116b62dfc3008b4b265a10c409594b116b64b2c5bf8b0f0fba19ac59c835529d6539457b952f83b654b67b290b8aa032e4c5c38b7f161e4bf409587dd26c64a6c5c689fb15ee076c35c8b4b265a2ecc5ad84311a662b025d9c7dd2a02206a35cc12b0fba184c3c08bb30d7253fc411552ba2c636ca8b0c53722c21502a94c1db1b89549e04c822d041154960eb87731bc5548e3ee881e9d1b241474650e3813a01e48715521921209b2790d2cb1e422d6aa8fcb7d25922e14a7d8adaaa3b2aec55e860115662ad455e8aa9086251d2a8dcb171596309c548551987fa0edaa8bcb7d2a2b2c8c57a8e09157d544e5bd8b2115e6382455e551196ae42c454f534b96122c3457f8b0b26962c0aa87c7dd0ace37a4a7f950f0ec2355c40f915b2a2236caa87cde90ace1f74a87551187fa14e2a87c53707fa36cc40f550d96aa1b345ac5323809a4c8aa85c7610d2a246aa84c2af2161541e5778ae9158e29dc5465505813e2ea2a81cb23050a2b6aa80d1631b66060aa7fc04d00961c3a35cc5630d712ece2b18bb2a9fb427c34a856929f90e2e38183b327020e2a72fc7dd0e06397a833d38120ce14daa7ec0f50a7153ee3009474a2c71f742009162a9f31f74a7bc78106bd53d61d9869e8ad7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4abe9a2882b25a22bbc5b88a9b057e441447d89d891231de45bc92af15c22e2c2ab828d0c02433445e833313ae22443f954fd968620ac5a7546f8fba207c5e38bf508095196a328b27169a2c44a89877903ee4d1456f81d7050a51bca7e83a7154a327c4798be925ea1f7499587b109ee4ddaa7ed4fd25e951bea328b2716222b7c14281d7268a2d345ae843117021e44a89877903ee51bc1d387b115862a9427b8a6b2b3e23b497e8b890c0222f2a37d51328ca2d745c0877903ee55fcacf879117121804a7350b79c3e2e0c5c58601216d5196a32946f25e90e9e27d83a6a8df51949a295130ef207dc3ee93ed10361ec40e084f729fa0ba44a2946f163e2bf45918b1716322c5456580490f8a10c41aa81d70e062c843c88de2a8df544c3bc81f70f665194a7e87b127da13ec10e959b28de558c5ac559b90862c32a37c2e90fba206c9fe935d1b660fdc1fe95552b3634c42a194bd28de4c4a698c5fb1a6214e2acdc84315415556a678b48a9fb1de40fb87b109ee4fb43ee881b0382555417594fd2b215196a89877903ee566cabf95a31d36567cad295a71c3e26dc9a2946515fa2c5c58a8acb16522c8455784310ca2075c30086db1ec9519670f9465105a2c4aa32d34528ca5672acfc7e10d6a5642a32c43126ba26dcacf9465105a2b82a32c1d7193e23b445e860128ca2e2aad1c1f72b45569e58f882d1705569658c882d16bd08a68d382291515568e3bc87b30f6213ec12755a1905a2beaacfc82d154d56764168b4eaaff13dcabf559b8ef207dc3ee93ed0f621ecc5fa84fb1af2093aa89d4352a262c9c5c081f7261e1f745888adf050a4d145ae87910ef239ac40d92fd17121be493c87b30c0253bc10e959991da255aa89d5132b2f2dbc4228b1eab0f0cd467a5513a86a07dc3bc95872a261ec4acace9b0a01544ea899593960e211457e5513a53a56343b79587261e4d743e28e8f0fba1de40fb8e6b10361bec37c881f05d6051473a842f1dda074439e86a10d8635642a187f313ba23f447186012a25564630b958fa66e1a72ac6cb43108a2c5aac3d4352b0e4c3aac5ca91055e2a32ac4c977049d561e3bc81f70f6213f43ee881f10361be46bc877903ee3602ac2c4fb2b0709343dc558183b60a341118cdeaa13076c1149508aaff109ca8cd3810be942de7a28b3d16be2a9c57d8355216d469e10f8223152130466088d8e9c5f1f7422384e5009205140a491a70a8103ee3b08e2f2a3200cc1e580fb0a7555f6156826caaf30f641e8873caab34b4441593e515f62b141109558aae755145c053e5851a4b42470d2b7274d07de47081f727ca19a4ab995778fae1ae43bb8f2f103e37a46c586bb177254646d98113254d55ce7f788e0aaa3075c3b9843118f62a4c54f87cf1ec955265b7884d163d52f655f8b0d15b62c8ca81823303ae555a9fec7031af14f960fb88e10eee1f5c9f285671aae1ae46c586bb177214f608981191ab214f41f885faa7cb23840fb87d718a219a49c653d996561dcc5664f339aae159c3eb8f3312922ffc1e993d927c94fe627e8eb49e931ddc7a45315906a2d0a866d02108a140765a78f59968620e458b48e183ee238480e87dd0ef60d7a470cf59170255245be81f7168a1dbc80e87dd15ae1de44708b55219a4fb4156881b03824c546d983f710862c7c4fd90dd15e24a746d78a9ca62b1f74381804922ee45864218b1ea19b2e0484bc84116dd40767ac8b812a92503a7acc1f70ef23d648b087dd06bd3d66aa481f70cda458447087dd0ef2191484b93ed055a206c36593f9253a3d645888b3b15862d7456f8af906aa08840bd90cd0c653d66aa481f70cda45844708779212e4fe494e8e8f27da1f7440d81c10d960ab49a28645262a4bf4aaa870f29fe3d6480e90dd07fa0fdca5e93e50a864d04ab7944727fa0a346a3cd4715fd511e94e945d17d63efa9fed56f0c8a4dd463d955115254dd65958a9515d22d1c1aa9374a62b07dc33688e1253a4fb43ee881b03821b2c3228703288e4c5457f80491a8e04fc27d9198a62b4fb43ee881b0e064c5474781c1055a19b49fe82eb29fa04fc8cc84fb0d3a0ec421594cf2ae62ad45558daf151155ce1468843162a2c64aa18a90aadf088411c8a8ca7fb45dc02453159efe4c529fcd3450fba27ecaa093f916222e3c5a68b3b15862d7456f932b164e075c3c892fd050a55429fcc7dd13f6206c36593452ade4fe497e93132ac61e449fe8645299e0a340eb901d2ac65544aaf501da03a2ac455a95791579558e4218b18aaa31914218954306aa378c54f53f98fba4caa84bd3452a9207dc336916111c21f7432293f91d1e4a7484b8b8f169a2cec5ae843106aa4bfc20b9562a12f55248b088e127f2554484b5563a5fa378c5c453f9aa9245843ee89fb261d4cae40f881b1b9e0ba4aa5516183ee1de4309954922c254bc9595161a7f2111c0fb87790cda5524322932b16222e3c5618b9715be075c95992f51e1e458477b84e118be2a943f08349094a2be49ce8239171202348cb532ba68a4fe422381f70ef219b4aa48645136e55cc74792f32aee458477b84e10fc20d247f084a525ea3c3c3da9061043a14e42a1956d2afa20a45898ac515f64cac5c5828d2ac64c32abecb0d17222afc57a8b85272e0afc3008bf8aaef55249595573a7f207dc3bc95492566) (ReplayFast.packedGroup 6 0x25ee277897aa94b01c4a5254238962508aa59c6192aa54ea60eb93a89c131e4c70447ad8f8a1eb28b8c07122e152c63be8ca6928f1f544a354658866499a782c4e31e0949ce2db9272a3470f648d151b1896e46c26e6c7db1b993b1e3c78ec6a1171f648454c1b80e2306a3d4c0710f51270612a89c084530bcc11452c58b6237a22b6c56d25894dae3bd952e8d731f5c35c4f738fae3dca628c7d718a14b963f18280a5771df49b5504d8f324132941c809257547ee3eb9282a30f1dec8fd4cad8ef232b2797c77d1e5d3d2640492e4936b04ec8c3449d893a26d25cdcb9b00364802736cfe715812e6e00d946517365344a144b9b80362e6c7a44db58dbe05f49664d099cda52fa5cdd46500364b2ca588b9b16ea2dbc5a98b1d16e22b5499f876b08621f3c300875d11ee33fa5cdc01b17324b2c6da8b25163e2b2c5908b190ed6075c3e786010862252c4e494291cda52cc6848b9b297f37a4a5f89fea967193c5574db5909636d26a3c77d1a8d36d600d942900362b74a598ba11b6952cea5989fe9b6b2dfc5c3860115ba1dcc9658b5b086251d44768db4aa971b046b854b180362d2c5a1884b162d519600d93929e9352c45874d1d8d6a3472799c6b51c4d006e0fb801b28ca3cccaa58f490eee1f5c2b38d571b16385c35f811302321ec429c85fb09ee0ecc215556d8d765642a24cb832892192c56255578ee63a8a75fd29f25922d6455092b51d7d4f469e88af0aaa32cfc58b8a952a122ba2799c01b2a9614f63bb87d70ace355c6c58f331c2e14f4153554baa96519400d87d718a24e32aa5c01b0fae1ddca328f2f0d7255dc3fd9090aa8b07a4a5cd47511d9519600d92278eee351a71bc2851c5f51d44768c9e9a8f1f5c35c86c121212fd671b8b3e8037006c3bc81f719861de40fb8bf50f6132465f5863297eb489c6a382490ef2006c5fa824d043a11e40fb84e52566304697995731d1e1de4acf8c11172e2be45618b8916761944a4e8beb1dc9304697995731d1e4b44a7e8c11051a52e2608d2d11c5e20ac54d8c9116e22bbc55c8a6b0c021b6c3288c109c5f2a9c59e8afb158a05ec3288cda97eb07dc3d88bf50fba206c64b881f1b9a1c14717543f8ca22b0a6a3cd4728692fd63ee881b103e2fd437d8e2ea6834d043288649157d4d0659b864b1561489e3bc81f70f65441e3bc87649a8f006c3bc8df69a870f3430b443d887a350a030c34900c122461ea8616803751943bc81f718424d14a3281f70a124a7474788910baa561400d8b111702286c5408b4d16ba2b7c57c8aa5086212d411180991a8e2e5c9ce8ec71b4e23ec144828b18ee35ac9d883c50abd351ea37943f171d006e0fb95851d1e006c6a38b3f16062d645758ad1152e0a3403f822303d223b45de910710522d7a883d3ed055a3efa6a3c01b253a351c91393412ada07dcac293751d1e0a34883828d2b0a1de457d957f154e0ccc25a807f0446026430b8f4106e6427c2a18b3d02da13dc2fc5375969e4d1e4148b48a44f351c00d922726832c4c98fc8291619489e6a389b7003607dcac28d61268e55ac0fb95851d1e0a34883c82915ea55145504d61a20e2d3a6a3c01b03ee56143bc87dd27da45dc40d87b10f660b6418584f7043a2514aa586cb1a8e1f141568e8f1b664d041fb8d61244d351e94e8d471611489e94e828d2aae489c63d8a9d153e1804aa85227a6ea2d1200dc1f72b0a3a3ca3790b700362cfc5818aeb15a22d7c54b82bf051a01fc11181e911da2ef47df50b7ab0a1de435a959f1a3a0db627b842706da489a00dc1f7253a51bcac28e8f216e4c7c52a8b09160228ac9608ac915c62c2c5479105096a01fc1118099115223ec4b180c321d206d4689848b229e221c0bd835500354c7e0fb958528de42dc7479107263e2b5c5788a9d051a551615f8da6a63f4a740fb958528de42dc8838431136e3a3c98f8ac715b22a2c15f9105096a026447d8963040e122c10e83550f7213dc566531f886207dcac2929d051a4c7c5468af300fe18043ae88f703d94c7e146843103ee561415f8da7153e180488288fb131e4c7c27b8a9306aa42e4544531f8f7208748af8a889b4f01fc1118da6a20f2b3c57493a5152a27641118ca2a16f26dc7478b13169e2b8457d90b7154e0a3427b84270446441c63d48919d1e4d14a32889117022d345ae8af908624c7c5c792b3287f1f7420b92fd17124d0e6998ac2a63f22445ae8b4d16ee12bc57c8adf268a51943bc81f728de2e5c95b92e5273a4c7c35a959f0c2e544c1998aa5276236244ec531fa73a2e0494e934517124c7c3009513287d224644892b3112251943bc81f70fba207c40d87b10f66327415682d905b60934280954b049a007410e86cb1d1e4d1497e870f26820fdc1ca8333288e55141469342a88f2d545ac8ab50c96511aaa2c24d043a553c2188cdf1e6a2a2454f8aa11a662a72448d46503ee51bc9dd88912a8955664158b82a7773a3c3bc86b50c2e0cccacf951327762a3c5808b0727ba4b045648ae3044631fa9ddce8f2b024eecaac8b52ab034b44abf959b10562bbcac08a9aab3720ac5a1557f969e2b8457d9581154d544e27e87ba91235194a37889129732c1c957c82b16252246a32946f11222d4c4158b5e912307dc3bc94651d1e51bc4db929d268a53f42188891255e1eec27e882b2971)) (q (ReplayFast.packedGroup 6 0x162c0eb93690ee64c3c9c687d70b8a171ca5c951f2b624e343b981d7086225dc76a93412b66012458a8aaf06aa508c2c4896112ce1b2c5f4881d0e920b9c57255b3909a41a45988ab906aa1624a5f89b31b9e2bbaa8fc7d716b22dcc96484af12ee4d04ad954b997664c3c3eb93692a3e52e4ad8cb532b17213458c54b98c4e162c5d99369261e1f5c9c6951f0b8e17143bb877303ae10c479786b9050656c4218938d261e1ddc3b981d7109a562c54d90691b9e327ca5c8b70aa3f2c8ca81951eab674ac42c489610d961f3c5eb8b84ab632c7454880491eae2b946e78aaf164252e4535551f8ee6075c55094bd193e150c4768d8b0d76547aac5d29f0ee6075ca1c94d10a0219b43d9821d001256c454d8a451446562c5468dd30f9e507c35d90909eaf32147ab8cdcab630a14642884d15dd510e3668b469767189c5d99443244e2c42a21d4432b5f489ca1a55ad86aa1f2c90a54438c4e510c0eb8bb30b161f742e285c7244e1dcc5bb8b2714362a045ae8a4100921bec40e82ad05ce2be410f8dd325fa567635a92e2a8f723b405c9422a8872ecc9138b4ca80f19bc940c4fd0f612ece5d992a2a18335e410d4bb39766564a833c21d18292ece9ae87c503ae1dc42c586690ef21ec43d984ad043a56345d98431117a1d744b088ed12060d540f4807f1ec225dc74d94429ec32a6c4228a909cbf10ec1ab896097672d4c5cdc8451631189e28481f700364b2c5bf8b0f03ae2e6cace8bb30c022e1c80387e117260a347b0933913f62bdc313816f270217e42fd84f91cbe1af480d842b0a6e0fdc86d4e5fa6721f8472f90c08c4f2d6c5a5843115464db467b8099044623b45de80b91a26189c2454f618a1218048038b93170e1f845ad8b4b161e1ad4a608b951ec223b447a8c8720ce44bc59c959f280e1d84071947aa0cf231c1468b5b15463f946b583330a86185c3b0853b01c644eca0385850f5a2ce457b82ad084e08542fd83150e793d865c386b5161e14248038b93051a1f840eb8b4b1ec244bcacf876120ce4a02a03c8c701721eb440794229ec31dcc7b08aa2976756745cd8bb326fb1f5c6044bb3803656745cd8b0f03ae2d6c5a584310ee62dfc9658b930f8a22f445d89d711da2fa45d9937d26721f845c68773161e075c21887c51296258c45e88ed051a175451f8a7d0a1220244fd8af719ee2a8c0b793810bf212b427c8b3928461924a03537d971a2c3c5c9828d0f8a1dcc5c386a3149e1fccad68b390a862a8c27c901e9767006c5a5877325962c3c0eb8b5b08621f144a589630eba243445e88ed051a56745cd8b7f03ee2ecc3f094c1172a4e04ad58aa3225e2ce4acf94230ec2203c720c53b01c61eb25d9cb9b2b3a006c5a5877325962c3c0eb8b5b08621f144a589630eba243445e88ed16fe39045ca937d2b5a2a8c0b7912f0bf62ce45d9841f2846203c3d680e3076e14e2ad6c28d03ae56ae3b98f60a6fb4e045cd4e419736567438b801b16961dcc9658b0f03ae2d6c21887c511762fa445e88ed12aa0a3417985d516fe28fc50c880929322bdc67b8aa31c8244bc2a18b3926fa12c419a8853120a21644f94e41a9322bdc5ad8e4116720d54ad4d0b9158133de3b98cf6ab3b2e6cace85670fae006c5928f731ae22e3435d88372a1e2e52acec01b16fe56743008b870fc2433cad3d4c126c156961a080349ed71dcc43d8f6b10a9568e3768698ab3b006c5878b5b25962d2c3b981d717261f1421888bd11da2c9414290cf26c2526402e8af6ab030ac499354079296258c1aa848b026a22ec5f48c1f1eca18c40db85aa9c83109c27c94069737006c5bf958117365674720929aab3b56743be894eab3b18045c38d1d257e1bb4a3b558180362d2c58792cb17362d6c72095808ab31dcc040855908a956060eb84310ee62e4c95f87c50fba22f44fd88ed15ee3054abfc221158155de0408454aaa746d44a750e38ee6438a059c64d016536be3b98daea7831e549e053f78f5e4fda6d3c1d51b4d08063b58200a6cb01c49b2525d85ce49723fac7f51cb542fe33590bea61b192c98648df80e2237a7f2c7731fc94a363b6928ca41b10cc90654b38e2e52ca1ebd08f07ad373e3ed8dce98131df4a588c09129154be37e87db103616c42dd881d029a3aec024869f25c60f3484241438f22081c04f809d0285374e3ca8dd2a1531e448544f4b8ee63d2a76dc7cd1db542763ca909c84df1f141374f658f223d92a73c79129cd25be327896ea1c71e5487140b38f2a02caa4ec78b293937963008de49b5f1e546d74d4d80e235329edc79527b53d063b98f40a7831d649e0545da53a5172a6fc7e304fd338694f8ce0a7ef09249fb53b1a68a4ec21bbc4b106ed336e11c8cdaa9a31de487b438f89da0e3a6d3c7731b4d52fe3c994de840301c4100547180b251c2a29c79128a552161199484a6cb12cc9b2525d8e12497285fc77d217d46860bd91a0a31b09248c64fbb8ca23eea848c77d2121327e3b98c9ea6571f6c995520f8fbe483a0ffc5c503fd51f6a78912c9b6f1e446db4d8f8f26363a9d5c79128f94c363c9930ca71f1f749c751fd8fb64eaa46fc4c911bd1fee3fd91fca5171804945485b8f22216a946c4d5251948363e1920ca1731e4c85c4ddf898e377a4b2c07112c935060ea8d409db33b4476c4cd980e233627b4c7731ed1) (q (ReplayFast.packedGroup 6 0x30826b0c779051a20a4ae68b372846258c3d0801f157e29ac550816f049a3582957c08b0ef23ddc334959f283d365670f84f706da1de43368c5f2b0a1ee410e92af273a557456188111b2a5272957c28d105250e27a4cc5117be2d7c5cb828d19a22cf4a1189630f4233443bc875920ea007c9c3821d02de358627d8eb5227933463bc95d691ab16c446a87d70ace362c9138cd116fa2e0c41b8b1e99a3180466886bb170a20dc5904cd18d762e2a46ac5b111aa2e0c58f882d170123562d8860111aa4bd466887790cd2567c6b04cd197161de4334959e91ab16c42d785b325ea180466888d50d6a35865c4882d1641235646a804899a301245c586b511a92ece31380cf0b6216bc2d98bb317063344aec8b4516aa10c470f877316122e0c3e581d7117a23b4146940f01162a745358aba99a32c7c41b882d255e2df25d9c627019e16c42d785b30b162ecc5818b1319a23144580877300922c0c7a48d6115fe0d5425892151d1e0924ab34d6196220db498f4cd196262c0457e947b0fae1ddc2b38801054e04646688aff2846259c5f49227161a1b546b04cd19626334441b8b0ca8f72bf44168b109767189c06785b10b5e162c5d98c510fae159c3bb88010506075c70b82a70232489cae0900f085617fc25684fb2bbe576c3e58b3d28f655caaefcb5f2bbb2c6441b8b58abb71dcc0eb8e1f086225841aa92b1162a20dc59e55d789ee310aae0cb17169e20dc5a44d618c92216a668c4f721012ece0eb8627019e16c470f85af0b66162c9a28bb317be33445ae8b9708621f2c472894b11d627a4a118b3b09ee0db4aae8811273a0924452436d811619bc1b64cd18b6616bc2d8858b17662f7c9a281d71c3e1f1466895cd0862239447594231ac2570459b4d618f8a075c14684f70cda56146b087b8ab9b2d7c4148b58ab8320a459e4d61849250e44148d6099a32ecc5ef9345011619a43e2828d03ae387c1b695b516be2a5c7bb90b715d654e415f8cd119ed56d6218943111ca258447583551e462a4c7bb809915cd35867a28caf270d022e0b7824d09f643bc00f913d01c2012404581cf05a645525efcb3f169e2d344148b491eee19a4ac28d6097674d145d98bdf16be3cce58c882d16b92f7e70f843125ea2f7c5938b970f960acc75189e910221b2c799931897bf10c40eb828d0f8a239445e875d11d623b448194232b6a13ecae0882d162a19a402287b9155e27045ef8ae4ab8325dc59e55b5aae61de4334882d22922c52ab9cb29193e2a9a46ac66f084e23525d9cb17169e20b45a640cf8c4e033c5d9957318a2489caea4f6b85263daaab9cbb3277655cc5c08b6f0fba17142e380492b6256be4208b7ca777565c5c04bb3976656bc62893bb160e2c4c4158b10a7771d5c5d995af0c024acc2c595b72b6a573487793bb2b815736adb87790cd2567c5c48b8b10562dc29ddd5b7253e3ddc334941f27762e5c5528af9273a35a4ae2cd8513b1507e5c4828d283d56d6adb95b8ab5f2ecc9c695af17671f742e285c7176656d462895c4ab27564c5ab55c58c02012416c881d0e0a2e245c2884116e1564e6e080489767171c2e287dd1766564c30080492b8a51345c255c58d761c14971881cab274c3c5d9d5c50b8e17142c592271766564c5884bb38fba18045d980490df6498c0de866912ee4d7639d8e0b9c161cda5d9c04924c60b9c5d995cd16b92ece93182e726ba2ecca0f55cd964e2a9457c8285190957162e385c50fba4b1c02493691767567493140cf8c4e2ecc5b795d7019e2e0cae2882b17015716adb883516f9033eaeb87dd0b8a171c02482d9103a06fcae2929d0ef2092462f821106320c7c08c80cf02e557162e285c700921f74aeb95b116aa2d145848b6f0b165714ae695d998a22e02aebcb1f16de211495795d5aa922df2957d22717012ece31392af1765574e41a8b58aba32c1cadec83516254abeade92af2b9f314495955bdab7a4a748fbc24923ed56f695795bd161a314458395cb90822c42aded2af0b8a56f42c595c52b9e3144ae555cf8fba3144218824d03ae1dccae78b770f8a252c4b194231f862cc2ae7c431049a12bcae6877929e21ecc3da881d0c8a13f4365858906aa2ceaae6c4af086209340eb87730f8a25844208fc32561370616c8dc0ab8b171c2e287dd0b16314494f95c52b972d4cae4cb5d10822d62ae2c1d70ee610c4ae2804929e22a9440e870525fa2e244a58d2912c62be479182491c51571621881d70ee60a343e2875d11ee571454d95c794d62ae2ae2c1d70ee610c43e288bd12aa155c6b589daab7b3144ad6cb43169221045a652afa55e56d470f52afab6e56b45888b072b6a4abaad6d5b7268a162cade95c52b6a43bc76a95c103ae571c5cb95ad1675571e21881d70f8a25841aa8b3d10562cc2877c24d09fa43baae2d5b7169a56d4a7e55bdab6e162cada95b91eee56f2ae1cd6b154d56f694f93452b7a57065af8b532b7f20ac5ae55bdab7a2a6c5bb8aef051a3212adec1d72b7a286c5408a41172e2a949ce8af90f96088c6e955bd8862075c3e2894b1056258caddcaa71ad22beaadcd4fd169956de3bb894eab6b1f74ad9c5c50b8e0124ad8c2d924c52ece3138bb31c3e4a743c887dd0b8a171c02482e724c6547e5a98b19297321345ac4bb3976652e45868b07109a2bf2a5ccbb30c4e) (ReplayFast.packedGroup 6 0x3d92af9c82915e956de9a28af915be07549548b81172e2e3c5c493190c0256da67bc1d519ed573e294940b2702573c1d9948924662542af0c35502f64f6aae7d18f2bc214e2adbcb5d169a2cec21886491ec937de6fb82130436092c89d540b8a52304497a53b596ba2e0459d8aa515860bdc57c4df78fca0a0216fc0f90fca0b7c1404c118fca159c6ab93b511f20a8c8e683d317fe17ec2fa940b09f605c2294c7790a5237dc3bc8c10a82b0d242164c11aae614a46088dfd2b9d304629495732be23c3cadb941508f23ddc33487b30f62087460855f1ab9e55ca0b9c1cf05a605caa91d523168957be50a8a3b14ea2f12af6c3d90d9157ae56f8af903aa2b7c57c8aa52bd3088c61355e7960e2c745778e09157157965888b271586382457c55e387a2572639e8735037e0742adfd3b5230615cc697555980fe031aa8bd5171656131c54955178986134454a442d87320e5c1e7842caa27545c586549d960e2d0c58e8a9b15aa0a1464f54798ef2310aa35c0ab04962222a0dd34116fa2aec32b8b32a82b14a43bc934ca7eb087c1138aa8a4ab20141ed91cc9a2b087c68a506982f6336a810d48517093df683085408ea71f949fd95e10a7d14a63cc852927ea1d4c5a98f7d28363474ae44173863e0c6408c81729efb1d4c5a98b5f27ea3144adf4d49a04229da68ec2d111c31ddc3fa88f88ea71e64294875328364fd43a98c510f3214a468e95b91eee4a7433493450ef210c44708b6f15aa2de45b88b771572466c57781d5220a088447d898f1a2651ac04c86511536544c59848e19eee4d1425788e12ab24d147bb84af11c210c494e86690ef23df4968882b03aa2e2c5628601220a08840bd88fb131e344c04c8aa72a262cf43288d489f1709342804f7d9eee20ac57d48e188624aa494e8b8115be4adc5c48af903aa180447288eb11c2440c7c54d1d9a3a1ad4a3c8049059e49523a9d3f518a256b49fa8c510ea62dbc5be884117011d4e3cc852927ea578ca0a953105a21f9440f85c5232a31449a2875315aa0eb4a4e90688ea710c43cc852927ea578ca0a82d11aa21f9440f9195253a1b2c2c58c51268a12bc3a988411efa4fbc5c28af503aa577c30087c1256225828cac2491ff51d4e218877915be2e3c5c48ac30c02192c8ca8b3b0cda577c6108aa52ade2be404c81d502f61d4c69955e3ab9e4fd2af0c0f7213d50563cc8529282a4fd2aefc24d1f8550563f2948923a2505413f54898d7a5222aedc2cb1fb957663f294d2830310c40c055b58d8638aaad9c0330d9153d638194f4a7eb1e6429487e52ae651bc9fa930eaae750d4913938c99e71e441ab8cf293770d544dd556b8fd250d2ab4cb350ca22af27bec7e51ef9559e3bc86691f4d554e6db8b889efb2b6c29694eb1efa534e2e394b585ca207aa4ec1d515dd51be797941f8d724732a0dc7e527eb14b4a7592e70092171c40f53c9802a0044009909aa76b1f949fa52af81f24b9285bc7e501f214ec733827e86db027c9da408ba55e006c2d88ae10f96314456f956b255e31449a28acf15a22b5c00d85b11c3e16bc2d9858b1eee022c1b690b71d1e2b6430095b4a55f4abc564537d89ee229298fc7c50f962e5a957cacb003616c457082b30f96387c2c58779263e159c7b98bdf255e20444f58d8d2bae4de298fcacb25f320b456f52af95c254ac4a38f5a8a5302842948adca4c71f74ad9946e9767101c2f1452981422ecc294506996e64be46e09068a223210456d4f8ba1de2a927a4c98f217138b641a8ae09767006c5d98adb15aa31444208ade976756dc56f92d10fba17142e395b11ef914a605085291fad26e60498cf4914335a46c295088c4f076ca9f8d688a53489c294455985ce498a294cad51596211456f40a18a12189c0678b4b16fe2c3c29485b30b5e16c4024812b0ab202843008b87200e506c0e786b50de21cda050c5b1172a1f2c09581d716b61dcc5bf92cb1e4226844ee937d0b622e542d985af0092162c5c9941b051a1dcc2188ea312c6508c59c81d70f9622f447689e914fa28640e784271c5a1cf436586f10d4220445c387f30d120afc161855b0aba065443f88a1014207b22acc0cf0c4e14a42d88b95164a433c7b98837171914a60678b7f0c4e15643008b8717663d245ca89b925721df435d894f27f614a48884f49a57631d69e4929a9767033c5bf85590c022e1c313942917b21c147c593928ab3033c5cc8b75161e2d2c3138bb30ab22e5495c8c75106a2e3263ac7e92aa5156695d8bd9034a0bcc0eb8b5b08621dcc5bf8a3f2596162c5c9828d0f8a155c79088e512c2506c4c289dd190e23ac1ac86fb0fe615646b58f23296a1a8457b9417013e101c63a85e29767033c5ba8b0f0c4e2c94a14884517b22e4c5d987cf170e1c147c54bb3819e2dd45a58b5b08622c3c965862716fe50a42e28b9903ae1dcc2c588e511d63c8c04690c1164a075c3b98a3f14fa286457b8ba1055e374a46ad4d324c9033e31380cf0b622ecc46a8b09162618045858bdf16223d2498f90b78cd242da7a4cb0b17be36565888b131ac320b457e4bdf8fc2159c35d8d8a91ab16c42d785b30b1623546288bdf17020a34a078b55168a162c0458a9d190a3ddc5784bdf98a21d643a88e1f0c022f7c7a48d95255e1de46b08b5d1712557459d9423031227ac408939d2ad2)))) (q (q (ReplayFast.packedGroup 6 0x52ac54a84c51535579eaf38b6eac13111c3ee8149028a582460b4e7581f239d221ecd6b159105f60ed8cf3087a58bc42a817d05760274106563d82f6063ab1dc87f10f62174b17809d036958e642a885d10f622dc0ca828901e209c2b1bcb210c025872a71cc6329c558d63008ad6ac67193c561526fa4de2d22b18c81f18c6101288dc0150022446c519562f910e215404e914eac5b2c2c1578af2ac57194c32a8ab0ac532c042628b06ac4f2c1c57782af163958961178ab8a1b32dbc3238b728b33166486c51d997d64c32856c7090c86013c8ec48a38cbe18fa2e2c01111451706a7c801b0b8e17142e08bfb215a11fa1b6c9c701720db47da56238fba37021b6c36d12fd23563ee88d4ac4304641544d278542349ab0fc6450c7d587657e94751595586e32e8ca8ac2b076cb0a56198f2a2bd2b0bd4f900361c246f545d78f2a06242eb8fb4ac2b1e544b050759392252c3d09074ac2751645a455ffabfe2ccc3298b7ca1672cfc5a48b2b21662d12b08cb6f16862cc4a118b52ac1f0c740698318ac1358242a0560d88b63f62b05cba1173a2b72b04c3f91ce92096a7f814510491d465c78adb051a2c32346c75116111a2e345868cac0f1db40f55477803a0e520ffc1ff28ed581616c87051045397e3018e5eac071e042365601823a00d2914d229163d407e277901eabff191c3268b36abfb1f7485555fb9666133c5b755f9803e035aafbc1cf26b91d4656b828d17011a2e3a8868aabe7418425551838efe460aaf6c2e723ad573e1198a88ab8719b490b489f80e6227a0bac175022e046c23855bf89e2485aadbcdc50eb60bdaacfcb1f15222c6458a8aaf1b8a2b92ac4c7dd0b8a318a622c77b188955ee8aa8086aa3337141aa87571c3126ee25d864b137537161aa879102f608b404c8dc5217145de3ee85c722ed534e57e8b0d10862c42a51caff161a195c556503396062c049608ae322062a3a18ac315162d1c06380869e83f31f940fc94d30036197c0fc90330b8a006c02487090c7551fe17191d6a06707e43f2801b2066197ca3f503385c640caa3fc01b1a6201228cfcc6325cd3e2e7c587b2a20f32a40244d2392c61212299c3ff080618e20fccd2303f21f9400d9107088e14cca3f804905022fec0e08667233d4abe0df863a9a4707e48d4801a83f3006c32f801b1a6207e24f2cd23167d25465a795c316bd07e60fc801b220e1d84223865f0ea718fc4f287b083f3006c4a886631a6207e44a887530036198c5fd82cf01f24abc3f294a304fd435686a8b4ca947399c6ac941f80660aaa957c9510036198c82a50d596ee12bc5ae50b7849a25a24a8c01b27f625426ccc3fd07f2190a4a8c01b0cbe07e44a8801b17f60b3c85b801b17f60b3c929801b0ec2111c3d995891b312fee31f88210c75254600d865f03f21ddc00d89510c76070438849518fca2fec7f7880504fe03dc35f41f983f2006c3318d310036198c3f28ca921a91d4e3bb95be83f3006c9fd92af003607e447087e50ea657b43bc865f0c2e0f54a0f4753803607e43a986bd12a150e65988835166d4fee32f8d30a55f07e489f92b2a20f1f94883513f8eee23e23a9d2af227e0122294d43915b507e63f2877903f2006c32f8d310ef2006c32f87b30a5225dc127865f0ea618ec02592af0e21350e1fe83f90c7134c631d84010c7d14a600d865f1b31022e29c8d590792350a00dc529011616c400d93ed05ca1f74855881b27f613ec97383fd07ee34c29fdc5b127da1f7440d92e707ee5462045c77901154d361f985fc9bef474418d40cf89c20bea045c529011616b49a6801a811714a43cc808b0a5237dc06794a3059a0b3c27b937d27f60b34167936f08360122a51c5291bee033c27b87e50cda561400e94a30b5e323c210941ea94713dc3f294a3283d37de29480cf09ee345c6fb553b8c021a22a05cae5106e2bd218acb1915ca2a4416ec4312205033e294879901160b74067940b059e0b3429486690092107c2d79489062a397422d938102da44daa44c41f0b5e1cec18693810bf5502e06782dd2816073c3f285290cd222cca0f540b819e0b74a0585290cd2567c38a841f0b5e0c544598e5d23a2390c22d4315a70217ec18a87b2a817033c16e87e50a5219a4ac2940b084a507e8e88278a8171cd4361845b270247440b680f70112048a89ed13b050132162188f6485bf2d3c5af8afb15c2321455342dd8a52033c16e82df1b0319a46c042df8cd213ec3d842dd8a521f94aa082df0b5e16cc02482dd0eca304624e821a85bf14a406795410cd20b7c608804f083e48d41fe8d31a70234c2608c52905be550492987538162086a067c5290f321d4c045c0cf01162b223a9c529270214a46fb88f9182216ccaed858b0ea644f4a0595b7105243c29fdc5af009144f6126816f09f6007c89e47538a5237dca4491d11822576c3f2801f283e1d4c29887648ea752248e8875327f60224299909f02da048aa0fc24d2a7537de29493811bed502e5c18b3d1722192499750b591da01726fbd2f50fca507c4004c118a52502c00f95cf182237dc165957b216a22d26fbc5292816573c60887e51bee1d94294801f2af642d621792a9268a56dc85a8b8328272e2ca098ae0a16b57cca079397283657dc9bc8acd15162b444ca8355216957de0ea882916b22e1459b95f58c02) (ReplayFast.packedGroup 6 0x2cc42658a9aa43716d490d51778fb245da8dec77722ef40fc3fe5163870a0d1c1b4846b1ffd456e6a183b6a1cf052c2e650a185b62fea715c77d006a2ee471545d196963a546f784548b9b173404585d09f4307fc5c6899d933a2dd2797c5c9094504ae045812a9bdf10cc2188b509ab3022c2e688229aaf08f40ec80752c0d31663bd8c589a77198430b4c978ffa0f4c2ff410987ee100c2fe406980d204245e04c07982e185c02781bf180e1cd260bc6171cba1cf4603c38d1dd92f66113817b180e363a5d8c43316d91e263c484a492631ddc69c48d58cbe34c48ed47dd81162c123d2c235052e153c63d46b9817218fc1a48e188b831c0c37e836a8b631dfc903891b023a2ee20ffd30b261107deb1f8b3881432c642598b16811707dc3ee80a103fe16c440d94f90036562493c808a83ef1f7405081ff0b6253e400d95890b8245dc02441b19e5e2d22045c1ff01424fb43ee85b129f2006c2e081f921425624a97865f0ef24e0404540a181421f74a7a80a103ee02843ee81b12b4d07de0ff85b12c0a1f748f741b183fe16c43ee88d5103e01240ff8567258a24c4a8592dc81f7075c56d40a183fe16c407d81b12b1202845c686f92932208c69d81f729124c8a13ad105270502860d89589009a07fc2d887dd0e2e028422381831036325c9c783fd080227c460b40a1a9f203ec0d8958901421c5c07d81b104ea2e4c9b181ff0b6257f213ad58903fe16c413a950e83631ae40ff85b10fba01240d89609030506c607d86b900925764a7c80a101f61ae40248bd9172607fc2d887dd10364344379936281f735640ff85b101f61f7440d938107ee0ff402681ff0b621f7495394f30bf503ee35c81ff0b621f7407d81832c12012207dc0fb0d7206c402487dd03fe4344121c83f164106c6a7c80fb25c21ae40ff85b11aae37bc5d88243167e01245aa8aeb16321804a9894af0d9646f455a864f1b1e2fa44e687a911be06c48978b2c848735640ff85b117621ae46ab8def01f653e497087dd0fd24bf440d881f1f421b2c3878431096647bc15680712452012457e8ae50c0204fc0ed894b11f6263c4e4915b0f4a090c6db90e6a2b742c43d48a910c9a439e4fb8b1497631f740ff85b1103e03ec3f48bb110353e8602490d1162d37be6f780489efb210c5ac4c17982e138c7be4d599aae03ec41d81ff0b621f746ac94eb21562c8a6acc6b92bb201226abc83f01f531d635486ab10fd27c6170881e90a319f4135417d968e12cc5ab40fb8d7207fc2d887dd01f6111c0c1881b2c12012441083fd271e458c60b854109c60b8483040fb81f62e2463a8b811a764bf40be94eb03fe16c43ee8b1129f22d345ae8431265a2e3c9b089fb15f2076c9a1417d81f634ec58892fd0d7253e49968c7503fe16c45c48b810c022d345ae84312992290450d8a8100e217544048049024a37bc57c94ef03b6271c4a588fb12c6263c6ab87171ab22c9c42894af13e21b2cb19817c9ab308aca8487a9154a19340b289f71675355ea9893609a7703ec35c95d9009253ac0ff85b10fba42ac9b04c7583fe16c43ee95891036207c5d8c6f328f903ee0ff85b101f651bc7b9950e84eb07fc2d887dd103e159c96283fd0a6e4a9c3b082751aad03ee5ec81ff0ace4b142d887dd2b122ec407d8d5722b614e45ff8d5897b307fc2d887dd103e159c498814525ba1d845ff8fa0976307fc2d895890fba4b9c40f49e783ae2b7a35cc1ff0b6253e43ee85c10b8e1ae44f38b8d0df6208c17180a093cf23543ee81ff0b621c5c9b082d9103d23560ff85b10fba4b140e0881e8d731f740ff85b129c217042e392cb29f21ae40fb88d50fd24b8441d883f17b2279c37d8bc710462c8457e8ae5162e2c640de860103b612cc218873b220a109c4b1898f13922c54326835521ce4eaa4f3c1ff0b621f742e088d50fd220ec5ec86b913ce53e497094e10b8e4b2c586953515ea4b240ed8601117a23b458681db0ea22b6c1128bb097b32df45e3922891ab1f740ff85b10b821ae40fb94e10b8e4b2ca7c88d517b231d437d8bc7258a208c97e8af929922e2459381bd0c0208ac39d84271676193499694ef138e1ea263ac1ff0b62543c5c74bd983fe2e045be86fb2589235635c87dd03fe16c4a7085c10b8e4b2c02794f90e2e2124a879535164e4cb4a80947d25fa2be4a6486010c8e208ca7781bf138e1ea410e8231063e05bc55246b98fba07fc2d882e3103d171e9b981828b831c2440d40a181422b720ffd4f90fba171c0ff801b1a761bf42e0881a83ff1ae42e388d525362f6437690db03fd23562e38bd925ed1ae62e38c750b8e588c46a93cc8b8f53e43ee86b924c6006cac496430092171c8bb8c95261d590e8b98709261e198c31d5617a8ea40ba931c6b924c54b6e3278ab8a5774e8c5ad5263a726498c94d46b9a9f21f7435c8def2576006cac495ed00914aee35c92bb1bde1f749e694eb0ab201226f7c7dd0b8e37ba35cd2db18a253e496d801b2b1251bc3ee9617103e37a438490a10d715866b0c8b58ac2f53e496d801b28de171cb21961705d5590e2e395890fba475c02452dba5764b6c9e6561bac360122a67c6fd1bd53cbea678b4c8d731ddc32f8f2f0d72022c8479090a21b2cfc5808ae917ea55443ca910cac8323ac245563f8cae2b02b17c907264d48f691e8048a957)) (q (ReplayFast.packedGroup 6 0x2efa651c8c90ec6382c2524c738cca59425cec76d159522be651916f0faa2c843af9257246e46144e08afd165222bc565876d15ca07545ce876300e2417458c84e31c7a23ec8178c731d8d38f636087d716361f54590876d00e21e84b1b8b1f1fe610cc58b8577014a38f440156378f4231dc36087d716361db43b1875f1e76197458a86170666079cb03828300e6200c0528543162e10cc2648450a0bb1b043eb8b1b0faa2c845948ae503aa1ef452c8a2d140e10e42ce902f0f42248453381e705060a2440185430a3a147c1d08eb2a05f2ca43de89e910221b2c36d9002994722bc565876d15ca2e74038879901161f4c3ef87db16362c9c9b0939315fa328c58c843920ba16f42dd961b205e2c7a82ecae5173a2b2c45787d3164e1e649b093930fbe2bf43ed8b2119462c643b681d50f7a531482e900315ca2b2c3b688af0f321f4c9b093930fb62e740458b1b164e1f7c57e8ca3163210e4038902fac6e40ba82ec08b163610e436586f30df62c7c024860102ca27dc58a864d1ec9400e78c8b1e99471d8c27185b7094a023405491f510460ab465194a4915f2b2c5ce87630f322a44457808b0fa61f7c58d8b2726c24e4c57e9003162a13546718b1720ba16dc26b94c509463a2c1b5505d9522400c58a88af0f321f4c9b0808b16362b2c5728b19013210e482e8e8b163d400e45787df15fa1e643e9939326c22c9c0458b1b15222b2c5ce87632006338c58b84eb2d3719ac90b5699884e5a62801c427152212b42609699163122be5488acb15ca1d7c594923724ae45bc8c287d713822c6cb4d8b19115e12b426684d5162e2c542bb80a5084e400c83948af95ca2b2c5488b290ebe45bc92b9237230a27043eb8b1b2d362c643ea8b2115fa07545ce87630f7a01c4b508ec7011a5a7c26f84a5094e162c1a48365163e1b6c40889eb1b1a22bc52f569f962a2a445728b9d0ebe45bc92b9237230a2ca456581d513821f5c58d969b16321db4b5187a913921e84b4f8acaad47196455756a1959623ec3d0969faa36581c03980a4915f109c26f8aaf0c8a193c00e88af163d5a6e26080992d362762b4ec09921625a6e6c2898cac9b59342fa56998b6e5a64a5785fd00965932b4cc4270fbe1d8c26f85b7298a12942fe9697827a0122b4ac08d18955a4e277965cad230234673568f9dca2fac7fa568d9652022c58d568b8cf61472899c7912265236e00880131a2628a20cdc8db10b203b40cd568988723d92b43d0d11b82372e02485bb1b953b36219859d1d995a16a058afa8b8f1df4b4087d3240a16dc2e38c0926465a0ea6c9198ad031f648bb8bb90afa0a8c400542d8b3a50b2b3fc6bb0faa59f66b8861721230f54848567b89c2322a78ac7d5100215f478a5443a8862d22b3cd323103a100c40f5677a8922e42177c04f05dd39e673c842caceb16dc2e35673802e518a7fac071045e05ec29346e78eb2076442e8cf511161b9c3164ff38f9a3fca4b7c22f00e2271c5de817b1cfa0aec15e81db017231044b7909d111502ce4e38bbd00e205ec11789cd17d2193c31687590412081409986030c6602e466980b30132027467d88551fea06aa8a8c33322a1329e6539176ace302e45de90b101321d6c0ee8cfb0915201635f8804acdf15142198c7eacbf1d8cb2f566d8fa632ca8a2d28d00fe4512b35c9c90f5158be6208647087201c4677835512ca167c5f8505d92ca35bc9464ca7979e329a0a9c7db103504e63e880eb02a60ac42cf80972c5e04e2446c1d7087203b4049807520ba223447a452f8f2214bc31955b79a0223ac062848902a2162c8cc42f7ab6e1d5c17b5669866a217463a56678cc63c42b32c17b0442075404c95191b0a344ab31c577128d5986042816b01b1597e168827a872710841c9565d8efe15dc2384c6789d6319a21dc43b0c0a252ab2dc5d52869464640d881d0b7646425f8c09d17e218cc36c8be4acb32b7c41d8adaacaf04842c35655879e0f542fd4e358aea38d2b29cb4f0aae2e5a9aec1d126b9382e05491068def323495786f71c155946250863ea7d700741cd4f5597d24faa79dcf3b1eaa02a491c564f8bea17f4b26c11b02e1592e2008398ac9346e423856478eee1ed2b22c3a30dba1a1a6d2c4f5049a3692b21ca6901162a12b19c7c32c6558fe2cb858d2c672bec0458aeca1571f7c8555623906a2beab04d2e1137557f6309936aabb313b42d44dd9832e09aa6a1cd431bb1569e5a98b5d0a922d42ac4c1f9254d54c65528ac316ee2c9c57c8b6b16762d740ad9343002e0264814550f91620312a7acb5308622d0a9d6c59d1f693d167a2808b1c613d0e1b49223009e53d2718ce311bde2cfa4e0cf4313824eb2a85ce7d26f6082aa7cc8110b3a3cca4ccc99916a153d637a92349c6337bc71854f3964e153c58b54ef951e2bfc5818aad25824f6a646d2af191953ae2dc84e10949538602380c6a95f16dc2fa5499a0a20daca44c04d015d51be0bd83530dae18ca6eecddd04f54fb63e387c916c9414626d844320a14e3e026814b27070dac904536388861dec9305051a0a22ff29a1c0990f2a12ec890532da3622db2985cafb17064bcc97ec17b1a254bde1568276a5c324d405c91b0a5bb195c0e5860991e6334c30452c98d823f62962c34f06a62f9274ace9516954a9e7008b6b16ee15145a65263aa2e) (q (ReplayFast.packedGroup 6 0x18c32f8cc3262906ae5a580630cbe4d143e981ab21425b320d5c063169606ac3b3971d2de506ae5a58063268a1f4cb78406396961d9c00d8b45168249bca6b8b4300c6069c27284fd2e2219b461041a78ece310a074c8351691018e5a58b450ece006c5a081a716925c14a21926f29ae2d0ca2c970116562acc3258b4714162984518873f0f6a12b40318db917864a2c8598353069e51547878a95159e005c11c80e9124606ac1018219847203140618155293d06ae45488ad133e234c8bf8e4e81d31d1c3a2888710aa0554047807501d2031444288a680c72d2c0d38767168a006c5a08b492e0a510c93794d716865164b8087b5095a2cac559864b168e282c5308a310e861cfc4c78995132e241c4cf8d010c3a23ac05d890322fe46c44208b3f1e1e2a5400b8f1720fa44a47278323124624ac494889d0eea08e419781ab00c6030c062807502aa33d40c6406383e2282c53087470e8202340318cf1160209b41458289005906ae0d5812904310cbe5598b4514c228c43a3873f15d20cbc5ee80950356221ab80cb2b1566192cb828b47043a09341248a9515d2515400b80bd2619535e5a28ab3034e2d2432597050ece006c5a08b470e7e5c745a793452d02403c59597010f6a317c10e8ae9274a4c345f594d6ae032d14256970109c2265459f88eb03c15c769a295c18fa63022937cb4b034e2d245598b452e0a2d1c3b38b1724de2ba498689971206382458093692d024d12937cb4b034e2c5cae0926f26d15c6e3e99719903e2074a7f971788061732937c1a716921d9caa08843169a5c549378b3f15662a5411f8b45034e2d2432597052886006c5a08b47141629843a287430e7e1d045678cd11656005c859835519da54f409c859b131e26544cb907d133e187447580bb06fa122c6b280930e3a26f41928cf4ae2b1f4c0c184e10b6e0ba43da8de9041e208641084a8ab83069cae0570189ee1384859526fad022c027acc59d1021069e0d3876705f5069e93784e11eb24d140d38f7720393d669378ab3168a3d6459586512e0a2d1c57497011dca2d3c0d39344ae032acc93784e9152a2ba41168b4528aa3d6459580170ca202f605e8996a4df3d645958ab300362d045a287470e862cfc1aa926f15d2371485c8a95132a13ecb80526f8e865c145a3876700362d042568b3f15662d147ac8b2b0ca21d141aa942d169e4d1493785010cd23a6a937c7170fa642ec2ac80490b7a49ba7acc76700362d045a284f709fa13943378b432e2230849a28f59169e5c4e3e990beae232a54b888ab2ae0b5c149a25711a8aa2ba41168ae9152a1d1c39f8b3f13ca5c3e6c29342ae1b0c6c190970b837a074ab82d7052e131f5435d82631b16048401a57078faa197cab65705a68a1d9cb81c7d517fe3682b80c8eb23622d0ab7fc2ad043a2fe2b7ec91f121532ee1b4922319755906b2088e4adf7185c34e915d07fa1a62b7cc4ed25655bde39a841f22ba1a6ab7ac77f230956ee3bb95409f6731445b684330efa11e47d98b7918123fac80796810f7a2e2c59e8b130d721914334865f1722387c5c183552a4a2b829ffc1d71bc51ae6562847908964cc459e87b31842561410e8ae115f62f24553801700fe02649ff80c30d72229a16fcc212b0a0b7a7d9d5bb054a3ecc3368e2a9f672cf4add82a116262b840eb877318a23a645b6858d0a8a175423c843308961df4b798e1f170646c44b189211fe614747d98b8aab7731445b6858d0baa11e4225877d04c62e2cadd8b3d158a5bcc5c1860123620d543288967265e2fa47bb90b915f55bce32f8f8b05e156ee6288b6d0b1a12bc2a2847908961df433695df184256ec57056f18efa31443b28c45183a1122b77c4eb09be3d12177c04d05dd5bb60ed908d1cf95bae5b0882b16d95ba621c843316ba32d45a656e78ec61a641fe869cadcb111cb71c6990d3e0f341da56e1810a0484238522588e2021491256df868a00d2b6ec24d2c8d5b6e38b85d527195b66026804f05d95b5e2a28b6cadab1ddc8a456d388f2387c9978489272e3122b68cb37109a2c52881c60116e12f3656a8b53153635ac5e69102ad9f31a497396cd98d2207c8eb8d72a1f32a645468a9d21f22a7ab65c773163e2c6c5728b210f265b2630081d50f9a3522b63cb6715ea2df45c290f983aa1e4c87c56c583aa3522b61cacd28462b42b60c27b022a00d2af4c1d52bd15afea188f22a04f12d48138f22ad7b2e0c5948afb158a382458951098ede10cc2658a4708a2201c03e807722115aee71390850d353bd63018ef49f0b1d8c7c256b98d4626f428a87f2ad6f0c1c917527ba4f62e4ab5acaa109822d62b28c4a72ca2128a826d04d16b62a8c25f8b38ad67348491254ab954213345a4539fa9564e7a893d12715462d2c2658b38a1d72e3c5b38b4921d634ae523854f1a555ac631d8d310e215abe576854515dd5ab63678b8cad5722fc0af56a9a3a20b3c18e56a7849a13a43dc56a58cd232d2b51c2232cdd5a8627d8c22ab773d145af8951179a56eab4fcb4b0a9e2da2b1bc5fb0bf2109c28253c38b3a2daa92bcf8727862ea291bc4d7094511de3af881c88df11bc3b08476a2df0d8c605511584ce1ea282ec7cb0fa22d7c0458b50a05f2c0c0ed8aea9c7b1d8c6fa4c73a7261f4ca144c53a95e312c2db8579015a44525dfcc5318e6) (ReplayFast.packedGroup 6 0x17ec558840307fe48443c28aba90ef05bc16b831f1c5a2b0c41d8abf039e384402485bb10ed3a264fd90d1208538b616b87d3140a434440e85bb1aff06fc02449b9957220f4418884715862b1455f87d3140a0b5c88786f9100b439c10a453d82de13e42ff444f8aee200a0acc7d51009018e03187730ed6056456e438d84e65bf429141a79b9a373c6bf804882b30e3438b80630ee61d9c9a2853d1c5a022c3e98ad31d122a2c4dc85c715aa3b2c68e8aa9239a2b2422781a727b2056456389fb18be3e7612482d7093208420d3c53d09ca069a227d6cd18d23dfa0acc017071a195c208822d00c61dcc56c8a01149a289c38b87470e861cfc56b8e05261a41f44c78995132e0d4c4cf8d010c3a240c8bf87751e2e2f742279019018e056443e45c7acf61384b8a866d0b8d3b2e0318773159621341c64e89a68a38b429e838d0e2e018c3b9876709d23c3c4bb8f3f0b8e3f5a716ce2d071a018c3b98ae11d1220d456a4e89932e14f49a2838d0e2e018c3b987670e861cfcb3d84e10c8a197c3da8ad71eb6500441b8249159538b6031877315c214f49a2838d0ece1d1c39f8903106e20d45658ad52d0259ec2708aa91592197c3da8c5f15ae08747658ac6937314f49a280630ee6131c2658ad527b219b4b3d453da68a1d9c8e680630ee614f456a894515a24284545838d0e2e1d9c91389b901162b4c3d985451c5a257c4b59343231a3f5a716c9b900c61dcc29e8ad5128a489c3b393450f6608740458ad30a8a1f4c56c8ad121422a2c25a8a01149a289c1c687170e8e1d143a089031fae092468e8ac7159235a48588963055a24844cf881d0a3a147c36583a50742403a4dcc0630ee614f456a8e2d071925165688e890b2e022c570453d80c61dcc5548ad121422a2c25a8a01149a4d141c687170ece1d1439f91cd0a7a022c3e98ad318122b2c11f92950b16167c2cd8de9103e2514322865f0cda2b5c9bc93d906aa26544cb8017137125160e080630ee62aa45458acb047e2b4425a8a01149a0e3438b87670e8a1cfc3d987b1049e13dc7ce82e927b21c1c4a2801715ae4de41aa8995132e26e630e88eb01760df42458d65066a26e294ac0630ee64d143b391cd15a2428454584b5071a1c5c3a28743244e1ec427b916524df3b0456b522780c61dcc56890a1151612d41c687170e8a1d0c937453d8ece4d148e6968100c61dcc5688ae10a7a018c3b9874515a2428454584b515524d143b3968115922b848ea8ac7071a1c5c3a1922724df197c3369444a44f018c3b98ae10ece0e3461088371595475604c822d1ad23614763453d8b16167429e8ad2a143018c3b98aa900c61dcc9a2838d21422b1cadd8ad51c5a018c3b990a1158e01149a295bb1daa2b541c687170ece1d143a1808b1d123a6c32f8ad722ca4736b819708a143018c3b99345071a25dc9ec865721422b848e68d9d15ad47363b9808b15a61f4c56887670e8e1d0c1aa90b9132a23acb6191b10b162b546f4881f18061b2cb7f50a1871a018c3b98ad112ee4f6432b87170e8639e456b801b1eb63b345694e7992ee367632f8ec0885b39e4216948909512716272866d1b3a0d944e283f70859403e3ba8eb29eb305342e64ed79cfe4cba1c6c0630ee60e3456d4c0791422d625e1c7d52ad90e369a280630ed61dcc3b386c115ba19a41c687b10f6613ec60b8c07049a07421c6c7670d82018c3b5877315ba2a2c5e18669201e185c5e180630ee61dac56e87671bfa2b4425a922715aa3a241c64db99b163b5c3ff438d8cd21b043b387b1071a1ecc10e8aa918862b5c6fe8ad10e8e1d1439f90bf2b921f4c3ec8c2115c22b2456382bf1ad236145ee4c438cd234ec61183850c7d2f0e03187730ed62b749138ad30cd21b043b393d91b72310c30b8c991b722f0c33486c10c2e1f644018e17068d2f0e33487b30f621b0430b8bc3182e0c3c727cc99100536e633486c11b161ffc6dc8891129136e636087ff1b1619a46dc95e3239936e63608de71b15310e3b98ad70ece1dac56e86692cfe2b643e987d92a562b845648c4315521dac3b98add0cd21d9c3d886c10e8619447668ad12cf60cba621c7670f6608743a3873f18422b1c55482bf02f62f74328893197d64b32031d37100c51dd63a187410d4e065434441fba07e246a0d5c3832529018e9a28b4b00c606ac5a486630ece07ec49887750d82185c5e18c17061e200c31f83d5070a0d1a3bacb4b00c606ac5a487670eea2f0e33191471253330c760477580c606ac5a48b4b03f6198c3b386c1065f305c60381d08357018c3b3871703562c5c1978b4f10864da45a687d312465a043ba4923abda538c442c5bb23a91dd638b81ab26d22d2c580888509f62a54256876700c60cbc5a78b1710862d343ba8b3f228e2cac0458b412e0a2d1c5058a6114621d1c3a2874115d24434aa893b311420d3447d858b120e267c6f486cb22fe2b3c142932704d60654759488596960bc403147758fa6451c90284e10b6e59d4b678c692e2a5a0a197c1ab106e2c5a0d5cb4b00c65c145a387670e7e1d040d58b4f0d9e0cbc59f865f0eea20d45a18c21268a3144b408b41274a3d623bacb4b00c6197c0d58775049a561488f95b88eeb27ac0c48b4b00c6197c1978b3f03562d3c3b3934518a20bc46108b41095a2ba45fa898c865f06ac5a78b4b0ece))))) (q (q (q (ReplayFast.packedGroup 6 0x134b2740538ec61d8441090db1822014c27085b72cea206c2488d7908025b5a248c5b72326392499193e880a71d842178763088e110c41090db18220ab46c0832f2baa12446bc82e1034e17246dc881b0d421b2c20096d700a6351c03193691fae498c8f08b6116e22c1c99f90630c02527447988ed1346231c34397158a2a4c9a8f0c84d23c2075c58656d78952083c3da51e1909a2d9c5508b0d2a06519463e8c9ea0c72c7454d8b07267e0a1403f9063193d12464108d81065e3f5c22190db088e57543b0842f0ec63044156824f0f6a124440d96c92dae014c365932323c20eb442696e4a3c3018caba884d15ea07548f056e596ce1f345c256d7865e1d8c41090db18225b24a688db30922206a6c0c7610ec6208460896d71bfe35e46c056d790424c3ab65c7cd16d55006a008b7098231d8c608881ea4b72c5c5488acb24b62c6a87bc1d518fd304660888210ec2124487b557595de2ae45b8941116e54fce3b196e4982330443b1881ea44f1c0c9f950db8ec65b343b18c691af21d84410824f1ba120863b1922710425b5c22184470ec610bc3b0971521b6162c24885cb0b921ec43da80490c8a08746e082d92b62207436594692aea2d1c54f8ad915e65a8e0ea966ea8d32a645b18b41165e2b4c5769469156d55d603187cd2aea2b5c56d8aa9158e34cc4208e8f1a3a2b7aabac7cd2aea2ba40ea971eaaeb1f3403185452aea499ca83860119830754660557592aa257c643891d11ee43e481c8c2701c60a0474750db88862084b8a96d700c6111c8558e8f21b62ba45768a8d158e01fca32895f11ee55d455550db8ec65b5c40f82db05b201246e690db0df242ac74782ad0d96110c4109715088e10bcb658a9d16c62d14b518ad6ad97351c74791e0a8035b2c5a351e18f26018ca0d971f1982180455e8a9f16ca2b6411c94651b1336245ee4cc18f26252c45e898f12aa363ca008a8928ca2ada410c7630ec243440c184e10b6e47846608820ae2b5b5c2218063088e1d8c2178b6f16c22b54577906f03aa5c740288dc12b625c52b8ed6d715de07542238b6120de110c0318763085e436c40f94f10df23734b8acb7316e234cc55c56d78ec61d8462f849113f546f630691bcad8b5b5c5a751a7a34e2df441a8b82a34f4bcc03196c527da20d45508b49170a2b6c8d38af4a49349242fc51bda37a110c0318447085e197c32296c90eee0cbc6b887b50a860874b8882491cb63a3c6a397152e3e5c14b8e8f35279f2a7c9e78a9cae3f018c5a48ab3168e2d146998ae8ae3b31fcb828ad715522b646998ac6ae2b2a6c5a18b3115aa2ae48cd8cdaae230cbc9c656c98eee47325e1c7771786110c6c14bc38eee2f0ab62c06325e62bec5a78b6d154e2ec45c58ae10a8a5b228d3c6012d8908a611491a715955c165b38aa12cde2b6a8e5c7d923955b2e54f8b6528ca2b62933ca9d16c62dbc9338ad693271f64b6741c7960a2c0454794651591014e27487770fa637a440f81c7163e3c1c02987b305d2093a0e3c4db0fa6207c6f48993126e234445484e1163a13a454884e5162a2c5c03184ad065e2c8c3bb8619038e18a68e68db2838f192430c808b16362b2ca32895f11ee255403f85450866104452c8a2d140e0f746e68b212d9618044f8961d155e2bf400b8f17047230a4798837f067234340aa887b0c52221c0e3818e932731dc2708b1d09d22a4458b89931636519456551c987464722b81cb290f1a2c621c7c32f0eee13b41c787b4ae032a2c568952b231542661aa909919dd5bfe55b859d15895bc66e28ad0ad8715ec4a44db98ffe385c6dc56c1855e5bb2b41cb6308662d12b1acb2f08662caaafccab708662acaaf1ca9508662a62adcc75b0eae10e45978ab715322bb46e28b62ab6b2bac21c8aecaadb2d7c21c8b6caaa34e945a754e395622ad46778aba932324442bb89912cb9535e4b19342a93f0afc8585489809a012c38a526da17651142ac926ca8b32ab40eb8aa8a88b499444289fea7b3146499353b3903a05346f453218092173437d881aa3ff0b6c18e50919626075c5704d47a3fe2c2c3e88b6497632ec45a74c43857e4c8260bd5f90a010cbe36086690eee185c313832f0f61189e8488d70865f4ecc2568c170eee19a436086170666351cb3f87bd0fa61f643d9821d065e0924126830f1d1e200c2a1846700c632642728c431cfe388c71893d90c4e4334a22963515b1189e0318b01167e2ba49638626a88b31fca21cbcd15dd4f660318a95153e2a7430090cca767305c3bb86690d82185c276903f10061ecc18792972b91305e36086690eee1cf430b87b1182e13b494b53718b3a228268dc7df1a354d161ad85b721b618dc2544f03a33200cc08d8f02a52b2afc94a8ab9265f13841785295909a20d44208aaf158a2b0c943c7d3244f45cc202cc69080a5b32190c16f064105ce0258172a31b19acada517f8ab23a224dcc1cf05b20c7a43bc21d15523a04120823d151221dc55c89b9106202ac65e8ac4a21f147c14180e304ed42861a283daa0870f6484796c09c5b5c5c40e4877955208f4544824102de3a0410e8877158a209c4178ac3157e3b2c7088049083e40fc2ff84e3181238b455a500f90060c14a104ecb839e4a1a716c241155208f4544816f104e2b0c4178abf207e1f5c55b859d08721f5455e841f0a7a) (ReplayFast.packedGroup 6 0x93469092a2adcb2b6c3b88eb715ea2afc110965b16fa05ec4bb934103aa1e4c27a877b2dca3ac43da8b2301960a5c0f488f311da2fa45de951322d21f7c156881d0d9618cc1a492b112322d62b72cb91105a3ac459140dda35e037287acb8f0f8643d4b67c08b16cd2f160758bc4ad97147c28e8105064a2f02b50cba51b155a1645e90b4acb7124c73c563f89fa199c3dc56198ef613d43da4dd18ef23742a88cb8f29d71dc456d546b8fbe5b3a5e1cbc307994dd60388b8d17221e343c78b5915ea38545c8878f15ea1e345ac878b16fa4dd40388b8d28d603a432f948517f602b4a75938ca90b493c31f546b972201c45c6946b0f16228c5be546ba8d62e443c58b7d00e20bc45c6546b97221e345ac878f15ea126c10d53ed829a2fea9bad3ed26ea2e429f6d46b16fa1e449f68b58a8d701c45c6877928d531f663e8d6aa8d701c45c6946b09e25212a35cabf00e22e34333808b0e9e2d24a35961918422c8ca4284fd09ee2a845b9823f2e0952160388ea9171951ae0388c1d17194fb60388b8d27cf1394a3c537580e22e343c5878d16fa30745ac531589fa13c4550946516913d3e5b78f4f16f1467eb2d8b76845308a45468ac7046a2b92851caef2c7e2baa7f7d36b0ac6428a73ac7e51ce90f367f783cc9c3b13ec1784c35849613a40558889803e22223a9d31516910f366288e1d0036197c698808b065e38741e6938d0036197c3eb877727ce1d4a1e6cc351c3a006c1e6865f22b50eb61d6808b25524c1483fce1d03f10eb61d689ca9d770ffc75d502196ae2a7cb8795109b57467c40f49cb93965b2c5c443ad9b561de46a3832f0fea5b941d6968128990eb66a38dab0ef21fd43e68b1b065e0eb4b724fb7850609da3fac8f905a21fd23e0cba523950a8e170881d29fe41c414082a301f90eb63e687c116d61ddcb40884d075936ae9f68b8b0f9a2db2634c793065e2c8c56d8b67157e2e149fa81d51fe605eca42860111f6263c5c88bdd0c5a1f4c6d545c18eee5a02166caa91a662b6213acacb03aa4dd2067c0e90ec23c3c7db8c69059a1d84067832f16e62b6c5919341157e171c8e690211721033e1668fb70f2631a407484e90886018c3b1842f0ec241fc0678adb16462e3c55f81d5043e20b40bd8b910b6e300c0c1881b055a170413a8b84a0ff0bec5b94fb798d2304457a80cf15dd3046074801f182131a607487610e2e3edc00f8c1115de31a42e396849f6f3edc0f8876108860b3430c8063088e10bc83f85c7239a5a046a38e8f289220dc9bacaaf1a662c8283fc1f10e2e018c5b08ad520de4734aba4fb7859a1c5c98787170c3203a427487630ec21ed443a85b7103e206c2e08db3021210047db45c18b6e37342e091991f6f033425448758e2e4bd224ad2e520fe39ba166c2cd092a21d4197967b1f6e1d842e3967b26ea3c1a2e3c32f0b8d4dd6b3d8837268b197c5c14875892a0b3443a4c6995ca210c57c487581d2033c634934510ea4bd29a2cb1f25af210c5c040cf8ec2033a8d3c5b7103531a65918b7d171e21d44168b90982313a4221946a90eb1d84b5084e90ec61ec42db8c03268a31a40669198892b2dbc074849389d20bc2166c0e90ec23c3a074c761059a03a42498b6f0cbe21d431f44938ec2110c24982cd01d2014c5bc8ad520d63044031842f25665b24aba824918be125410b40e98ec2110c249805301d22e442178447059a304496b8e9d17064acc5a78b6d154e51944af88f71162255403f96c5150a290c50e8b3d2a2e018c3b18ac50472005c61496c9295a030c2ed8b8b2966469c3ff808d0c02092467886a11d3e2c4a74ecaa70cbe2b1461082392d4503a6221849301d2124c74e844721ef20d45b34e9d885e110c029849325ae545c16687c90a8a164495988352d922cdc50b8a3d14f22a8455f8b8500fe519411c801712aa257c48e88b111ee147428f8c2901860e941d0806b10c23d2c45c8e9c9823124c16680532719124e1668053065e50d4166832f00a6124c9688ade89271d8433487b3043a3ddc166844708860cbc953842f09262a945bb8b4d21ee2be2249c4470886014c1668f770ec219a43d9821d1822124c31f9374ad472de45a796a316d94dd6a7e96eb26ea20acb51caa72d462bea9bacb6f15362cc455c8aef233619449b7c1d519b530463b082fa859b1d84661866918221d8c60484e1182226d43b087b51986317c029865f059926d602681670b724662166c447043a19142218763015e0b34254836b07e64dbc2fe8311136a09ec9ba42cd888e191422187630b6a01241669375a8d23a3c8de972326ea5b5eb908aa7167a2b84b6b8b12ae472a9456f8b4d16762b0c8348af8ae4320a4b8ecb67166e2a8456d8b0d2daf132c67151bda81e2e028d5d28f0622595c3cf42cd859a0a048d5827898231d84661866909c2014c3b191bd00a64bd25e8cc110cbe2f42b26c1712b9f04241fb964ca45f05c486dc13f23312f463b08cc282af055c2a88bd11151418e8318a912b9e2a2a831d063047208d45575063959608fc5544c1189c21d843d88491095202b4608866902e346647818170982313843b080530ec630442fa85f9083e48bc40092f4982313843b087b100a6110c2238763182205c42fe83d1237a161a608c57d023617f420f92f490432c5c5488b150996496a248c36b07e6)) (q (ReplayFast.packedGroup 6 0x4e728d5d6570232578418f87af256646ac2ff83f50bf157860e9804f009610ac95985ff0bf613842e9505b8d6a56fc00f82ad2682014c84f86bb02d2093418d811d20b64acaadfc0530d761ad4a3cd47909ee4acaa89c54f1acd52d635e93d49b974d04a5a866d09e20d0cadf95df0886372aa5ad34100a61aec84f86bd0d6a4ef495953d5a3a239ba9dec57909da4e2e0b69016a6831ad435d92f500a7183402952ab963610cc58b5263aa2e498c5a140d996aa192c55a40538ef21ec43ed87792556036427480530ec94c7e02892b5a96a0122948c7db1ae7370420b8dcd1ae5036606c9290882f1f6c20b52ab81b21394948c0890fb6448e3bc8f508bdb2ddc593815b154903663ed877917b6036489184f50bda1ebc8b345ed8bda1de435d86b518424c3a891c6b50bda1aec3bc80d918be4c3a84bc66d09e20d0c6e5c01d212915be9da8b2681b317b43ed8089213e1aec35a8c450ade007ca0d8dcb103e20742c586cb0e065c5c8738141224603648789097243721045a95097803e486cadc9096a43721045985097a436425c1aa852f1082466a06cc08509ea036290dc4ad096e12fc54d808501b1448e5c08b6b15f22b0c5bb8b5d16760d540bd8439096e14ba6e5c7db1b96370416d80490e06206c1fd869e9e074a749e893bd091233bc04c8a929b9717b435d86b5261d17b63ed909f0d7a1ad4b438d31180e17b4891857909da3114127816b02b1301e3ed8dcf05d2372a2f6cfab1a621f6cb438089213e1af435a96790bda13ec4bb8f0310320ed434f45ed9f5634c415687db2d0e022484f86bd0d761ad435094d109c2301c2f6816110361c141754c0790123d1494e9679095a13dc21589b7276a301c4ee88fd1086544a603d3b51316018c603858b0bf6150c3f9828729a5301e9da884329a62a846038af4a2d32ab417b8b029f571f6c69882e505c6372a698c7db103e20743828884936f2c7c58c8a91155e2b94af08b148adf1de426d8443196a182c2b7497b9536164454c48d5a5222d123cfcb9716222be45ae8ac323aa2a92386d65316f11c0611c8ac08d2b155c53b453f91e257a229ac08b2565022604586bb0d6a02249594531a63e26dc58840898d761ad4044808b2671022604487790fc2427c35e870d01ea576400d865f0eca14d4698853e81134e040448445003614c429c86951bd514c63f085b30b5e14c429fc701009102263bc93810fc2427c29f853b0d2a16b446a801b12f6576484f811727024f5435e86b501123eac276879ea1db45a487681f8a2d3022c35d86b5267144ce32a8ac4a1eb4b9491f8e70a1db1e0485ac4451b853dae26f921a9a4f0b2c6934eb59ade1ea2601c3d921da0c6a4a1c4790baa1634b6792b4913316045dc4889845e01c44e689c701662fa45de80b9234242e404f87570eb242741f581b911150576863831e81bb023465e403f816e596c4bb80dd111212b427484fb16b222645b9803f18d243d201fcabf16fa4d041798b49166e018c00d8b670a8a0d54899896318ee384c19c8335031226144b38be912421e442c68181086629e451e8a1720721474082806710aa217445f8943007e300c1d4812f025a03ac3399093161a5b4c3658d1a807f00fc204815d0bc5226606e8b4912ee2cdc44484fb16e613a45ac80632cb6006c5b3854516fa0d54256913312c631dc7098339066a16344b5890312ce2fa449087a10f22060421980b714f228f450b8b2327162e449a08abf261e1f4c63490390a3a0414033839d10aa5b2c44c808322d208cc6d08af51e620a8c5864c698ef247341d64c03924210cc81c851d00ce217467a8943111618cc36f83a8911322243bb80dd1692596c00d8b670866018c5be87b11d6a1ed43228af5049a473463448899a4a22243bc8adb1d6a075457a488981ba2d244bb8b3711122d64258965b16fa0d543c890b50c8a006c5b38b8f0a9e43d40318a79147a285c3bc8abf255643746018adb1646087414b8f4101023dac47d898f22d23ad457a516996462afc5be81f102f6544c8b48633055a1b2c6a84f6b852e12c43c8843318ee1e8477a88071ed54aae5c78ea1254522263bc90b511122bd49558f0f261d4aae06e8b492cb6006c5b3843300c625dc59b8b7d0baa16dc56d80cf094607541ad8abf069238942b687db1709222606e89770156092c44450b5a16a09345c893752cb6037400d8b6716922e3c2a7806312ee2cdc5be92b31ef62d641aa859d09620604039801f20b542d69558b8e81bb037427a8cc4a0ef2df43c98b3711fa062468991b1011a41445ac4f49811a344a5f1c355087215b63c986011fe63d220acc5f90bfe16ec21540dd8c2613d406e8b8f2dba13d43bd87b501ba2e3c55f8eb715ea13d43bd8977166e596c5be856d11f623fc3d08be902b21d0c85c834925622d6422191af0196129a2b6caf516fa1e4c3bd87c12a25056656d8eb715ea2afc11081d509ea1dec5f184f501ba2e3c2b68adb1d6e2bd455f822112ee596c5be934103aa1dec2178c69174a41dc039808503d20a0c0ac40dd92ee007cb2d8b7d26822b6c75b8af509ea1dec59b87e90ee243d4b728073235e11cc06e8b59085e09341aa8b23052e42d45918af516fa2afc0bd81d50f26303c5de88bd0c66544c8b486010d960ab45da8b84adcb3adc4bb801f09ea1decb72907701ba) (q (ReplayFast.packedGroup 6 0x47f693686ed0d6e47f497193b305d55c8e337972322922c1ab91c58d1bfa2c0a8f4c77f23d149b63e9926cae035c043bc8b0eae034becb80530581164c12b90c1d900f207aab8dcc071b9e5c16442881eae031df458856f995fa51ec589832f1622211458387792dcb367c581832f162207c40458b050f6213b427d8b01151e2b2474787a49b3f367c661547b85e651ec86588372dbf0cbc58656d78ebe02145dc96df0c2d3f4e098813726691a3e345868f0da61b447e956d382ce17ea6ecc1db10ba216444590191bb15b3e2799216ad9723c464f568f8ec60d94b38c4df2ca15996b2e80852d65596e3b1965789b2485ab29c42b07e616d4234564589c63be2b1dc06312aa275c22a87f3169958e63e9881ca9c3538422a562f96ee10445c755e18f2a58eaae7c7cf2c712fc604f8bf086db12cc1b646e78e9e1b9aadfd70115ad495e3c6925683fb1e4c0fe5531845254c2151c08b0545055e03e8156aa4b1f3ca924d498ee63522a8ec0632a3942763ac909c8057506c0154f0388f23c0a84cc791213155ce197971a80d3002c03445d1973217428a2c4cd228950b6300942c98871f1c621546f8f2651ba412c1471049397e3c88e5ea93b4cfca4e50e383aa438a670c06319c1416e82d929aa93f076ca4f55518c9e5a3aa79c6012c892f763c98bdca75b1e349d654b58f2659922ccc7950b3151f62bb917a8b6315dc2d84db58f2636d29f9c08b2ae53f7e2218fde83ff1e640ff4bdf97be0f329dec00b0862112c031800d08ad00ae55d8a9d16662df40158b1e93b7276c54d5341971e4d0456153ab971e2b0c593934180562cea999cab70a9e2aca924d4f3163546de1b084e7095146ae84f96e6a25b35e49024e699fe62e126e5d5cf1bd125be25484a70b924fca12dc07104b51b662bc8fff022e4922286c50d0d76014c5c986b526724a6c6e687db28fa060a286c6bb0d6a2e3c0298b931702191c038808916d62a045208a1b16ba10e42868aa5098225bc896933920b62be411891ab00c62d343d489c7017239a453f858b0db2372a8d5c09904621ad435d84c101122dac21c8b8f0c8e01c484f91ab0b16122447589cf183659628d5c579225a05b42fc85fb09d6101c59d8fbb15851b6636586d910460ab4b384dcb81662b0a4b7c6bb00a61ad494d450d8d761ad4029929b0d762d740448b6b1702014c5c986b5213e44b48d58dcb12de13bc27c850d15f2416e99c8e899b9e1f6c744450d969a018c5c78b810c8e143482d87a88a1b2d745c08b3b06aa10e432380711502290450d89c9139a271c63b8be9017258bc9d38603066a07f4286845092df0234179816b171e191c0388a811482286c8db90eb00c62d34561933301b6087412387a915f22b7c4e3809f02f607540598bbd040a009c3e8896ea6672b0c1b7816b08722e3c32380711482286c039811f023a2b7c11d87a9040227244e3854d18ee02e422b85f92e1a162c1238da915f2027474951b782d62e3c32391b700c62cec1aa8a811482286c561801f01be087412387a911122be28dbc01f2cc146ae5ae84ad299212f48758b3a9b971aec5ae86b5171e2e4c3238dcb09de13e40318b4d16764eac47589cf26721ea43ed905b15f2373c744505b844a59626e5d09f02d61aec35a808916d61af46e590eb1726416c99c50eb810a15e486bc34308dd416e5ae8b8f0c8e018c5a6905b21ae162c442897f1b9e23ac4e78e810f51435e7ca85f90836423ca3e831aa0b701c410e82470f522be456f8ac3138e07540bd90d69b9705ac5ae8439171e2e4c3238b3b12ca23ac4e7938b211e15e403187a9043a5c326d7c54d08a936262cf809f12fd355656f8b4d16ba2be46d78aa49a7f2d9c5b5882916d924ee5b58b770b1a2d7216fd5eb1699043e08c810f29bd014e35a86bb0d7a427c02981f325664bd462293bc83e707cc16f80530ef2022484f86bd0d761ad4350806325664bd48de8c2118be55040b682490cda12b4270970d0506474449d882915b62a845a4807f21d524ee0318adf15862d345528b3b16ba2c4403f82391a7e24ea35cc03f154107ce16f86bb0112014c3bc909f0d7a1ad40f986b9169e2b145b68ae1172e4ccc9599541049205b4553970d04724744b6b46b98d761ad43bc96f92ae107ce35d86b503e64bd216fc6bb00a61ad4a3c82df2682014c97986bb011243ec84f86bd0d6a1a84a0d86b90baa05b49de91bd1aaa2e5c56f8af9158655740ea822102f62f7447f88fd17d227ac3198811069246dc2c58b5d019e3bda6aacd55105200fc56d8abf15422bd45a48b67166e55bc03f84cb03aa36245234d5580c6290c50e8a8515c22db45628afb169e2cf42a781d504422f7447d8c77184a1fcc14182992e1a44241268aa6980701fc2658a468d73014c35d86b525650b7e02986bb0d6a4acc82d95bf1b960ab49a0805301121aec35a94b52aa20b7c847965318050b7e35a86bb0112014c6e5905b0ef24d048d58cc3055a56fc84f816d296a554471886bd271612b4b2b82831aaa074c18f821d05be162c2fd842b07e20fdc34f95e10d722d7a16fccc31c6243c43cf882905bd595e18e81d31aab013c025842b1aa946ae82d95bf1b960ab49a080530112427c35e86bb0d6a4f548d55267a4ce2d128d5c2ad2aa246ac959816d2e1a594e10e95e1172e5b5c5b655e1ae42) (ReplayFast.packedGroup 6 0x35ac4af88f72bd127163bc8cc3160e10f4586802718c2271457f841120d22c0454784c7004e41a46308a8f15fe2ab400b843d29462c0456495e911e618fc4698f8e938b00744e24c619b3e3184588877709d21ec2819c4fb1915367e73c802698c310f45868c612b0a367a630c7e929a610f66309069087a139496080dd09fa2a3c27b8b071602009cade8afd159229dc4af88b112aa02e403f8b03095a3ddc6e88ae3206608742ed914ca4b31de4b79443da4b2138458180270cc610f292cc32f1622009c583882b162646863798deaa2d31dec2768c22a0d3009c7c4cc2f1d53197c2164d9f90822c1a6cac65f230e10b665a8ec081bb009c06e8b01085a330627682f0885b03745808cc1161a365426d842c9b2b330458680dd1602009c3318cc4885b009c33184f10859358691c863a9983574458380dd16021dec2a1808b160a152458887d31b162004b6f91e315f931861788026985f1dec2788ea890cb1b2c6f545df817630ba06ec44b01ba17542a293dd0bbe2c123eec7772e0d177e2ea8c51065e022c9c645c799a630ba06ec0270cbe2c1c2a180dd0b8e2c0c2708d9f2cf6033c5898b110a9e2c142ef8d610b5a1384661875f27c217e22e3c0dd087b11e4216cec1004d037601384f705e1009e01380dd2e7d071e5ee87591b1d03763bc95d701b9009e06e866d0ef2452417987dd151e10f438b80dd0cda171c00d8b0914aa28ac5838865043a09245718e8f038e2ab400e879312aa192c0bd8c0f177a0824b9d8bdd012a13942168027069218ca432c86501b91f764bb80dc887b03743368b0d087a011487796f915c510f621e8b070fba3ddcb6f8afc8fbb1de406e8dfd15c6171c5808a8f087a2c1c00d8b05065e2c442a7877901ba5c8c5818cdd159110f606e81298ef2452a06ec5c700362c145808779161229545158aff01ba2bf4094947b2dbe2c4c5838aad180e55043288b0b24b22a3c58894d3002e153c42186691b3e2c0c56487911ad6255463b8c0f053b4a2cb9a412981ba2bf4ade812916062c2457180dd155a2bf457f85c700362c1403187791d1e2f8c585829d161a0cbc33496e51b290a7606e87790e2e4734a69412995c6037457e8129155a13ec98285d50b8e2c0400d8b050866018c3bc8b090f462c340678e8f106e34cc589829d161504a606e812909c25342094c0dd15fa2b8c5478aff22d22c2206ecaff0b8e2c0400d8b0508661de458480dd161a0cbc3348f7716222b8c2a787930252330cac28b0326f62a3c25883550916258c63b843c825303745868f770b8e006c5828b010cd21de45839731151e1ecc5648e8f043a59ba06ec5c70ef21f7406e8b072e62140462f812881bb1de406e90dd02532b8c58487dd05e6171c580801b160a10cc09440dd96122bfc3ee8b0306aa171c58084b10f22006c5828433049231849d6848b01ba2c4a630cb090fba2c0c3c88aff0c921c5c4b38be926963fac6038b1110522c4a094caff151e2ab400b8b0306aa2c0425887910c922954515817b045a4dec8d08e1929de229c4b38129004e3e223eecb0915fe19242e38b010ef21f7458384e11e1e2b2462f8aad151e2b8c74790688fbb2c2432485c71602006c582843300c65cc441a8b132522351c58586010d9a1f741248ac919822b8a3eecb090b8e2c0400d883516265cc454784c3155a005c56481c7047201fc4aa895f181e22c498680c301ba2b8a2e3c77916122ab42e39743209209247bb8b0719262c34b988a8f18c21f7457f57438b8e5cfc27687a31d6e5d0c589973929a5301e6038d30ae875cfc27687a3161a20dc57e57418c264d8ab9fcafd2b7b5b7c58347dd960656f4b0487dc8b8f5d04583973f161a171cade574196122ab4571973f161a2b242e38b13106e2bf47588a8f09da311457f94b516062fe64da80af20a1171e5568ae3159208847478b092e7e2c343258c4515fe5d0475885c716060d54ba18b0b0c021b345fc94d3055a5cb4ab957439da2534a2e3d7411d625cfc57e8b0d0ef22134a6985c7160d5d066228aff155a2b8c56482212e7e2c34584817b0f262a3ca5a8b0309b653448289291011a2c2c8ec8d12ae7f2b8c5568779161219a48c387b1196a2bfc27a8b03159252d4547573d89ea1eeab9dcb030f2205ec9bd8208ae731f4c1c75737811a4142b9ac4bf06aa10e43c8893712c6122c620809728c55b7e422884d2dbd5cce1999362adbb13f4b6e56dfadbe2c42b98c24d0ef23c9c3bc824d16122c347588b0100362c143d98f0f2bbe19145818aff0f221634a11896710822fa458891cd26955cbe3bd84f50f6d4fde401811d27ee4f7e215804d07ea4f7a6c1c3cd088a360ab96c77d0fa6302492c572b82de091c18f5729910a318c8f7525995fa496458797292e265caab94d259161e5ca457f8afd16165cac57e8ac9046e1f4cb3a92050b6e022c582930524da326c7478e491612312c300864d1a9a2c02b94d259161e5ca42bb891b0d822bf4b95c84916195ca692c8b0f15fa2b2411b972910923a2c58657299602018c57f8b03097a01c40458b0516164c1458486010c9a35343d48dd7139a49b45f4934aa4b31f4c19785c719a2496448d880117721b1c08c815909da51060458f50a4b31f4c92c5305ae4e51046a3d3051a8d5c9e58885310116262aa20d03f0f7a5102b92c6bb03f5)))) (q (q (ReplayFast.packedGroup 6 0x553456b85c5153955361d680630f225394aa68a2715b24b3c5008a4d159e2a2cba68accaa9b018c3c894e50fd20eb40eb828d2a9a2cd45958a930c021a8c2a7807f117a58eaaa6c0630f225394ba383551bca519aa72c3ad15a62cbc0eb974729c94ffe1d680632a9a5d1cba2879106aa4ffcba58ad303ae53929ffc063168e4ffc567574bae96289c56c92cf14022934545974d82ae263aba5d5252e93338c54f57478e2e506aba2cad72e8a2d8a96ed54d00c6539496e8ad72e8b2d146718a9ca5bb018c96e9745288153965b194e516c95d161aa8de4ae8713dc3d7c4e10f5e3742b34d56f151608b456347af8f5e3b02af5caa9156e2acc6718a88aa9b2cbc5668b2b19c62a4aa33cb65168e2a7c56c8abd0472338aa20cb35153e434c57951098a9e442296ec79100c6258c4b38be925ba293caa69104a5bb258c6128c7700c628ec53a8a1516ca2cd45a38a9f0a9e442414786af0fe5279e0328717004e41c4698880909c213b47a2806309ee022c96e94670f2251049bb8b8916d6263c4f38ff2a8831de427084ed0fa65102acfc6012d11459656c860122c9519e96e877900ca1c5c0138b810fa6207c2f2880105064e5656b81d709f62a742768b4509ee302458f8c9f266723cc669802aa5bb0194838880909c213b47a284f709f65cfc3e98b3b169a2a9496e8af90cbe18fc1a48e1912c61e84af552dd84262a945a6802700c612b4045821d04924b7456f925b03ae01fc14285c711e607a2032c02709da13dc27d808b00ca4ccc5be93952e862e3a9cacb491ba20874b8e53339a622e1430090710f2213dc0458b6709da20242708f4500c612b499980fb1fe54cce59b861912c6263c677858b10461b2ca0d885a82af153c63b8c2522120a3c35587f280cb009c69884fb09da12b4045832f00ca2e245b28b47153e1de433487b3043a338c56c406582ae009c27d84ed095a022c0328b6315ae2a745a2832f1702338c2e2c2391575055e37993e11046198c2f58c8c80cb0cbc01390711a620eb440484e109da3d1403184f709f612b404585d50f2218040ab81f126663cd410e824924b64e540eb9475050a23b449a81e928fe019432885c51675019630c806325860194a338b3aa8ff2a6403f8b40a8cf018c03285c596561e9454940658c021e4445d8be9251623944758c1f1fee252c1aa8cef053a59042cf80650b894e563c88063144e28045268ad315be2b3c5458acd0a9e4e54328829d18ee30943f986ab22114cce013907109f6202427084ed1e8a022c197806315862acc5449333155251d4a3352dd843a092492d8aa91586516455b8ab30f4a2a220abc6010f2220247a28063095a055c74788e511d62aac54490d31561055e19781571e6b1de479341578c021e4430c802710123d14031808b043a055c74788bd11ca22ec3ae895511d62fa44818f0329aa162c41186cb09062be45638f3515da01fc52344838f2205ec241863482af180430c856f02ae2b940ed959e82af18043c88063050e5b045738a8d14a2280c5148aed15d2194400b829d0a9e055c63b8c251fe649dc3f981df2cd141c627084ed09f612b40458b51167e2a5c96e877920e22d6433487b3043a5ceca3f8026ad8305ecb60573b8fbe14b4b82507189c213b469884f7165a2cfc96e973b16aa13ec54b8063095a19245688b570d462d54366808b16a2153c1d6807f148e25544ac8c0f13ba1fcc141828d160641c4a2e52dd9a6213845ab973b16aa180427d8a9709da2cfc27b8b2d075a20247a2806316ba1de43e9832f103e2d642f2880115a20a0cb548aeb054647cc6048b19156a4b7464f573b89c25cec5ae97438fa65cfe8eb9704ae7736ac01384fb09c22a5c2768b3f01162d442568dd1043a51fe6718ad0a05f40bc6998aea9b571f7c6d5947f11095cc62708c5eae53100c873429d802e263c14e564bac961c52b91c4390b3e025c2444d758b7235d20dbc631036e18aab83c52d0fbe37fc98f57019a4245eab7ccd21203d5b962198cd8a2af01c421c84bd22ad5b7e26b836b094556c620f948e9b3f56c46ff8d9ead531e4c0ea8caf19ed59c63bd84f51845581e3ef852d2bdb221440d55d782ce1cb421296a8a94716f4a7753dda7ba528a726c78d1c995746125963e9cbb1cdc72e8714ab97131c67155bd9fe6258aacac07f29c154be00b94e0a25748e489594a2a9df0b6c91854d38b6a16e4a51d2390092073c39b4e0b86ce382aa3dc4f9210142f685e8d38a7c3221441153dd8de61cd41f98638a6f71bcc68d534b8a3a1a044a552c189ae0d9c25151ff82ce47fa8facf95282e22128efc7d51965366e6cd82129eb31df43af8027161e3d64588514d93921e84b03459589c61652834c6e507553e3e3af86ed103a206c34b83fb29e13d66a6e9537107e209c57e8b1321a247d423b8ebba3be206a6cfd4f100a2207a4b4c3650ec259c2491d1732e51009e3bc802681bb092c4b44027804e248c33380dd15c6451c610973e9247009c4918d9f1625248e06e8ae3087a009c75d952f12465cb43af865f1842534a75dc43d161a2c1cae580dd2e022b8c83480270fa657b475d804905d25b3432f959505e13aee0138c630e0e3aea6cfc65f0ef20374571947b18422bf2630c2490f710376013865f01b927161fd8f5881bb41a45808c61151e271458180dd1592) (ReplayFast.packedGroup 6 0x22c07d8027062a142c2e095b90d9615bc42d8843132a23ac2e240fb86aa36ac17b83ad00821de43d8866d0c8a0bc43d1808b0baa0954a5f852913ce03ec7be804105e21e8c3bc94d115162b7c67687d30a0e162c5f0cbe1103d3df617b83ad06aa52fc2ea808b00821e8c17887790f621914336852901f6293c4cb80bb0d9a1e44a9281b12e724d0455240fb80821e8c0458b67171e2bd407d8dca8a530d54294884315b514a60eb87710a52210c5b345298f2210e46f2910514f214a217bc3ad00821de43d8866d0f46022c5b28b85166a2a7c17b8af3062a2b6401381d71b9638de4218b889b9701043bc87b10c8a5ce428380630d965a226d5c0410ef21ec433682f10eb236ac71b86011b962cd455e8b5716422a7c5c483152e722b6401392c7050a550a71bcdab0eb201043bc87b10cda0bc43d18b81153a2c7c55d85c12e72009c56b8b45050a4ccc5354dab80820bc43d18daa9b9718045798b35157a2d5c59082f7153d36ae6d58601170a210c5904daba2c22df26aac0351a4217d41e7846c99b72214024804d21b52f860208db329fe4c8caa08dca93cf022c718973916ba10e45b549b79bd2206c5c08ac3171e2be43ed95e502f62e24a4988fe8c532abc58d8ae516322c8421c935e8bcb2b1c5668a8b2de22aa228ac823264648ba285c7df1aa2206c17188848a0f1f4c92f93b32986012218ac7df05c23fec0c1824b13cd055e3ca8be080835d0c0204065996210aa020c041004e0194156880909c213b47a2806309ee13ec256808b02ae2cb45a88b3f152e141c5758ad10446338c5ae87d30a1630242f28b191b160c542868b568a0f13840ab84fb152e13b459f808b16a213dc5968041004e019415688091e8a018c25682d7180e2c645ab8315a0ba28cc5068a6515a247cc03f8285193e23b447a88c7123a321c993826b08aa115c2878515032a141a0abc065062a0b9c44281571bd21b2c19782e900920f7460383ad05ae0104013880909c213b47a2806309ee13ec256808b283606c44db87910c522a4c58a8b35159a18040eb8e368c53418c31487590c02180c53a8a1516ca2a7c55e8ad916420a1409c888d19ea336a4dbc041004e0c540328157065e1f4c16b8b1f15ae0a149ca4629a0c61e441aa885b1eca26544cb81d703be516430e88eb01762a2c56d8acb14022934569801706fa29fcac38d648363018c5a28b2b16824b1c56781d72d11055e032831505ce0ba40248c0705ae010427084ed09ee13ec25685d502ae107c37c86692469055e01388091e8a022ca0d81b102ae2e0459d8b89171e1e441aa952515bd055e1d680630c5231dc9de89b7214e210c5b38aa1147a29e40ab8b84936f2c545488b1b145a2c8452c81568c53506c49b898f25864ca44218529a8362df45b38aa1147a2cdc5c28abf0f220a7218ac04100ca0ab440484e109da3d1427b84fb095a4a7418a88fb126e258c4c7852910123d143148ab11512434c55d4629804e076cb34915e8a533c0c2c5808b15d22b9c5768a8d14a2280c57883550b3e166c24580931556194400b837d066a33d431886330c021b2c0a98af28a171de402080650fa60cbc6f48c092cf218a218ac77909c24a740208065101213b47a28063062a2bc42858af30fb6014cb4392e315ca22147358af51086473457c450b81162bb47478ff2862b01040138065055a13b427b84fb095a0c545998b45153a2aec04c81db002e08b485889011a02030c03f8ad6862b01040138065055a202427084ed1e8a018c27b84fb0a161f6c02983152d0e4b8c58a88851cd62cdc3bc8843239a2cea285c1db253a0eb44a5860128822a7c4b580991206081c1168abc862b0d54020802703b631dc270929d00ca20242768f4500c613dc27d84ad01161f6c029968725c6443444293bd1cd60c542e28ff7091638643248999148a2a443e88ef518822fc44cb89030a150c563ed806509c213b44048f45008213ecb438027055a13dc4b58903062a2a44285ce0915110c56a8489b6821b01fc54e404180821f7c03282e3110a206c172804907ee0b8415684e109da13ec2e08d548083019417282e300921f7c442881b0df21b2c7d583ad05c20b446d5880909c213b47a284f709f612b40458799062a14a44c789950c3a23ac2e29563184a17148b0899f18ee4a7403194410d4644144de953b2abe1714351929d1fee018c32483552586122c020806d1332142c1d283a10fe62174aaa810d033a21fa2e2d3cb16b114a603282e505c601243ef888510361be417082d11f5636ac27b84fb09c24ca42948b5916fa2a8459b8af505ee2afa294c4f71b56138403282d105ca0b8c02487df110a206c37c8fab10864ca218ac4ad062a4ca4294829726f10c564ca88eb1e063df418a4529a5de0eb40318529131e26546128921133e23ac78193d116a22d5c5ac96b90a9e147a294d329108614a2032c4e109da13dc27d84ad1a6241c403287df1b565cec40f85e513ce1712853c843166d17164048f450fbe207c2c58f0312ce2fa42e2877923964dda2e2c8091e8a3c0c4b18c7711d64bbc031808b0b8a4594b6390f91ad6153c4cc8b65214e2cba4f3c7df227a086a2e2c7e901162df456b8b45153a23546b5895501723c0c4219195163d01968388d31101213842768f4509ee13ec256808b004e01944f3974327fe)) (q (ReplayFast.packedGroup 6 0x7c10e82f101164a740b8819b062a009c7478629071628e45098a7116c62ccc55d8af127e22b5c21c81cb10860a145c0852900c65c7c25890e3060225ac3ae860510b20fbc346858b110a12240d295048d1b01043bc82f10f6219b43da802b049a1e8c01f954105ee0eb40b8819b062a18a41c5884317021f4c94e864517c226da1f7c40b0da20d441d1859b07dd0c0614288f7120621cc0f48d4b113e0c021c5ce8f0c8a20243668601071614a442194e687174a740318f45071518a618a8027033605c417b83ad0ef200acaa080410f4600fc3da824d0f6219b40458f07159618a430080630ee2539c294d1eb0ff6481a18ac19b02e21de4015954100821ed412687b10cda022c2e083151e0e2c5458d8aaf164e2b9456587710a2b07545f143158b8201043d1802b007e0bc496b85c100821e8c015803f062a210c56f43158b82066c0b887790056550402082f1253a0bdc1d687a3007e1ec4336864501160c545588ab715862aac1aa84390ee2503218ac19b0c0201043d1850b0d9617043bc802b2a8200fc3d886450396210c5ec8af8833705c43bc802b2a82010417882f70f4600fc3da824d0f6219b4322808b16ca2af45bd8b2115b2066c2e08e3683372bcc0bd81d5166a0d545908a1514ea28ec1d680272c5a0a1470494bf11f623fc3a186030f42241c5f482931cee09aca29946f033603ac815417185ee05c45ab42f78ef200acaa080410f6a09343d8866d05e21e8c7d58d310fb6014cb3c92e319b505c63bc802b2a822bac0208ab505e22d543da824d16321e8c01f821d10864c345ae89970b82240c9df402b80821de43da821d0f6219b417887a30056570462f80fb02e21d8c3ef802705ee0c2c18a858b25e243c428a8b5716aa2ad45688aeb051a1dc45e8930c8a2b022c02087a305e21de43da87b10c8a19b401582f32b82317c07d81710fbe1d8c17b830b062a162c97890f10b764a747478027043a56e428a8b33153a2aec5788ad70d1a005c25f80990ee256dc47a8956862b01043d187790f6219b40b8876305ee0c2c0158c5f0fbe3a3c07d83ad2b820bcc3da821d0c8a0bc404585d5233217f42fc8109080e150c41182ad13ce0c5402b85c51b56301c56b852915b536ae5c2851516f5301e3b88027051a3a3c10e8c0716fa2aec57886a322be3f1c3f94c07ab724a74294910516ce1ae451e8abf053a2cda2e2cb572a1a511a18ac3150b8a54345ab49e780821e8c3bc87b10cda05c43b182f7061600ac62f95c105e2279c59d8b5d15862e0457c8fbb15490c2e2db84a3269a466217bc1710fbe1d8c01580fb00821de462f95c105e61ec433686450f6a0bc43d1808b02a20c2c17b88230d960c5482584a2862b3a3c18a8b8916762d745618b8115f22a943008dc4862b3a3c01383ad0b8a2d445ab8b5916aa2ad4568945d0d460a343b8898f062a40bc4cf8511137917162e286b9157e2cdc5be8af5296a2b6a2e2ce8f004e087428a8b33153a2aec5788ad70d1a005c25f80990ee203147ae88a885ef01043bc87b5005605b462f81710fbe009c3b180fb075a570410e87b10cda191417887a3011620242c585b725e25acc17b4515875a14a459a8abd0a2a2a7a294c6010d9a17943b885c485ef4a748788e8f00c63d1497782f716ae2d548178ab485ef50c496e4171805601043bc87b505ee22140b882e30a520c4413c452980560bdc44281711a3606fc17190d101160c7414f80fd05010bde07d80410ef21ed417887a31036207c6d9830b021105c602087790056317c74790d101f60eb4ae087b5043a1ec4336864505e21e8c045858b0b6e22142dd92f121e20b6440e86cb037e05c417b81510a522d545998a9d15762bc4adc8017097e02648148d688a533a3c01383ad05e6087404585290c02179414687710b8a51745e8cf5d131d171630095b91eca2ac46998ee085ef207436590d101160c742ff82830a860bdc18a8529966a2af454f95930a2b2bcca5a8ad8862b4a7430086a30bca1dc43f989dd1b1a238cadc945c85ef4a745aa8b3316f62a7455d8af115ae56e43518017097e02643b895b713c21fca0b8c42b0bde4a3c18e40fb8fb65a1a015c0410ef21ec433682f10f4600ac7d58d31180e1f6c029932325c62214917402b80821de43d8866d05e21e8c01585b701f605c428a94ff2c9905c62db80410ef21ec433687a317a235d477b817107e6593a07dc041062a464a015c04101f6534402087790f620bc458f87a30cda0bdc468802a85ef0c54013804105e22b5c14281d715762a743d18b7d0f42210c5358b812e722d1207dcdab00821de43d8866d0c8a0bc43d1808b01f62c8c58a8b1b16324ca45908a91155e1b341aa84390f22265400b84bf0b1223ac83e858b1c32101c572964f009653fc17493e081f736ac1d680410ef21ec433687a3011603ec55f8ab515622adc55e8a89149e0d5421c899511d63864555831528b2210c6e58ac281f701043d180fb16b2210c54b80410ef21ec43368b2d0f46279c5ae87d30b825ce401391f315a2018c59f828514d601fc26588f5190e340422a8c290a86054464b815881f736ac1d680410ef21ec4336864505e21e8c045879105ee03ec5978a93166e10e4366884316761704b9c8027159a018c0d881d7050a1d7447b8a6a81f736ac02087790f6219b432282f10f46) (q (ReplayFast.packedGroup 6 0x2d6498784bb0b1a10e468d80270ea23b4c57a93431a52258c33a95609da70b5c23b8c20980f1e4cb6045dd8eee1ec42569639055a37a42c587d3276601045b9808b16ce1ae401f8a79142e28f456d8c0716b2173482e843907fe0b5c1708b23004e18f455f828503ae2df470284f1166e4ac4a0d91b1002e1772702cb490a8a52f2603cadb2c7237a43e9804116e6022c01f8c0700a232d416c8b4923c22c8a664c2491ba12fc64aa80b9131929c62c58ef686bf1f941af486590ca4e5a312d029131907360e6865f272d073632f86251efa07348258b7c839b197c664862516aa07341e68b63087240ac5788f7d00822dbc5bd86cb0fa64ecc6f485cd07ba4a74b1c82ad0b161ddc32283ad0fea38147478a7112c6259c4b5892117d2240c4ec8a9d2dba3ac485980630a8a4d2a538c3cd16c610e45be8b7b0da628e45388a1326862a74b6e8eb11f763b4c89085991fa202745f246259992197c81581cd0d963df4b1c82ad1bd2162c02083cd21b6429c702905d0c4a26cc366890116ae2bcc47583cd16ca10e487f9343166a5b7454f46259efa07343bb865f21b6429c3fa802720561b3457981db19922d5c1e68b65087229d450a8a3b008226cc36587d3276637a42e683dd253a58e4156858b0c8a0eb44ec8a9f2dba3ac47dd8ed300c60d548d889611cbe259c3128be917e2083286dcf7d00821b2c0e68cc90cbe40acb1c82ad079a381482e86cd15e6075410f90db17ba2af286dc65f039a1b2c7be9639205601046f48cc91c0a0f34156905d0d9a2d5c5b284391366162c48088eb21fe19b459a505d8d722d9c5b9905d16b1332632f902b039a1b2c7be96391bd21f4c0208645180e014401382d9214e19b47dd90db20ee00fc35c8abf15ea08a400b8e0902f6332286dc65f039a3df436596391bd2014416c80412ba9429e5918b210d9a2c7a83bc84d13653eee7dd8b36a0e31ae45b38b7316b22b6c82ecaf52b8a4d0a810cad9157a2d94579822103aa4082815c6cb1efa0734b1c82d7205600fc32f904b80825524817c6cd289940ae0e686cb2c720b840138de90fa6530c02882d7055a162c02083cd0c8a19b432f8e0503ae40ac51e8a1714f21ae45c28b3716fa2afc5b38b7316b2540c9588017097e10e48d885dd92ce06244698edb0bba0dfa815cfbb136655243668abd16ca2d5cb048a9e839b197c0e6500d908220a45b8804117153fc6a598b82839b07347d58fc7a72e3fc47e38b829fe352cc7e3c041108226ca7ddcb330d9a2cd20e6d397039a2e448fb93971722239e020930e893b12743b241cda72e2e440208af5261e19b43228abf16fa2e1435c8fab02f608b4a7581cd0d521aac33c86cb272e2e4468d802700822dcc0458b6716fa2e1436e803f14f2285c51e8e052e3a2d2483b8909196e4ea480c80e710f9073659b86cb272e2e4468d8027170a2df430086b9045a05ec00b82f30f2601045b98fab01162d9c2a486dd0dbe29e451e83ad039a10cc5a48e050ea21fcc83b89dc839b076cb7688e3117a0af44ee88cf110e1fcc0c788e7051e07327d5cb81171e1b345c44f7d972252cc9a247b78ef613b4afe87b69ebb55745c04e998eee317a73bc28d19ed2f2e5e583a89c6f368c77d83ff245a3c4a6eecb1117122dac5ae8adf0c0210e4a3a4dcb80e2193c7f9966a9b570b5c7cd4d318cb209143d44cdba2e65c12653c9b726c131c625f81e097d73e446ee4bd189b64d8a531c24509aa005c88a49e78b1a165cb4649b78fd24bd402092a28da3166c2cf888a8d1b0d5425f8a628c5316dc806438b8efa4612015cacb00562b741c589e70c522b4c4db8adf155200ac56e868d15ae193c5458ac715964fd43e98bd10d961b445678beb15aa529c3d489c7177a02e4704934315922b44603c81b103a0b8c0284beb8efe1f4c56b864f159615dc9038beb15920a9c704811d12063ffc4e88ad109821ea25f5c77f2dea2faa368c6cb15522b7456b864f15964fd426687a9138e2ef47048ac90a161b425f5cca71c091b4656e86d115a92f864238ada97a3193c563817b00e22a2c5658a4d1402289c5e88acf099a1ea44e689c701662fa45de8ad11b1e1d6410282ad240a2f625e8c64f158e01c4565877f02f61f047688ac915b224c470449e7936e2b7c554802b15ba1a3456b864f15962b1c3a1876700c6279c5708bd11b1e265c4818e090f822b225e8cadf15ba2b2c3658bd11c0a1b048f58bd990962b525e8c7d30a1a1a624f3c02b06b62b72314c02b15ba022c31449b780562b7441f8aca913f20fc56f4873910a4ad2368c84b15951a360158add159614a40158add1d1618a61ad8ae08a53212456d438b90662b82180c1f9004d00ae1c58ad500560c04570438b95961de4127884d1e4e2b6a1adc83315950c565f58bdc86032b2c180832f25f10c06565883715b50bde5b386b928ca2b6a0cdc0cd09c246247ff90010bfe4a24b2940cd819a330a0b8c04125e9033632f84e10baa033c63884e10f6a175406780cd02e2162c8cc85fd07e63bda0b8c4e10f6a033404695411e1e197c01f804102e2170497a417180824bcc27087b5043a009c4e092f51fe23a648e69449272e20444f588fd1d8e502a020c5d500821de43d187b10f6a19b40158171019e0d6c066830a82e30bdc1d687790056550402087a3007e1ed412687b10cda) (ReplayFast.packedGroup 6 0x3dc283bc15b047e0312825d033205f5264817503389b63312817c44309b6129c904814b015d21b675392b28bbb21d45c88dc90bba21d43d18b908bbb2d3c43a8cd1167a175456284ad09c213ec5af8f45154e40bc5c1801b1c3e19442ee8b6d15c22e441978b970a9e0d543288017150a290c4368d6b1652255463b87a5181e5cd43ac81b6a05f334427088751722198c7604e9d8d421fca662c65f198921d638b80692d9221d42768e9d0ef255c274eccd110ea13b41788b831d3a2d7c38b80692d922b1497a8afb205e2cf22eecafb16be12fc2ee87570eb63712817ceb1154e52d45704e9d90ea13b417887170ef233440668e9d17f2534274ec4ed0ef2110c62f8d751a42066a43ac71700d25b243bc8e9d09c255c474e84e105e22e0c6688b3d169e21d45538ac50cae2bec0bd936f15c13a7638b80692d923a7497a4ea1849e374274ecf4516be334459e8b4f10ea2a9c2658ac50e2e01a4b648b970ef23a74610865f1706387c00d835516da2b84436c54f049208e46718d6b004e255467880b910d93a767a28cd1167a2d3c43a8aa709962b1432b85dd1b3a2e0a2eecb5f15f602641aa817b1c32426c4b587591206177243ac71700d25b243bc84fb1d4221d2692c33326d5300e34c869d07fa0ed2600cb1f255609d25d8d25304f105c6094817094ef013c02585d2937f13dc692438f865e50d20ced57516dd036606c945c80d301a44ee895915c20e3c3bb83cd16da067459e866d2daa2de453b946525022a9a0cec38f079a2db43bb8ae100d227744ac8b91033a197c4df8b7914ee5194b6d8fb3154e3c3c5af419d971601a44ee8ae117222b141b7838f0eee36344788b83149e4c345af8afb1822067459496db16f2170427080cd004e42446ba8aa7050a327c5a78577033506765628b9100d227746c68b8b17064c3457d8a4f16be0e3c3bb8c391e1e5cc40ce8bb0937f0e3c1e689bf18b62d3a1c7c06913ba36345c58b91071e2d7c6008a4f1706197c1b78ec098033004959438fa5662e2c03489dd1b1a07341c7877b19a22cf497a84e119860bc43228ac5214e2e0a1c7d2b3172e01a44ee838f1803334459e438f871e2db45a78ae112b20dbc3bc80cd18062a9a1c7d32f003501a60348b4f18023a74622857709da1dec3d8902f2b763a641c787632cba11b43058345100604749ef9072a05f01a45a78c0109da3a7456285c121220bc45c18c45167a2e2c5c88afb2cee4c344ca8eb111d62a9ca8c8bb09d3b01a45a78c0109da1dec5c58b91075a2e5c570877110862ca48248afb19a21ec417881d52bfa2e0c9798ac528264c340bd82212ada39164cb89031c8a4142600c069256629de5a78a7718022b145c58b830c020f345bc8b91039a192c74e8b5f2ada39fc6228b3d06aa12dc2c44e9d8ef62e447878e9c9f773ebc3bd866d0686333406a91ae9d3b2ca44268b7898032e2c53b8b8316f22d3c5c88ac518022ec4b6d4c0197220f34553801d158a2db45bc96091f5e2cf25d8caa715c208e45c18b4f16be300474c8afb261a265c481930b188a5cda53bcf89169d182604b809317c910b6617842c80d3112c034860914ee4acc3bb938d18422ec488f8ae1049a3a725d8cbb100c63eea623c08d188d3eee5c183ad28253b5e19991ec94ef01a41e692b28c1301a40cec64516f2112c03183ad0ef2197c3368b832566006c5628b3d17625b1476b84c315c2504c9c68f0f04922a9c00b823914ee01fc4af94e111ee0544a56970c80d3112c5c880691f762e5c5d8819d137e2ca42e0865f0cda009ca248b3d2b7618224dfc44b17621704013819d2daa2cf45948b91206618268488aa715c22b1414281cb0cae18249c3419d8eee06746618fb316bd06763bb844b00c63ecc32f8b5f21662e0a034c44b00c62a145218b8b172207341d686a3136e40bc3f9904b16da2ec43bc90770c8a197c3368b83158a2cf430090a7131e31dc4cf89bf2a760e941d0819d21662d7c998968900d21152859c3ad2e62504a853c6011b6e363c5af973115f541de3bc844b176256146618c21154e2d7c7118afb096a026483b8955181e02e4245834919a21de46618b5f17162e4459e8a4f0c7e2e0a83bd58508962544570504b83f2009c1468ae0a05f26dc225854f0fe22db400d81f90ef2197c6e88cc31842451cac2821d16be2bec7118e8f167a2a9cab28ae0a0531f7c01350219686338c54d4fc7924a0cea7ddc08b079a2e5a7d5cfb512c631dc6ae4f7d8ee22b3269ec0731a7926ce125972e8ea30934b9745dd96be2bec7119526839b1b2c2ee81cd0c7517762ee88650d963fc402087511f5637a4b1c89b300a20b6483b90a693673eec2ee8f7d0d9a21947f886cb0ea23eacb1c82ad039a01044d9808b1f8e30e48104fc78bba3df436688651fe20104a264fbb9efa21942ee8ff10ef207343d98041049a40ba7bec8650bba3fc43bc81cd0f6601047be824d2a913df643285dd1fe2010436581cd13661d447d587790f66552454e808b16c60874b1c82ad1bd2346c61c82d915e23a3c0288abb16aa5c3c8af47519f8e177643281cd0d962e145c885dd171e1d447698ca68ea30eb40e68b8510ca2e443a886cb0bba2e3c56d86b915ea088c653804116e6022c5b386b91a36009c65a95cb16911d4636585dd171e2b6c3b8808b16ce01045b985490d72))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x284420b8eb30b16147a8e5d21b16b1464e3e287711c76434475587a103ae464c27a84e91e8a4a744a54eab9c7601a4868828d03ae3aac38b89b70e2e01043bc87a10ee21fa41248dd1232a21045b08ab923963c3c26d8a9b14d656b28e5c2d700822d4c21c8791220a2dc420b87db197f207465f870321cd3aae3d0828d0ee2472c7bb86b91d562afa8e5c0410ef21e8498b90678cd2419c3d951af8f222c7a8cad5af16dd32463c98bdd02f632426acc31d03a6431c027804b1ab143463d0877920ce1ed271dc7a1182a434471d84ed0ef608743da5193982a45aeb348aab04462a22868d0d1105a20ac58e8e3b0ef61e843348f772e7a3cde5778f371535458658d8f7715d943463f48809256540963bc8929a28e197c4944e3b9c76006c3d08f8fa0ce374271dc82d10121e8414681d71c762d0458d96eb1f1e2a645358ab69f1f5614334882916cd38ee41687a11c762c5c9a386691eee2ba44158b432b0a2a5479bc223182938ee40487a118ee153c4148e3b136e1ae49568e771ad61de457a97312b9938ee219854f184a0a343e287710fe61a843d08c770ef219a430b833308a2255c256821d0f71327e404878b26ea4bcc7bb8b1e934f087471d423384660bcc8318ab909f61e8a358cb49193e1ae234ac69514b21e84524823318291a5634a8a610d6229f43d089a71829387642088291b832a140208a6c934f3ac45228239149126963af90d124fe3704af6492d86aa1b6c83e47a79a423ffa358c7a1182a08ec5244695984a1f14146877103ae38743f986a10d2a29f40388827107e20f441d8a852c8629645368a7908661ac449687a68d6301c42198a79143e00ec01c8037004a27e4010802318ee19ac32e8a5d18aa132477a8ff3120a1ac442e89a4925b00ec01c8037004a0084011875f21a244ac62a8f8f1fe657ba3d3c69514fa1dc43e28c251c3a0a343f986a10f42185c19989570f4e24b234acc77204a29a421989a714da210434a884505ee291452c824d1e69269e8128a690866309470e828d0f8a1dc43f9803b007200dc01280210046075c0208a85105a20a452c8a791e6e31543c58ff30d621de43348f77134e330cac28a5122d6359c5324f3780822a144148a79105a29643d08f36a04b112c3d085090036590c416882b105229645368a791e6f4094331807f2b0a291270ec44b0f42155c2a78a6d14d23cdc53e801b204a01fc70e8a44a04b0a343b890249e6f153c4139642925b31dc3b88451104e10ccb21435d811628d2193c3271e6d0c860e7816f06420c7c847924486530ca428e8fb5077a0f9419d892d06b934de69b8d128607193c32c8b3d06062e0a89ec64f158944360458068a1ff01a4562823b172943e632e812aa1b701cca5650a7974a412e3f187fd179e20027d9c77d23953b5e433887f117221741928f669d7f43ec0fc85309cb70bdc5b94da595862e3c56f8b8928222be25e6c45328f126fe5508b2315ea54245ac486d96ca153c5a3470d88420d041cd45dda5ea114e668838f0bba3344229866d0ef201a472d88e1054244fcb3f8c6918424f9c5dc82ad0a86046c4328e311cfe388c408970d13d609344ac81892a0e3afc41a85df979a2d0a2eeccd108a619b43bc8069004e17742ef8c2127ce38c473f929f0e1a20d45778ab9153647545a9470d957e2a8457a91d516b1177e668838e8bbb19b427e89bf2b060e3a229cc5117be0e3a21ec7d50d760c0630b8341180501a6180843d0cda1de4034967f06021774959430195c20cbc5cb8779087a17745bc8ac520962ca468b8f7721de37f425684f115f655bc5538b5f169e1c340ea807f19ba3d0473f828d060110f65708ac5167a21b455380170bba2de42298b5f096e08e421e8063169e3d1403f85df1652056ca7096c50e1a006c3ee83cc8bbf3d145a78b5f167a2de47d98b970d2a255405c925921b510f621e80690cd20cbc2ee85df1eee50d22efcac510da2a9c2298b5f167a2beca5a8ec1170510f6562886d154e2cf421e8b97065e3a9c35d8b91165236942ef893e9b4b1dec4368aa70bba2de459e845316be12dc5628da51722195c20889bb1dae3c5a6d2cac5167a21b455380170bba2de42298b5f096e369433490a6887b1fa45628b3d10da2a9c00b85dd16f2114c5af84b7087a18749598da50cd21ad4853d56706660d141be865117061bacb5d8f109daf3b5c5c1443d8fd2177447a92b30ef62b144368aa704721ad4ab38345182a10f43f190b5180536961a483552cce2e0a436c5dd214e3694034886d271936961978da52869429e22990a71c462bec2ee8b79167a2d7c25b8ac500c62d3c7a290f9065e1c34a1a87790cd249645c1801b0ca205ec1aa8e7f21323eac30083331f4e2e2a87ccb4f16be43e49c640898fc20224ac791eca14f429c2298eb7169e17745af8f7721f33ecc95950db9706006c99650b38ef63dc68598f0f2e21032e065905088a7114c2ee8f710ef242ce78794349ee3114c3bb8f0f0bba5c42229c453065e1ddc8e6806888a73dc45a78063158a2cf455385dd16f213445cb870d21662bec570807f0ef24ab433490db004e14c473b828d11ea23c464389dd08a626ac3f950db954e2bec11681f92d4542ce2ee90a71eee4aca853c5dd16524e24825c5dd16f20cbc4228b969ee317748258f71071f0e3c9c64f7189b6) (ReplayFast.packedGroup 6 0x4434b5c957d03050e0e35681071e6e2e347c78c250f8a0a343b887e903ae0954829838311aa2e1c3ed8e8915ee088c55189a705b253c444287031ac61a7c35086bd0fe6150c80d49a7843a05bc18d928f055204844d3888527c217ec2fc870309f210aa4d3cdcf2afe2bda46ac21d011630943b887e90d4644343f989230a865a7c3b18701154605bc80f84ef102e52dc2384383971a022c2db82eb170e1a8c3f985432d3e135c22184a3295e11b41c183f324050bae2db960505d51cbe38488130e0e01240b385fb2caa10aa2f5c7db0dfa3aea175c7db1b9a47ba0a4c7c50d5638ea083cf8f01161ab461287c5051a1dc44d386a10fe6150c397810705d64abc21c814923224b5a0a4c14909ae1c94a574477a32628fa175c1070e5e309414687c50ee2269c35087f30a863e3c3f481d704aa0bac44286fb05b2073c2f584770e76486c10e842f0f4207a4039900285d7309414687c50ee2269c35087f30a863e3c12a8bc705d621b65e3886c820f1cbc612828d0f8a1dc44d386a10fe6150c7c7808b10121ab43f48f452d3e16dc41f9249178e041c436c6f9226e059c024410781161fa4612828d0f8a1dc44d386a10fe61ab4b4f883f24923e3c404872f1e8a16dc2a189070f42206c3c187db055a041ca7887ad083e144c2fd8aed168205bc67b95e28e5f1dc43e281d7134e1cbc038894b1f1e309414686a10fe6331c04587e917f621b478c88d490db180435a886c97f71dc43e281d7134e1cbc038894b107e09543568f8f184a0a3435087f3198e150c5fd8e3d196e2f1c175c82305b60b5c1754cb7a3e21fa444282d908ee17ac0e7873b196e0c74947803522aa400e3058474996f05b422d45eb910a0b641e987310bd632da71ecb1f0c021ad41214cb788ee00d48aa91f108e12fee7c787710f8a269c612828d0d421fcc6638f18978b19749f64107920e0ab43d6810701161ab416b92af140e090c2a9929685d7012420f82eb2976116a5e0c04b294616f49f0881b05d222ba397c1d70ee21ab47c78c25051a1f1435087f3198e150c0458695120e28fc50c8b692d3e154c2aa8149178a1cbc02585bd27c2206c15682e90fb632dc3d69299170e06540768a6717812f1688686b5170d1cbe04586ad16d23e3c483961b009e0f742dd8c6327c21f6c1568b87196e06545e241498b6e1e0c26b8c4b088645eca5784a30292107c3978bfb06d5331e2a186f90df61c9444280490bf6058422d49a79f1e022c3568c770ee2075c8f089a70de61be437d888500923cdc5bf910d1c7a4414a2d82e924e602b40c18aa31896339cb4f8b4b095a331a71ec08b16d21be437d8049110a1bcc21784331696312c26b813d0bfa109cb6f4ba189c638f24d3d1e11f1e022c40486ad0f420a343b881d720061d7c3b18ba11e32434441193e10f064b2c95e910d210e44147a289a725af4abc21c8b18a10f1d8c3af808b051a1dc43f481d72452505c0e784270bce17ac55d972b281208ec0f490872e894436965910d16d14af696582f3107e4abc886d10d16b543467c7808b0d5a1a544838c770ee2075c15682d705ce0ba440b8cb70f5a01240cb819507ba107c95780eb01da4344939964f095a135c26f92bd107e28fc50c8b39178a2d2c7718806a57b2c9458f92ab00e24412868c7e92596299c5f2883f2452434458c4be5947e28645f252af96d220fc58d52978d2a241c15682d705ce0ba465b87ad0092065c0ca80eb07ba21f45e28ba9232720fc5164ba1a0061d8c3af8ba1232619747c785b70f061cd439b88c9255e01240a48c4b094a4a5c30b5193a3c2241c7c78ba10f060ab465b81950f5a022c3568695051a1dc40eb919325454ad620f8048a547516c4cf89070f8a28fc50c8b6915ee2dfc53380eb01da3acc6ec86a929e5464e3d08e8118292e868f086ad0f421dc40eb92991742441478c919316fd2e864048f4520061d8c3af8f8f0f420a343b881d7134e1ab43d08ba11829464641f8b5a934f4a0444294170bce17ac2f78471134e26e2801d1e11f1e1ab43b881d7234e464475d9002a503208ca7895b1083e0c3469085faa327464c5784ebb9d762072801d29901164a0441f8b1b163210e48829002a5034a640458b6916b610e488292539e322dfa121c243170d48bea51912aa3c31ab43d0828d0ee2255c8f08eab170d464e1128c149f1f1ab43d091931f1e2dd28c9c6ad011640348988c250f8a0a343b8883d0a921fcc3509193170e47863ed95a2a327414c612828d0f8a1dc4356808b201a15243f9883d0fd24e4c35486ab232653c48f0521b863e588418c51e1843a2b04110821315ed464e356808b201a44c43b881d707ba1be45e282ad104617241ff8b5b0f0a4af48864bc58d5a286451f8695120e32dc3d6819701ce2f12886cb7f21a310e4882506785ae2f1c41186f928bd40365b4883d16c13e3e7558c149c77241c533867d1c753cde8298eab847621da71dceb304e11abe5b0884116cd1ab671d910d1c761e8403480410d5a2d8442086af16cd1ab671d90d100d2010475587a10fd21ab4953854909ea3cda356c7a11f1e1e848688e3b00d21abc75586ad23251abe3bc90668d5b1d5c612828d0f8a1dc43f980410d2a248463b89b7232a180430186ad16e62e1401f931525222dcc8e5894321e11ab602087c50d5e1ab4420900d146e)) (q (ReplayFast.packedGroup 6 0x11c540832f14f234dc1c083bf15090e060238a81070229841b1801b14d210cc031869514ba00dc01c8023007600840128c55065e29e4325877700ae016c02087d30fea29b452a8a4d098615143e891cd2bde4d7c5288e9913f60e142c589850bc50efe0238a810d2a297401b8039004600ec010802506c631541978a7900aa016c3c58a75095a20d45368feb09c257bc1df8a6494eb011c5408e9914a229341b18381003629a43e480370072008c01d8021004a3154530843300c6011c540832f14f21ddc0ea8d33239a29d21c0c0370072008c01d8021004a0d8c62a804715020cbc53c864b0eee0e04536804109da2a143c586d51b7e317c8088a512bde29340bd861d180a4b326dfc04715020cbc69b8a788703011c540832f14f20e0441a9642870329346df8a4504720e026dfc5d50d2a007c52e80370072008c01d8021004a0d8c62a804715020cbc53c864b0eee370425b8a651e1e29640ba8a510c3a233c5de87c11c1229520bac44309ea3bec6df814102e9370634a8a5d006e00e4011803b004200941b18c55008e2a041978a790c96370453292e1258537060238a81065e29e43bb8f0f1a6f3c1452c43818d2a297401b8039004600ec010802506c631540238a81065e29e4325805500ae2914268960914ca136c1c09051127e0234a874695808e2a041978a7919a229b434a9643109a2964b6e8a45149a08e4622805500ae018c53084330a8a131caca469599a229b40238a81065e20d453c4047808e387453c438187025ccc961461180fe132c6144385927222ac1b1805500ae12b496184e909b6291453082392ab1011e3bc8dc114b200dc01c802300760084012836318aa015c52683850c222974328869507024b0c1998f0f17a22914530801b00fe29a46148047148d1a5601b8039004600ec010802506c631546e08a59149a0e143088a5d0ca224fc05d861d1eee294230ec0370072008c01d8021004a0d8c62a805900aa0884b1e4611806e00e4011803b004200941b18c5500aa015c33790ef1bfa3084522956f14ca4a74528809902f634da1c2c4ad05f50d8e7138363070a29743088a7d0d2a29e40e686570c3a3ce44d8c21d1ba1187632f805900b6235c130861d13621c8c35082f10c2e12b474e46958c2229f41978a81149a3c446e08a588c2339d43088a79070a297432c83631e72334c4e688df14c229ec80186951509400e3088a79106620c44138a5914da2a0471ec57719471b0492546958cba1a543d484ad09aa12f471e84cf148a29943b28a6d0b6e328a73ac23b14991a563b68a4c870b30c41b1834906ca0e1453c86951cea3fe63088a7c9ceb298453c8a650cc2015c02d8bcd10120104b218a6d0a8a163425785e3130a06247da879514a230844268a588d2b1a546178a7c8d2b0e1453c861190762124417884720062a021c2c661070a29f4094832f14da3fe454043858cc20e14964903b15010e161b1918d0cc2414c54086c10c2e06ac1c2803511b22a1441895c914da05b481f908086c7389c3bc877d0c221e0453e8a81149a298411d883b210a29e44e489cd138e334c05c8f390cb2297431f869514aa1d84038834906c60d9453284b31f6a162c73a8a690b1a406a73ace75220d421611d883b14f2414c46f8a5ca0a7197481dc83d203729b42138827107e2a1452c805f8de6528c646805ea007296454295c114d93c4670e8a790cc63c4410e822104721ee45288a4509f642f4536882b15093c4670e8a790cc63c445368ff9905634b45424f118cc6015402b9585025245a45228a5d14c201fc26580c7115231dc34a8a4714aa07e45344dc1908a20b46e04f05906e21346e04e9d86660e0271dce572271389e71d8e271d3a29e435a86eb1ff23e9a74ece9d150238ec41d8a7d0c761bf475dc82900d1389e74e8a811c7618547138a791076387453e4e278dd6389c34d83c9210a3c4274ece3b1d1b1df4b3f4e6d906a01a271dce3b0cc2197432f8a7d0c8a293411d8e6d14ba29f425684bd099e38f45328a6d094616e491d86429cdb29e453e8d0b1cd938ee3308a5d0cbe1914526834914fa08ec71d8e8d0f0213245304e3b869229f411d8e3b1d1a38f43b24e8d80aa016c1bf8269183539b63d4883b00c63b445404e3d899212f48dc8a609c7729f43ed87d5150a358e4138a809a1727346698f38998f2dac7268b5c996f2de42628b4e925b342c01a48d58f02488422d480789aa4f8c69847c589d64202380c4ef09c650ba1dfc6510c0224b20a4c6ad0f420a343b889571d561c041c186ad03ae1f1414687710f42255c0f6807311aa3aac5ca8a3f0fd24afc8b6800b043a1a544908c2518ee05bc5608bfb04422bdc7828ecb014e4c045ad804907ba32dc5a584311296052487c866b0cba2da4b4f8b3916fe44342ce851d0fe612c430183bf1d1a0ea20a4c7c516b62d2c218894b083e28fc6128c771ac62ce42588807198e39842a193810fe62da435081490e6a1bbc5c34cc7883e16bc201969f198d358e20f912f0a7a100c2a18cc79d3a1cd265bc41f09de40ec7ca801f07fe0d0c335839097f7035c06d84f9003d1c063808aa2934f49fc34c48d58d5a49041c1c7a1070623541208c1491ab414c3568e6d0707041c7c7808b0d5a267c4838c250f8a0a343b881d71e6e2da45c683830ebe248c5bf9687170e) (q (ReplayFast.packedGroup 6 0x29840958a3314ea02ac7b5882f106628f4516922d039e5caa53ac12b1466186451784cf099228dc5188efb18da368a534c12b146602ac7b5812b146629a4775824094d348b411bc237145929865308a2493f3193c0388013001e00543d489cd19a6234c5f4818f13f2245c31981c3147a28ec36586b50e6e1ce43358a6894c3288c122864f0026003c530911494d328bc203837e94c304ac51184cd146246e426a8a2f095a1e041a19260943f27344e38be9177a46748fc49f980e2004c00a8647280926963c58013001e005436a864b0c6630146b2412b943e28d421c8791002200544fc8a65091e258c63b812b1486010451b89a50ef228943258651147a28bca039187144628c4a328a2694ab236c51349f994aa2692095c9a514aa27e400a8013143e28d421c879100221674247896717d2245c51d812b14ea18d45308a6894eb00540098a1f146a10e43c880110b3a123c4b38be9122e28ec09586190d961b5451e8a6d80a65bdcab34a61802a004c50f8a3508721e44008859d091e25ac481812b0eb220a44168a3d145a56147bb8a23145208241118a26934b287c51a843902561e4430c8013001e004400a89a5147e29845208a65091e258c4b3892111a62fa431886330c021b2c3bc8a3b00a6185c1998a6d14861b5451e882b146e1cd4203842706f628ba536c7c300821f6c51b86970a92490a532c59d0b1a01a40208a3694c3269451f8a1f146a10e40958013002200543bb8a65147618045304a6582563a32530d09b095a1ec24d2ca1f146a10e4095879108f229840318a310966446c9e489630c0231dc51d8a65134a29a67468a40934b12cc3cc8827107611dc2a78a43147a26946ae4a65946e3b6441e8a4094c3298451b8831107a211c4258a43148228f4b368a2c94c3287c51a84390f22004c008801514c2290c2ce8827105e123c5208a3d12ce1dfc2bb894717d2245c51d4a6194c229045268a650d8228f2532ca6114821f4c4248c09145929863cc8a1f146a10e43c88769107611dc51e8a61145e29745128a23098209144c54a61907628f43cc8477143e28d421c812b001e004400a84bd12ca4f244b3860111a628ec1be89a5934a0ccc7d34a5d82de34843e24a4d8efe47aa50fc08b1486287c51f8a4d14b320c451b4a55948a28fa526ca1f147e022c5218a4d14a320bc51e4a4d949a3dcc5204a4d943e28fc0458827148529163278a24846f08dc5134a1f825618645228a1e949320dc5164a4598b2006a50fc08b148627e651b8835147a233e197887590562902095c12b147e19143c88013002a19a43368a3d145e21d451b84b713f224d460780b90c621d5c7fb4875825628fc3368a2f0cd228f432287910026004400a804110ea1b54319899511d6233c51895fd146a10e42ce848e93f328bc25b8eac919f11e4258911a825727e425e8a2f0c321e640958a35087219ac46749f9944e1db430c8799025628d421c86450f22262c11d8a2493171ea46b78ff6919f19145138a25147a1e44009800f0022005411d818d119e303c5de80b9175a236c247882f1476162c9958a42930f199464642cd95b60b3456b494f833a2b52489cd47171a2dfc5608b8726be2c3a46bcb8f15b645acb8e487393161f445b54695a6762cb42648b3e8c3b251456a43bf8faa1adc6b8826312920f2c6d043858faa42fa1c0c905013a2fc21b1cb67065e2da2164d3c316b9041e25d8e4680b701043f487df2156207c40d8ca700b30b9437c93208043008452440578e0e497a02ac5752079011e27787812cc900ee3e9877d0c4e34ea01cc1650bfd00de3ef96070a5a1be44394025a0861ffa011c7d52e3500860238a7d1cea011c53e8059004600846b1402380b2011c53e882f14f1008652680370072008c01d8021004a0d8c62a804714fa193c685877d008e29f43b68059006e00e4011803b004200941b18c550c9e1ea44198831095a2964536894f1d2e461453495ef14aa075caa88a511e72016401b8039004600ec010802506c631540238a7d0c9e01c402a805711a2233c46b8ff3181e340421784390866297c5328a61069202942ca84a700e6291404680be80b3041c540877d008e29f4526805914b22a141c08a79020e2a0401b8039004600ec010802506c63154327884b14da49b48c28a5114aa187468f8e0880b3011c53e8e75020e2a041c08a79150a59b45309643059229b42a2804714fa131403180370072008c01d8021004a0d8c62a864f00b2015402b805b0f5227344e78cd3130e063c2f1817b0b16281452842c9820e2a04ae08a84820f0e0453c8a85006e00e4011803b004200941b18c55008e29f43278769107e20f452c8a6d149a08ec08387a9070a0b245224107949a011c53e883d14da20fc52c838114f22a1401b8039004600ec010802506c6315432789c9139a041c6698a550c3a1f7c8bf8a508593011c53e8a4d047620f4536883f14b20e0453c8a85006e00e4011803b004200941b18c550c9e01c450f89f9077e091c528817b03aa187446888cf020e303c5de8a551a2608143ef82d10592060c4898a65213a11f431843bf895a011c53e883d14da20fc52c816f070229e454289b9110a44bc7ca8a5d003e107c25e80df009202a4532438594fa135426084cd14ba29945308427189616dc7ef8c2d178e5a5a1c0cff9008f) (ReplayFast.packedGroup 6 0x541ae8a31095e3ed44b58903090e447c61c821d11b5121e43a8a4286bb04ac51c815b185e28ba10fc15b145e096c519812b1472004c00885c714521e542438a37144e075410f8209120223ac1ae84af185e28c21aec011002a1234890859706b9121e0958a3902b628bc333804109ee322c24345c782b628bc2e386d50e3f01040948bcc8dab28dc51385c71462229c0ad8a2f0022377c0228a228b8f229c0958a3902b628bc333825b1466003c00889b3144a288c2e38a37097641da2e3c15b145e04ac51c877b228d121e521882d1481056e0ad84871486096c51986d5097e288c2e38eb114911b5612d8a33090e290c3c6815b06de004400a8a250cae1b5451b85971f7a3ab236ac15b0b8e04ac51c86d51446289432b84f504b628cc2438a430f1a1dec009800f00223ac4516865f195a0e9c10e8a271452359468f8d128dab121c52185c70ef6096c519800f0022005438f859d0b2e28d451b936b2bb20ccc03986d506fa24fc45880c3043a1eda36ac6d502b51c7e513801504b628cc2438a430f1a0044246896719a6056c2e38013001e391c514871f146e41245168235144a195c6b2471f802a096c519848714861e34008848d12ce234c0ad836f0e3d121e0ad836f04b628cc00880150116010451a8a370872299425b848712ce234c38fcead0dab195c512415b8b8e1dec12d8a33025628e40078011002a28f41979169148228dc25b86d51486022c69c8a352ce2087421c8a651446121c4b1896b116203140ad8a2d26f6289c3568a2a8dab171c0958a39147a45a44678a368c5f121c5108a6506b9171e2e38a2304b604ac73c8a3886bb0d7452145c7825628e44d8825b146628c42588a270862003c008807f018622a445387a101723fdc3a78c2684b7096c3178249145a289c0958a391c2a288c512865f186628bc00882f1196a13845188a371bbe22b42e38845147a0cbc520462f84b608740958a390cbe004c007862f14820cbcb3d8a3d144a28dc60e82f1145e12b432b8ead125e0632317ca29025628e432f8779144e075436a8a430f1e18bc3d846d5825628e432f8d2d008228dc4208a3c8c5f096c10e8013001e004425684db09d228c451190f300fe289a12dc12b1ba228e2095c013002a04ac519825b0daa1d2c3c58793148628a402087791e7e28dc51193e7145e289426886510e3e1ecc3348a3d1d5a213449a8a2d181e4a44815862e8e3f096c0958a3327ce28bc36a879314522894328878b1486010451b87791e7e288c268808b146a003c00880150492289c5169077115222b463b88d328ca0df4518833317a11b560958a3304b61b549f38a2f0ca2289236ac12b1466096c30c8013002a27e43008a3b00a61c7c31986cb148a290c36a8a3d0cd2287a522c7db103a206c9718050943f4f9c3bc8cb50c2e4cdc34d49f9a3f21c7e513899712062654680871f146227e451488db044228924fcc25b025628cc9f38a2f0ef2003c0088f3f1446289403f84cb28d91c7e48180bb04b604ac5198013001e32d46418669043a28f451288db1aca0924516425b947e096c3b68a2684b728fc0958a330e3e290c50f825b13f228ec3008a45144a01c4009800f0c9e02f48fc4a79848e0b5c7894a4594b2289212dca2d147e2a045168a45144628fc50f812b14661c7c52180710026004400a85b724e600dc5148a2b055e096c23b88ff14822fa453e4a45947e287c38f8a43148a28b44258a37006e2eb45158a29055e29e25d6ca3f0e3e290c50f8a4524da2a1623b8a4094f328fc5228a2d14f22a064258a3694f3004451f80710e3e290c50f8a790026082c47f8be9148a04ac51980150b6e00dc23b8a4114fb1f4c6f491fd0d9628ec3008634948b1c7c5218a1f14f201c40098011148a00dc5158a81055a0b5ca788a292176082c5208a7d11f52a060958a33006e28ac4fc8a3b0c02004c00a8783288a1b2c5208635131e29f60a48a26948b29e451b84d3148a289253ac5c9291927e63ed86ed13f12916009800f0c9e445250fc71f148604ac5198a3d143e288c4248a2d148a29d253cc23d144d29d6423883b146e48145204a458c8e04ac5198011002a0ab416b94f105a228a46e68a2b046228ec0ed9196943f1c7c5218a3d025628cc50f8a2f09ce291252cc23b144d29160958a33108e20ec4248a37148228b42db92051bd205bc08494f0943f28f4323871f148601c40958a33108e28dc2db92731452298450f87a9107621242648a41145a40245184a1f8026004450f49f99b9a53c440e471f94a21c7c5148a45144608c451289f914b213543358a2e94b3004c00a8a59122e28ec7468a69904e290252cc997120629d2522c71f1452291451b8a61025628944fc84ad098a133c5188a2f23725a6a522c71f145229645228a6911fe298453ac011002601c46898a2694d301c4009800f002a334c5f489170c6628ec36586b50e72070c512822f031d29660958a3309c61c7c0078015080e109c517864d14d2234c52c837f099234845184a69945201c4009801111fe3c34515882714824614757822511b529861128a2694b31934095800f002a234c1bf837b09920ccc51891b92c0526963778bb48e3f26940958a3314c202ac512871f13f1269652c8a6114ea04ac51980ab1ed629a453c804902ca16e44fb8e11144a28f44d28a2c94f3)))) (q (q (ReplayFast.packedGroup 6 0x2b34554952b0b3a2fc6328918a83df005c0f74be7ab720d545f394b52a5a180454f4be786aa2a2455e8099097e1804b204be586aa05ec04c84bf045a386484d896b0eb2437a542cb5d16762a145524bb580ea2172406c0691a7e46f45d6817b00d25734414859d08721ae459b92b1097e4f6c406852e975b2afc4148ac297532b0c4158ab8950b52d456f402180422f92540c0212545003e00780211dad1b4600780210da1182600780210c110a760078021053929f600780211bb11a3e010800f0d1d29a6010800f23912226007802111110866010821894cb0084007925694c3003c01092c494b3003c01091088167003c01080b28dcf008400786e694ab003c010967294a3008400795ce86db00841b64a49801e0084af045ab801e00842d54a45804231d20a1c0210285290e0078e928abf00842af4a41801e51c212ec021001e097251fc021001e518a137c021001e09ba51ec021001e406251dc00f00423aca1e1c00f00420f0a51cc021001e374a51bc00f00423a7a51ac00f1e0128ce010800f215128c6007909c945f003c0108d52945b008467d4a2b801e00847a54a29801e3d32513c00f1e1128960108fb09447003c0108f86944300840078eb8943f003c0108f5293f3003c0108e90800f003c0034861801e218242cc00f10b1279e010800f1db526ce00780211dc52176007885c90ab003c42a49b1801e00845d4488b801e008444548878042003c4434881801e00844404043801e008402148678042219a441c021110500b6010802c90ff008443f487d804221f243dc02110f5262e0108cf4927f003c0108cb8925f00845f34915963a279c58c48db905601a2467c3550962060243ac65110b521ce20185d28f7f1f8c8c783cb18051ede39c924503a11b56332968e8d3f13e4a3b462f88724dc22e3d6d1166115ae5778ae5109a211457a832f15f1139e5b7856b16fd12d69db8b0e88ef1a7c1fd96e2802b05bc273801521010c864399726862f2d042c68b4282b7056c561420ba9b62d620adc83d157104ae5ae82011699017e3df9632802b109c7ca8321002716d42dc8048802305bca3d400f801e005451f820b14820044516812b1472209c521883b107a28f451b8665084e017a007ca27144a171c51e8a2f002a28fc1058a410ed2196411d800f0f52209c26784bd148628dc25a8a32801f18bc5118015147e08ec51786590b8e28f423b820b14820044516815b00e204ac51c8013001e27244e689c70292334c5de8a2b031e236c0e18a7b08b60b2c12391d102d20c5a317c015147e28bc32c820b14821da40098a628b8f005451f820b1076290223bc015147e082c520883b08ee28f225ac15b08860044516812b1472528c2db92c1178e012223bc011145a04ac51c865d096a4f7423b44b5896a056c3c0812b147219740268eed08ee04ac48a8a38896b04ac51c865d002228b489594a308ef290c1058a41002a209c51f420b802228b40ad812b147211dc1058a3d091b29ec243c949043f2e94401420b843e082c51b4477802a28fc10f8a37002228b4363894902b62e943bf88010fa620c4521421f802228b40ad8015147e15dcae08a43043e200c3608a50843f056c0958a39002228b4ae08a43002a28fc4a48a7b14a1004600a8a3f15020bcc00a8a85002a28fc10f8a29045601c452a815b0efe289400a8a3f043e28a411580710026003c00888ff19a611dc51e9185259228ac51781db0cb2332a23bca25002a28fc10f8a290456004c00786551ac9099e2778577240e1dfc23696e121160a9a10fc21f14860bcc00a8a3f109611dc51b421f802a20cc51f415b944a056c5218015147e087c4198a2c843f087c00a8a3f0cb228bc32a8a3d02b6290c133918d104e20c45208a3707071b041aec949207e200a133c015147e056c521877d14d1096e7088d60843f28c40318015147e01c410f8a33096610c452c898a843f005451f8a59025628e45188015147e087c46f825f145d087e009800f04cd056e5138a2502b628cc5188015147e01c40958a390476087c46d8ddb0ec61f4c93887df148228ac41e8383146e27245d788df145d087e5128015147e08ec518890313a2237c517815b146604ac12f8a38841700544238a3e82b728c400a8a3f043e28a45308479002a28fc03884b3223625ac481812b1472004c00882090416056c0ed82ad14561f7c72c91d7147a22144238a36843f28c400a8a3f00e212cc0458a350866018c10f898b0c8a096c51b835d145a11de23b8849148249b451e435d825628e400a8a3f05ae336c3e9863b14821bcc41d8a3c84b7005451f812b1472212c41e8847145a290451e823785ae335a10fc015147e08dc16b821d0425056e23c8015147e01c4259911b12d6240c00980110412082c0ed82ad14561f7c40f40158022005412d8a33043e02e40ad8a3706ba28c421884af0c5d056e0958a3902b628bc617825b14660104521878d025628e40ad8a2f0cce13dc6458a41043e02e4518911b096a288cac2882d1459087e0958a3902b628bc333825b1466003c00888a7043e28b424384f718b256145128a2718c228c4511956f00fe12d40614487843e28b44aa812b1472056c5178a37090e022c51a8a27185e28c4a328a23049a58fa243ca2704b628cc51b8a430b2e1e3410f8a2d025628e40ad8a2f0cce) (ReplayFast.packedGroup 6 0x2e048c38b3b1b8a5a945ae4f5383963d4c7a683d7039610b40fb80630e8e1d0c39f81cd1f422a945c0822d02f6363c4cb89030412023404c8b5d188a41427d0c7712a222104414806900822b527c3cfaf00c5382640d935d07ea48d2543c17b1c122f745438027055a50740344f53885a0e7479c4f4d87ae072c7a6824d1ea6018c7b9c0411b924bd27a9c06307ae072c7a6824d09ea1d9c3d88669261d3d3603181cb09ea1d9c3da4f4b80a60d6a79cc0530d390bb69d782ec862b0c549864899965e163459843d787ae226275cc343192619b484a8eb908dd3b5e35c8b3709a242921ebc3d70396018c3fd832f271a478c6e947fb8aee13b462d94b10ff6362a2e7c5cf2705376626d84431b074d8c3078cb498930cbc6688faf1f76007242dcd1900c50f5e0e58d8300c61d9c02088cd188a1f0476883d715aa2d845988d19039601042168b6f163a0cbc0e6802703ee018c3a287430e8255cc7568b53055a59e442d8eb7131e2a6c48393d923150f5e0e58899065e018c76881cd188a23340208d83085a37641eb8ed7128631245b1858d16a93b5e0e581cd085a07dc3a287432baa312435c8b5923162cda624c5c71892562a756c0412ae60cbc7568db3276537660e596a100c5312623c81f70e8a1d0c1aa84b70b12250c42689149133018c3b387ff11322002466c0630ece31246ec41cba5d6018c0e58ba51ae1072e10f806325d61d9c3e08b0f1dae2da42168b7f0d422ee436081010b022e344008119023a0a949e68ac1043e1d9c0318fff16b62c941418ed1170e1b3450c81f70e86072c79c898f135e21d43918b39080e233279cc6cd07420e943a38741120e267c3ba953b1476065c13682b114d13c462218fcc9daf4bac8fd8062885b3b5c2168f110cba4bac3b38d7110022ee415293cd2856018c3068a4c9daf3b5c788c65f0859374e03187670ffe374c3fe4f0d836a29a2784ca9b1522213435c48e791ce4bd2782cb770ee22b5276ccb6b0ee22b4a231c46300c52f6e5618771155110b621680630ece30bc5ed8ec09287250c5ac4463985e3b02216d2eb0ece3b6430b86c100c62e943638463085a110c7608f0508de13ac9e64f0580c62e943b3960110013b6603183431e0210b276bc063174a4baa231d2eb00c61d9c21684630c2e31265dc8ba51899118e0318767068a118c30ac949100110b63b3876488470d144a441f79892185410f8423085a018c6248bb90b021b045c687671dae047440087630fa63e8463381f69daf1d9c624842d1772018c2c0821f08461b045c686c708de11d43b1880112922b0432b8b3909d64802624c42d00c62e94211821f085a19143b386170c4e1f4c5ca87d9161e1d8c031834519d62ce47688b8723f62da43a2873f0e82200cb00894908e22c94256883905662dd40528b5b0b3a3b045bf86db189233ba6c1c0630ece360a756c5cd00924dcc40f442380c610b43228c5b065e108c00e8faf28360cbc0318c5b003a3ebc7568ed699172e94237442380c610b432284f519150cfe2bf86c5067e108a216c42d1db24bb2780c4431d813bb63b387470e8630842f2926e9dc7211456a4ed99db210b4031877109e2136c5548645159a19449374eaf9d5e2cc276dcb2d0ca22d5276cc6451daf1d9c3d84eb981aa0072759cb311572195c5b94eaf8ca22dba216c645085a1d9c10f87b1172510b610f8b93085a2e0403184f1287e2cea216c21f1726191421680629d5b136c760421f8f32087c97543df87ca0f7c1bf4e9f96762ddc267850916ba24ec9d391710de63a761a48784926b2cec50d87450e861cfca488f99126a303c05c863109165c8c049898a98a7135c6294e9396762d74a4888750c423e62748ca3b04e538760738a6886b71f6c34e421f8eda1e64031821f06b60d0c56a857718ce13ac3b1846f259216c660485b128550d6e10f876d00c62b542bb835b10061db4031821f15aa0d6c9038ae10d8236864178ada86b71db470e835b17721b041528adb10922b2a1adc0630eda087c56a8a4d15c236843b1835b00c615dc3b38e8192920a9473ac3451c8f021c23a4da18eda018c10f8ad50aee3682713c063068a00cc043846e9c3b018c3b6821f15aa15dc3b384ef1c3a1d8c8ac8bb90d8e1b040b590169c3b1db410f8ad5008e018a70cc08d1d8d295e0318767006615fc52b4ddf927e09aa6ecc7d300c61d9c48d87ff1ba715fc4a4421f8eda087c3608be0843f018c4258b9d0eda1d9c10f89490afe246c6e6c83115c1087e10f80629b8302140914dbf832e18226d0c7670ff936165ae84d716ed0cf61de833c9adf128c1b391989ac707346b14d65953a13045aa4d63ad5a2e1a6a9c4b528b622f269dc6ab0d5221ea69bcb7516b64a942c6808b16d1347e3b196570cd64a6a2a5c5250a4228d42a5887e9a173a04560953315ed28c63ac89c7177a08bc0598a310372222a0fec9c7017227345f481fd091533eeab38b8899eb25ac481919b04110c06029830099b731145e64cd790ba222a665cb6319de2cba45cc861117132e6568843915a532b65688acd17ca2a2a406cc55283620320e3cc0f177a071a63ac85510f531c65598a95167e2cac5f2c65117c931b6443887a98c32ad4b7f8aa915122ac44ec8d850d1931565428ac298672b445698a8b18e22b32602c7590eb607545688ad31516)) (q (ReplayFast.packedGroup 6 0x596a05fc21f01a6072c05f813d972a03263e992ea817f034c0e5837d067a202412a82f3043e034c5c6867303961d8c031873f0e822da43f384630e8e242448388ab04c224e40c489e90192204436d8b7f017e5a4c32e96d6817f087c0698b8d0ce6072c40482550fce2b0436d8b7f0d96018c2bb8b6905e602fc5ad813d209a3a74726413da2f619942138a77246902fe10f80d315462dfc031857705e6072c3b181f70ece135c0528bbf08da01cc59c8333002e02fc04684a5094e16e41a490011fda0dea05fc23f017e0bfc0c840c98aee162c2ce8b5b09ae029467385f9019204f48004747843e034c50c87470e8209b413580e701d624960cb819514d1118e069821f050a2b721bec7d725d50cf606982f318e6072a069c1cb00c6034c0cdc4f10ec6570a069c1cb00c6066c069806900821f4c782833d1d620df43b8846310825442231c6691dd90df60e580d300d21f4c5ed8063067a3ac40cd84631eee19a41be8ec11999118e0e580d300d21f4c031833d1d62066c020808b0fb607dc0e68fdf0cbe118a19ec1cb01a601a43e988e70396034c03487d300823c1419e8771085b2114565433d8396034c03487d30cd2018c3b382fb09ea0104696808b033607dc7ef81cb01a601a43e98adf00c61d9c17d84f51efa1f7c013808b1db2066c5ae8b27027219a42568bdb0fb610b41d283a303ee112c365863b170224d436f833d124a26c25e5ca990b1a2a6a506c325077a2f2c19e40d381a6072c5068d251d263d4c197876300c61d9c2768c5f0aee59743da846d1c4e182c9fb4f53941a034c0cd8f530492459a7a9c809071d3a4e69280d31012018c62d8c39071d34960cd8d9d1ea628347be80d31012066c0fb80630ece3d6c5ed8d250ee220b49688acb09da317a692c80900c61d143a18b5d170212fc8c58e930592349495b4f5b873a3d6c36588091eba3ec498c4f5b8d9620243b88f5b2a563ec635a869a941b034c75b806281a720240318a0d01a63ec41978eb12719034e50681cb01a63ec67d8837c81a7018c27a87630ece0cbc2bb965d08da58640699289202d28360cd81cb1f722bac80180631f7a066c7dc8b5309da2bac54b81cb03ee2d447e6832f0faa28340e688ff17d20bc4a2e4fcd83363ee47d88aea941b018c2768a0d03961d9c3a3873f0faa1f645ab80270f6a0e8c1d282bf043a081410390e9012224bc8f34fb99f7a066c0e580630ece1cfc3a08fb91ff2402480c832f0faa1f647e681cd004e2cc459782bf09da16743da8811043a27ac47e949ea0333ec47dc50099f72072c801c7d71f613fe67dc8fbd03362a4c7d88fcd8396018c3b3873f0e820cbc3ea87d70fb2073401382bf1f9a27f454d8a9f153213b41d183a50b3a1ed4408821d13d623f4763950b013e02745448ff782ee335a7e6c1cb0fb2009c15f832f0faa07343eb876300c61d147e684ed2cba01cc25f80991012591c10e949f1202340447580c31ad2005cb7f4fcd90121cfc3a08ad51cfe4c727dccfbd039607dc03187450e862a345738aef06fa0cbc3ea87d718b60734576859d23163ee27decfbd06fa0cbc41a8af49f7b17547de8fb1065e50e27decfbd1f6212dc2cb81cb0e8a1cfc3a0832f0faa1f640e68027057e20444f581891ad220d435c4fbd83362bac7d8832f2ba53ec67d8865f03363b027d8c80900c63ec46e486691f7a1d441c74fbd833633345ed4fb19012066c0318bdb25ea3ac4666cfb10ee22a145c0419b80c632d432f8063033633348174fa7857e0c5279ccc8121e533363b38f0f1f4e1d9c06681cb199a1f4c7b84ccda5fe1dc47eb419b80c6136c3b3801f1e72333417d819a999b018c3b38f0f02e9066e03184db03360924ba08ccc9efb2a943b88a8a9ea73df459d419b8336239a7a6c61319693ce60cd806309b61d9c6e48c5f11cd25169d58aa4885b2e243b88ad88337018c26d81cb0ec61d9c1978e99085a15dc6ba819a885b072c3e9832f00c6136c74c938c87af00b449541cb9ea60f5c0e5837d95f21dc456341cb839610b41ce8f3906f90bb69fe82ec86fb018c3b381cb0eca110c2228fbd1e9a0f5c21681f71f9a0df403195111fee4124a01437d8396018c6e487670eca110c7de8f4d07ae10b40fb8945039619a40318dc91eee07dc21683d71e9a3ef43b38765088a110c7e6877105f61564256837d1c123b647828acd15b22b4456b8a8b01261b2c2c690929f9b1d145528b8116762e245ae949116d612fca16806900823f7c36581cd1eee19a47e64ff78ee24c4a7efc7450e862a945c08b3b16ba24ec8c549459e0a1d143a18069128a1dc45528b8116762d7498c92b7231525163a287431fbd0df61eb81cb00c613b478284ad17b63ef47a6842d03ee1d143a1808b06fa1dc45668ad115ae2a2c4a2918b22ca1b2c7e6c5591c110df61eb8ed90396018c2768f05095a3ef47a6842d03ee286c5528b8117122d741be8fcd07460e9404b898a9fbf2b344a295be9f9b1d143a18b8116762d7449d909886fb3ef47a683d7085a07dc3a287430e7e286c5528b8116762d74a488adf002e122c84d896712d6234c458837d14de0c9410c4fbd839631140314fbb868642527d0d38f20a13d4e7a983d717b53d4e7a683d7039610b47a98fa10ee2018c8c38fa71f631d1439f8cad15ad3e9eb5280629f43018c3a38743154a) (q (ReplayFast.packedGroup 6 0x24e63cc8b991fb22e7a49ac939126926769c992bf048e0b5c8338cf12e5235424bbc77f19d124e63cc897d17320214b068b9e926b1e645cc8b9f095a435a489c77f1fd232ca488d39318e62442466c8cb09722ae2465c799173246e45cf84ad2d362d4c4238b5891472da458d92af10662dac9368b6c8d931994379898724691af615f8bdc8d5f092467882cb1c7649320a9c6cb02a607321cbc61707360e5c65886c8872f185c1cd83970d7a3eb20bac7db1a3101163bc8045003e05d461a4487865e31242ee43638d5e01a42438b1b0f32228c5b5883706c5228e3578069090e20b458d4813a1ce086a400c8551a751b3e170922b241d1abe0208b61090e2c6c367832f0d5d1b3e0208b61090e2c6c4268b668d5f21145b542ed9cd60bb2297c7db103a271434b4487890e1abc40986cf100214bc5764801a5221f6c02082d7197d1b3e357848700822d8417986cf15da45843a088009027121c0208b6105e61b3c5769161140a20065b3884116d51b3e357852f8a5e2b4a357c48700822b4c3678b6b1d161aba3bac48d102637aa246d173091914be3ba8b2f090e01045b08ab716c605ec32888010fb6014c20b92910b162d4425b94b506aa2a647588e311be614ba400c775165e2adc5b186510f2605ec3678b6b0442121c020880916ca18044008e0d1f1e23ec4c78e7d259a18c415686cb039a0d54411866916a201442e495f690031b3c4e58b630f263b645b581d503e21dd45978487008220047588be716a2360426d8d8290031dd4243804116c21de44208b670cd21ec46cf8f8a8d9f1dd4243804116c21de43cc91cd0d9d1dd6243804116c22adc3bc8799188a25dc9f3866d00c62d047188a9916a230845698aed22d607543ba83631d1a1f4c6348b651eae34cc2c58b63193a228a3bac1d5168201045b08b6b254e31ec66e828d0b1642ac013448785e61de43cc877516ce0d8c8b08ad3090e452c40044878ef21dd45b386690f66093454c8ad305e645844668b63156e1e645978487296a32d45a8477592262b4c3cc871719b6121c75888cd16c601a455b893515da07541108775004e0afc465477595a62adc54c8239119a2d8c49a8aed02f601a43ba87790f322cbc24394b516a203a4828808d1b86344c8ec8b64926b1e64124904926fa121a489c069106a2d82466c0690f322332243cb6900d2121c5b188cda04a2d84b758912890f2da424380690ef209343da87b309f619a487b8b60890f2b4c5978b69156e186403180690eea0bcc3bc8a99090e38c45a894b515da45841248c5f0a0246ec5b3802729ca404469f448795a62da455b8a99047201a424388cd16c220ac489c83506c62daa466cad3004e075c0348ab70ef25cc46618aed0cd20afc5b388cb862a401c69f448796d22cbc55b86510c321de4243973128d1121e24396eb16d520065b08c4512ee4f9c5a092a715322d4473f8cdc8eeb1e2c3c78b6319922bb23a0c7d300820cbc3bb87408d9f17545b4832f0eee0d8c4268835163601a48d684e70d9e1d0616b8a0518be3e74b8c46cf96d20d8c4268b1b106a01a48d684e716c61754243802703ae2d9455b8b2f0cae0cbc3bb8aed04420c5415697191e1e3764a3444e7a2ea123632f8ec10c7e014464e448796d21ddc1b18b610fea39b2176cdcf10360bb440f433d809e012c2e6421f8fa61ffc400821f22ea248c20282611772046c19e88191ab10cf690991bf0b99098663194f1103d087e3e988010ffe098c10f82d105ae2bdc0458b690fa623345dc8581169610cc489421f8fa62ee408d943d063907fe98481ff270907de2739549065e2df20bfc88b119605fa0e5c7d31199034e32e9054817f087c0e580d3017e2e1c3ea92ea819308b45ee40bf890e018c05f80d303961d8c02392ea817f034c10f8ac101a6087c0e5848d00c6121c3b180bf18ce2ce205fc0bf01a6087c0e5848d0fa62e54367833d16b61f5c5b4859d07420e8c3ec8b0f00c6121c2bb80c90e2e286439f874128561d9c9258bb9020207dc4c689630312267c4f58775144220420fbc21f01a6123424380630aee02fc38b81cb0fa650ac3b3924b177204043508aa315ba08e400b8b950d9e0cf45ad87d716d216741d083a507461f645878a1903ee1d0c39f87411b7e1a244d089a304c227b40c88811039228823b3c76300c61d9c3a3c0331ce904f649089628193034c10f81cb019204f458740c981a612b424380bf0e2e072c3b180630ece032424687d30aee59742368085068a1d1a064c21f01a6121c19e81cb209a24e45b480c9126924e67d28062926b034c19e904d04aa121c33981cb0ec6018c2848c670fcd1d1e5dc924b2855121e05f80d30396087c4ce433d817e034c0e5821f133a034c975806309ae072c3b187670aee11b41a296b300c6135c19e80bf0e2e1d9c36c433d817e034c0e5821f00c64bac3b18c67133902fe246821f01a62e3405f8b25067a018c3608747090d22ae6c98c428e8f072c3b18063068a295a246c0d325d50cf606992eb043e034c05f8b25067a2ce45ad8b8d039607dc03187450fae1f4c1b18b9508c62dfc1be84ad209a4b4c0b78e3d0aee40f2231c6c109190df61aa942c86f71b14401433d843e034c5c6806325924baa05fc21f01a602fc58780d3039604f63ec92ea817f087c06981cb017e0acc09e42ff8cd6) (ReplayFast.packedGroup 6 0x22c405f8f99018e34f428e45d78ebe30847a18640892f1884149875f0f661ec456187df004e1f6c5c4804116ee2cec17d8b5d096e022c1b184391276286c57c81db092e093427a8b2715be018c9538b4d050a0abc5f189e717021bcc2eb449785f62d74310804116ee2cec25b808b0e3254c2149c4970c420a4c38ccd2d05f62e043bc87b3184209342b7cc5515f10a4e561849700822ddc59d82fb16ba12dc0458363087224ec3108b27067a2e043bc93a70ca2258c4b388d317d20a4c2b785591c121b2c376955285271e8463b82fb16ba1e443d88b3b15861944a48808b06c6010449d8a1b15be3a6c27a8af900c64a9c5a693c10e920a4c77a88cf06ee165a19ec0410de6325419e8e0885f70bec3bc8b3b01160d8c0208497196a5ba43d887b300c64a9c5a684ad09d22a942f68ac3043a005ca70807f15bd125e334862085f718846cf875f05f62e043318c231192190437994f1092e208a17dc6211b3e1d7c38c84db05f51c669488b890c0218846cf875f1e1e2a943ef87bd00822ddc0458363254e2d342198f7715f22b7c74787931a91188638c86208c6f1c2465a80510c6e482238cc719164e09343ba8dd117011dd604583630e322c9c7588b4d08662cec0208b7709864a9c031824d2c5e18643bc8f0f0f6a24ec5ae93a70f22259c0c488cf17d2261403993770bc6105c02981510a5e100c8738c168c431884593871980824d545bb462195be01045bb8b3b154a13445618017171e195cb17808b06c61c645c0960916ba4a445c4877519062f44124833315f23c5c310930c8eeb0eb4561823900822ddc045836300c62d34219946500fe36944af82d7049222c471480c28e332b0c11c877900822ddc04583630cbe3aa43ba8c21169a42ac747966e8d871de442b46398d862242311c94316e5186e156826a8b2f01e40408c748b03221c69d44b98fbe27c2241cb6f02862d5218bcab902862ad20adcb7102862d5a0abc08b11b5050e2cb858d00d2022c1b140598fbe207c02c881a80b71fa42c5814302ae24546539435108a016c5a987790cd221143f494350b16329c7358b7102b6565c300879101162d8421c802720da210c56a8f05267e05243ae88fb11ee579c74d8ab91ec252748c38b311d5e0a720adc7e9286a468465341578fd2050c0ab8e7f256601a4415815b25a20c5c5a9880f0b162ea42418c2f21de07e4a7e8a9b004e4cfc11c93e518f6369c5358543287623b461088c70ebe1d8472044838fd2050c0ab8e7f256601a4415815b25a20c5c24190a3049230843dc877b04b61402241c14302ae01a441587e91cfe4acc0ad92d1062e49640a1815700d2056c9688e7f10562d4c40784450ef61d4454d89d911f6052445a8026862f2d4c5b7801b0ef61d448c38c2115362cc45d494b52145056e0a181570fd24b620abc1430fd2162c045805b02b62d4c8e595a70bb2055c18b875f156a120c41186cb0cd2162c20b8b5716aa1804013808b06c630843d98ad11d1e2bac94e821d049a1dc40a4828d152e263c28b8ce31b1e1a8459f8ceb1db5120e0a1815b2396162c0ab83170ebe016c01382ad05ae120c3d98ad1043a052447d8fbe8907056c0a1866923950c5e40f881b0df253c20abd23102ae32520adc3170286197c18b8ec10286022c1b1858d0b16056c88e8317157248c402d80270fd230bc33390b72b5a4a7c6108bcb15aa59a467143178286162c0ad911d01160d8c2c6805b004e2dbc24188991fba428c0ed866d0f661ec456a821d049a13c41468bcb062e380463d44838b16105c04583630b1a2dc42418fdd2145120e1aa8363087216343f481db15723c142b6415b8286022c1b1858d0fd23c140a1858b00b6009c16b90a303b61e5420b808b06c616345b884390fd20c840ad8b6f0c02441445e898f12aa120c44c84b921de461c18b8e01253e2fbc6ad44b996e64c3455c4483882e2dc4045836306132f8c55c415b82860b6416d93fb0091055e3af86630c82236469c83091975050e3f4858b1a6e44c495d9393257e11943b4883d01162d84836815717963a2c2c5906726361194b12858b02b649ac833931b01162d842cd859f0872284403887a9139a2fa40a193c70972120c5b881fd03ba36d4516414380e20ab4168814303b653720add26b0c9e056a0a1c9c9138e3bd45de81428907162c833931b00e248c441184b924d61b2c4a588fb131e056c117848282af10e441e906f0ed201c43f4815726360b5c85593c7097253745b88ad5267e51d411e828d238d055e0ab81d515a908c632780b30f51055e04c8231178e01c40ab84b9055a0b6c85880491202240c37c88eb13a2122c3d483490c8a186c31c8b6e897348c49e3910324d5055e04c823100e2055c4a59641055a23ec4e4923104121ea4311926a8847108c23643938fee1dfc2bb811d006a325c1e980870bea050408e80350a7a034415383930a162eec4e94473962a20cc59e4465895a1e645cf8b9912fa11cc1a187810972322c0428bb908ca1c642bf960118d607fa232cc8b08ca25da25cc799253611ce466879912e6232c25c897d173e2e642568935127216049a9899d08b641b484786a10a8608ec3b68085022a11cc583828d20621fca239c3430f0211cc3b1827e933b1e645cc8935127216044b988cb097225f40ea933f133a2bba2c0c5811a5d))))) (q (q (q (ReplayFast.packedGroup 6 0x73403487cb06be367412c859d21e20dcc15f881113d63634164916b259d0dce5798a8d15ce33b457842c9808201a462883630b3a30243b1835f0eee23f40c48f03095a50c4a6a85770846182a12ccad116ae2d645758ab516aa45ac7d341b182e233440138497008231441b187771d2e01a43e5835f0baa0cbc74c824918424124256864500c6197c70f81b1165a2b445ab8b5923e62a5c59f8ab516aa005c03f82390c02378c7f988bd06a622a44c788ed0c22030c9458871024e0b220d8c65f1c3e018c3228363039a01a43e5859d0362429432081d704b2282459a8ec9152618046f18ff31cbe3bcc1ac896305821824b5f425986e6096454f837d153919068b28ad684b31e640eb8239001209621b9cabd06fa2aea12cc59d0f9609647cf881084b301fc2ce82ad05820b0c10a808d131a409c1b98963002e0a24145825704b22af45348c6e892f2f7c24b456f976e13f63438689074a0e840ca8c74892f0d8c1af832f162a125c0e68b210c822c8419781cd004e2b2c0eb804106c62a4450380690f9613f4a5887630c16018c9558b1700fe132c2b7828905161c64b3d911f163208742ce87510c0a1e7c62e80b9123a204453f8a2f058229a23cfc8ed03d51d462ce81d70f9651d490a8ef312aa0d446d78a208e332c840e68acb03ae2a44591804100d21f2c3228f071bca418c55786012d123fcc1a480172bba22a406184e11b59182ea5887630eee316c2bb84ed1006182c236464186be2a4458a8777050615bc58b90410ff613b42f6c76320b115be27e80271596075c503804100d21f2c3b98433099615bc4768c5d017258743008605163e3c1c6e8967b043a2c64446859d1506216451188108adf29ac55744fd808201a43c597031e0e59ea24bc7771e2a385cb84435f8eee13ec3da824d043a56ec020832f007e01a4b4082f12d92009c4e0883706bd0e9e42e88dc86bf2c845918ae5163e2abc0ed83148593057c44088c4852700b44a941718e3219042b78b27092e05c414984fd0f46372427d937f27690a4e320856f1ee60b241498b970ade0d7c9cd853102e2125c5c094910c822d743c68b3b169a006c2588363198e062497a89eb0cd229b436594f885930a4c5cb8b810c82125c5ae817116761de45c493190c0213f43348dc9074e4dfc00d8aa515860b245f844fd8ade239a1afc56f06be12b42f6435f892e2d74149864106be0d8c21c8b9702e22e04a48856f16761de4663896325ea31dcaa08dc9158619449d8837d09f90d7e3bc835f00351906320856f892e05c43bc82930e322e042b7879f25663ddc57c8ac30f660934542456f8e322e0414984970ade05c43a886690f722d348248eb1101a2be23dcc71905261d443348f5d02e22cec5c08ac30ca2125ca48856f21f62e5c1648b5d0f1a1de4a11896703122fa44f588110c660ab40bd8af9049255041088aa515be005c03f8239011a409a3a8cac30e322e0424b81710ef256146108a8515f11c660b884971b3915be2b78b810e321dd43cf849702e23b022b7c7190eea1e7c3a8849702e20a4c9598f770add1e7e14992d88eeb57f462c4719892e05c46ce801a892f05c459d877905262e5c24b866919862ddc561877515be1e7c55280e904721c647bb8c2315f2136c3c781d5169a3afcb3782df1e321d945b588ed11ea1b2c3f28c5d1a024e7440885db8bb618423cfc4970cd21de466182931ee11dd624b86690ef2330c5bb8293172e1dd427487bb26b11dd60b88b3b15862e0432884970cd22a9438c8f7715f232d456f817b26de2d3238cc4970cd21de46618640892f125c997877902e203345528b3b1586005c1498b81264a1c645a684cb09c22b7c11c807f0eea023406188a7177a4bd462f92fd15f11dd60b88719169a13843bc80cd0526006c1b1843301d23d745c093251d7e018c5cb84a5094e162c1a4877513da204497a8c5f1b4a1d943f1939c8eeb2b0c0b88b3b171e2e0432482931eba4c943bc80cd19a62fa4319817b15f25cc44a24749899631e422b471982e21de426d88e7092e316482480cd0cbe2fe2364c5a31021125e14992b282e34f9c24b8129092e2b7c622937f169a05c457c8b5d05262ddc95b90d50c8243bc552879f2b12337224bc29319b505c6622829302e2125c2ee81292869125e1248f7712da2f320b8c66d0ef2125c61081708c830a4ca1a44fd866633ea24bc293172e125caef92f5164e04a441c8b76892f2be45ae866d0ef20a4c552914916ee4adc31084f100362d3427e84968c431de468b8cda82e30a4c0b8919e8bdb1e8c47344fd8a864a9c2788eb885f71bf431d429385f60a4c020808b09fa2be42f68b810ef21ec474d8c2109ca13c455288e716ba018c95394ed0f22255402c8ddd0fb61ad4b7d405980821b3c02c45ed85f613f457c82930082022c6178c1d254e5744aad8c77130617b461082491da60b5c3af8707100a49e22f6c04101160a4c60e893b185e43549538b7711ce17b45d986c889fb022c17d829300822ddc3bc87b109ca13c427e893b16ba4a9c5a68aa5092f337456f42fb8cda0a4e310866915860a4c3ef80270fb62e243b1875f0f7a01045bb8b3b05f62d7425b808b06c610e449d86210f621ecc10e84971d36308455285010bda2b7c00b81d70bae2e049d394910f221944300896312ce25ac4b0892111a6) (ReplayFast.packedGroup 6 0x10b4305803f0cd20b245cd442d877a040c21688410cce1de401f86690592565a216c42d020612bc3bc83bd008a199c94e805b0846022c1b185570ede1abc1aa8fab108a0ccc420803f0cd2559c1648b210466145455746af82061de4305803f280e19a4164884516291ab61eb833a885b0ef4081842d049a3cd435643bd808a199c94e805b0846022c1b187c30866040c2ab876f08964a7c35786b1158e2b5c5008ad105ba258c63b892108aa114428e8077064a0ef45548be514851ac6357844b253e0114211808b06c645ac67180270fbe022c22591228d5f2a5c3338a9d008a112c94f929d00b6108c04583630f86040c2ab876f0fd21abc3008a9f060214043d1884127dd1abe045836308662a3454e89fd1516075472f88e3117a2584866897112aa0d5428e8905077a290a333c6af00b6199c02284230206112c3f488411d164fba357c423011651ac3338103008a30743f48deb0de6210446b46678846182c8d0803e8c17210408142c9849a1eca0aec24d02b901163058045084649d416445c1a4ba01422b6c707243a4302164c423008a112c16487e92342239a164c2d7049215b416485010cce1eca022c423008a182c22585c10a0247dc256808b02061fa4357821d0602211492d87df05c214d4b8c46af8ef20114305844b0b82140433687b28c17040c30586ad908200fa305c7170ef2182a337d1af1631182e1258f27007d170602284230fd21e8c653856d85ae092462f82c9a23a1d7c77f8e2c808b1de41648f0f00890b262b687790b8219b416445ed80a61f6c3bc95908b83040c2e0856d0846022c4ed85ed2bb62104303cadb2e3a08e455f45ed90822c8a2e0c845020515b63bc84230116040c22587e90cd23ddc6fe87b31e7e087429a853f908a208229ac6cf0971143e566807f1525108e46d81028113006c3bc808886e7019c08280ee86bf313c4d84233908a2b92081c44b020608cc1af8bcc8603022c33687790fb60c021afc2330fd20d7c21188e686bf022c1b18433089638041198b7302060dcc4218b1c8467040c11987791bf908ce3bc850f16f2112c119801b1c020d8c02d8b53020619bca038a9b06be2c7429a805915aa4cfc3d24535889653d4a21450f8206143c877882d1639143e11987790896006c700805b020619bc3f4935b06bf53d4610835e84672d4c081866f04664a848778b1d1a5a0a5e41680688467040c33782331a5a2de2119d35708960a5c700836329ea016c5a9810321de2fbc2ef8a4715de255412490bd017201a49d6823313190a5e22594f500b62d4c08187e9011607e403480270f1a2b543568963286a43bc94f8f231f6a08ce046834921de2a6c6b48aef0492302c10a82d52471040e1198103049a1de479381030466108c956410395aa112c9318a9b04662cc414b850f00d214d41b181f9004e0a3435688a911f6040c7bb8aee8207112c1b181f9267e009c03f82f3044633dc8748ec711da231c2c28ab91852040c7bc815f189e230229ac233052e2a6c03f844b24c6291c4af8f7711ee57a4577450f84660a5c54d807f0896498c0458363148e257c3d18f7711ee14045778d9f1cee40a214bca9b00fe112c931823320da0a5c956808b06c63804523895512be247447b850f004e576c16890ab15de162c8878cf68a1f0a340eb95c6852f1fa4219853506c508ce22587e9163a2b542878b7304662a6c9318bef286a08d414b876f0896022c1b18e010866338c832802703aa1f7c2b586cf13e108ce2878b7315aa2c74598876f089655ac0458363086617b45a987790cd217041198e9b16de14fc55c8aef06aa25ac0ea856d12062a1c5b845eda34230d4b8380272bce1ab447d45c18a1e2dcc8d0956a8a7f016cb08450f8e2e26da211d5df1662093405b906d08961de40458f0f0f660d8c7008dd11daa38c45a9805b0cd22dbc67786b912c6259c4908be90a3a293c1ce8f4b16e10dce3bc866d27ce308402d835f8bbe2bba164c7e91842329a0d9c1b102e20cbc4268f091fae4da42e382f9293a2ae43cb8610836306c429f81b302e20cbc56d41b38592009c0d8817119a20d7c02080690eee0cbc5ef83630a7e4dd459b84230d7208d450b828503ae0acc3e5806316921ac41b9843300fe132c47688f520ca31744638c87264e09ac22b80eb01da143c19a881110b2001c0d9868313621b94303453f8082125e41b806888471fec2bb84ed0bda182a1b9cb490d6210cc65742c98b8205c20d8c1710b8206c212cc7d920fe0a8435741b182e2334424b81b10eee13843da821d004e5cc4747967b0c8a0d7c074804118a20d8c74b80690f960cbc604865f25e6096416480632e3e0dcc57a8af3158e2a345738aab15e23fcc03f84cb002e37944548db086e703a40e6804100d21f2c15f82cd08460d241b98b8516fa2afc2b68b3686e713840208069279e01fc1b98b331576132c00b8641011a339c2c588110a7e27aa320c2071a6a030a211c4e1008201a477b84a70b1602346a7881086e713841b98abd166a005c648817b09963ce21b9c04100d218046f18ef3069229c2164c433168e2ba49d295f92d060c545a4425986be40ba0d8c17119a2009c24b804118a20d8c3bb8e9706be01a419781b10eb610e47188c5b2092197c12c41b182e23344013849703623a3c0208e2318a20d8c19787771d2e)) (q (ReplayFast.packedGroup 6 0x2dd4472891f14e6321c2e882ad14323a5447189e71a5220241798405010627d4146884e84c318045bf8bc504c110165cc8e951696018c5b48b5b087234dc3e88b751432252c47288e31a52258c643891f13ce12242e8855714e60274433828901050fd601782b525361df410f402f856a53c41fa802f170e18045bf91a904c100be15a8305005e53c21fac2b5060a53c41fa8b87005f1c0c017929b0d6a1ce434b841d1e3d00be4a4802f075d0fd6141808b16d20ad41688b0f0fa20b5c25a82d929e20ab45ba8a1907ea10146ff945b253625241528bb91ba6104c5a58e9508661eba209c77f0afe246a1fac28301162da415a82d1161e0b5c25a82ad16b634dc94c843907ea4a6c1528bb916d21f4415a8a191ba6238c4f3854326a23a521fac08b16d22d6c21c82b505ae4a6469b830505a212d458794f10df20fd44a486c508310fd61418b690fa20ab450c8b931cf6279c17cd2eb11c50ad69c993cd28520ad417ac77f174a37c215bcba523050ad6a14808b18e64f349c98b751d2a1e5c2968d3717320bd417082e505c6012415b808b16d22e1c57b8b2515ba582c0ea82b519360fd43c642b785ca0b8c02486f91f2d0ad69658b7f16b62d2c2198063109a28643e686010d5a28e4790896113060be415a82b712e20d541ac85e3110e155c20942f58f2e4f34a148e5918e614b45cc8d3704aa022c74a939316ea20744ff86f92e2e439c092821b15ba2dfc40e86ed170e18040458b690f9a4b2c5ad8b4b0866018c5928af72c1607543d28f2112c20bd415a897106b23d044d89039189e0dca296cdff0a5a4c7a3d7cd530edf1d744718955121a1dba3d2ccd516fe469457b8b4b00c628644ff881d24ca01443768b5b170e180451c4797a8524f340459391272646d43608df118d6048470b85828f1b1bcc32e8eee8edf10cc3e6826d04d6279c07380eb01da06540cb858f0bb2287a356c063169610cc7f94001800a00043564751847a01fc6ab81e510aa0a6443d4743824e030a38fc2f301120cbc9dd4089811206c238cc70500a11b963a180bf0d0d1b3e0e7872727c11ac616c82db0d6201240b6830d083e116ca4746b185b20b6c024841f110a17ec6908abb00822dfc16b8af1045e0b6416d8049083e22142fe85fb05a22c24045903f17022b5c2568b4502925d144e484f911be2cca357c1d503690cfe21384eb0aee17fca3e877f2cc605b401a89d5067d199e2139417110a5c02305cbb9010a322a303c66b068613ac21393ea8bdb1e047e045578742153428e452f8a5e40fc9cb832f1eea20244188f4e8a5f4e5c2978ca28a7f1b04401452fa72e0cbc7ba880910623d3c0b7852f20790c9e63b80630eae4b1c2288455064e0ce42cb452fa07e12b49cb851500c60cbc7ba86cb0a5e1b144018ca105060a843228fcb2186506411d8f5f183514be65193968a2b05bc2bb84ef00aa482c489450f89b24a4a257c4432cad07be0228b1700b2461c0f74059819e1fa4a1a8045162e12bc26d8b19019e13d458a81ef0ef62c7c58e808b06c646c44b18f8f0cd2009c3d98059049d12be3d181ee877b1dec6e14297932e12944818f4883df1fa465340cf819e04366e48041250601a2067c045162e02260208296808b0224022804100d220a43b7844b0fd21de406784e10f461ed43d882f125064dd44328b85281e0924322801b0c022bd456d8bad06c6363c0ea84331fe6263a067c089008a0104034882d03de1fa40679283162a2c8479986691d8212c4218844b00362c7c1b1837d0ca22aba067c089008a0104034882d105207bc3f4844b1d7e1dbc1de801b193e0d8c6f780cf0f463ddc25684fb021a2b445aa8ab516ae2baca9c86011db6365a086cdef0ede1674781896312ce31dc5f48a470a1e132c257810d15ad12be1aa84ae89972b6403f8a9e895f297c7f98651180a2aaa067c44b003637bc022804100d220a40f7803f2b9a50cc022804100d220a40448b8503de112c00d940f28364ac4a16836281130ef422581ef01120d8c3bc8045008201a441485d5095e19a456d803f15422cdca07807f0996181c523895501720784ae680cf1b8512be1de8053089607bc04483630a9e1de4022804100d21dbc3d987b10c2e087425684fb09c20ccc99b927712aa257c05c88f70d3a1f8c0139745182a30ca1dec1ef008a1ebc17842c9809216d4b27423382ca029c06f42298092107c2da947283df112c38f804482c7218444d415d95ce2ccc558935f1669040e20b80530a5e5c5c40c816302b9011633380450846022c1b184330ede112c164877904522b1c56b879302061e8c33497071bfa1ecc2748e8f0bda2b3410e8a8b15b2441446881ef1551040e1149111020508a63bc82c90cce0114211808b06c610cc081876f04523c3c948823313b6519464388412d8d08ce2118229008a0b243bc8f0f22d64f9c081844b2a2e4a441de823301160d8c219876f2e0e009c14694670c0251d4acc42298ef20b2402284230116040c22587e9136e1e8cb838dfd09d208a429f442dacde2a421dec667077908ce3338233077b565c3bc82c90cce0114211808b06c6040c2258f0f27ce545c54e916b19c6009cb83919484671de416480450846022c1b1810308961e4c1198f0f27ce545c8b58a8d19c62104013970715e908ce022823302050b261de81030ef2) (q (ReplayFast.packedGroup 6 0x1984068921709e2187c67580d50d82236495f40d581a2035489a81b684d30b4c18e41b78cc2034490b84f10c3e07fa06ac66101a2485c2798781068633ac06a91a32b66391a06ac66101a233ac3c0863b0d261d92068c3430cc233ac7f180d101aa09a4645846f188a468c37e81b684d303543c086610ec633ac27884eb08ba09a43638615279909a627884eb2535035606883430cc233ac3608c2f11b2035423781b79a424afa06ac4eb257d03463308ceb1fc61184068834308b61c9404293ea81a311841a186610ec633ac068860b0d8e30bc00e85b1215d034623086610f020d0c0688397003a03547e1929a81a3118406880410c4103462308443267219843c0834319d60bec85695b312ba021c658839b01a24a6c4428e3482ff00cc26b86d8818b031427582b6818b022c57680c515e61f34256803115ee01c415b84ef09ae56d41e881b7091a09a4137828f1179010e03880b907d6303c02189ad0dd219341aa817f0c610a3e01b8e8e84df1b2c3008f1915e109a60188af70eda2b1a0bfc17f1a6209a452a41b787a20adc27784ad036e02e424641b7856e0f4404584d72b6a2bac2778a8d15ce03145798aed095a00c457b807114065c8c0db828f082604042468c0f118e247420c8af10de600dc571826f15f234bc526426f81ce1f342aa82910a46147c1d283a30b16208c156826d04de077c0cb8cd6851f022cada8aeb091a022c57683a10f9a280c5db891d006e2b8c8f48af90aa61aa428e85230d161a1c2cd80ed032e181466b41b7811656d45758ae715da1f340188af7091a303c5db88c708322bc4379803715c606541478af9240e06dca2282830c350a3e0ca87cd00622bdc03886ab051e1a24345875904e214646f6878488270adc27784ad07a2104c246c9c7151a2b9c0188af723d22be43b48d311555104e501886712f20f4404582b709ae56d457585d515ce2bb40628af30f9a112c0188af7181e231c48e841915e200dc5718413193651143f49207036e162c15685610506377a209c3d1056e00c457b803715c613bc2568af9082639cc0188af70ed21ea44e48f37158d10663268db688272b9c0188af70cb22aaa1e8c03115ee2bd41e8927c880b0fac36989b087a300c457b82b71092570457242b795de00c457b884b2636211c572966d15e906de15b8e8e818b1f6ca60803115ee2bd406286bb24f9031657a803115ee0314526927c818b2bd40188af7108e2bba02fd6791d5900c60188afb091a2be4209882b09ba2bbc6e48af48063104c20c8405003a01040188ae70cda13c41a191871f763ca485783d1231100c62468af900822bbc0458aed0a92017c209844b08322bc45558031080a2a3450180170ca2134426386690f6632d410e8aeb253a56d485183552362258c4b3892111a614745378f99141a194400b835509a246c44b388d306fe29bc4b588b117d218040db83a50c12178406244c795f2137457a448d882610645788405003a2aac54687e9065e06c457a8aef098e2b9c246808b15da58248178aea898f1fa40d8832f1f5d12363f481b115de0cbcb118af48827104c20c8af115d2011457c8031091a2b948e68af30c020cbc0e68c691556101454681b115de131c00d96af15da10cc0318a030fa61fd456396692a0e2b8c747807f12aa257c8328d4911620a0c94e87ff27ce1a84573856b8bb628da246cae9008a06c45778af9065e213457a4419806224a4577841915ea0cbc57c882b23422bea20ccaef106a2bec26e8af90fa6106401887f518a22bb45558405151a2b1cb348e8f091a30bcb378ae889bb20a44208afb00822bba018c7990ef600c40228ae8880b10147588418883b13d4662441995ca15ac0d880412b41104e57d8ae9008a2be41978af5036220d45774405880a3f0c5738ae9008a2be41978799006206c43da87b31ba24734274864515e22bcc0e690a315d61804988440595d201140d8824d0ad50fd6300878516fd0be671689fa82c71f3447189e6805f00bc0b142618fa205ec32880c9045a005c47d88ff120e334c5f4826d04d6063c94580eb032a2902017c02f0fb62e1c3e9929b102a1804929416382c62dfc01787d32536205478c4163805e1f6c5c387d31726022c5b482b505a22c3c3e882d7096a2bdc156861904c21fac3f786ab02c62a8c56080c911f6241c540826c82c700bc3e98b9304c21fbc3ed87eb056a0ab4a7883dd05a22c3c16b8af7096a4a6c0b18793011639ec5c3876316d22dd450c8add0292258c4c782f916963f6459c91b116b6137479783492b510be63e8843328ea1dba130c2b505ae2bdc3c9808b005e1f4c5c98e7b0fb62e1c5b482d1161e12d4a7883dd055a020a0b1c79301161f4c5c98e7b0fb62e1c5b486a101071f4450c92ed15ba0a343f989dd13ae238c463843f088209b40758a7c805f00bc0418b8702c6098c94d4163856a020c5c394f10e064222041c08b16d20ad41688b0f05ae12d4a7882ad14320fd438b8dff16b634dc94c843904c2020c6598b931cf6058c4f3828d15b9058e0458b6908720b4458787d105ae12d417c408381162da45ad8439056a0b5c94c8d3705a22c3c3e884b515ee28640318b4b1d2a2e644a58961219a258c1918489013a058c15a82d715ee2d6c5cc808b16d210e494c8d3705a212d458787d100c6252c4b18489013a) (ReplayFast.packedGroup 6 0x129e2b08aed06c62da41488b1b045614b44428071084e261c55b8b6302f6129c4e38bbd1c0e00dc58244a786c62da4442852d084e261c5b18ab70c9e2b4c3b6829116361584576822b081a2d440de84a70f5220fc2598b6b1682477429f45618a5a0a441b188a28a7f481c52684eb07265972296cb6705222c6c1b1884916d110361488b1b06c62da42db852a85c7470c5d841bd85222c6c1b18b69037a0f62133c42f04ce38c20dec53f094e14b440b85b716a20a4458d82e715da0b8c58281bd1e3256745b18b650c0210345978355297e2ada206c427081914fe442852d85222c6c1b18b690a5720cc5b644a785222c6c1b18b6907a22db444286fb07b321245b343d185222c6c1b1883316d10cfe55b829106c62da43228659165e109c36095c885230cfc5b6829106c62da45b3883b2b822daa19fc2910bb62d9a148c291067e0f641e88b6a87b31c9439386c51a5e25242be816d063a48fc2fd43d185220cfc393836316d2209c5b686fb0df22214024886d211e47fa19fc29106c62da455b833f16d6129c1e8854315a614ac4e487a107b2348429f43d9867e2dac1b18b6907b22cbc21384f923ea14b229fcb4106c62da455b823b153252a466c452b867e2dac1b18b6915a60f645978ab70476109c4138c1b16da12b433391f51682133454c43d1867e2dac1b18b6915a60f645978ab70476109c29e8a990a7e0f444138c1b16da13343338b4087a314ac5b1853f07b22cbc213853d067e2dac55b829115a627240a48b0507a2158433387c522f6059c439456195322b4ca3f856087a30cfc5b5836307a22da22b0c36316d22d044e68be913921e84569823b05221b2c5078b5119e608042ad855d0ea114ae19f8b6b06c62da429582908a7f0cfc5b58ab705220d8c5b484a78c9e14fa19fc36316d22b4c1ec8b2f156e08ec213903f100614f414182a1054a2a6419f8b051682075c2668a6b0f42272460d86451c551186728924a87b30d8c5b4839707b22d941b18b6915a61db42308b6b2b8230241c58b6d160a15845b184a7251a2a6428a8b410992117622e87a8894f18043b182910d962b4c1b18b6900e227344e389cf17d22ef46808db7259a297c8348b5106920d3c2538225047a2bb42ca8a98894f2b4c0eb876305220d8c5b48a0f094e2a6426a85b115da17840468ab7002e030c03980a528fd17863b184ab0436070400945b19d8e43a4048892e894f138c2ca84a71c322bb22b0cad307162c143be836f06c62da43b6865d08c6185c55b8b410476237c4e487a112ae0a0c727446187b22d94148836316d2118429fcb630a571bcc296446188c20a44569836316d214ac60d8827251a12f45b68a9916a216dc37d86f9009253c45d0881e8a570a44365836316d22b4c4e489cd02922fa45828db716a20f4641383d087b30a441b18b691fd61bb42968b6a85230f641488b67156e14ac5b58ad306c62da42b085e116c6193c29f85b1165e1856213866b0e6914fe2b083d905222d9c29f852b16d62b4c1b18b6913920524582882716da208c9f094170bde4f122f0c29116ce14ac5b582f306c62da432e912b178214b22e8c0f304ed15861ec829116ce14fc2958b6b06c62da422d816d063a1b3c296453f8a562dac1488b6707b22b4c29f8427084a2cbc8e88b05029227242b085b188c20d8c5b48c1b104e12f45b6878316a115861488b670a7e109c5978363072e2da229fc52b16d611841488b6707b20d8c5b48ad30eda14fc847845b02da0a7c2ff8b05095a05244e488270f522db432286cf0e7514fe1488b670a562dac1ec836316d21ce40e793e10a5914ae1488b6707b2302480386c107163284582865d0a7e25242128739061e46b45b18ab706c62da4aa8821315d9142e28589490af6109436285fb06261ce2285c50b0a5634bc3988e428a571094650924b0e66515a285d03f100652ec697429185222dac1b18b69105e57045b643d986c62da4569845d06c62da41ec8b6d0ac2142c2d885d10a562d9a2e8c3d90bb62db22d8c3d916da0ab41b18b690ba248b457685e1129210942d845e18c16176c5b38e3d0bc1182e2bd83d3100517865a08ad303aa0d8c5b48427165e1b042648ca10c8a306c4e38bbd0cba2d8c5ee8ab68bb70d8c4178b688ba30d8c5b4841f0b6320bc5b343d98a160ab416b82d105b60b644428b0500925704576836316d22b4c3b68b6b1e6e23ec4e494a5011a17442d895b10e7619143d484ad0bfa3e542fa816d13320f6462585868b630d8c2d88b688ba30d8c5b4841f0b6320ec5b3450b86c62da40de850b0b620b6c4428049083e2d9c6f4883b16d516c65b6850b2e160d8c5b487330e6232842b0450bae160c140de836316d2142c4428b6d0ac214fe81f853e8ac3209c5b5450b956e0c341b18b6915a617ec81f8b6b0a1614b64138b6c8a170ab45d582d115da2c146eb814911f62f7478c8b6283fb07f43d444dd85f6057a263c4210a7912362a183da88c30d8c5b48ad308bb08ec55b44138c9e2ada1e8c25516da3834296439b8fb25c6c28582a3103e1c2444243978cb22ada17dc86111890ade17086f910250a461b1883b16d106de06880630cc22d3c12f8f45036d09be4b18c770f4235ac3f88cf6836f2bec5538b5f01322b8403f8069172a13340ea8e73267a1e7c05c8c3d0915035691c91ce81a3)))) (q (q (ReplayFast.packedGroup 6 0x14c1d6810d00620734a0d802b2baa07543c9819b16922e1455f84332191066e03193670866046c13a411186f20334086824e819b02bc08884e90ef201043d190dd0bba0332088c111015e07e4031877901d2014c1d6810d00620cbc787803f180203a4197803f00a607e407883ad021a046e08d843326cd046e031884d129d04460b880af0ef23c3c08841138ea601a2088c0452b1902be05784430ef21b0c26d80352d660d147b89362815f110c3bc87650fca03a408686c30336044426d90511f4202bcb708085003e11c43d3811b0b9e038412682ef04ed044608884430ef21d943f2913901fa051c5fe40e981d21f7c08987d902e2096495640e98cbe03a40688f011a210e5e32f833f81a23b0212ccd9501d1044e66080e981d2044c02281710eee264c24340e9822601140b887d9065e1ddc0d882590cbe114cb7987652d4e03a212cc113008a05c419781b12719044e0898b1704b206c45a1833f107201a219fc25902e2044c0868993055739e47504259822604a658b8799105a1034020958c8227044c0948259065e05c4a7e932f02250966089812900d24cbc3a941298fbe0b44b6641139b3a044c197937b025205c4acd8068822736743bc8bcd228e1fd4ad6405382261de44948053022606c40228b45008201a40fc810d00624d1c3bc804100d21e3c0d880450f4619a4661914b09f638c4638411382260cfc0344113821a00c415587930c32044c0b8804500a609640fc92911abe0c04718810318e10cfe0898171008a014cacd42e381d21d92155c11302e201140298259168a53f437e8d1a84b3044c0b8804500a65632089c77702262f3c35f94df022a412a089c05303f21f8c3df8d8a80a71dec853825900a60ef497284451cde044c07e804d067e05c424a8417213e463c8ae95672559096602983bd25ca1114737811301fa04ec2ed833f09da17e20a2c4392a7e1222029c77b0fc609643b2844523a600cc601814524660aac37f805285571dec3f18765088604340a282d1088a3a9c87d806902e209648e99233022a043c1cb842f01c60ab40188e7108ee0e741f885351cfe14944b888fd10564b447588a9b16a607548b590b0828b09643bd87e30eca11148e980331806051408682e32dc617b417742598ef61f8c12c876529be0aac601918f0d324b8cb7383c924664b9ca0f832f23da1c4a30fc84d15950aaea6f877b0fc61d941559233053e46aa155d4df179e0aaca1a85eda99e014a155d4df179e0aac087941f04b2176c3f1810d00820bbc1da96e321ea0b8c35a8535275e034421545dba11e1efa29ac4ed0bed0b8e913910084b31dec85a410d821a1f94a7b8258821b176c08687df0a6a0b84aed804104b22e942f682e31cce333c41291528bdb303473745db821a0b84aed85db092a043417082e3043604342ed87df0a6a0b84aed82591ff6092c5f585ed1b8e02c22f6d4ff02964862171c10d0fbe0b8412c877b04361d948e082e28bb70b8402082592c7212e42f686370e0e204a086c10d0bb605c230dcb7116de2d4c30093d2821b576c0864111822204546e3410d8fd204349ad8068821b0964824810c84b31de412c8171008a186c02095db2b19186e034825902e2011441695db162d0ebe1d780348ac3396c5a4425984b2121e3ec81f91ea10966b6482591326158212cc259090e30445e945ed8eee412c2b045db8fd206c412c838e8b63075c07588e32a4115863ec832f054513660138b0e881b01a45ca43d1874a0e8463a436389b217b21adc36100910a560ec885c81e30d8c5b480f116c20f440788363081a0a545b180f116c20d8c5b48831108e0d6c5b691ad16ce14fe2538cd50de60b6c3c385cc894f1f4c8ba9630852b129c5b5835b06c62da40788b61094e2dac14a853f08bb0a843ec82d113fe207472a971686b703c45b0836316d220c44238b6716da46b46cf429595a62c140eb84a716d60d8c5b4876d01e22d84038877d0ac22d042628831108e2db48d68b670d82367c6358e3112922ffc1ad8b651a8e18044a589c9052a11722bec7d30efa1aec131894917fe0d6a2b0c4a716d603c45b0836316d214b429fc83116d914b65d2852b8efa1f4c8f244a781e20d8c80644138fbe367a1cbc0f106c60e5c206d00d16d50f6632e8ec0872f0d8c5b480f10ec62d841cb8cb307a3212c58d439781e22d841b18b69108e2d9a19fce6f1a1e4b92148c6cb17ad04de3e982d7197a052c17c40f186c62da41488b1b109203c2099c133026e25fa078cb6705220d8c07888a315d90a561b1841316d106f621384df2c9d03c6569836316d20a4458d822b03e22d9c1cb876b037a01c4507883f10662dac5b691ad19362d8c01b8b0523fa2d946a3860101e20a5425984cd09922d4454c8b2f240a59d4a6c89f6852b0d8c5b48291163608ac19f8c1a81e30abc14281d51392271c3d08907177a0a546a081e904da01e409680f1129622dc21a885c872f0a441b18397255e2daa1cbc29116360d8c5b483d916820f448f48b6c84cf135460c41bd85222c6c1b18b690a5610345a8829116360d8c5b4856115da08ac569876d094e2cbc25e81bd072e1ea20decad305222c6c2b08aed1392271c3d080b9037a13fc5b541bd86c62da42068b51094e2cbc25e856115da14b440481bd0b160a448d68cd516c6332c34682671531) (ReplayFast.packedGroup 6 0x2f40fc80cf0eee2a6c1258f3f02a637445b741f9819e0e3a0cdc0cf153602f419786b9163a1e640cd8b6f106e10340a98eb708f200c462280888337033c20e8a9a82eb35f405ec0cf15362c740b880bd16de01145a184f50ef6210c6118b72817b033c54d81710c32033c0228b4300a6009c75b80bc82a7033c54d832f0d721ddc30c80cf02a6017e8e6805e82a72ae4325877716a61e4404580f10872014c01393f91d6e2cc45a191cd06aa2dc4a928ad4817f014c013808b01e21f44067815716a62dbc55c8b31267e2b5454d84390f223abc00b8355097e05d45b9819b0b16016c0b887d305da054c0ad861b0c0237944c7907d017e267c38e89bc833712fc1aa8791011603c421c8053004e1214676896316e205248e6817082eb022c0788439019e014c013832f02e2016c0a48d2282af055c426871f16f9055e0ba8157297105d642681750336055c35c419b811603c48d8896717d2234c1aa84b7108a05c4197941b157e005c1bf91cd1dbe07346db4175966e055e197884502e1016604580f1019e2c745578b1f162a2b2c58c8059236205c44b3832f11a62c8c75b89bb152104be08388e70fa63462094c0cf00a636e208dc08b01e2043408380cf00a6009c3cc88e70b8e3f5c3bb87d303ae3cfc0d390631e1207342688d1900c64da4004843328ca01fc2a2895512be41944588283050a540ca2687ff155e1804350856a821b033caea81078cd20cbc0b88cb501b3011409440cf819e06c2065c6b9047e2afa044c08901b25a9402080cb0a5a2ae455f80e9908205c2065c1f101d2320c5d284db08861dec23880cb205d03a6b5288e681b3022455a405f80a61f4c02f40af8f262fb2044c041011202bc06681752a3d03363ed94c0815f02243ed8053004e01040f88ea71d624a440b88a97045a472c376881d055a3efc47d814915a1022602081f100a602240b8832f0fa6073405795731d5a0ab499194471d6259a2057c32f283607340bd879303e2014c013852d015e54544988b84815f0cbc29684db071207340208053004e076c057944b065e136c1c4941b02f61e4c029802703b6391496640af83e22dc4b138314811301040f88053004e02245a980af15363ac405ed5e715aa052447d4089811202bc26d87a310821ae2057c0b703e240ba044cb2d1db60224568409583b6055404a82bd01d6082447e888e811305ec029802703e2052411088d111f64efc7588a97002e0632029c799021a00c402980e9015e4a74066808901b205c4022819b04b2041c59f8b5516ae2ad48c38eb102f63b6c1108b2d152e005c415840d1a361b2c05e92cc820f0964044819b015e03640b880cd0ee20114086803103aa03a494e8053075a041c55d8ab3230e3ac41718ab0820f0964044819b015e046c06c817100b6011406680e9021a4a7402983ad00620954110810716f62d148c38eb116662a7425b801702ae026407895b90a924d0c4b1896b124222c4481851f0a3a030c4ec86af025e0dcc1d1835e820f033408680310442066c06c81710ee2011404481d501d202bc94e8053075a05ec08381f91c6203c45a392c712962f8c47d8b2b21de2792083c2590112066c06680d902e21dc4086803103aa03a4057929d00a60eb48c38eb1020e2a4c171c15717cd041e044819b1d62461c086803102f603341108259015e046c06c817100b61dc40ea80e9253a014c25d8107296a120459a910502ae56e212cc089033603640b880450236043401880cd03aa02bc074805316a62dbc5b88b43157218048c38eb11662371454d419b823603640b8808903364ab206cc0890236043406680e9015e4a7402983ad0eee0cbc1e6913f0fea23840e680f10a8601a473f82ad20ba20444f589e91b1a248406c84390a3a02fc41a819c8113046c0868031019a075404480af01d2014c5908b1f03de2c74557817104420cbc5918315055a55cc736411b8236014c12c877b09da0b8c3f28fef0b510b8e02080e905c606c412c8c590fd219a48de42e381d206c412c8c5902361fa4020810d006202bc3348c451019096608d81b1008a03a4020810d006202bc94e81f91c622d1463884f70c41046e06681b10ee2011407480cf0082043401881d5015e4a7402983ad1d6256140fc8e31258e548c5a28ab30c8a218a066c11b008201a40d8877901d20434057929d00a600c441480cd21ba2b6456b8adb0c02452c2f28aa90eb632b208dc11b065e05c402280e9021a02bc94e80530062033456c8ad7159e2aa430091871d6232b43ad85e4833702bc07480530335046e05780e900a6033408d92b303371f7c1689718823703343bc87f515aa39b456d40cd959602261798089019a3f5c0668089065e3b8c0b840cd85e602241c7808b01e203a408680af00a600c40ea80cd065e1c7c0b88045108a1dc4ac68b5316e2461c1848b30819b0bcc04488e70eee03343e09368819b0224179838f08960332089c4f10cda3eea066c04502e20434057808b0082014c0749573055a41c407882f3075a046a057c0af033603341979707022305c421194fc819b03343bc8111008a05c43ec93e705c504460cd8111015e553c0b88d1d0225066e05780410362138403480450f464d1a088c111008206c427080690f464a0a088c111019a02bc0cd832f2e0e05c4211901c833707e4078806301d2)) (q (ReplayFast.packedGroup 6 0x3c3c09b40dd805602f40048b2b008a05c40188e9905ae0bcc77087d30eee06c40d385012d9a1d0206cd1f70055033e029802703b600ac2c5841701d101de0f882dd01323d5c67a40098056033c020808b01e2202405e8063007e014c01387792bbe19b49f38c21253e3d140188e8f01b205c429581750a860374074800915a228045458ad91a520b74302896318ee248493b84550aae01da074c32f008200ac01f858b0c460c5c0ad84a71a66120a004c77900561ecc10e8c2100a63a3c02080dd10123d1401880d902e214ac2a185df001231fc54b4009808200ac4048f450ef2308401880d902e214ac2a185df0f6608740298e8f253e018c3cc800901ba1f4c197808b01e200fc3ca8f570d722a7c9e780e912c630fa074c795007e014c0138c770f42248421d84551e62155c2cb40dd805601044048f450ef2308401880d902e214ac2a1832f00a63a3c3d9821d253e022c0788063007e009c59f8a0b152a3a1c5fa8acf2e3e2d1c3ca8d69094e258c4b585330b9a1e844908903024a34347988f0d0a39036694f8053004e011402d8b3f152a2b3c02c8d68819f02f43bc866d22922f34065c32f02210326029802703ae4b5499f40bd988a02f43bd802b165a136c0648c5f0062032c61180891665032e01580c900822cc459b852d01d103260348053004e2b340eb80c9166202f459684db0ef600ac62f8cb5190600c410e82bf156220ac0b8832f14b62cdc18a8ec8819300ac02980270362412475880311d1e2b3454982bf029223ec55880c910522ccc8b48b36817b1dec0158053004e02f40658b31008206c48248eb109da01a401887b515263a3c56682bf043a052447d90b081970344278802b08f222941269096817b00ac05e8249192600ac05e824901960cbc7538b371ba21d0473640cb82e200ac05e8f7710822cda05ec02b1d6202f400e847901a2044a05ec0310f2a014c01381430f322ac40ab8a93013202f40788439224247544b1840d019e032c0b840cf8a5a00aa065c053004e052456640bd8056022c628806900bf20ac0b840598292258a01fc053004e1e643e887cb01b900ae0fc803f00b20e5c015805f11cd00fe0fc80d902e2017c02c803f0555017e3bc8059007e017a02cc77900b2043430c801b01e24f9c029803f006200ac05e80cf004e506c06c8171239a073408d8b2316922afc06582f72772071c4aa411b8fa2018c9b38433109a09d2086c10d092600fc7504059807e00c402c93e708f2186404481f880b340cc086403f817a016401f80cf071e046c9f3803e8253206ca61805081bb03c4045840c80b300fc70a906300b2112c60e80bd2a2e01140b880630056014c013865f178603c4219854501ba1ae456d950300fe075c83240dd817a187c05e906300a6009c0eb884d0859016601580cf26d2016401f810d206600fa02cc0cf071e01641b78619007e046c05e405980b2037401588e681bb00fc0158c49025e2c5424b8b3680b300ac0679368807f00ac094803f0496016406e801b1c6203c4029802703de075c03180bd019e239caa4884d0eee2c6433787b327f2191458a8355239a3794a26412980a6009c02c80dd003603c43e88e3103de075c01580bd019e239c9b48f0903ee15140948d490f2252e4337412981ba0164067802b11ce07dc300801b0eee0e3c3e9812901e202f40298e0503e6513212cc6011a91037673c80dd00b2033c28082f081bb1de406780dd27e603c206ec059019e00ac9b480dd019e014c01381ef03ae00ac05e90632cde3c220f7c02b019e3f5a03bc077148506ce1aa843912c1016675b8058817f28ec0a94059872e007405f81f90226016205fc01d072e1dec0fc8113017d055e25b81b2805700ac8d081f88057033c1c78259065e05c48c387a309b613d43bd80bd05c6055c0f7802a85c71dec05e815700b1096619780d902e1093e21c814511c6025c4d08106847f022c07841b389762a4a0d3c7db0f6a069c28041758cda10f20a9c54b0a8e1482083c689124a1a1a05ec0cf071e033c05e80b702ea041c00e877902a606cc7d78d9c8367022c5a1804502e21f4c7a84153819e2c7405e810702ea2d4c0298027011603c43bc843902a602dc1278ad5003a2dbc05f87911f0e3ebc180949d16e253ec476419ba39a2dc20bac0cf020e2dcc0a980bd163a2ae411f80b700a6009c3cc933f15aa093c142817516de20dc206808b01e21f443bc88e7136e1f4c0d38b7127ce346442d8b43293a498c09481b308662fbc12c4175819e2c740838b73092e054c05e80b7049e15b46f54107820e033c1978171008a2d0c0ba91870ef6054c05e80b7163a093c05f86630bae0cf20bac0cf2869054e0fc8153019e05d45a1804502e21ddc3da84ad033613946e880cf168601140b8832f16e61f4c3bb806300a6009c04580f10fa202f458e8ab9047e02dc5b796c916e24cfc56a8129293a2fbc0d9828504b31a8447988ed20ca268c46397151379066e0678175168601140b887770f6a1ecc05e80b71ec505d63bd87b30cd21dec3da84f11906239c6e8877b017a02dc0678b1d017e017a0a9c0cf071e022c078843908662d4c6418b42817b02f41978777019e2a6c02980270336018c5a181f9011603c43e8843304b2054c2748175239a253a0a9c1f9017a1ddc0678a9b02a62dbc7958d9c84b3) (q (ReplayFast.packedGroup 6 0x5bca04ac04500ee4aca022c077008202540b880452b59025600d802b00120dbc9438d9c80ef022400d91a100ed0226812801a80ef0104065405f83a60c7a020cf890037002401580410116314400d806902e2017c75880771b923ddc018882b15aa2dbc5a98ab9296a2a6a03bc01b00563ac47a68bd080bf010402f87750035017e020808b2be101063cc80f100ee01042ea8089159e02f404a805f0b1616442c7840d00564a449638b4700a6009c0eb8b4500120bcc3bc8f0f15662a543288239019e1c5c1978f7702e200c4a2a8149051a1e4c130898f0c5a0ab4a6540cf968a2d1c0158b49108205c43e98741103e00c41568314812b01dc02085d501122b3c05e800906de00ac7bd951680bf01dc02085d501122b3c05e8b4501e200241b7802b0ef2017c0678171065e3c3cb649613039a506c54a8ab3002e03643a080310f26025483e40d980ee02245a48e6d008102565598239168e00245a48053004e075c5a28a0b007e00c4b8f9455062a110404a82bb14c1033e3bc8acf001200ac0298027029223447878a9515662104328801704722d247bb94550319017e2ea80bd00564b1c94880692d92017a05ec053004e075c5a2806301e200241b78e31167e3b547438cef0f22258c7f98149168e5b240b8408980561e64067840d0a5a00ac3cc80cf081a3ac405e804101e2014c013817101b200c40448ad716aa2a740a494d6811302f40208799019e10340158eb102e2036494e803101e200241b78053004e022421c91b112c605246568aa8819f010402f8053004e033c01882bf017a01042ea832f106a41c2067c0f10082164440480bd00120dbc01580cf065e3a9c61c8645106a2d6421c8ed6819f05c44158040817b1dec01584db18be00ac75880ce808301dc004836f00561e6405e847900822d0c5b7877b09b60374206808918be00c206ec4db0ef600ac06e8c5f019d037640490b2819f00241b7902e808301dc015804100d203745a2904925be033a06ec04100d2138403b878b019e03743d18b4881bb06c40208eba819f06c40208069005600241b78053004e320c65a9049043a00c47479051057e19a40468207105223ec0a48ada817b01dc0788009005602f406e804100d2033c3bc8ad1159e2b5c56c8cb921ba167462c86010c8a56fa06ec0f1017a01dc004802b00a61e645a18ad516de4cfc5a98b711d6210e43c88355153612fc06e942d081a03a46f2852d1e0903a63c8800900a6009c5b9832f157205c40a4829c81bb00241b780d79d5e2ae205ec07701e200241b7802b00a6009c05e804100d2033c3bc8ad1159e2b5c65c90dd0b3a41245458031097e0afc8ea8c60819f010403481b100ee03c4004836f0056014c013814912c6033c21c859d01ae2d147589049153a12fc78140d781e201040348077019e014c01381b10292258c004802b03c2035ca9e877921b9035e004804100d2014c01381b10292258c0788077019e078425688fb03ae0dbc015877b1d6241243da8031043a0afc8af8c60819f014c01381b1029223ec020806900562cfc7589049152e00c415f82231f7d02f603b80f1001200ac029802716862b545b78b531d4e3ac421c81711536016c0a484bf12c633ba03bc0f10012014c0138045086605c40d88777065e01dc5b98ad516de192405e8b530f220d54a92819a817b002402281b102e20cbc03b8b6f00a62b5401587770896018c078843306de00fc0138f0f24c62a6c5f780bd00d21e2c8e68ab9033a2dc400b823904921804a3a88a70406030a05ec0450362112c015817116de0cbc031803f25221d04aba4077805601140b8832f0362112c03180f10866002405e807716fa158456d8955190e02e48d88b5925221d04b634077801210440228171017a1f4c015832f0eee06c4225806301e210cc1b7803f00a64734a0d81cd0e8200c474782cd01ba03a475680cf2ae60f74156807701ae088455a8abb2b3e2af206bc02b049a112c0318433008a05c419780531d1e00fc01882cd00120dbc00f84c30a8a009c2e28103186e1154228890500e60cd408689810bc6054406b808d1aee3c8a086cbbd0172547473e85991fed040e031800900a6009c4aa895f177a02e4a8e88f7040e39f47e885991dba02747fb4077806201140b8832f0eee06c42258063007e014c8b593cf00ee1712074c04502e2112c3bb802b017a473403180f108660cbc02987411d1e00fc01882cd0a8a3c3c8b58c7f279d0376022817108961ddc01580bd239a018c0788433065e014c3a08e8f007e00c416681cd0fa6002426185450362009c3a5929d0f263c3c5098a9d1576499c5bd916b002e01fc4aa906529c22edc141828b02aa1ffc3508106817b01140b8877700d2473441a804502e20cbc0d8844b00c603c42198053004e2df42b0937515b62e14a7d8954801302f40048b2b008a05c40d8832f16622cdc736802b01d24a4400480bd16560114029802701ba07c40b887d318a258d41978b3700c600fc273815c81d300240748a9301ba02f4595804502e21f4c0d88b31005631443bb8b2d11323d5c56640e9817a0024595804502e200ac3bb81b11e1e5bcc05e8009165601140b881b100561ddc7878c5100a6009c06e81f12c6a0cbc59b8063007e040c0ae40dd817a0024595804502e200ac3bb81b105e600c47708a0501ba) (ReplayFast.packedGroup 6 0x1ab642380d88397072c0f9469fab821c5c2684621813e1882349c2d7100a1a3616b80d9009e1be440e93e10fa62b5441e8ade8ce31be45d5466f81ba018c08184390b3a1ef407981570a8a384c7d590cd12aa0d2462e83ad0d962042336c1d72a89117633184ef088a117214ec7910539089e1138c068cd3137cb4c406f8eb601ba1c9c3931499187e379861e8c130d5430445d3a4e6314a22ec77f1321099e3e682668737104c22e42e185c20e6a282c5b50a09142628485d28b0f14243f345838a12161a29bc5090b0503f628480fc8893142422443b58a120ed21dcc509077103fe28480fe81e314dc078453b8a7603c22b9c57301e103d607a80f081ef03dc07840f981f203c22b8c57101e1170e2e180f08b6716cc07845af8b5e03c22d6c5ad01e115a62b480f08acf159c07845658aca03c22b1c56301e10ece1d980f08b7f16fc07843b1876203c2223c44701e1111622280f08cc71f5c078465f8fca03c2007c7e101e1002e005800e8c971dcc3cf464183ae294214ec651053918de3e78a7c820f1f3408346238f26218a310c74b146101be3aa806e87270e4c90342318ee64192117c22f0461187e39789228c371dccb5442a38fbe0a8a304c4bd111117b602786f68bcb00c4b0e45df839a54722eec77f24490be616b82f88007000c6df45db8f2622aa1bec43906f904ae095811084b7199412d45d780664e2a2e7c7cb14c917363b691448b8f10e4a1645c58fb24952272c4e527a1170621194c68b53509409b45998b8239922abc4eb1259099e2198556848b091413345978016165a2b7c79317c915b632c88068ad71a7c1c84303860610322b0c0030c11152e3c590688a8f196453145418f26310a29cc7812d6500360068a428a6b487c081450f88f2143a22ec03708b914ce9168f9a873700dc1cd45278f1e149a298c77f22b1141622192c08a07135469845018ee65c8227dc4f321d513de3be87c089eb1bd48b744f18f9a53ca276c4ef2cc10d8e221836289d31df46dd44e78efa37c2239c473021913966b280c889c316e45d04309861209d226dd4ab02251346b2c80d889771df4b4044b7a1b2055a050c0a1028512d6b1484d8892f48a40644495a9920442249d31b0235121ea6e84d8890749ac064447faa6e136223bd5010191114e9d18102887b54d409b442da89e04da211d11709b110869eb840c883b49a40ab44179a8a056a208cba301b10fe6457814287eb04fcb5b43f190ee056a1e6c53901e10f262a080f0878f2b3c7ec8acc877b191c316400980123dd2017c009005d0ad600482b48107002404143ad80120fd21cbc0090d590e3e0048d1e8713002448843798012342a1afc0091a6d087e004821e867b00246a9432f801212d2010c00900410c860048700848700241214317801250aa18ac0091fa50c26004905a8603002493d42f7801258da178c00920990bbe004912685db00249cf42e580124f32171c0091e410b36004945a8573002415c42ab8012518213ac00926c10986004942884a70024730425180124ba2126c0092679092e004933884930024981422180124c02101c009266907fe00492be83fb00240ff41f980124db20fbc009272507ce00492ea83df002494c41cd80124b2a0e3c009257106c6004929a834f0024969419d8012432a0cdc009219d063600490e082eb00247f34171801226220aec00904a5056e0048ac082af00245ba4155801228620a1c009164904ee0048502826f00245c3412f8012094208dc00915ed044e0048b8c822300245c9410d80122ce2081c00916b503ce0048b9881d3002428240dd80122d2a06cc00915b9033e0048aa28197002433840c980122dfa037c51d0a4604c4037406d9d0610e40368f6d11ca247c28f40bd86c2430204ac4bd06aa07f2045c009011603c45ad84391a6e00ac5c98e7b0a39022604580f11012109c2fd85fd0a8613acb77808916162b645a38a9f1d56338a044c00925d6022c078802b0112280456b8ac915162b445678601155209143278dcb0f5208040ef89cd138e01f45f4856f19e62002044c089155a2c245478b010123193c66c40899d56075c00492eb011603c4ba28dcb2bd501de210839480a70b8410d82e10fbe022c8e2404583b20f42015c02b1396022c954402b808a43ec0298321244e0b949728009008a0c8407887c321f6014c37e92270a1a1bb43de814701e604ec01587bf231e0f1c2fd929a80d300249f0929a80a7011407887c3064243ec73887bd2dc60fe434c847f0a190116022808b0a6203dc876948a808b022c29887bd008a0ecc14092330012022c8674045811614c43de80450a721a7484794de808b022c87a853080831f24292403f8f0629d4a66403180122e74592402ba13e300a013c1db211a352a00dc3552c290026044800906de010404a802b0ef202f4787926318a203c400d804500d201dc0318053004e032494a875308661f7432f8dd11872087401882bf0f1e5ac431f81a5069200fc2c885a10b4625ec7598a1117de26c400b87490c820cd40488858807f006c004836f008201dc02280690ef200ac04a8c5101e202f478780c90ea6197c61c80310f1e014c01382bf1ba208743ee81cd0866498c031803f102227ac4f4895911e2248461b85612802155c41a8f2514562b5205ec01b0ef200ac020800906de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14b40f9802e817f08fc0ab8103011604f48d8402f838e103401782b50a5a04dc36180c90c0208fc3e686f70d42056c05f80531fb20d4c0e681b386be06ca1a9ca750ee601442e59417039e10a4019928f0d7106ce0868103034e06ca05fc52d02221fbc064823f02ae1a8408d82cd071e02fc0818be30ea102fe2968111047e0554350841309b23f640868651017e1b741d183ab08120d4c44b8994817f19440bd85490d521aac30087cd017e263c31685210cf225d4486827104d6039c43e8a3c817f1aa435587cd017e44121c7c02f0a5a0444300823f0f9a055c0aa858b00b6164c2c791a51046104c1c786cb09b2043432886231b1e10fc220898f120e18da3b9cbc70ce248f2290c6010f9a19440bd928b0c5a0eac33b85210b03039c07585808ee3368c8278efa8edf08fc2a284330f9a162c02890390a3a29cc0d280eb14d11cee4938a448e03073407990cc8d87071c2068e8b038e103429f81110d861b6629682b48d871f4c11f82b50ceb4a1c2248bf6838f071c06c45c381ba055c26180f304be04320e3c8090d42071c2e184d887970f2429d83cb22b5170e0ff87010569071e0ad81c70e76037403181370f8e202437b81570d4207f40ff82b50db219743be84330b22151430b83330c4e170c081822101e6384c86689550cf6408a2e1c76302ae15142c884330f8e202436185c3049a046c22890cd057e255433a88688d87521477586c32cde033a36cc76f03fd071e15a81c709b204dc064860100122024124873b01ba018c37b86a103fe1df436c86be8ed7289c69d41c7826e055c37b873b00c603740648809049200243b586a1038e0ad43b7c77d0d7d1dae30087c7086616442a288e31de625c416182c12072147407683a5074600823b4c2bf1c051d5632e91070ba200d219fc65d067d1cee39d81c68ea705eca9347519fb2043239dc2b510121cec064846303f91d2644387028e770ad43c086a10d7e2e9415a8781026e1a8439d87630e621d0674088028e770ad44048cb303f91cc63c0880903fa200c7ec8949021a0d144bb871f0c2e12b4397c1030c8a0df210cc651002e18043e388a9126e263c4f491290c56270c408834f188e0862393c87502b51c7e2218ef08ae72f740ad45718ae615c2389c15d22cd1bde37b82b48e13075426c805302351c0e35386a510f50ade68482b722491ace01689a90d651c063be86ff8fb238e237bc6f702361bf60ea80d88dd3191432e86e88def1bdc06c81d709b2014c0ff46f79a4e1bb628d84d88ae315c401a46e99dca032236cc7d90f8e055c2c884330a8a3bcc47182ad056a25c415090e5207109ee07c827a8b87112c0ab82ed09863cec08645bf8b8616fc02446c3843a08e478980ce8d7f198c3ff87fd0ae22522349c239019d146e0eb80d88a271f1c37086790d265bf4138826b01ce288205fc9210d7e146c28980be8d7f248448382710cfe054a35dc7c710223bcc4f4843f120e28ec13646b9a45a4a12356c4f31a091a7e0ba815a817f147421f80be8d271f1c37086e30cee148407580e718d91a363e689210d1a0e9428e468d924228ec81c461d94d21a42303d62b157e196459b453f826e1a8c08944898dfa3782208c7d31a12156402841dd8822077424443ab8c021b741d544fb8c0e13ecb0645298efa1b040fd4489811212242748de709cd0776294841080df24847f981dd07a201ba294c0891596036401b8bd889130364044889f159510460448acb0a520362147d18100a1022606c808915aa0a3c5f043c78c0a31dc4908d5b1aba099c81c806700190a3e1478ac701122b540e580d9047e20240668ad90f9a20f456f87d32cda0e6c6cf8f4515922b44232861d078e2b3400d853f15ad006e300801a878f022456a80d9107a5c4c56f42d995aa036426284cf078d0a3e0448ad5039603640388a01047e202416b86ad15b6033456c883d15be1f4cb36839b140a367c66a82f9103a03cc7a28ac90b161a4c5688ad7024a1b2c10e86011552193c6e587a90b12077c4e68a2d17d24a2a06ac2d7178e3e0402440898d72035416b82d91f02035416b82d900964f843658aa901b23844a4b8a8b29462b5c0b385bd051e49b456f80531d122b640e58ad109821ea404489cd159a2fa420c42d9851e035416b868d1552072c06c8071140208fc01f804915a206945e386fb039e10e42c5972b1516525c26087a9138e02e4b918489090a024c1a48643145a2b5a147caa901b219643278acd11b22b5a06acaa901b2035416c8379051e19643278acd15ae109c4c3888524610b6635d8adb1f8a036206ac0d905b20b6c7bf869f1ce60a3c06a8adb0822194c38391cf1599035616c82db01b22aa432c864f159a035456b469f85b222147bf80d90d3e2b341bc8aa90cb20a3a35dc379051d1a7e20d84f91f290a3e35c8ac715521a7c4e489cd138e2fa45de828f047e033456c8aa90396036403886bb055a1afc56884391fe62b5c32e86f319524f8235fc0cd15b216dc3c192310d962b5c3008d8e8d772f747458ad68d3f072c06c87a901b212b4563869f15b61aec56884c1096612f45458acf14ba2b3235dc0cd15b203640388d9f2e0e16dc3b18ce71592128c04683490d762b5c91883671efd1aee0bd952928a11ae6ae084d08d5b1ab456a426384c61aec4a48bff0d39009674782a10049) (ReplayFast.packedGroup 6 0x2152091c90913d6048a0b9c0050d4205cc29f91b5022207ec18b417381b213640a1802f01ba018c09b817302220c040e08e8b0599070611f843302363a2c064860128ea23b427f4173800a1a840b9818b8cc6159c6b84173805e037421984d902860364142811b055e0cbc6a38063026e056c0b980c91d16093402e88ed118e2144a3a41738c02089a091c26d04d603ac0738679032e21ec40885a1110d02ee36a8764805f04dc3508005023602ec09180bf022200ac0a18781005e043406c81f305560754416840d047e00dc26c82af09fe136435486ab02aa1a8447988ed118e09b413580eb01ce19f433f81971a76291451d8887146a0d2c1989045067902fe0a18a4d0a62113c1c5840d0ec6198c26c80bf20ae5972091c6a1017614fc0888005149a0c5a05dc781000a1a8405d853f022215dc604924b10060a943b1834508da11d427780868177001435080bb02e6048c01984250aea14e42fa83db088a0fec1dc412382e61a8405d802f000a38f43c08dbd026e0324300810d0236048c067861701b207cc0ad864503aa062c081835517c6304c2228efc8317348438f41238f0202dc091810308864982091c7811b7a043425f812282e71a843c080bb1b7a00bc086811b000a12b426b84ef0206033c091c1230f021d14217875b0872158c23a807301b20264086822303d623d468080c3002e056a091c0c90ade056a05dc02f021a046c002813702aa1a841a28e3d02221aac3548173095a135c277810303de033c04c80bb0506474426c832f01b207cc0a4822311f6258ca4f90b10f56417c20682bd047e071c21c888d0192453c49740bb821a13bc06784d70206119c23584ad068a046c0aa815b006a08b400b810102da048c43e88c10176103411f81c7087215bc06440bb8202184c08d809905e6175405d912b024a03d40af862482e70d14002802f0d4205cc0c5840d035e56c48ff80490c261bec39b41af839e348401a888502da17e20c5c1af021a02ee30988090192046c09b815b0ca205ec77289970176062c39b8e5d03820c7418c816f025d062e0e18379031506be32e8d212256059c2fc85ff1e36534c39692230c7905ce09b8005068a38f408886a90d5600ac01781550506474426c832f035e05cc3ab86050cfa19ec51d82711216247c3f68522835f0d143c084450ac658042384173868a38f40f991d1065e043408d86a102e610340e380c9035e16dc081825197c6056a0d7c3451c7a04440e380c923e203648e884d90292258c08696f9019e06bc25181030872434a0e3c65d245d06be1b586f9250105ce1a28e3d022203648e884d9029223ec0f9832f0506046c0aa825102e6162c2ce8103088606bc04684a4835f046c1bc8ec682e70afc35486ab0d761fb428940bf895a135c27781030c5e033a017c00509d61a8427d83430a7e04442bb8976800b00bc29f8111038e103436c81370d86032401781130d4a1a9c29f91b5022218040e3840d047e1f3437b815701ba151409e8005021a130c05f82b50192044c324823f01ba10cc03181370c021f3410f82a101b229e4166833d1bc625541a7859708a902fe11f80dd0866044c06486010f9a055c0aa80cf017e087c14182a101b2186c26c946502362554502891d0edd02fe0ab884d0285001637b81c7081a08fc09b87cd0d860324300802f02261a9c352813d0a7e044400282cd005a033c05f80dd047e055c09b81550546036426c94651d0a1dba016c02d01560a3a05fca05056900b605591b723021c3c6bc8822800b071c20686f7047e04dc3e686c30192180401781130d4e1a940ab80dd0a8a10cc0318155072e22f447288e3131e255448f89a1000a116401685930b1e02fc0b98702817f10cc36686010f9a340c44380bf0a460e94072c59701b102fe3e6851922fa0dca016c23f0a8a10cc3e681550a3a40e4033810507a1001609b80c902260dbc00284330c021f34472891f0a8a05542ec851d20720e9419d892b005a039400640058f9a180421988e31342239448f88bd12aa15143668155219a115405f85930b1e0f5c00283a50646148c3488635020a06bc50f43d782aa0cec495802d02e7020406c40bf88661f3428e9039074a02fa09ec15701ba1514219806301920554081835f05c6073407987011cbe25c445e81b3207225541b78455017f0cec08283d6805f04dc36180c90c02071c206823f0f9a1bdc0ab8717056a0bcc017806301ba10cc2a280bf0fd21f4c2748d9f1292040c1af81cd01e61c041dd8e5f0366213c1b78fc713e502fe0e3840d005e0ad409b86f70d8602fc1b78111047e03742198063019218043e6813d01b2104c0e68173117a1fbc26c88ed00a60de40f3441381b2104c53c84d906f20cf4146840991da079a0b9c6a902ae03742a2843300c6032430087cd02aa040c1af82e301e61c0472f8971067629cc39d413d82b6055c06e80cf05da036411f8545086608e46a48ce3039a104c26c40bf826e044435486ab038e103411f802f01ba10cc03182b50dee1b0c06486010f9a055c08684c3017e19dc0ad86510c465a2408d810300a629e40b984d8817f043408880c9017e104c26c8157021a130c11f85450192055409e82cd05ae3bac0b9c773019e01440b9821d071f338c06c413d886618043e688e5219a247c19a8a3b241900be15a81c7081a)) (q (ReplayFast.packedGroup 6 0x53a082c42f0eae10dc21a80f1073a1a441d3819880fb01bc11f840d00ce001403e80e5905a050a037c067000a01bc03ec4bb022101de9e2804880df00bc06e843300ce0954031811b000a04dc0aa86a10a7e1aac2a780e5081a09340ad812300ee34ec681819f00fa05b40b3912b019205ec037898f1386245c3288349021a109cad2856a80fb04dc08d802f00c6019c12a80dd086614fc355854f01ca1034126815b00ee055469d8d03033e048c09887cd000a1a8403e912b024a041463b892102e6033c0c781030b3a147c28e80ef0cf6442a0c7d12b0fd2534c106417381ba05540b98a590219041600285d500ee048c17981370d520554355887d118214fc08d802f00c6019c12a80dd0866153c072840d049a056c69d8d03033e1a84098807d225604940af87e90f9a22a4468896313d20414086818f0206534c10680cf0c220362106c2cf28e6138c27084250bf209f42c1418f88661674258881115060b1444341058246001429f8137023600bc031806704aa037421986ab0a9e0394206824d02b601dc0aa8d3b1a06067c350813100fa44ac0928619148a253443c86a30f9a0dbc21383790cb61cf40e18173019e0064897818f01b2162c0bb81d514d2041428e4173a25603742a7811b016e08340b991b312d2359c081420d859e4744084c12f063501f609b811b04aa10cc2a7840d049a056c0cf8155019201f40bd806f23a2263c9e289c3122e194408683790c2a1c542018109225e12b426f80cf02061674240419f82aa197437480c900de263a03bc0e5081a048c098853f000a056c01780dd0a9e04dc35584330f9a018c08d86a10202067c0648601006a01dc03e86450dfa188a03ec425026e0324300815b081a055439e8735039e52240248403080259542b5810d0ca23b347728103131e51cc63b8a59019d01de212815b01ba05440b3816f019e0074116807d038219ac1a086150e7a01dc0e78401009107b62138dd48383033c06e8063021a0bbca97419f820200d409180050a7e1974350912b02ce0394126802f01ba153c09b84330f9a018c08d842502e646cc1bc81d50536020411881e9095a23b42fe891d117a162cb4541738cba44ac0b38dbd231a5954a698ec0826314fc002813702aa1a8436580090cba44ac39a8125084a0f0c01a81011a75048e07287e90335041606e854f0d521aac21987cd00c61a844b8895911e23c942cb87ef02090396033853f006e001205dc4272b91028e6b580d880cf00bc06e80630236001409b81550d42351c26c832f02e607040cf811100ce08fc0e3854f086603241668601072e23944c7891f0146037411f843300c6056c0bd86230c6a19143288349021a109c30a856b282e1be41998885009243348978167185a07e2051c6dd0dbe19dc2c0920c80cf04dc0cf81110d521aac19784d91a8e00bc06e806302360554206824d057e019c2a781eb0fde048a033c24d081a067c08881c102e60cbc26c8d47005e046c00281370d42028c098865d2256019c302867d0d421aa435580dd017624243f787ed12b223c4072810581ba018c22c83331b7a07b48d94067857e018c3ae890d017619e40338ef281770afc3f7826a80cf018c47189eb0eba243445e89550b661aa435580dd02aa19e40cb87ef0fda161405d8447175e043410690cd08aa0cd40828067100108362568df505dd04c605184d90236103415f824d026e067c08886a90d5607040b9832f1a8e00bc03180050baa03240048601220a3bcc45e875d0fde1fb44c789e912aa24342c2826b0262065c05d847904ba0fa431a817b02b502ee2c580dd00c6055408185a50b9e21f40828455096207e4897810c81470934206819f022205cc00281c1065e136401780dd023604dc350842f0862040c2d683230ebe0d2c05d80c90012028c1c686151c1e0a3a051c431086e0afc0aa86a10c2e19140ad817b0dd21da42ed898f132e08b43f78907120616141068a290262028a1c6c11b266e0a3e2d684d9081a0afc06e80350aca0a3c1e640bb8cba36f405d912b02ce59541a3434b805e03740cf8111026e05541a54323800a00bc06e840d033e04441918172869704043b543238862040c2d6842f06460cee29d83318aca15a401a43238862040c2d6842f02360c8c019816d0ad217e407884e31f5257ca191c4d9057e0a3e14780d886031ba40ad428f89b2038c7ea87ad094a242427188f11cee033a111c24d03de06863e98d9e833f1fa40b9800503821c5c19784d91a8e00bc06e8063023604dc0aa86a1236a570435f840d049a0afc1388301019e05bc0cf828f0445067e35081a1033e40fc1358461120e162c75e430189b2046c0b980052b82103415f824d0d4207043f491b50d7e1c5c1978d47005e0374031813702aa0c0411181a1033e09ac48480d911e233da180c6a1000a05cc147c3bb06b909c6ae0840d0d96002432e8ca0844710cc359855101ce07ac484897104e619fc29141c189b2046c0b980050a7e0444ae0840d057e358c01780dd1812198c219824d026e044c35286a7065e351c031815501b2088c47683790381088e46394750c0a19f474841c1857e1a9435386a110e21c0c0e082831006150c0f58909134227ac40885a30b42221c0cb82730a321a443028a3a83d710cc79288e30cfa19ec51d838c838307a403c81231e4a) (q (ReplayFast.packedGroup 6 0x9ec064800905020a3e20f87350802056c01a856507aa16742b5810d0ca24c42140c4310c8a19ac0ad810d10ea3b344c7856523a209f626c955701b109ee002841f0d421bd432e8734845b04dc30080fd019103fe141844b00f600bc00281370d4202c43ac86010c0a0324116854304e246cc8da865d02b6040c35086ab0d5244ac07f8e110b2e033c11c8f4084e3048432e8639006908b632e912b02ce384417b40b1820608b421880b0845b03740028d2101b2037413884d90d4204dc002802f00f6040c082840d22f608b492583d9041908b6116928e84e301ec00291d10aea5be4033422da45a0bcc820903708c1083600480c9000a044427d8149021a263c3934105a45a1c5c2ea823f149a12e483392310cce044426c80cf01b203240868149053a056a058c02f245a01ec08284b92462136406c81cd0161041608280d8840b17ec12983131ba904161108103050600bc05884d902b614cc067806700fe08e42a183e11ad502c62258063050600bc916807b000a04dc12a81d728ea23b405895ab019e05bc1238ecb00920aa40538e57029d02c61418949084a15ec2fd816f019e29ac0ad407b8b16001401781370d4201ec936877d04e21afc098810d031e040c08284390a2a384406e8509096202c4091418f9812004c16981cf031e492c401821b0932084c188903c831f17a43fc831c82631df48c6835c820b1df435f8103087209c4936858b026e0bc40588ca1024614241b4863f291101ee0028717005e175409b811100f6191432e866b0192056c00f810d020a012c16981cf2e56033c098823f00a600fc26c80d90206052414e4131800a00bc088807b0c8a19ac32e80c9003e041416981cf2e56056c0c785ad026212b417784431a421e04033846d0b0e183a098c02f022201ec322866b0cba03240ad801f020a063c00285ad0492103408682d3039e5cac06780170b1603640f982390262150c69080dd00fe10cc22a8f9312bd04c606c8131019e04dc30086a90d5600140aa806709b20a340a481d719c6263c35d80dd07561e045108fff0202021a0c7c40d02620434002802f05a6073cb95804b009e04dc300858b0206142443a9311131e03742b18067021313640a480d8820b04dc300810d0b1600140178885002610340818131262203740828049083e16bc1be8d21095a398c17841058b660df425682f1048e08ca03dc005005e04dc35081050192048c916807b0d961b6c39b840d039e4f8203dc02f0d420014091922d026e044408280c90c021aa4355802b0b1605540848049039e5cac39e8737019e109c2f385ef0df6043406c81f300ce3b2c18e840d049213640ad821d05060524328898f13d24b3443a8a5f07562044081834f058628842d6898b00f611043364123883e100c39a4109826e0324026804b0b7a16cc2dc9489081a040c30a815b021a19441be945f05e1041689593ed245503fe3c08e1103f102c6322865d0cd60324767810c80df02c4037922c8163136409b80ff01620f3403783b68163200c08880b10e2e17540b3831d0bf6053c0ad84270e5a02b406c810d1e32040c0a4829d019103fe26c810501fe059c084831d0bf6103439693e081ff012407f841f29750426401811102ce0c7418d85fb0bf208742138733095a03640868ce3029203744b184d70206488c0f0863f0191041605880f5006902c6024806f883e52ec01a4067800a00bc16580670cbe09e432f82cb0502086c03e913a80cf1a847528111005e014c2068131000a019c037807da3a2109416591bb04360c4481e84990bf501be8e8842500a610340678137020610e42ce807d039e4e8445980c90c8a19ac300806e80fb4744212805300fa17ec0b38311016233c203ed1d1059601f4187821281fb1974895407d884a22cc39c94210cba1c52037d18b0219019e002802f0596019c18e816d02ce03f413b4067800a00bc3508ea50222014c2068131026e05540338101148a019c0e782cb019e04dc0aa8a3500de1744024406f883e52ec2c591a90026100c1ff80c90206185439a83ad021a19148c54067859600d4212827701fa051cb69402f800a01bc198811b01b20754037823f081a01f400280670cbe30240888131026e1aac29f87c704aa00bc06e806302aa1a8409182ad0212063c0678cf711e62fa44d1819f060244ac06486010c3610bc21881030b5a14ec082906110be245a0cfc65f01f216cc0b3853b088e0bda0c7c23f081a1f1c0b78199033e01242d9818f0bf610948e8419f802204340b781cf269e109481e88b327420c842718645019257d40814199883e16bc2fd418f8cbe09ea084c06f047e103408d8123058e0b1415680d900fa0014033865f1812044429f813702aa0a0c14d8d3b110e0f74084816f278a09ec0244109831e01240b38108831f073c097831882470014033807d00de197c60481110a7e0de408d80d9047e10340988137049a00bc06e80630fde075432f8c0902221aa4355823f081a1f1c0aa86a1024633dc0f480cf010205bc0088d3b021a22740b9818f08620c8408185ad0bf1063e0ea81e919ee22f43ae8ef312aa240c2c582070bf204d43f684ad0b2e3f3c19a8d5c82e718142cb41238cbe08fc20687c704aa055447988ed134631745de8811040a081c2c5808d020a22f430080c90cba44ac07c8167059e) (ReplayFast.packedGroup 6 0x40c2ce881113d606240f0804705e10c16936840d028612ec26c82b31ae2198c12480c90b1620444f589e903120c1427d810d023a040c0f084ad0bba0bc208ec5b502390c166b886630976136428d83968603109c07f429d990a040a08ec77f1006029408e828f0aae0daa147c0a5023a1654043427b8d42019c03d8763000a00bc0e8820c84d31d8c3b087fc841b35c40cd41d18ec63e142ac8d792e09041603381051e321bcc0cd41c7809a02b42dc845f0956458c2fc41098cba1e0427d8a7b2c021e9c7604105800a1a8408280dd0a6200bc3b181090cba13ec760410989ae35d4923410588961a8400287e9020a109c21291b5068e36f2082c6a100ce1974ae440ff83a21ce203dc005207e01ea07ec4330f8e0acc40889e91242099c346407b80ce01ec0cd40ef8b3a508a03ecd6b019d01ee002807b083e013c03386a10df21edc9f0407b800a3484002807d01de16dc03d40ef81de3a2c002807b881a40fc03d40ef800a01f42f38543066204dc064860101ba040c35080ef081a142400494890e6a1914766866b021903be09b80dd0862162c017800502aa1a849368053110a044426c86fb0d561aa430a868d021a258c2588cee80fb019c017807d081a35e441186fb0092086c10980a702b901f6036807b8222019c072406da07e0012033c00500da0374690806680df15d42bc8577195648da033c06d01ba01ec002802f0d42407c067806700fa03bc169922d060e0c3420f873907fa428403740ef800a01f40b3816d00da037403d917b021a00bc09b86a101de49b43bf85312496200c285840d0d7e1d8c21283132472355439e80c9095a135c39740ef800a01f40b3806d01ba01ec8bd86a101fa03bc26b84690bea03d620f836a81df04dc350800500fa059c07e80c90c0201b406e807b203e019c26c802f020603d408280ee81eb040c09b86a1000a01f40b380fd0192180403680dd00f6407c03384d9005e19c4077c40d041a0362058c36b08d101f603680dd00f6001480f806722f600bc09b86a10bf617e420f84d700fa02c430083d9019101f62fd841f245a109480f80cf063a073c037406d80f6001401786a1089601f40368803022203bc2fd85f9084a107c25680d9245a0c7418d81cf043a091c01a8049019e019c17b84d9015a338c07a814e81df01f4350800500da01ec017816702de019c26c80fd01b204dc064860102de033c0a888030222052414688a901de17d4256815b04721844671810d047e03fc1248103086208b2077c16d0147109401a406d800a40fc2a1807d0896018c002802f0d4201b413d865d038e44ac916840d02ce0c6c1238331019e036403f8f81020608840fc859d187a0602036c11100fa01ec002802f0d4201b408680a3063203bc084873d1cba17cc1344109821a032422581c302b6007c19886511b0e033c177810881df0924206844b0c8a007c6c380cf05de03bc0e18331021303640ad810d002e044403f8239148e256c669819081df056c086801f1b0e033c00b844b05de19140648543026e036403f823901de1364165831d02a217c40e080c7085e3d5445640ef82b608e403f810d002e04440a4828d115230a43a1829c814704dc06486010a86040c258828f01de19140ad83010d961cac43a898f18ee028c165810881475cac05180ce86032eac206837d06610a3e212841f0be648b418e815b0e5a194401a8bab0ad20df420640ef8192040c1aa84b10862073409b86010e6a1b2c0ad865110ea2654475848b011a03bc338840d051e0df42b440efa45a086a036c0c9022201f4225807b000a00bc09b86a1084e19ac30a912f0e7a033c00e81cf01fe040c0e681f9060217c4036922d0e2a0c6c11f84b9043a0e3c26c406da25e033c36586a1084e180408886a90d5600ac2a1844b00c605541ee8671080210342b5828f066604042b48d5d1a7621f42ce89551a06317405c891d10225c8c0369039144603ba180c3990802323a07fc66b084e1cf40e7912f003a185418c84df2c9501f603d8005005e1a8407f807d0602109c33584df0e7a0c4c2fe430182425b0c2a180350aca112c00f8d8705de033c088828306020c1410e80d900fe0f84523430588660c1416582a8860b056c086801f1b0e033c00b844b05de018c06c831f00fe08e40a894e086030c3c8dd82a885031974140407d805e03fc180807d050349446b0407d860203fc002802f0d420c6403e82d3060a397203ec301005e03fc00286a100fa1cd439b841f039e0c3c8a1804880fb1a84002802f089603fc06c815b0632103400481370f8e092406483010506018ca448281039e5cac39e88b300fa033c213924b09b201fc11c810d0222075c0f48651029223b414e89e9118e0c54a4d428181fe01ec01780050d420124775806705010c6616b8f81007d0c0607f8283089601ec002802f0c8a1974335815b003e04346c380cf00ce0bbc00b84d901b2075c03f823914d623d468086110186054409385fb053a1ca45d58248853b056c0eb8a6b11e62fa409b80c90c0204341168437086a0eac9458020850313640678137019218040ad82830ce2107c12494bb0bf60fd41888313042a1ce47ea83fd079a10cc06c822d8896018c03f82390cd903fe225807b000a1a8407f841f040a1a84002807b01fe0134116802f0ce2088420681030242)))) (q (q (ReplayFast.packedGroup 6 0x374064860102260a1c0b7857b098e043432481c30bf601ec2c584e32622040a0e1c57b098e043432487c701ba0ac430084070c160a8406c84d903ae0a740b787c70f16037433980050c02138c2fc858b0b5a0e5c21989af13d23bcc3918541055a070cb95811a850f20240fe4033850e055c01981fd0afe14aa158c063050e055c01981cb03f900ce158803308c60322019ccb30cc60ac42bf966d006634bc14391df026e1cc420642b18afe00cc69788030efe32cc3b186ad0cc61f643de966d23be20c4570909117162cf426782b106f20c142318b82860b2b843b6877f0c9a180460d915713922d7c3d090db1e210ac63b6966d23be2e2c0388cb30cc6091c71b8b5f0872118c5c195bd23610a1e2bf84ef02de01ec1e98286821f107c3f18c651ce2043c14f83fb20f617ea152c7e30fbe04dc4e1840c81ef03dc632425d87ce065c12e428789de4a244bb427d89c607aa13dc3b3231d095e0078697076200d20f5c0130f1107962a781988383027c04e802082d330ac196848e82bb116c0b4829f063504163c08539010a1e9a07fc29f0a71039e08d883b105e2be457d87d31245032e2718d6e80fb0a94715407ba07e17fa036cc670ec63022017caf900a62c42014cff117210016350800500f614fc08891b5005203740178a4d00d900be526840d0aee044c3b1802f149a10342bb84ef106e1d040a1402f88da0d1492580fe805304dc03d81130d4a1a9c29f91b5022200bc00281550d42032c0818431005201f406481cd020a10340ae87d90cc6136438d80d90b3a1f1c36686010862112c03181d72a4a238c779835912e228842a880e7207105763508005005e01ec29f8111236a04dc08986a70196040c218802900fa07340368105826e0324300844b00c6055411f95c122ee246c283972d0fa635e43e681430a861c3c06c881f034a0a140eb858b11c6058c4b882b12072387428e407d805201ec29f8111005e001403e87d31af25cfa03ec07b019600bc0148317245a476c109821b0e22091c889406d98120c5a01dc59d07460d442058a8303122252014c0291c3601ec29f91b50222001401d86a122ee136201dc137019201ec01d840d1ac6032c11080050052106c1ee8103022614fc088806d02ba180408986a50d4e198c06c840d0b3a1f1c218844b00c605540eb94751de6255418b8a210a7a154403e406d80f614fc0368110807700a41ee80cb020610c42258063026e01ec08986a50d4e14fc8da8111000a0554350823f2b8245dc48d85bb2e5a1f4c40f803b0f9a050c2a180d9055a03240e681d7050a07ac30089090b624c9c13580e7032e1d22014c0cb00f614fc8da811102260014350810500ae1a8403d853f236a00140898111019604140e08d99207e184c18b8029249507060898ec1020b040c08684b1086204dc06481cd06aa192408281c10819041609b9177020a5cb20e0ca4f132a23ac0f0866302bb302407fc8370285032e09b8005005e01ec29f8111236a03fc0e085b5009e0134065841b09be3dac25180ab0ec6302416440cb800a00bc03d853f022246d4065903f021a056c22586a10436023405580cf002e0bbc06c844b00c608e403f80c31ede22a40eb87a109b243f40f240cb82b601ec089810d0cae001407f85b5005e04dc29f8111236a070422586a101961e7432183fd07ee057404680ab019e0bbc00b80d9047201fc06188a9115a31dc469821704ae0ccc38e8f1684af17141ed924b2db1085e22580630a8643142b3415d8b6a12a410b85e109c630240ae40cb8196185c99b834719320f3c48d870a8383044c350834906ce10041b080c90a0e04343248249062e12ec35f84d908660416a9280d881ff01ec29f91b5022200bc00286a101fe041412b815b0436084c7c6849f0942126c5fb866308660574067821d0896466406c8151062201fc40185430381095e896813704ae0d94064860104920d24206864514be263c18b86bf097610cc13e42578c2e0d041ae8316820b041461886a1005e01ec29f91b5020a001426f815b022244b42068d63026e1f1c225806302261a9c0aa80c90492180413d8c090d7e12ec3b18bd50866136425180cf0b16004c0d280d903ae08b477988bb0516095c16189a30c3909ee017807b0a7e0014088912d00f60c5a082c0ff00f60014017853f022244b418b801f02b6043422580631b0e12ec06782ef09b2005c10d808d0426087406c807f03ae3dba07fc07b000a00bc29f8111225a48b418b407b805e0014350806700f6041413d8287060a0c3419084df01fe35e401f80ad1af503fe027841f0df203fa190cd75295e00fc20f8d78863f59143c084fb09ae3ffc6ba84a320020dac20f85f6861b04143508005005e019c03d827b051e066a182c28f0b6e066a000c00108b10a1e002802f0d42019c03d810504f60a3c0888137060a1364072840d020608fc21c8143050e0734064860102b603640f981d702ea0c1ea3a8408860b0a3c029819a851f04dc0648601028649b440184bb081a09246b88d4709b2002433182b3060a0a3c03180dd08660c1c081859d0a363bca183cd710cc604dc0648601100612ec6a3926d081a0024182828f01ba10cc03184d9050609240a19645019e03640eb8e2e851f49b42068143097613641598249019213ec18384d7051e59142484307821a) (ReplayFast.packedGroup 6 0x180400487c7207e001433180d903ae0a140c580a50b5a111c1ce96450d0e033cb6589a08317075c064860105661f1c08182e3086224244d08ef3264e1a1c2c580e3073a0f320b0c0390602136418b8137207e04e43f4818b05ea0c141868fdb236a1b046de92471006071c0b082a6861b00e40a1828503ae00c406e8433081a0acc3e3831700c61fa411081030b3a46d43608dbd06663c6436581c3102218144f589e912b2241c490845704d6099c0ca859685eb00e406c418b862e40fc331954a81771fa48da918480730c5c1068139062e00c401c8b4f0d8202ec25984c9099a0bd45af8b3d061a2a9a05dc03100722d3c18b86c1031610cc1c58b8b00c6108484880bb1706372c56240bb80720c5c1c58b1316522b8421086c10cba33fc3d089c918362b1432c80bb1679015e1d5860108660d5402b942328a2167c4c542f5896613245af8fdb167900e609c831700621b0401c8833162e0bd405084c9099a2c54548830d884e19ac30a80ab0e7a52247b58d7e85eb20cc18b838b0d82062c0188b17086604e401c8b1f16422bf456581d70482018c15ccdcb155d00e61c586c10efa00c4031865d1b7a358419986270cc6090401c8833162e2c8457e8acb0866075c15c8b1909c22a44a8d807f20290ae65658dbd06661974038859d0456258c61e8e4c845710cc63b87a11242555c22b895704ce0a240b9422798364d944e485430f423cb440140398d821df46de86270ec612b46ba803883d710cc2a8957682730c5c1068138833b16cc4d341398272046c15c840d049a0c5c09b838b06f20cbc01880dd0d8240fc6b886630866200c141838b09b21f1c0a1815500c603644ab88ed118e2474a3a838d0b0a09ac30280ed032a1a1431b85a1145d04e618b820d0271063637586988273063418b803100c60c046a3813903d6089c5948b4f15f62e2c5898b8308660672113c22710662b92113c31706f2063409c81eb06020934018806310662c5c59083f915fa2c7c21994b103b618042f28acb050610220f5c6630ace111c2d680a50a762fcc7f082f482730c046a389c1031a093418b803100c6089c0f58b29169e2bec5c58b13086608ac0ed877d0d8219746de88c90666189c57087630daa33fc14281ab027107ae3be86c11b7a189c41983f8835712b4177965103d606ac64642278cc6159c22385ad014a14ec1828fa9044e128a182ce1706f50c061c5831685eb0424113c4ab09c641820c6c317031a08363ea86b7207e35c20c6c3170062018c1c58d4705ea06345948f4515f62e2c5898b83033b18041138ac4831b0bd418b838b1a8e2704360824d0062018c419818d033a2c5c58c83f915ca2c7c30081db0862083436d8ef30b3a159a17ac3170716351c4e086c10efa093401880631b7a0ccc313866307f20de401c8833169e3d1457d8b8b1626076c570828519fe04e684188ed11ea231c45e8c8704d618142288195025b15342cb40398d8212b40fc8695084e185491c903f0071047607c85b30a75045e3e485a107ca1472084c4470b5a128a062c447175d02fe2c58fc8814b16b42b3844701e101ae035812d0d1d015e19a83a5069a224a018ced10062015c052803100ae1f4c2bb84eb061a0d9a02bc77f062e0984b7a81170aee0c047888085054e0c12018c03100ae029617a82e480af13dc01881dd0fa615dc903830d09ce385c153811902b212b42778057017e07341bc80c5027257fc0528c1a817f00c490384f7054e04642bb84e70fa60c341c140a5939a271c5f48bbd265221241a540578aee139c3e9877f12365cfc02b842b0bf618349f64031862e098423985770d82113c1348031017e046c084828e806309842bb83170d8208343318269089e5bd46a380a500622b2c1208b2115fa0fe40eb8109163e19343009157023a2c62052c261062e5bd4360844f050615dc106866304d2351c4198ae108422e2c848876d07262e0c326860122ae2d7c052807303d223b45de96bd023b047418f439384c20c5c3608109089d0e3e0aa8005026e1b34083438d8fa203acac0403d807a1b4c083438981c64b9207bc0f701f249fa1c1ce1702b213bc389430188ba13bc2bb947d084e17fc0b581651a5e1424027840306010da656c8acd15a22b5c21c859d2421045e2bb877f09d6045a148c7d505210c3622184d70b6e0c321b3c39321ad04e60a1920705061dfc2bb891b027213bc5dc86c70232056209cc23f026e1f34081843903ba0754086815505e2033c04c8fb32e5a542415788a1027223ec480859b120e23ac136905f01da18da1aec7d12609045e21390730bfe045c08c903508e10d462c6859116bd0d2e4df8b0c868f28d44454323832a28ea186c4a51c4a128a182c30507120b92182c5771006481c697831680ab05bc27780548563164c4d8429d8f9a19cc002815509f9070e06e843300c61f34339800502aa22ec4718ef3134625c41618689020e154449f40fd85661f1c40880fd13d206544cf953a80f703240e1903f00f60e2c376407b821a01ec06787c70db61e2c3008c0907161b0433184d92496200c21280d90506056c3b3865104725a243b481030236063c2fa84d701ba10cc11641c38d8204c203dc6010f8e0e0c28a80dd00c605bc36284250af640f4230853d1d4a12b4271858b01b2043426c9307020500ce339852f0066)) (q (ReplayFast.packedGroup 6 0x2cdc7558abf154210cc3d4807f19b2005c4e489cf0a9a15443d08d01144a4014308404180ca008c60486630ec61ef425d8feb004e097c6d0882f06f2375c57a8b0d0c0e2d242198b37170a018c03887a91a9a27244e689c71242234c62e8bbd157e0afc0fa8ec7011a149c0bb81db08f217540ac88110d961a043218041069203ac0768a5513f105662ea858b0b4612ac252834909c6295455040658046302433184bb1fd6009c031805d00ca36844178eab0f7a285c5ac8b85161a2afc08c8963139239343d481218692587a08cc1d70b3a01c463b87a1120e2484aab843b03d63b9c1338a2f10fa28ec1d18685144609ca05ec6810d0628bc144826a815708942ce82bf03aa01c44e489c718ee241c490843b18ba2ef405c81eb04ce20446c4803914921b84144863680cb20bc5a4405d8866394a01cc09d1319009e011877f00da30243b1802709ae05fc29c4027804630243b1802d00da009c753877f0aee23e46a385d500e20bcc3038039105e28745298b1321222d7c5708b3d154e2b1487f876d0a06455c4e489c7139e18143d080b91a0234347739723008e01cc03a847510ba0ccc43f840f0ad9011e00b82450186057c04982fa8073181c6a3807117222e145868b5915b62a8459b8abf0b3a10e43b68eab03ae455c2818605138e317405c898d1506158437182c1102100c65dc924a805b008c6048763008d009e01186631811008e01c802309ce40fc01c802309d2139c090805d047e00c407985372e0e385a011c05d095a00e4018802700ca0374011815705da03cc26180ab021a02f4032805d0062008c17680f3004e03740ab84c3021a00e43e9802c804700e411f803100ca037421981130286009c02e81dd00c60584170802303560d74b9680c9026e07340eb860128ea0b8c476890913420e347b4838e80cb009c02e84ad007200c4032802305da03cca1380ab017b02f413040658072009c02e87d30062019417680f3284e00b66ed802c80cb009c02e80310356077a013c2e50efa00e4b9280650236050c25d84d9055e04640648039006203741bc805d03ba1f4c11f8063026e18040ac802680cb0b943be80392e4a019408c803900ba1f4c01881df02b348148d396791b65046601c87d32962385c02e84ad0efa5cfc0fd8bb9211e04642fc81590cc24fb2032c4bb05c9017603282b5007214a402e816b05c905d60ba83f082d700e411f803100ca0374219814303ba1f4c03184bb29620584283802309b20d7414180c90d96001409b81d70c0208342db920524e644b406783f507ee08d403f85fb0a8608c202ec0650226050c426805c801710cc63b845508a2241449087cd02d60cdc005416b8f9a10cc63b8921120a115442e83d1116e3d9a052cc77014a241445c405d80ca1df401c81572e4a019409b80650236050c01c81570976136415787d329620a0c70b823f06ba07740ea83790062037421981550efa018c0fd96791772423c08081190c52040c0f790e3294223ec78e816b0a9a017447688f1118e51d44f386050b3618da0b5c155055e528447d8f1d12c60754219805d11da231ca3a826b0c0a065452440658072077411f803100c60904032816b019a0a9c1478ae5162e2c7c59081d508660ae2147c16b054e212c14742a7807213a42738121047e00c493684110a6e0adc70b428f807205ac273828f207e2bba147c16b05620a3c153803909d20a0c06681dd048201c411f803100c60acc4e48c1b0c9e2af421987cd0c025a12159c16b007213a414181dd0062018ca5042b1807207740ea8e8f07162bba153c03902d6139c032903f16dd0a3e01c816b09ce00c481f8b4282d705ac2ea82e484e339a45be416b80ca00e40ee824100e21f4c11f803100c605ac58b8b1d163e2c8c21984bb2962191c1ae8afd05061ea40eb907482d70b9401c827100ca077412080710fa608fc0188063097652c401182832e5a075c0b5843310922df45c28601060d09c61728065007209043be823f0062018c25d8e8f02d621241389725170909c65be84331b962afa0b5c03102d501963be803900ca09c4274406585ca1df401c87d329620194138c27109cd019601c87d32e7e12eca58828302c259e474781dd04821df4018806303f62ee4847811911de272460d864527da17e42fd8065070e18fa134c59b04cd09864b78719095108360eb843302aa073417188bd121226844aa838d03d6041a013c2850f9a046c0ea843302aa040c0f780270cda11ec226816283bf02840b584b310922d620e3c58f056106ae25680390fa600c49029273225a59d417482ef08360b220c5c7cd0a461a14139416b9692212458b41618a0e1f4cb9f87071af100e601c826082732ba42628aee814b10cc63b80a481fb2dbcaa88ab881772d1c2628b70814b248422a8373207100e618b820d006200e406e840d028604e418b8063207e0584256818b0492032400480a50602136407e858b0b3a17d42fc8103084e0bbcb22816b1a5e09a2052c03101ba050c03180a5017613620c5c16100720c5c81f80310fd2062c7ed91b50d8219746de88c904d206aa0c5c4ad01ba040c0fc84b1021a109c33285ff02ca05ac91c8d2f0e69058601c8317207e04e40b086c104d20a3a07ec433026e180415987c7000a055407e8ef3102215440ef89e9133e0a72052c1370192) (q (ReplayFast.packedGroup 6 0x2c1c56a933f16e208ec21c876d1b962dbc2318dbd16860ccc11386591662096c6708a9b12be23dc613409b8396104404d8dcd0136072c20880230efa1b0411282591a8e04ec3b68eab04c6118c9648831143a2e2c5628b1321222e0c59e8303041a372c3d489c9139a1e844908be91dce4a2c1d581531a1a07ea0a9c43f088221644d983d1038e054a131c41104b21df43608225027608d40c0409b81362b5212cc77d00461f5413141819d561db44188b8b158a42445a78b83196e10cc6e5409b83961df409d802304b2477c1c28de1128e08d40c080d70dde150ca2f809a84b3008c0e5877d0d82089499f8b0708222de48358ab914223aac3b6813b16e209642318f4f16de4b2459882610f3605c2130c6010c9e372c3d48441087e27344e38be918ba18ac94583ab10b2298451186c884b3008c3be86c1044a4cfc55c8eab0eda04ec5a18433046a2dbc0ed8dca846b0a0401142258dfe008a106c4d303f71e6c55341db8f360bb20e5c77d004a055c01180d903fa08fc3e9852d0a56087c06e854312920a842198bff09b23c2c3e881d7026e06849438a790192096406741a1804628143e982d7103a100c409413b8cc604ec01141818d6e1f5401186f10d3a3c7c9cc41418342008a03dc02300f604da09dc6bf1a5e15c46264121a4660c72075c4d70061017e21985451a91009e067895528c900960118027047e20240ee81cb0a5a57043be852b00be3aac01284651e8a04840a080eb142e2afc5be8b5915ea372c11782911709048601195c10fa60b5c17c881d0afa53fa075c02703ba008c0e595c100be3aac01284650276272429688091e8a08fc4238120804b009c0ee8eab00be008c295877d2b8214b40e587d3047e35cc0c08abf16e62df45a48b85098a10cc0758dcb054600920c0c023004e1f4c3be8181140a29e42e4849d2181060601180270fa635cc02f852b0efa570429681cb047e0504423818083572aac5798dcb15e106065778ab916de41bc5a18b71086634ca0a0c0230fa63a3c012c2d1004904863d0807115de075471981208277306c42384b682432dbc7f98b7080bf009c011852b0a86570429681cb03ba1f4c11f880900e245d494384a708ca3d142c5812105ae0be4026814100be091c00e813b035614d44238aa1169201fc66c81810c8a505430341ab883a026a090c0270912008c253858b0a5a20249438f452b8211948ba852b0a861df40e581dd0fa608fc038837903b6049416d80250356285c55f8b8516b22d240fd8963139212140908c1a83f71f340388c770f4224845338d5b04ce165c77380a48357008c01395c1250e0de423281dd0356306c423841c83b70124b8b91be8357009c11f81dd0046072c29695c10a56150c94384a70b1612241bc8847138e02e44e4846500e22bbc508906f16e22d4c5a181d514ce36240ac80a483171df43e9967c815f060c8d382ad0d9602ba0b5d22d0425058611e902c81372a6c56a96e51685009e01381fc80532d5421c84e4804f01c40118027095a026c5c88c091fd612ec01886631716018c5a78433099a12cc2648aa716be2cf412f9091170600a432386011bca3fcc1a4898f17aa0ef483c8afa8137009c25680230062026c0b5879b105e136a04dc027095a00c401184bb1fd605840c5825f0135062e4178b4909922cda018c02318121d8c3be857700da11b42eb8345006105ae0138161905e082a020d49707e1009e0118071004e018c6048feb0976198c0208161169e2e445c58b13170610cc323860115c251d44e38eab0f5105860118feb0082302433184bb004e20bc075c06316922e145be8b0d15b62afc21981d71d56372a04dc09b105e2bd45c28b7d2aa22afa04dc82f161901060118c090cc612ec01380630baa0bcc0208a1d169e2c4c219816115c2026c12f90ff158a181c00f8b3d11be361c4e489cf154e1e84680807f19b2005c686861101861534065c127144a404a04dc023097601048488ae102c230243318027169e10cc5898feb17162e4450e87630f7a018c0388afb04be0de459e86531a9a1ea430289c9139a271c63b87a1120e24844cf88d3177a07ac5628ee7019605ac07582bd031652942a6809b18e9032e59e8b91143a0e8c2058a2f0b160fa41bf8017154e05bc065416b80d605ac0768197057609ca0b0c0231812198c0138041169e10cc25d8b131fd62e2c5c88a1d0f7a018c0388b5f02c22b1432a8ae1212243fc3d489c918ee1e84490843b129607ac77381df03562cf40fd8a6903b507ee33081a52d61077e2cf826702e60bf20d5c43300e219543d489c912961e847738c7703d610ec4908a1d03561a140cb81db945e166c0b541ab80e219543d489c90f423b9c63b81eb139e340421d899f120e287401185d505e605fc03c80ed295a011c1398aa7055a402a0bfc85507a21c0c347416b911626c442e887d0a9a24120b0c04116be008c25d8b131fd62e2c5c88027169e287460486630f7a018c57d837915c2056489987a882b3076c21980711392271c4e78c77120e24844cf843b177a02e40f58d8900ca215442c8703080a01ac2cd83a30d160654517406b90aa1c0c42c885d03b618dc4458a3d05121abc0cb827307a201aa032c09d1ff901060118c090cc612ec01380650082097c417801f1b0e181c03185d505e6285c5a48b0d15b6) (ReplayFast.packedGroup 6 0x4dc002815500c61754179880324960a0c1dd8a6b045a23d44788601190e3404064807b021a0bbc00b8c2903d6030c093815f118221f40e48195034501ee011866100f9006e04d80231fd6570436081310036103403d903f0cba071c760401b8136008c360813100c6302433184bb1fd61df40c783791d1e006c58084230866062c1ec80bb038d006e112801a817732646de401b8136008c05d816f0976063c74783790d8204c40318c090cc61ef47f595c12496118481e858b095a138c02e83d9027206ac1028abd15622ad400d8aba840b008c04d8c090cc6018c02e8feb03561ef4ae08205142a2e2c5ab8b7b0a5e08ba102c05d00c6372c10c8b551706284c59980ab11bd02ee011809b0976063c74783790d8204c40318c090cc63facae082ef044a200c9258205038e02ec5808433031502ee011809b0d82063c1128803050604c417784bb1d1e0de40318c090cc63fac3be821f157a2aa45598a89086601fc05d4225a07e026a10fc023013612ec0c78e8f06f21b0409880631812198c7f595c11006492c1418205038e04e410f8b471716132c5798b7b03d2315c7fa421f85de018c10c84331b962a7459982158cb203b20e3c09b00461b049258425100619749d0873d00260c4c230418f8136008c3608131003e018c604866309763fac0c7816f048e361c7088ecb207e017434a804908c2403c091858b042a191432e808d038e3aac60d89c7017216a42e094e31d06075c6e58b54817719b484186010175063e04d903f031d071e011809b1812198c7f58369038d063e04d80230d8204c460486632b82200c9258205031e118418883f50425081621280e9040a40f40b383132842142210ccb4f15d255445a2420d98fa309a0e9c0230a7a13e420d8ca50a12012c0e98f1a838f0774570413ba46601240b3831a825b091c00a40ed83ae01fc266914d0f5102ee8228aba8137008c096852d0046071c05d840d025a055c04d811b026e07f43bf815b004603b409d846309b2164406492c90bb61944086412d8176036404d811b03aa056c011806301ba04b4079877d041a08fc3e98141250e35cc0e584330226032409b8d471a65083601181c7017610340fe877d025a02ec06c809b023607540ab80ed0276170c26c8591030104b605d8023025a08342be8136841b02ec06e812d047e10cc01187d300c6036404d811b03aa056c3e6820d022634cc33a80c8841b08fc3e680230a561df405d80d90136046c0ea81410d8213a4745894901920f5430b86010cd606ca0e5c02305420e6c10f412d804604b40e3c3bf03f904b605d840d0efa037403180d90136046c0ea815702aa0de409b87c7025a136415f81fd0d8204ec2a284330b2206046de8333219a1144115860512aa27a4463891d017a20420c0c1c7026d04b605d840d050e03b63be86c1044902ee04d8023004a1df43608259044a02ec2968463259203b409c876d106204b42678b3c82732b8456c8ac715522b24aa88ad6825b026c012825900461df43608225017614b423180ed25923a3c09d837905e620c450e8afb158a294c1818b1317062cf407ec7a91b9627344e38441087e2fa45de8859075628f45ee40ed95722bbc5b88b07025a2de205dc0250efa1b04112813b04b2026c07680f3284e04e416c80bb096a050412f8cb7030203f2096d55116dd03b6096822700c6009412c80230efa1b041128d4701363a3c09d837901da050429584e91d1601742a1828312920eec1ea818b0c2e191433587a91392271c3d0894b0bbe341c77381e9258e0c9c0b98b3483172c2c5568dcb161103b60c5812d00c6009412c877d0d8208946a3809b1d1e04ec1bc81811b7a0ccc50e8ac5169e2e2c5898545086603b48668451139218144aa895f11be247447b8b3d1dce21c4280825f07a20d44517418b906204b6031802504b21df4360822501363a3c09d837915722b545a18b71160e10cc6e58b6f0cba3a2c6de8b79066603b44b189c911be2cc431f8365069239345a940ed886631dc3d08a6708ae1144773812c8137072c011877d0276096404d813702b6083408180ed0a5a118c20680c92592069c086865106f903b60e5877d0276026c106810308720d7c06c86c1044a13640eb815704b204dc6a3806301ba03cc2a282190cba36f40c583330c4e103433790cd1aba3eac16182c10c0a255448e9039022e03b401042198136055c0e5877d027603742a28063041a040c21c80d90d82089426c81d704b204dc6a380c90c0206cc380866b1ad9083601181cb0efa1b04112809b09b203640ab815b02aa096409b80671a8e04ec208840d0b22083423180c900124b24086879b019e05c410c899f0dca05542c882190472180411d84411d4508ee300859102aa08643d0899f1a1a0a72106c09b02ae072c3be813b082210342c880d90d82089426c81d704b204dc11a81c78192002430081c28137072c04d81c7041a089e0ee8dcc841b072c04d81c708ca0964011877d0d82089409d876d1d560834296846310622d7c5c58ac521222e0c21c8dca841b3aac3b681cb0136071c23280230efa1b04112813b00ba083432e8dbd03160ccc4188b5f158a2c4c8488b4f044e151463f8659154e096c59e420d838e09643be86c1044a04ec0c087d303f711243b241c788ca0964011877d0d82089409d8ab916a6))))) (q (q (q (ReplayFast.packedGroup 6 0x193425e82e7829259aa126c4450f02197c3b24221833a407a035c6b500d503de126824905020882062c7e3088e03dc173829f23a2095c1d886f101890b9e07b94de85cb03dc97242c9839a0b3422184d724e635d401f82d705ce0b22037c1d109ae16dc2e9832100de0fcc1b542e393ae041a170c7e3075d0b2695a82c8816b34840b7805523a200d427680b51b8109e6165816f00aa091c6fb415384ee09e47c8875f1ffd006e00d815284c3006c130405f8036017a0bfc01b02fd056600d815883eb006c0fa41198036046205ec01b017902ae00d80aa814b006c05241b3803606ca001c00306a504f600d813c838b006c0e242df8006161a16dc01b078d0b660018582812b006c04a408b8006022a034c00300d1051600d814485a7006c19342bb80360cf215cc0031b090ade0018e9e856b000ca4842b380360ca2095c00302550ac600d91568553006c18a42a780060c22151c00305bd0a8600d8ef2853b000c268429180064dfa147c01b08750a1e001948084eb006c72f42738006125a136c01b1ec909ae001849484c7000c249425f8006121a12dc00309050966001847e849f000c23b424b80360b8a11dc00308a508de001843c846b000c13a423380064c62116c003049507fe00181fe8407006c101422b80064d22113c0032739089600193b083ef000c0fb41f3800607ca111c01b242906c600181b08337000c0cd421f8036353210cc01b1a65085e00d90388427006c792420f80362392102c01b11c507f600d88bc83cb006c4a541df8006286a0e9c01b0a3d072e00d851c8393006c29241c780062e220e1c01b102106ae0018af88223000c08841a380062c9a0d0c00315bd067e0018aa4831f000c5a6418b80062e3a0c4c003170105060018b768273000c5cb413180062cea094c00316b9048600182a8823b006c344410980361a1a083c01b0fe503d60018ac281d7000c58840818ac6135c04085ad0bea45ec07a40c58b7e0f22017c00303ae00ba04dc5430021023e39c842527a9020626b810880d749fc39a8737083e01aa03ec01b00062e244e489c7129651d4017c1d5005d01ee32f811c804b05b4012406d848e05bc2778ecb033208cc024406b839e0122032c1d703aa136488c811a80c7075c3844061803634aa01dc29b0aba02041184033850604ea018c54303c900b600d8431242a0184866402b8b5a111c25240278b5a0312012c29f0241008e198819e803700ac001c0030036008c012852d044203ac0fe40258efa000c03880d902aa1d343a5802301ba009412482cd039a08fc3e9852b2b82072c16b8d730252150c0ab84d9234a001409b8a790d9628dc0134025800601c400d811300620934110840d004a00b4011825f191100c600180232b824a1c0d081ee804b000c038801b02261034012802d906a055a012c00300e2103411080dd01b2033c03f815b0472006c0aa874f0e9a1d2c011825f18123fac25d82ef0cc6001409b8d6309b200b40128543042e08c44aa828b176e28dc2d18106805b000c038815b021a005c33180d900fe08e40aa874f0e9a1d2c39f828314d608c447985511ede268c14e808f020d00960118c090ec6000c110824d04be006c4018bb902da175c0c5970c8037000c012801b0442008c11a8222804b000c12481410399006e0018023046e088a001c0230136302433187bd09763facae085d505e6006c0368577005a00cc71e924b004a044c01880eb0d422ee40aa815b01b204dc20684d9021a033c2568103020205b46b18017087216740d1803b025e000c37289a1134606244f681308007167411c81d7049e1814031881113d627a44788189133e3cc44c697230126000c0bf406385860b042b088872d561892019c09b003600b42bb802318121d8c3be87468037026c81f802301363024331801b004a037421980d9097613640eb8feb026e056c08980630f7a00cc1bc811b1a66032403e807b1772019412f84e30bad019603d8bb90202008c04d8c090fee5704012840d09761364019811b057e198c06e843303ae3fac6b1813702aa044c03187bd0206074c2ce85d7021a070c40884ad007618144f589e913de23c447e89071242267c0328f3103be01aa03dc09b004605bc0128feb026e018c0ad811318121ef425d84d903ae198c06e84330066046c69980c92b82103415f8d630ec6200c141807b0272138c6b7858b10d6204209cc2bf00c6040c2ce8ec5102101f600d802501b200cc089809b004604bc03e8bb902da068a019c023013612ec01284d903ae3facae0840d1ac604dc09c816f048e068c925803304260ab40c741a38046026c60487f72e19063e011809b09761364ae0840d1fd604dc0aa8c090cc61ef4401924b050601ec1dd801f1b0e040c2ce81c30c0a20444f4890704d60c8c13641398046026c6048663004a037421984bb09b2075cae0840d1fd604dc08980630f7a01f45dc8101027203240c086010b46238c4d0838e8273008c04d8025022601f45dc816d18121fdcb8687630272175c074818b83160c74863821b0936190a0c5c2d3041e493c00984aa8273009406e80cf00fe056c11c80230136302433184bb09b2075c7f595c1081a358c3de825f020607e42ce864b18ba02e4098c811188e263203ec0dd019e01fc0ad82390046026c6048663086612ec26c81d71fd6) (ReplayFast.packedGroup 6 0x231c0498640818f003c0ff800d02722b8458981491392031c1818b4f167a237c56240e9801e04e45708b1302922724006865d03fe07cc013806d167a2a9c04fc5031589003e17a800d03fe003c0cd406d888e138c036400f8baa07cc17980d3001e209c0ef812901d6071c19f818f052209ac0748131013e067c07a807f03ae140c32c89c9138e273c66c87a1051e02e4680810b07da011a04fc827001e04a406980eb067e063c074813104d60a440eb81c703be17540f980f511be27244e38c770f420a3c7518bbd017221c47738a83026a150c2af833901e2115c0d580791d8e149c42c809f02ee26c209aca4b1aba0ce40b940f1848e05bc0cc816a81d3197421384f5191a0bec02440c78ac6111432e901f11aa16cc895400f904e03ac1408227001d03164e480e8801f0a040d5802702621974007818f018a031c074c8df01e9031e0138131088e16b42ea8717139a271c4698c5d177a3b1c293808d005612ac78c84e306921b2c91c80f5033e070c0928659002e05dc1f18a3e818b111c01384ad05de01b6b288e0b0055003e2d687810ac6407c26b8fff0bf205b4043400d833601b406280dd0192103406c800f0cbe07fc0f98231026e0024300815b01e2040c218800d021a0d5425888750ca216244ca826d0b1623ac0ea848b023602346fd8ee923a203a419884250be9003606e815b01e2040c2188231026e1804033811106de109c3358303019e07e400e807f001a22a447d8963131e04ac08d8135072a0d24242858b018e297a09ac65f068247446fd40c7860607e431a8187018e054419882f6825707543a9400d8862180463b899f220a3f946b5810903b20f14192800c81e308c4033813701ba16b422382210406043417780cf0ca201fc00b80f11152263c0618ee5011a099408d40f18c02197c4cf8109073a0cc407840c5801e01b40ff81f3018a2b840cd8139169e2e0c2ea823117161804562864f02562d7c7a284b30f5227244e689c7139e31dc8828be9017234040ec928b183e067459e94230b5604d44b2419d9e8a2d7c09c8b4f0baa0dbc1818aa712a201fc7f2855b018200342d58da88257193c1188b8b143a04e45a785d50e2e08841018b3d05de2a9c010807f002e27244e689cf11a62fa4680928b075618440618127147e26c4445834f14520a5488240c585ea066c062882703110316007823100da07cc06282110256209c098819d18760082095c06d001e07fc1188211018a07cc1b7830303f2209c0cf8129052203d411981c700fe193c300812b0f5227244e68c7703ca2fa411281d919e60f1400642318d6a09ec91982e4818b003c03681ff0b5a111c1108211018a080c1778827038e067c07a8131251a005c32789cd139e2fa46808a5f1bf20582108c827031d031635a80c4801f01b40ff81f3001e2e0c5708b13169e103409c81491392008459e8221023b2d7c259809ba27a1ea2010c64d09921ea2007c06d03fe0a4c26c819b001e03740818431022203640a4896303e6026c08684b101920d54245808d2846162c47d88a9051a075c4078021019e03a463d85430bf20544308815a8043037408682b502de12c4088824717f601cc7a08031245a0842007c11101b213640a489e9051a075c06e80c90baa07cc23c800f026e019c00486010042070c10180cf00fe07a447988ed1346231c08e810905520972101c5ad02de138c17c4021888e16b4088828d03ae055416082bf0586046cb2280cf00fe07a433688f311da23c421a84371346231c4ee80210212041c1cf855d0c81003e06e84470b5a07cc06c84d9013604440a488fb051a075c007824b04620bb4067807f03d223b4463820301c60cea176c0c909c63be415ac573023508c635a84470b5a04340888149131e0a340eb80c905820afc161811b2c8a0bb4067854300fe08c40ad8757086a10dc328854b0041092e08880d9029223ec0eb80c9095a0bbc77c811b057e15ca04dc111051a075c06482210602040c09b806708621804125866d13ba01fc083809b019d0a4e03681ff05260c2434a85d503e6209c0ef81a10312063c0988129052203ac15a864d0f5227244e68c770f423a8c469837710e2180c4ab82890abe165c0954309852601b40ff819b03e6209c0d08189052203ac1358301038e1804a3a89c70f520c1632780f486070cc400843018cd6109c03582fb82ce16cc19885fa85270a4c0cd42f9866217e2149c29305eb209c0d042ed801e111c2d680f11fc212ac05689a6852707fc11082f3088e16b403685d503e6209c0ef8189031e04c4075864d09921ea44e489cd138e273c3d088d3177a3404438801f01ea3b9c7fa81ab1b0e067c308801702c2023409384ab02be0d244608f99067221f2110c5ad06622fca036c06d033506760c48131025208cc20c81c68103193c3268ab080db07fc2b184fb0102093403684d90222036420680c9021a040c0a48355126e263c0ad865114be04dc35a800f0442003c35a815b09f604342b184450f02033c1788f99066611d47c8819d0a7501b60ff824d0102158c27d85d50e2e07cc17681df027206840c48131025203ac15a864d097a1ea44e489cd138e1e844698bbd01ea007c7fa8ee7035601b40cf8017146634347cc837f0b4a0f04149841485db07fc126808109f607cc4138b8315c20ba659e8b5f1626)) (q (ReplayFast.packedGroup 6 0x1ea44e489cd138e31dc5f48ce519e60d24052856b0a860ccc00882248147009c094859d09f609ac0c784330312077c0f98233038e03d43278dcb0f52171c4e689c706b20d5c5f48c5d01721b9c09981c2804f00ac33580230146007400a802723a20c3cabc40a38046137c27d866b084e0e64386836105b201240e78024804f44bc0b793c50025003e0138111081a039401384d9022203640a4896311f6075c064840d001e00340ff8167015a043406081030b3a10e41aa81e1091e12b4178808d01450306088814911f6075c064840d01be027e2dc8167013d02b60b384d9022203640a488fb051a075c06484fb00560374081854f18f6033c008912f029605340ad86bd0236091c5fd831b023e0482013c027033501b602685b9015a4fa2013c00f03fe07cc0138b8302722b845898149139201b459e864d00424a343d48b4f154e12b425e8b5f23720412036cb8309f600ac08e8b4e804f009c17a402b82ce109c0744027801e07fc026800d03e600ac0eb8027104e06240c7806d0262030409485b90196067c27180a927d1032e79e802080db009c413818f086606240ef8167084e19ac074812904d61674036854301961ad430a80f50d96193c117820119b206ac039819f014e091c5fd406d83ae036c144828b02ce109c0748129031209ac13a818f03be0044036819f0ce601fc07a864f04021ea42a689c9138e21ec49080b9128228bc62083a881b7059c21380e904d604a4335818f0312077c077854301963d0463d86b500e6067c30a84f9225e03d4365814b045e036c12381aa81df059c21380e9025219ac0c780110bf6067c66f8333003a274c1ca402782ce175427d8827031204c40608129057216e401340e98b72137c2fe409f89ae009e69085f8801f003c088840d09b203940f981ff001a0364013810d022205244b188fb03ae0324206809f01ba03bc08180df81be056c00f86bd1b0e046a06fc0dd0222033c1778ce2813f07cc0ff800d01b2009c08681110292258c47d81d70192103404f81030b3a10e41aa81e1091e12b4178808d02de028e0ad801f01be091c35e811a813f07fc0f9800d01b2103469084d708861e04088828d03ae03247ff846d121e01cc1a283b503d2027c47988ed11e204dc002800913462774300947502121444083402782220a340eb80c9081a19ac27d80dd0a9e066c0358137000a00240c086010a2d003e00681f3004e150c00780a303420624075813103ae1934074818f08660084264821f1392180c63b87a108a2115419c85971dce03d2074c1ff1a42009a051c0a3001e009c0ff81f3104e2e0c5898b3d029227240108d21169d026e584864d15fd003e0138543001a07fc0f984270cd613ec007809b0342032c035819a819703ac0eb813902521674135818f031201b40e384f90c0200b204dc09b0147209c570409b801e07fc27d81f3104e2e0c5898b5f169e052425989c90135003e0ff84fb004e150c00681f301462e0c5708b13169e10cc0cd8139051a13ec5a7866b00d62e2c300866d28ea01fc4eb8aa7020e44bc350800f0025028e0ff80270a8600340f98827034203ac0cd84fb031e10cc0eb81890cd601ac0e38ff3131e0c1466c819f025a08aa013c00d03e6009c051807b018e2e0c1748138818f209c0c481290262030632684bd1d6a0782051c19b00f607fc013800d03e6028c5c18139143a2c4c8488b3d02920a3432688fb131e27243d4928d004212b45538b4f121e1dc402a87811ffe0ed40248afb00e6027c0d28ac517162f74300866d07560af41a340a385e6009c00681ff0baa07cc41381df031203ac09880a3031e10cc01084c91392271c4e78c770f422ef468081eb003e03d47fa81ab1b0e067c03f85cd002e091419c80cb02c1028e0c4813103ae077c3c0844309ae11b44878345076a027c11981c70146067c26a826101e9028e0c487710356554407a409f8d6a49fc34d40278336009c0ff84fb0cd600340f9806b002201b403dc2f515c101b60fc806d027201de5898aa719c62d3a036c1f900ba00ac0eb882703be0624094819f031e08cc0e3859d00fe1804111866d040a0a841ac828b051225c41338a208057209c075402783fe066c011c4df084e42042fa816d0026116c007c1cf03d900360ff800d001e0444206802700460392013c1ff06620034007840d00da033c0ff807b0056009c1ec402b8b66044406c84d9029223ec14681d70cba07cc01584d701ba01fc41681e9028623b4069828102ce231c2fd811b0b0a1094071915b079900ae2238d750056386408d406d801e07fc006807b004e19740368ec0804f0cc406880270b6610340888077105a050c0b382f680f7491c00640778606066a007c00d03fe003c04f807707b20cc407c85b30cbe197403d83cd0ec246348ad86b5031901de04f83d909ea586a011c24d0182008c32e923900ee05b405140c1813e19740b7830300ee0cc407c85b304a60f34aeb8d4280ef197491c80770147116c051873480ef15a414f819900ed027e32f865d0b5a111c464961b01f201ec1e585690dd61ad412b400f8336003c0748b5f02722b8458981491392424400681ff03e6034c5c580c7154e1304060809f167903065af81390292258c454828d143a109c0688b4f1e8a01fc66f8c7b007607a4060866d078a150c476860519fa) (q (ReplayFast.packedGroup 6 0xccc6ae895f11ee255a027ce8f00ba07cc02780610222055406c84d901ba040c08d8137051a0afc2a7859d1d86279a030c05d03e61a5441381df034203ac0988129031e03d40d581c70156237a027ce8f00ba07cc213912f09f200442c58543009e04440aa80d909b2037408d8067026e0a340a482bf020e279c4f4816313ae084c0e188c7123a02f2027ce8f00ba07cc41381df034203ac094826b031e03d411381ab038e04641c0802d11f6258c4f486050a4e36240fa8ff6809b19746cd401d8336007401383d9001d00760ff800f004e013c92382d50cba0074026875f0436366c89d924d208e5252026c2d5009a46348e88754803b07fc007804f004e012c0fc800d01a60b7c0308101003a019609c807715c100760fc81fb1eb200740328110803b00740fc805d03e6209c0ef81a10252063c0e380f5033e167408c89631e463934049834922a2023a04fc06509b1023e0fc805d03e6077c0d080eb0252063c0e380f5033e08940eb954712aa07f4144891d0c0a0f445174061801a07fc00780270096013c923804d084e034c1dc81f908b600d41a0918d07b63d642a1806100ca209c5708b5f169e2a9c848820c80cb03640678ce301b901860d08129031e067c0eb820c809f3844923404b801e009c19f40338066209c0d081d50355011609c82270067209c094819f2d3a06aa013c19b001e1974464800d03fe07cc0098025009600ac013804501ba033c177811101b2153c671807f09b2291c919895901a627747c08005025e00cc083404583fe00340078013004a009c015804502722b845a78b3d0a9e10cc5538cd90cb22b12013c04f004d011617a80250b7200ac0b3804b002619744648045246602a406983b91f0204bc09d829f23a21094b2a806108b61232030c8270262063c07a819f0866196466c4045804a00ac00981f3104e03ac098818f008a013c0cf821501e9013e2dc865d09c63e54392863a808b00940158013104e04c40c780eb03ae009c0cf893d0189009e2dc802b02ce012c32e88c909c609f42fc87610175009632e88c9220d004e32e809f1ac1003e0cd804f0192103406c81550222003c12a800d03fe07cc00981030b3a10e401280dd0a9e002408683550962508c7d58963066a24840e5839d02b619441be8137014a1ad43f1812524fe1a5a004c11101ba153c20681030b3a03640f9866b0012033c0fc807f1ad601144aa806b123a085c0718026801319ac21380d903e600448978009059e051c01394890e6a423c13b4027859e4b92004d12f002213e43358427020610e4206859d019201ac2848137000a002409183ff08b6423c1c881150666009c4f492f70385009e08880dd0a9e31dc612839708b2078c0834025801a013c0098103087210342ce80c9001e07fc2ea871709f604341aa8027019e0bc40f0896312ce248466988d317d2009409282cf02b6194400b837d016a04dc1ef83890391009627d810d081a0324081802705e2033c21c815b0ca215bc1be811b026e0b2c4d28024804f13ec047401383fe013c064840d01b20444007800d03e6009c08680a301ba019406782ef00fe291c4aa895f123a22c402286b50fc6521c056801302ce0b3c0ad8017018602340a780e3241a0e748c740458222291c4aa8bb7086603240aa8137000a0024300806103fa042414c829b008902b6012927f021d019603280ad072e04dc35a87e3290e08a416780a8815b263c47d8027021a019488c811b02b605ec5ee86511dca0a94156813701521ad4a438228814707fc0078d2109ae110c07f809f0f023ffc48780492466073cb078152809f066c007800d03fe175438b81f3009e2e0c50e8ae101462d7c21c80ad024a2b1432780bf167a0d5425e87a9139a271c3048cd311a62fa405c8afb1882259404680b51dd22a9a05fc4390272109c33584fb169e153c259936519b21ea41998aa7138e15ac89780b9017d02b65af8439143a04e45c180ad167a193425e87a9139227344e38c7719a6234c5f480b918822594677808d0b3e03045a7854f04022544039816f17f62b14123860915f503065c18b5f167a0d542ea8717011e2a9c56280b594aa005c0bc81ad0c6502b65af8439027213ec5a7854f015a2a9c89e8cd8815b04e427d8b4f0a9e19ac2138b5f225e14241ff8ac50ad6193c19993648147013c57081391706003c00681ff004e2cf432680a3059e027c0548b4f154e153cb7240a3809e2e0c0ff800d001e009c59e864d15c204e40f980ad169e153c219802119b2272455387a1223205bc1148afb278a075414181e6809f0bd400681f30146013c063408f84f2007c05a404f81460bcc007800d03fe17540f9804f024a0b3c04f80a9104e067c0ef8189026203d40c7928d0c9a10cc4e78cd90b9a34042a88335011e1842054c5b902ce138c05494730bf2053c212811505b1013e05182f3001e00340ff85d503e6209c0ef818902621934056818f0866008426489c9139a273c63b8be91a0207ac027819f0b9a0cd407a8611002e0584093808f82be032c14a88c2809f4464114822b009e009693f80492466073c012845b011d02b669084792372135c07f8781121e59240249233039e583c0128086814707fc0078255001a07cc213866b09f6209c0ef8189031e009c094826b0b3a028c35a806b0c2a049407a86cb0c9e) (ReplayFast.packedGroup 6 0xfa00dc00f00020774066823f03e6006c01180250056063c0e38189026210cc300807d0041009600094a3004900ae000823f019a0774b83800f1b3e006c2db8bc700660114011802b000620245e481f3009605244e487a901022ccc5a288df1575012e58486010095008e6cf875f047e109c011918d185a05b416c402b9b3e16dc5e380330ec612b417784a300560d6a022cb47153e1334022404b95fe2c0404d821e808b2c2cba48b468037003c0018001101207746cf8bc9019a08fc0f98e8b0036063c0e38141031210cc262802c8037000406681dd2e0e003c00980031012367c5e48763047e07cc12f8045107a2d0c5778ab90866006c2568dca808b20f45b7401b8292263c47d8601107a2ae48cd864f041232043184013907a2dc2007c003000220240ee8d9f17925c1c066823f05fe004c0078157022204dc00284d90a920a3400d803f83e6044408389d713be268c26c811b02aa032430084f10576020c220843f10b228f2007c013001e05040008d9f05fe04c426780cd038e000c0d5970701d6077c40481dd179208fc0f980f5007e010e7458188807f196407e40138002367c17f85b70026135c234836b0df2243c2bc845b250100ce2708228801f00046cf82ff001e006e32e88c90bda0144a778048801f00046cf82ff000620240ee8bc92e0e03340f9800f02e220f412f80d705cd003e17f825f029223ec4c789c9001e1ea4040825a801f10b420b95fb0c0220f41318b31233642e41048349011a2462001c2f300020774066823f03e607c402980030036017400781110206018c09b800509b203740a4828d0a9e258c4c18c7b020e033c4ee89d720ce00744ac8205123a162c07981571aba18040e98e831c960acc1b8886f0bc5003e0008e8b000208fc001801b00ba033402981dd03e6003c0c480eb04d6071c0eb802c801f08fc02e80cd00a6003c00e81f90066075c01c8ce3168a2d1c6e58ab280732a745448dcb153d00ce5848b01151e2ab4013c54f01210076833824702de26e4442401b8006000416b80cd00a6077411f8a790b320c640ed806104be006c0eb8189031e071c0cf81410c02017a00dc1db04be20f481040038002033402982f303ba08fc404871703e6000c013801b02220554064810300c604dc00284d90872180414681fd13ae23b408385490aa6055c429801d13e6056c51280ce803707cc00081dd0006009c0668053047e006c0c480eb0252071c0eb84390c0201f401984fb003a03d40988503033d00ce11f81290872062406681c708ca00b66e580f4804f3a2c000401b83e600040ee8003019a014c0f8823f10121c5c00d85d509f6007417880270f52020454e8b330a062aea013c2f1139227344e3814917d202e45848aff16162a3c581809b155a1064b91860108724a2c021401d85ae13bc02a81af2e55006e0f9800103ba000c007c05308ca002e00387a9107a4b6c12d40079392052497d400385ae014c11f8d9f0b320bfc00580030d42001c088815709b215246c8400d9f46041a003c2d71b3e166417f800b0006116c08086a114ea29e40668053047e001c0ef8141031203ac0cf81c702624a3430089c900fa1e84490899f09e2035402881a501ea3b9c00d400b807e135c036400785ae29e46cf859905fe014c41e825b04be2a6c598814913924a32001cd9f05fe0b5c02980028003066c07b819b003a0034013804b00ba003c0008139081a2b845af8b4f15f612cc2a78007036e2a9c4a88b3d013209bc66c895f091622c41ba8160800f000409c8ae1001a009c025805d003a2bec0ea8b4f081a2d7c259803b0a9e28740228255001e197430c81ff03e6034c5628b8b000e162c8978b3d11be272400c86ab0015001e562813903aa1034259803b0a9e2874003896313923a0c72588df013a0d2459e84270ad60ccc6ae8955123a0cac0e540078a9e075449081e5009e0062000c01d0096009c0068001000e044406c80cf01ba040ca89811a800f07e40198827101e04a40c7819f03560b744b187a1054500060228255003a0034013804b00ba003c30c81ff03e6034c003811102aa036406e81030236019c0ad813703aa167400084b10076006447d896313d226345418fd1038206e416281c28033153c612800b0532041a000c11103aa040c2ce854f02aa02dc1798717021a44bc00088d111f6258c4f480190c0a00b40e1820703ea1b8c0e0402d8c0a040c2ce8111055a0b1c162802d07ba0e8c28481cb028e247c4f08fb7020d00b60e0816911150066088854f02aa08144b889dd04ce041c14d8299110621fc474899b10f2196c00c81a88003153c0ea8c77184a24840f2810704ce072c14d829902e600041e8400780ba197430c81f3104e077c0d0812904d6063c0d580f5038e07542ce80070262196446f821f139227344e386050f4224845de80b904ce362401c8a8305fa05cc42c89b1037205dc1628e3f032606ea003c59d03aa0dbc21384f90022150c01683810c0a0b6c0038963126639341968349022e15ac4b883331e8d013e33d81ca808b00740258027001a0114027819a808b07e4030804500c9018604f8110808b07e474788270089013e0ff800f01a600740068027009619740f9804f027210345708b5f169e2b14589828d0966153c0a489631392237c59e8427225e162c72583490ad6)))) (q (q (ReplayFast.packedGroup 6 0x1426c80cf0a9218041468a79020e073408189dd08720812001c00100060364003800301b2000434f800b0006040c064840d01b204440ff85d5049200041bc821d0e2e07cc0b783f11d960024086801f001e037400a8c25029213641658ee902ba0c6c0538011050601240028031020d005621884b10ca20d5449b8963131e3ed454185a7101618cc0bc8185147d0046000821d06f205bc76582cb1dd20c6c053829f009249fc170400f82de13bc02a920b01c100260008379043a07fc00580030206032406c8111049207cc27d801101ba150c218800909b20a340078137000a1804009d47505c5003e335912f1dfe01aa004c1ff09f6000c005824900120c0a001c00300f5002e00081ff001e036434f80d900020de410e800b000d003e0ff800106f208741208041001700546444007819e08e40ad40039d5600060008e8b000601c4000823f039a0b340298007001616dc16481d10632003a005c00300e207cc00081dd02220334166805309b20a34002874f047e055c2a489e3020d001e16681cd24e60b340e68a7903ed000e0008e8b0016044400182ab0002033409b81dd00c608fc0f980c90c02001c081843903fa1022003c001019a002c09b811100060aac00281dd00c608fc0fb85b7006e001c01f94c50a9e009406e4007800208fc001800b000e07dc01b85b703a2004c007c01b00c1001e000800b0222000c1558143019a001409b81dd00c608fc003803724e6136408d803f02920abc2a788fb1a2a5a5406e400b80023a2c0078001000e0774066823f03e6002c09481c7005e062421c8601003204c427d826b0059002e000823f019a0774001800f0042008c02e81f3107e09cc1218ae50142002c55740238042003c001800103ba033411f805300ba07cc41f82730486028457e8aaf03ae372a010c007000200dc010800709f6003c0008003019a08fc0f98e8f107e09cc1218b19162a180400c4021800e13ec007800100060774066823f03e6014c41f827304862c6457e8b15010218040eb82b0801f0004745800103ba000c00781a32e0e03ac142802f019a071c11f81f303121804010818f08660c1a010c001000e5c1c2db800309f6135c0378469298a0daa007c0011d16000400397070b6e000c0ee823f001e008ca62802500420bbc2138669037a03a409f8182804b00042db84fb09ae02c2011c0012e0e16dc0ee823f03a2004c00d8021907e2c5c57e8ce31521006e25682ef1aea06f2009c00109f601ba007c001000e5c1c00185b724e6138ca62883f07f2060cb3a8e49009212a40b289f706d5001e0fb8003800207740f98003001e001c081811b00263a2c11f8439019a04dc03180c91fe623ec00d80cf0256056a00dc0c9019a04dc11f802104a20432009c103022208fc1af80130de64dec3c284d9069205244b18e4b01e603440d34013847e04440ab8549020610e40668005026e018c08d80c90c023fcc0d9820512c619ac4b889dd2686022c0e28107019e0e840718283051a0a6412f813d2cbe5b3a003c00f000600040ee81f3000e004c09481ab008608fc21c802f019a071c3008ff311f60064098802101ea04ac0cf40198c9a0ac2009c0011d16001c007800300020774066823f03e6006c009801916aa2d145788a9d0a9e0754106401983f2017400c8601004600940ea8dcb0072083c559807f190e153c525402595d22a340138aaa80472bac0058ab480332d1c54f80271579004e11f805d019a004c50986b116f62d545a28af1157612cc2a781d50076008c59988df0cb2272410f814905a61aac00c402382de109c27c801123ea423c367831c802708fc02e801300421a5404087a9139227344e389cf1fe62fa405c81d903aa280c5758ae915ce015c555402182de109c27c8011225e47d484785bb110a53c4a1b4013819a2d1c50a817d16ae2bcc55e80130c9e44bc3d4858b110a06941b6401b800e1754007800300020774066823f0e2e07cc27d801300360bc40108a1316aa2bc45998a9d1576075404c85030cb2005c15889c7139e18145de80b91a0206d401480c3176a1b42010c2f10c0202043d489c9139a271c66988d317d202e40108439183e3fcc78181d50b3e2a345738aab06aa02d2010cb2d15d62a5c55a817b0a8d006e003800109de47c446a8055035e56c40b7878129e20c74b70803480272dec50a8b5715e62cd4ab48abd097a18243d44007801e000c00081dd019a08fc0f98465000e017400981ab038e075401680428027003c232800103ba08fc00986f326f61e141a4823b00b6097c02c8e4a8027000411f80cd03ba003c00980070006096c02e846503e620f45778ab9001707546e54007801e1194000823f03e6001c09484390016062406882b7026203d44758659139e1ea2005c00103ba000c0d581d5047e003c0948439019a071c0f9802c800f003c232800103ba07cc005937b01a2001c3d4883d15721964598400b800208fc066800f0026000c005825b03e61804040883d16a62bbc59884390129002e007800b04b607cc000823f019a0774007801300061804232883d0476098c02d8a9b03aa02640a2400b868619ac232800103ba07cc2798fd908b6485c042876308de423c08a827f0015003e001800103ba033411f88091b3e5c1c5e4800f0036044409b800509b20374146854f1d16) (ReplayFast.packedGroup 5 0x9643b1808903e616dc5d7860701da00540cf40198002006c0c581df00160224002800912461f7c12c81d70bd608dc11f85d500e20bcc0f980d10262003c3298129056212f430287a9139227344e389cf0f4224844cf88d30172340407a8ee70032067c00b97231a1a011c03a885d10b205fc43f8197081e3e0c4d8401b80160224002800912461f7c000825903ae17ac11b875f047e01c40f9883b02920a3450b89631392006c5ac8439003a2d24105854f19c61ea467c8aa10c8a01e401088c7123a07f43028dab15ea362431b8269003d00860f9895513ae35744d58106803f01e421c814912c60a340eb8bb7118e07f430281730c6e1aac0ca83eb07461a2a00ec00b1076000400d8b59000a002449187df04b202240a489c903e6034459b84bd0c0e1ea200dc00b000a002449187df000209640448149139220ec3b185b7175e003c59b8b4911be2afa00cc0d1047e04a421c89230fbe03ac2f581c703be05bc27780110a8600642c581d303960e8451d40198bfa46641f98e20802b05bc271830a8023407c8568884801f248c3b185b709ae141425189b500922eeca74400b800208b2004c00103e6001400481df034206240c58647045a00bc11f800b025210e475580f5001e06ac10c81c70a1a1f6c00887a904d61a6438288852df213040cf401182f601c44e489c7016607945de86d70c420822007c00901ea06847558001045a08fc0058129087200bc0c481f3054e36ac11b819f0982372a005c005000208b400481a1005e062c0c4864700e207cc2db82eb046e180400583790356003c3d484ad01ea0864986817b085e0a5a007c5b7047e068400081f3139a01f45f48433050e063c1a49178801700240c48001000a08b400382590b6e06840c5864703e60b5c9398823033e08f4076818f09ae11a4200800b06d500260028071000208b441d829d049e00245508abf0c9e003c4e489c702922ef412c8053000e2bd40958b58801f0004550823d03e64a343d48b372d6a136c005c50f06c615e40434009800220ec116823f049e0a74002807103e600245ac84391d562afc6d58af503aa002c07d8270801705ec000829d0c9e20ec5ac822d00e207cc47d898f1392344c3d4847d28a203ec5c240098002093c14e883b045a001403884e324e616dc175800706f22bd4747823704b2052447d8abf0c9e05ec6899691015d001e16887df0305001600081b08007525c34980d8800300040018379043a0132001c001000607740ba8005000607740008379003a0fc47558692800b000400181dd02ea00041bc8003019a014c0ee823f03e60fc475582390222018c0648157026e)) (q (ReplayFast.packedGroup 4 0x1cc23a861f0031004e00b81e9018630a447988f7012e057c4d183ef117e00f44434011801600240008007000a044406c89230fbe136414685eb0a7e07cc006800b047e00240008007000a034400781030872043408880d912461f7c26c814912c624dc46888a9051a1d8c3af85eb026e1754089815505e607cc2a185550022033c1788015111a056c32b8017002601cc23a83331e2e1c840c8401985ae42b403440138cda30a430284dc800f002c11f800901b2044400081f300261d3c0e682cd05ae001407d8007228249cc29f84d9019e0a3400c80dd0a9e01fc5d3810680331d8c2db88230002135c251840106d61c3c1b181bf2af5004e00480c9001608fc000811301b207cc0028013020610e400d80530236075400c81370432056a00dc00b047e002406480050026040c21c80d9022207cc26c8019026e1804b0b4019801603ec0024013847e0004004811301b204440f9800705d6136429f813702920a34300898f00320374219854f0025006600c86450c9212bc08640198b6e0bac26b8469290604da00ac103019e0bc4b91400980160224755800b000a002449187df011217ac11f800103e608dc12c801b03be062c00c818f002a04a413580f50caa03b43d4819f02b236ac0734015803600640c7800b000a002449187df0002) (q (ReplayFast.packedGroup 2 0x248c29f87df09b20a3400780dd0a9e0032007c009022203640058007000a248c3ef84d9051a17ac000853f03e60034004800b000e001449187df09b208fc00080d1001e040c0f980d902220a3400881ef1b56033c178815b0e9604340a488a90ec61d7c2f58063026e14fc2ea811302aa0bcc2a185550026) (ReplayFast.packedGroup 1 0x411a8009000a0de4005815b1b56000a002c00901b2044400081f3001608fc00380050bd6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307655 : (runProg 6 (evenMask 217) (s2307655,get4 s2307655 0) p2307655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h64 h81 h82 h114 h123
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2307655 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3207 u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1341,(R Z3907 u90 90),Z1341,Z1341⟩,(R u71 Z2003 71),(R u57 Z2499 57)⟩,⟨⟨Z440,Z3376,Z440,Z440⟩,⟨(R (R Z1480 u85 85) u89 89),Z4011,(R (R Z1480 u85 85) u89 89),(R (R Z1480 u85 85) u89 89)⟩,Z2185,Z2712⟩,⟨⟨Z633,Z3578,Z633,Z633⟩,⟨Z1608,Z4079,Z1608,Z1608⟩,Z2271,Z2845⟩,⟨⟨(R Z924 u17 17),Z3758,(R Z924 u17 17),(R Z924 u17 17)⟩,⟨Z1825,Z4156,Z1825,Z1825⟩,Z2374,(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3261 u128 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1377,Z3940,Z1377,Z1377⟩,Z2048,Z2603⟩,⟨⟨Z495,Z3425,Z495,Z495⟩,⟨Z1511,Z4028,Z1511,Z1511⟩,Z2214,Z2753⟩,⟨⟨(R u70 Z679 70),Z3629,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1639 u128 128),Z4097,(R Z1639 u128 128),(R Z1639 u128 128)⟩,Z2300,(R u64 Z2879 64)⟩,⟨⟨(R u6 Z1077 6),Z3805,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1860,Z2396,(R u64 Z3064 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u64 Z3278 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1393,Z3975,Z1393,Z1393⟩,(R u57 Z2083 57),(R (R Z2645 u83 83) u123 123)⟩,⟨⟨Z550,Z3470,Z550,Z550⟩,⟨Z1549,(R Z4045 u84 84),Z1549,Z1549⟩,Z2233,(R u114 Z2790 114)⟩,⟨⟨(R u71 Z721 71),Z3661,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u114 Z1731 114),Z4114,(R u114 Z1731 114),(R u114 Z1731 114)⟩,Z2328,(R u57 Z2915 57)⟩,⟨⟨(R u71 Z1156 71),Z3847,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),Z2420,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3323,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1440,Z3993,Z1440,Z1440⟩,Z2147,(R u114 Z2676 114)⟩,⟨⟨Z579,Z3524,Z579,Z579⟩,⟨Z1573,(R Z4062 u90 90),Z1573,Z1573⟩,Z2255,Z2820⟩,⟨⟨Z769,Z3716,Z769,Z769⟩,⟨Z1777,Z4132,Z1777,Z1777⟩,Z2355,(R u121 Z2933 121)⟩,⟨⟨(R Z1237 u17 17),Z3878,(R Z1237 u17 17),(R Z1237 u17 17)⟩,(R u7 Z1965 7),(R u64 Z2455 64),(R u121 Z3148 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3211,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1346,Z3915,Z1346,Z1346⟩,Z2016,(R u114 Z2578 114)⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z3384,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,⟨Z1486,(R Z4015 u84 84),Z1486,Z1486⟩,Z2193,Z2722⟩,⟨⟨(R u6 Z650 6),Z3593,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1618,Z4084,Z1618,Z1618⟩,Z2276,Z2850⟩,⟨⟨(R Z972 u18 18),Z3763,(R Z972 u18 18),(R Z972 u18 18)⟩,⟨Z1831,Z4160,Z1831,Z1831⟩,Z2381,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u64 Z3266 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1381,Z3949,Z1381,Z1381⟩,Z2059,Z2614⟩,⟨⟨Z507,Z3433,Z507,Z507⟩,⟨(R (R Z1532 u86 86) u90 90),(R (R Z4032 u84 84) u90 90),(R (R Z1532 u86 86) u90 90),(R (R Z1532 u86 86) u90 90)⟩,(R Z2221 u123 123),Z2761⟩,⟨⟨(R u7 Z694 7),Z3637,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u1 Z1650 1),Z4101,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2304,Z2891⟩,⟨⟨(R u7 Z1116 7),Z3817,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1875 u5 5),Z2404,Z3076⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u64 Z3282 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1408,(R Z3981 u84 84),Z1408,Z1408⟩,(R (R Z2112 u73 73) u97 97),Z2653⟩,⟨⟨Z554,Z3500,Z554,Z554⟩,⟨Z1558,(R Z4049 u90 90),Z1558,Z1558⟩,Z2237,(R Z2803 u86 86)⟩,⟨⟨(R u71 Z729 71),Z3680,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1746,Z4119,Z1746,Z1746⟩,Z2332,(R u57 Z2919 57)⟩,⟨⟨Z1176,Z3859,Z1176,Z1176⟩,(R u70 Z1938 70),Z2425,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3328,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1448,Z3997,Z1448,Z1448⟩,Z2155,(R u114 Z2684 114)⟩,⟨⟨Z593,Z3550,Z593,Z593⟩,⟨Z1579,Z4066,Z1579,Z1579⟩,Z2259,Z2831⟩,⟨⟨Z777,Z3722,Z777,Z777⟩,⟨(R (R Z1794 u67 67) u97 97),Z4137,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩,Z2359,(R u57 Z2947 57)⟩,⟨⟨Z1292,Z3882,Z1292,Z1292⟩,(R u7 Z1976 7),Z2465,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3237,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1369 u83 83) u89 89),Z3923,(R (R Z1369 u83 83) u89 89),(R (R Z1369 u83 83) u89 89)⟩,Z2028,(R u114 (R u82 Z2582 82) 114)⟩,⟨⟨Z477,Z3390,Z477,Z477⟩,⟨Z1491,Z4019,Z1491,Z1491⟩,Z2197,Z2726⟩,⟨⟨(R u70 Z664 70),Z3599,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1625,Z4088,Z1625,Z1625⟩,Z2281,Z2856⟩,⟨⟨(R Z977 u18 18),Z3787,(R Z977 u18 18),(R Z977 u18 18)⟩,⟨Z1846,Z4164,Z1846,Z1846⟩,Z2385,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u64 Z3270 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1385,Z3957,Z1385,Z1385⟩,(R u57 Z2067 57),Z2618⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3439,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,⟨Z1537,(R Z4036 u84 84),Z1537,Z1537⟩,Z2225,(R Z2776 u50 50)⟩,⟨⟨(R u7 Z701 7),Z3647,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1661,Z4105,Z1661,Z1661⟩,Z2313,Z2901⟩,⟨⟨(R u7 Z1124 7),Z3828,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1886,Z2411,(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R u64 Z3288 64),(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R (R Z1425 u84 84) u90 90),Z3985,(R (R Z1425 u84 84) u90 90),(R (R Z1425 u84 84) u90 90)⟩,Z2138,Z2657⟩,⟨⟨Z564,Z3509,Z564,Z564⟩,⟨Z1564,(R Z4053 u90 90),Z1564,Z1564⟩,Z2241,Z2809⟩,⟨⟨Z739,Z3689,Z739,Z739⟩,⟨Z1751,Z4123,Z1751,Z1751⟩,Z2336,(R u57 Z2923 57)⟩,⟨⟨(R (R Z1210 u84 84) u86 86),Z3864,(R (R Z1210 u84 84) u86 86),(R (R Z1210 u84 84) u86 86)⟩,(R u70 Z1946 70),Z2433,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z391,Z3337,Z391,Z391⟩,⟨Z1453,Z4003,Z1453,Z1453⟩,Z2166,(R Z2698 u84 84)⟩,⟨⟨(R Z602 u5 5),Z3566,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1586,Z4071,Z1586,Z1586⟩,Z2263,Z2836⟩,⟨⟨Z786,Z3737,Z786,Z786⟩,⟨Z1800,Z4142,Z1800,Z1800⟩,Z2363,(R u57 Z2953 57)⟩,⟨⟨Z1322,Z3887,Z1322,Z1322⟩,(R u71 Z1988 71),Z2474,(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨⟨Z163,Z3257,Z163,Z163⟩,⟨(R (R Z1373 u83 83) u123 123),Z3933,(R (R Z1373 u83 83) u123 123),(R (R Z1373 u83 83) u123 123)⟩,Z2040,Z2594⟩,⟨⟨Z484,Z3412,Z484,Z484⟩,⟨Z1499,Z4023,Z1499,Z1499⟩,Z2203,(R (R Z2748 u85 85) u113 113)⟩,⟨⟨(R u70 Z673 70),Z3615,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1635 u128 128),Z4092,(R Z1635 u128 128),(R Z1635 u128 128)⟩,Z2291,Z2866⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z3795,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1850,Z2389,Z3052⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u64 Z3274 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1389,Z3967,Z1389,Z1389⟩,(R u57 Z2076 57),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z533,Z3446,Z533,Z533⟩,⟨Z1541,(R Z4040 u84 84),Z1541,Z1541⟩,Z2229,Z2782⟩,⟨⟨Z709,Z3654,Z709,Z709⟩,⟨Z1704,Z4110,Z1704,Z1704⟩,Z2324,(R Z2909 u128 128)⟩,⟨⟨(R u7 Z1130 7),Z3837,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1904 u69 69) u97 97),Z2415,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3319,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1431,Z3989,Z1431,Z1431⟩,Z2142,Z2667⟩,⟨⟨Z575,Z3515,Z575,Z575⟩,⟨Z1569,(R Z4058 u90 90),Z1569,Z1569⟩,Z2251,Z2813⟩,⟨⟨Z752,Z3710,Z752,Z752⟩,⟨Z1763,Z4128,Z1763,Z1763⟩,Z2342,(R u57 Z2927 57)⟩,⟨⟨(R u57 Z1226 57),Z3874,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1951 70),(R u64 Z2441 64),(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z431,Z3353,Z431,Z431⟩,⟨(R (R Z1476 u85 85) u89 89),Z4007,(R (R Z1476 u85 85) u89 89),(R (R Z1476 u85 85) u89 89)⟩,Z2170,Z2704⟩,⟨⟨Z622,Z3572,Z622,Z622⟩,⟨(R u64 Z1597 64),Z4075,(R u64 Z1597 64),(R u64 Z1597 64)⟩,Z2267,Z2840⟩,⟨⟨Z905,Z3746,Z905,Z905⟩,⟨Z1821,Z4146,Z1821,Z1821⟩,Z2368,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z1332,Z3899,Z1332,Z1332⟩,(R u71 Z1997 71),(R Z2484 u128 128),Z3194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3208 u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1342,Z3909,Z1342,Z1342⟩,(R u71 Z2004 71),(R u57 Z2502 57)⟩,⟨⟨Z442,Z3378,Z442,Z442⟩,⟨Z1481,Z4012,Z1481,Z1481⟩,Z2188,Z2713⟩,⟨⟨(R u6 Z635 6),Z3579,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1614,Z4080,Z1614,Z1614⟩,Z2272,Z2846⟩,⟨⟨Z958,Z3759,Z958,Z958⟩,⟨Z1826,Z4157,Z1826,Z1826⟩,Z2377,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3262 u123 123) u128 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1378,Z3943,Z1378,Z1378⟩,Z2049,Z2604⟩,⟨⟨Z496,Z3427,Z496,Z496⟩,⟨Z1517,Z4029,Z1517,Z1517⟩,(R Z2217 u123 123),Z2755⟩,⟨⟨Z682,Z3632,Z682,Z682⟩,⟨(R u1 Z1644 1),Z4098,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2301,Z2882⟩,⟨⟨(R Z1079 u18 18),Z3806,(R Z1079 u18 18),(R Z1079 u18 18)⟩,Z1866,Z2398,(R u64 Z3069 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u64 Z3279 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1394,Z3977,Z1394,Z1394⟩,(R u121 Z2093 121),(R (R (R Z2646 u83 83) u113 113) u123 123)⟩,⟨⟨Z551,Z3471,Z551,Z551⟩,⟨Z1550,(R Z4046 u84 84),Z1550,Z1550⟩,Z2234,(R u114 Z2791 114)⟩,⟨⟨(R u71 Z723 71),Z3665,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u114 Z1733 114),Z4115,(R u114 Z1733 114),(R u114 Z1733 114)⟩,Z2329,(R u57 Z2916 57)⟩,⟨⟨Z1163,Z3854,Z1163,Z1163⟩,(R u6 Z1920 6),Z2421,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3324,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1442,Z3994,Z1442,Z1442⟩,Z2148,Z2678⟩,⟨⟨Z580,Z3530,Z580,Z580⟩,⟨Z1575,Z4063,Z1575,Z1575⟩,Z2256,Z2821⟩,⟨⟨Z771,Z3718,Z771,Z771⟩,⟨Z1778,Z4134,Z1778,Z1778⟩,Z2356,(R u121 Z2940 121)⟩,⟨⟨Z1275,Z3879,Z1275,Z1275⟩,(R u7 Z1967 7),Z2457,(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u64 Z3219 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1347,Z3917,Z1347,Z1347⟩,Z2017,(R u114 Z2579 114)⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3385,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,⟨Z1487,(R Z4016 u90 90),Z1487,Z1487⟩,Z2194,Z2723⟩,⟨⟨(R u6 Z651 6),Z3595,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1619,Z4085,Z1619,Z1619⟩,Z2278,Z2853⟩,⟨⟨(R Z973 u18 18),Z3774,(R Z973 u18 18),(R Z973 u18 18)⟩,⟨Z1833,Z4161,Z1833,Z1833⟩,Z2382,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u64 Z3267 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1382,Z3951,Z1382,Z1382⟩,Z2060,Z2615⟩,⟨⟨Z510,Z3434,Z510,Z510⟩,⟨(R (R Z1533 u86 86) u90 90),(R Z4033 u84 84),(R (R Z1533 u86 86) u90 90),(R (R Z1533 u86 86) u90 90)⟩,(R Z2222 u123 123),Z2762⟩,⟨⟨(R u7 Z695 7),Z3641,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u1 Z1653 1),Z4102,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2305,Z2892⟩,⟨⟨(R u7 Z1118 7),Z3823,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1877 u5 5),Z2406,Z3092⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u64 Z3283 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1411,(R Z3982 u84 84),Z1411,Z1411⟩,Z2117,Z2654⟩,⟨⟨Z556,Z3501,Z556,Z556⟩,⟨Z1561,(R Z4050 u90 90),Z1561,Z1561⟩,Z2238,Z2806⟩,⟨⟨(R u71 Z730 71),Z3683,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1747,Z4120,Z1747,Z1747⟩,Z2333,(R u57 Z2920 57)⟩,⟨⟨Z1181,Z3861,Z1181,Z1181⟩,(R u70 Z1940 70),Z2427,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3331,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1450,Z3998,Z1450,Z1450⟩,Z2158,(R u114 Z2685 114)⟩,⟨⟨Z596,Z3560,Z596,Z596⟩,⟨Z1581,Z4067,Z1581,Z1581⟩,Z2260,Z2833⟩,⟨⟨Z778,Z3724,Z778,Z778⟩,⟨(R (R Z1795 u67 67) u97 97),Z4138,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩,Z2360,(R u57 Z2949 57)⟩,⟨⟨(R Z1293 u18 18),Z3883,(R Z1293 u18 18),(R Z1293 u18 18)⟩,(R u7 Z1977 7),Z2466,(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3251,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1370 u83 83) u89 89) u123 123),Z3927,(R (R (R Z1370 u83 83) u89 89) u123 123),(R (R (R Z1370 u83 83) u89 89) u123 123)⟩,Z2034,(R u114 (R u82 Z2583 82) 114)⟩,⟨⟨Z478,Z3401,Z478,Z478⟩,⟨Z1492,Z4020,Z1492,Z1492⟩,Z2198,Z2728⟩,⟨⟨(R u70 Z667 70),Z3609,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1627,Z4089,Z1627,Z1627⟩,Z2283,Z2857⟩,⟨⟨Z1008,Z3789,Z1008,Z1008⟩,⟨Z1847,Z4165,Z1847,Z1847⟩,Z2386,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u64 Z3271 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1386,Z3959,Z1386,Z1386⟩,(R u57 Z2070 57),Z2619⟩,⟨⟨(R Z525 u67 67),Z3441,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1538,(R Z4037 u84 84),Z1538,Z1538⟩,Z2226,(R Z2779 u50 50)⟩,⟨⟨(R u7 Z703 7),Z3651,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1693,Z4107,Z1693,Z1693⟩,Z2315,Z2904⟩,⟨⟨(R u7 Z1126 7),Z3830,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1892,Z2412,(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨⟨Z315,(R u64 Z3289 64),Z315,Z315⟩,⟨(R (R Z1427 u84 84) u90 90),Z3986,(R (R Z1427 u84 84) u90 90),(R (R Z1427 u84 84) u90 90)⟩,Z2139,Z2664⟩,⟨⟨Z565,Z3510,Z565,Z565⟩,⟨Z1565,(R Z4054 u90 90),Z1565,Z1565⟩,Z2242,Z2810⟩,⟨⟨Z745,Z3696,Z745,Z745⟩,⟨Z1752,Z4124,Z1752,Z1752⟩,Z2337,(R u57 Z2924 57)⟩,⟨⟨(R (R Z1212 u84 84) u86 86),Z3866,(R (R Z1212 u84 84) u86 86),(R (R Z1212 u84 84) u86 86)⟩,(R u70 Z1947 70),Z2434,(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z421,Z3339,Z421,Z421⟩,⟨Z1454,Z4004,Z1454,Z1454⟩,Z2167,Z2700⟩,⟨⟨Z609,Z3568,Z609,Z609⟩,⟨Z1587,Z4072,Z1587,Z1587⟩,Z2264,Z2837⟩,⟨⟨Z787,Z3739,Z787,Z787⟩,⟨Z1803,Z4143,Z1803,Z1803⟩,Z2365,(R u57 Z2956 57)⟩,⟨⟨Z1325,Z3888,Z1325,Z1325⟩,(R u71 Z1991 71),Z2476,Z3183⟩⟩⟩,⟨⟨⟨⟨Z164,(R (R Z3258 u123 123) u128 128),Z164,Z164⟩,⟨(R (R (R Z1374 u83 83) u89 89) u123 123),Z3935,(R (R (R Z1374 u83 83) u89 89) u123 123),(R (R (R Z1374 u83 83) u89 89) u123 123)⟩,Z2042,Z2597⟩,⟨⟨Z486,Z3417,Z486,Z486⟩,⟨Z1500,Z4024,Z1500,Z1500⟩,Z2205,(R (R Z2749 u85 85) u113 113)⟩,⟨⟨(R u70 Z674 70),Z3619,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1636 u128 128),Z4093,(R Z1636 u128 128),(R Z1636 u128 128)⟩,Z2294,(R u64 Z2870 64)⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z3799,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z1851,Z2393,(R u64 Z3057 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u64 Z3275 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1390,Z3969,Z1390,Z1390⟩,(R u57 Z2078 57),(R (R (R Z2642 u83 83) u113 113) u123 123)⟩,⟨⟨Z534,Z3462,Z534,Z534⟩,⟨Z1545,(R Z4042 u84 84),Z1545,Z1545⟩,Z2230,(R u114 Z2784 114)⟩,⟨⟨(R u71 Z714 71),Z3656,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1716 u50 50),Z4111,(R Z1716 u50 50),(R Z1716 u50 50)⟩,Z2325,(R Z2910 u128 128)⟩,⟨⟨Z1132,Z3839,Z1132,Z1132⟩,Z1905,Z2416,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3320,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1433,Z3990,Z1433,Z1433⟩,Z2143,(R Z2668 u50 50)⟩,⟨⟨Z576,Z3519,Z576,Z576⟩,⟨Z1570,(R Z4059 u90 90),Z1570,Z1570⟩,Z2252,Z2817⟩,⟨⟨Z758,Z3712,Z758,Z758⟩,⟨Z1768,Z4129,Z1768,Z1768⟩,Z2346,(R u57 Z2928 57)⟩,⟨⟨(R u57 Z1229 57),Z3875,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1952,(R u64 Z2445 64),(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z433,Z3372,Z433,Z433⟩,⟨(R Z1477 u89 89),Z4008,(R Z1477 u89 89),(R Z1477 u89 89)⟩,Z2177,Z2706⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3574,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,⟨Z1601,Z4076,Z1601,Z1601⟩,Z2268,Z2841⟩,⟨⟨Z907,Z3749,Z907,Z907⟩,⟨Z1822,Z4153,Z1822,Z1822⟩,Z2369,(R u121 Z2975 121)⟩,⟨⟨Z1334,Z3900,Z1334,Z1334⟩,(R u71 Z1999 71),(R Z2485 u128 128),Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3209,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1344,Z3911,Z1344,Z1344⟩,Z2005,(R u57 Z2505 57)⟩,⟨⟨Z460,Z3380,Z460,Z460⟩,⟨Z1482,Z4013,Z1482,Z1482⟩,Z2191,Z2719⟩,⟨⟨(R u6 Z638 6),Z3589,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1615,Z4081,Z1615,Z1615⟩,Z2273,Z2847⟩,⟨⟨Z959,Z3760,Z959,Z959⟩,⟨Z1827,Z4158,Z1827,Z1827⟩,Z2379,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3263 u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1379,(R Z3945 u84 84),Z1379,Z1379⟩,Z2051,Z2607⟩,⟨⟨Z500,Z3428,Z500,Z500⟩,⟨Z1523,Z4030,Z1523,Z1523⟩,(R Z2219 u123 123),Z2756⟩,⟨⟨Z686,Z3633,Z686,Z686⟩,⟨(R u1 Z1647 1),Z4099,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2302,Z2888⟩,⟨⟨Z1110,Z3813,Z1110,Z1110⟩,Z1869,Z2399,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u64 Z3280 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1395,Z3979,Z1395,Z1395⟩,(R u121 Z2096 121),Z2647⟩,⟨⟨Z552,Z3472,Z552,Z552⟩,⟨Z1552,(R Z4047 u84 84),Z1552,Z1552⟩,Z2235,Z2793⟩,⟨⟨(R u71 Z726 71),Z3666,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u114 Z1736 114),Z4117,(R u114 Z1736 114),(R u114 Z1736 114)⟩,Z2330,(R u57 Z2917 57)⟩,⟨⟨Z1168,Z3856,Z1168,Z1168⟩,(R u6 Z1923 6),Z2422,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3326,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1444,Z3995,Z1444,Z1444⟩,Z2150,Z2679⟩,⟨⟨Z587,Z3540,Z587,Z587⟩,⟨Z1576,Z4064,Z1576,Z1576⟩,Z2257,Z2823⟩,⟨⟨Z772,Z3719,Z772,Z772⟩,⟨Z1780,Z4135,Z1780,Z1780⟩,Z2357,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123)⟩,⟨⟨(R Z1290 u18 18),Z3880,(R Z1290 u18 18),(R Z1290 u18 18)⟩,(R u7 Z1971 7),Z2462,(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u64 Z3220 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1348,Z3919,Z1348,Z1348⟩,Z2019,(R u114 (R u82 Z2580 82) 114)⟩,⟨⟨Z474,Z3386,Z474,Z474⟩,⟨Z1488,Z4017,Z1488,Z1488⟩,Z2195,Z2724⟩,⟨⟨(R u6 Z653 6),Z3596,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1621,Z4086,Z1621,Z1621⟩,Z2279,Z2854⟩,⟨⟨(R Z975 u18 18),Z3784,(R Z975 u18 18),(R Z975 u18 18)⟩,⟨Z1836,Z4162,Z1836,Z1836⟩,Z2383,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u64 Z3268 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1383,Z3953,Z1383,Z1383⟩,Z2061,Z2616⟩,⟨⟨Z519,Z3436,Z519,Z519⟩,⟨Z1534,(R Z4034 u84 84),Z1534,Z1534⟩,Z2223,Z2767⟩,⟨⟨(R u7 Z697 7),Z3642,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u1 Z1656 1),Z4103,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2307,Z2895⟩,⟨⟨(R u7 Z1120 7),Z3824,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1880,Z2409,Z3094⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u64 Z3284 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1420,(R Z3983 u90 90),Z1420,Z1420⟩,Z2130,Z2655⟩,⟨⟨Z559,Z3503,Z559,Z559⟩,⟨Z1562,(R Z4051 u90 90),Z1562,Z1562⟩,Z2239,Z2807⟩,⟨⟨(R u71 Z732 71),Z3686,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1748,Z4121,Z1748,Z1748⟩,Z2334,(R u57 Z2921 57)⟩,⟨⟨Z1187,Z3862,Z1187,Z1187⟩,(R u70 Z1941 70),Z2430,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3333,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1451,Z3999,Z1451,Z1451⟩,Z2164,(R u114 Z2687 114)⟩,⟨⟨Z599,Z3563,Z599,Z599⟩,⟨Z1584,Z4068,Z1584,Z1584⟩,Z2261,Z2834⟩,⟨⟨Z781,Z3733,Z781,Z781⟩,⟨(R (R Z1798 u67 67) u97 97),Z4139,(R (R Z1798 u67 67) u97 97),(R (R Z1798 u67 67) u97 97)⟩,Z2361,(R u57 Z2950 57)⟩,⟨⟨(R Z1294 u18 18),Z3884,(R Z1294 u18 18),(R Z1294 u18 18)⟩,(R u7 Z1978 7),Z2468,(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3252,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z3929,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2035,(R u114 (R u82 Z2586 82) 114)⟩,⟨⟨Z480,Z3403,Z480,Z480⟩,⟨Z1493,Z4021,Z1493,Z1493⟩,Z2200,Z2729⟩,⟨⟨(R u70 Z668 70),Z3610,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1630,Z4090,Z1630,Z1630⟩,Z2285,Z2858⟩,⟨⟨Z1013,Z3791,Z1013,Z1013⟩,⟨Z1848,Z4166,Z1848,Z1848⟩,Z2387,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R u64 Z3272 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,⟨Z1387,Z3961,Z1387,Z1387⟩,(R u57 Z2072 57),Z2620⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3443,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,⟨Z1539,(R Z4038 u84 84),Z1539,Z1539⟩,Z2227,(R u114 Z2780 114)⟩,⟨⟨(R u7 Z704 7),Z3652,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1695,Z4108,Z1695,Z1695⟩,Z2320,(R Z2906 u128 128)⟩,⟨⟨(R u7 Z1127 7),Z3833,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1900 u69 69) u97 97),Z2413,(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3317,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1428,Z3987,Z1428,Z1428⟩,Z2140,Z2665⟩,⟨⟨Z567,Z3512,Z567,Z567⟩,⟨Z1566,(R Z4055 u90 90),Z1566,Z1566⟩,Z2243,Z2811⟩,⟨⟨Z746,Z3707,Z746,Z746⟩,⟨Z1754,Z4126,Z1754,Z1754⟩,Z2339,(R u57 Z2925 57)⟩,⟨⟨(R u57 Z1220 57),Z3868,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1949 70),Z2435,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z424,Z3341,Z424,Z424⟩,⟨Z1457,Z4005,Z1457,Z1457⟩,Z2168,Z2701⟩,⟨⟨Z610,Z3569,Z610,Z610⟩,⟨(R u64 Z1591 64),Z4073,(R u64 Z1591 64),(R u64 Z1591 64)⟩,Z2265,Z2838⟩,⟨⟨Z789,Z3741,Z789,Z789⟩,⟨Z1809,Z4144,Z1809,Z1809⟩,Z2366,(R Z2972 u50 50)⟩,⟨⟨Z1328,Z3890,Z1328,Z1328⟩,(R u71 Z1993 71),(R Z2482 u128 128),Z3192⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R (R Z3259 u123 123) u128 128),(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨Z1375,Z3937,Z1375,Z1375⟩,Z2043,Z2598⟩,⟨⟨Z490,Z3422,Z490,Z490⟩,⟨Z1505,Z4026,Z1505,Z1505⟩,Z2209,(R (R Z2751 u85 85) u113 113)⟩,⟨⟨(R u70 Z676 70),Z3620,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1637 u128 128),Z4094,(R Z1637 u128 128),(R Z1637 u128 128)⟩,Z2297,(R u64 Z2873 64)⟩,⟨⟨(R u6 Z1065 6),Z3801,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1852,Z2394,(R u64 Z3058 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u64 Z3276 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1391,Z3971,Z1391,Z1391⟩,(R u57 Z2080 57),(R (R Z2643 u83 83) u113 113)⟩,⟨⟨Z537,Z3463,Z537,Z537⟩,⟨Z1546,(R Z4043 u84 84),Z1546,Z1546⟩,Z2231,(R u114 Z2785 114)⟩,⟨⟨(R u71 Z717 71),Z3658,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1718 u50 50),Z4112,(R Z1718 u50 50),(R Z1718 u50 50)⟩,Z2326,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z1144 71),Z3840,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1912 6),Z2418,Z3105⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3321,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1434,Z3991,Z1434,Z1434⟩,Z2144,(R u114 Z2674 114)⟩,⟨⟨Z577,Z3521,Z577,Z577⟩,⟨Z1571,(R Z4060 u90 90),Z1571,Z1571⟩,Z2253,Z2818⟩,⟨⟨Z760,Z3713,Z760,Z760⟩,⟨Z1769,Z4130,Z1769,Z1769⟩,Z2348,(R u57 Z2929 57)⟩,⟨⟨(R u57 Z1232 57),Z3876,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1958,(R u64 Z2449 64),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z434,Z3373,Z434,Z434⟩,⟨(R Z1478 u85 85),Z4009,(R Z1478 u85 85),(R Z1478 u85 85)⟩,Z2179,Z2707⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3575,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨(R u64 Z1603 64),Z4077,(R u64 Z1603 64),(R u64 Z1603 64)⟩,Z2269,Z2843⟩,⟨⟨Z916,Z3756,Z916,Z916⟩,⟨Z1823,Z4154,Z1823,Z1823⟩,Z2371,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z1336,Z3903,Z1336,Z1336⟩,(R u71 Z2000 71),(R Z2486 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R Z3210 u128 128),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1345,Z3913,Z1345,Z1345⟩,Z2011,(R (R Z2511 u17 17) u50 50)⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3382,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,⟨Z1485,Z4014,Z1485,Z1485⟩,Z2192,Z2721⟩,⟨⟨(R u6 Z642 6),Z3591,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1616,Z4082,Z1616,Z1616⟩,Z2275,Z2849⟩,⟨⟨Z961,Z3762,Z961,Z961⟩,⟨Z1830,Z4159,Z1830,Z1830⟩,Z2380,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u64 Z3265 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1380,(R Z3947 u90 90),Z1380,Z1380⟩,Z2054,Z2610⟩,⟨⟨Z506,Z3432,Z506,Z506⟩,⟨(R (R Z1528 u86 86) u90 90),Z4031,(R (R Z1528 u86 86) u90 90),(R (R Z1528 u86 86) u90 90)⟩,(R Z2220 u123 123),Z2757⟩,⟨⟨(R u7 Z691 7),Z3635,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u1 Z1649 1),Z4100,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2303,Z2889⟩,⟨⟨(R u7 Z1113 7),Z3816,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1874 u5 5),Z2401,(R u64 Z3071 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u64 Z3281 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1407,Z3980,Z1407,Z1407⟩,(R u121 Z2102 121),Z2652⟩,⟨⟨Z553,Z3498,Z553,Z553⟩,⟨Z1553,(R Z4048 u90 90),Z1553,Z1553⟩,Z2236,(R u114 Z2796 114)⟩,⟨⟨(R u71 Z727 71),Z3668,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1741 u66 66) u97 97),Z4118,(R (R Z1741 u66 66) u97 97),(R (R Z1741 u66 66) u97 97)⟩,Z2331,(R u57 Z2918 57)⟩,⟨⟨Z1170,Z3858,Z1170,Z1170⟩,(R u70 Z1935 70),Z2424,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3327,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1445,Z3996,Z1445,Z1445⟩,Z2154,Z2681⟩,⟨⟨Z590,Z3545,Z590,Z590⟩,⟨Z1578,Z4065,Z1578,Z1578⟩,Z2258,Z2824⟩,⟨⟨Z775,Z3721,Z775,Z775⟩,⟨Z1789,Z4136,Z1789,Z1789⟩,Z2358,Z2946⟩,⟨⟨(R Z1291 u18 18),Z3881,(R Z1291 u18 18),(R Z1291 u18 18)⟩,(R u7 Z1973 7),Z2463,Z3155⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 Z3221 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1354,Z3921,Z1354,Z1354⟩,Z2023,(R u114 Z2581 114)⟩,⟨⟨Z475,Z3388,Z475,Z475⟩,⟨Z1490,Z4018,Z1490,Z1490⟩,Z2196,Z2725⟩,⟨⟨(R u70 Z661 70),Z3598,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1624,Z4087,Z1624,Z1624⟩,Z2280,Z2855⟩,⟨⟨Z976,Z3786,Z976,Z976⟩,⟨Z1837,Z4163,Z1837,Z1837⟩,Z2384,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 Z3269 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1384,Z3955,Z1384,Z1384⟩,Z2064,Z2617⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3437,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,⟨Z1535,(R Z4035 u84 84),Z1535,Z1535⟩,Z2224,Z2768⟩,⟨⟨(R u7 Z700 7),Z3645,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u1 Z1659 1),Z4104,(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2309,Z2897⟩,⟨⟨(R u7 Z1122 7),Z3827,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1881,Z2410,Z3098⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u64 Z3286 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1422 u84 84) u90 90),(R Z3984 u90 90),(R (R Z1422 u84 84) u90 90),(R (R Z1422 u84 84) u90 90)⟩,Z2137,Z2656⟩,⟨⟨Z560,Z3508,Z560,Z560⟩,⟨Z1563,(R Z4052 u90 90),Z1563,Z1563⟩,Z2240,Z2808⟩,⟨⟨Z735,Z3688,Z735,Z735⟩,⟨Z1749,Z4122,Z1749,Z1749⟩,Z2335,(R u57 Z2922 57)⟩,⟨⟨Z1198,Z3863,Z1198,Z1198⟩,(R u70 Z1944 70),Z2432,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3335,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1452,Z4000,Z1452,Z1452⟩,Z2165,Z2690⟩,⟨⟨(R Z601 u5 5),Z3564,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1585,Z4069,Z1585,Z1585⟩,Z2262,Z2835⟩,⟨⟨Z784,Z3735,Z784,Z784⟩,⟨Z1799,Z4141,Z1799,Z1799⟩,Z2362,(R u57 Z2952 57)⟩,⟨⟨(R Z1295 u18 18),Z3885,(R Z1295 u18 18),(R Z1295 u18 18)⟩,Z1979,Z2470,(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3253,Z161,Z161⟩,⟨(R (R (R Z1372 u83 83) u89 89) u123 123),Z3931,(R (R (R Z1372 u83 83) u89 89) u123 123),(R (R (R Z1372 u83 83) u89 89) u123 123)⟩,Z2039,(R u114 (R Z2588 u113 113) 114)⟩,⟨⟨Z481,Z3408,Z481,Z481⟩,⟨Z1494,Z4022,Z1494,Z1494⟩,Z2201,(R Z2747 u113 113)⟩,⟨⟨(R u70 Z670 70),Z3613,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1634,Z4091,Z1634,Z1634⟩,Z2287,Z2859⟩,⟨⟨Z1019,Z3792,Z1019,Z1019⟩,⟨Z1849,Z4167,Z1849,Z1849⟩,Z2388,Z3024⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u64 Z3273 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1388,Z3963,Z1388,Z1388⟩,(R u57 Z2074 57),Z2626⟩,⟨⟨Z527,Z3445,Z527,Z527⟩,⟨Z1540,(R Z4039 u84 84),Z1540,Z1540⟩,Z2228,Z2781⟩,⟨⟨(R u7 Z706 7),Z3653,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1698,Z4109,Z1698,Z1698⟩,Z2323,(R Z2907 u128 128)⟩,⟨⟨(R u7 Z1129 7),Z3835,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1901 u69 69) u97 97),Z2414,(R Z3102 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3318,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1430,Z3988,Z1430,Z1430⟩,Z2141,Z2666⟩,⟨⟨Z574,Z3514,Z574,Z574⟩,⟨Z1567,(R Z4057 u90 90),Z1567,Z1567⟩,Z2250,Z2812⟩,⟨⟨Z751,Z3708,Z751,Z751⟩,⟨Z1760,Z4127,Z1760,Z1760⟩,Z2341,(R u57 Z2926 57)⟩,⟨⟨(R u57 Z1223 57),Z3873,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1950 70),(R u64 Z2438 64),(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z425,Z3351,Z425,Z425⟩,⟨(R (R Z1475 u85 85) u89 89),Z4006,(R (R Z1475 u85 85) u89 89),(R (R Z1475 u85 85) u89 89)⟩,Z2169,Z2703⟩,⟨⟨Z616,Z3570,Z616,Z616⟩,⟨Z1595,Z4074,Z1595,Z1595⟩,Z2266,Z2839⟩,⟨⟨Z903,Z3743,Z903,Z903⟩,⟨Z1820,Z4145,Z1820,Z1820⟩,Z2367,(R u121 Z2973 121)⟩,⟨⟨Z1330,Z3895,Z1330,Z1330⟩,(R u71 Z1994 71),Z2483,Z3193⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R (R Z3260 u123 123) u128 128),(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z1376,Z3939,Z1376,Z1376⟩,Z2045,Z2601⟩,⟨⟨Z493,Z3424,Z493,Z493⟩,⟨Z1510,Z4027,Z1510,Z1510⟩,Z2211,(R (R Z2752 u85 85) u113 113)⟩,⟨⟨(R u70 Z677 70),Z3627,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1638 u128 128),Z4096,(R Z1638 u128 128),(R Z1638 u128 128)⟩,Z2299,(R u64 Z2874 64)⟩,⟨⟨(R u6 Z1067 6),Z3803,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1855,Z2395,(R u64 Z3059 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u64 Z3277 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1392,Z3973,Z1392,Z1392⟩,(R u57 Z2081 57),(R (R (R Z2644 u83 83) u113 113) u123 123)⟩,⟨⟨Z548,Z3469,Z548,Z548⟩,⟨Z1547,(R Z4044 u84 84),Z1547,Z1547⟩,Z2232,Z2787⟩,⟨⟨(R u71 Z720 71),Z3660,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1730,Z4113,Z1730,Z1730⟩,Z2327,(R u57 Z2914 57)⟩,⟨⟨(R u71 Z1146 71),Z3841,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1915 6),Z2419,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3322,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1436,Z3992,Z1436,Z1436⟩,Z2145,(R u114 Z2675 114)⟩,⟨⟨Z578,Z3522,Z578,Z578⟩,⟨Z1572,(R Z4061 u90 90),Z1572,Z1572⟩,Z2254,Z2819⟩,⟨⟨Z763,Z3715,Z763,Z763⟩,⟨Z1772,Z4131,Z1772,Z1772⟩,Z2353,(R u121 Z2931 121)⟩,⟨⟨(R u57 Z1235 57),Z3877,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1962 7),(R u64 Z2451 64),(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z437,Z3375,Z437,Z437⟩,⟨(R (R Z1479 u85 85) u89 89),Z4010,(R (R Z1479 u85 85) u89 89),(R (R Z1479 u85 85) u89 89)⟩,Z2183,Z2710⟩,⟨⟨(R Z630 u69 69),Z3577,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u64 Z1607 64),Z4078,(R u64 Z1607 64),(R u64 Z1607 64)⟩,Z2270,Z2844⟩,⟨⟨(R Z919 u17 17),Z3757,(R Z919 u17 17),(R Z919 u17 17)⟩,⟨Z1824,Z4155,Z1824,Z1824⟩,Z2372,(R u121 Z2978 121)⟩,⟨⟨Z1339,(R Z3905 u84 84),Z1339,Z1339⟩,(R u71 Z2002 71),(R Z2487 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307655 ok2307655)
