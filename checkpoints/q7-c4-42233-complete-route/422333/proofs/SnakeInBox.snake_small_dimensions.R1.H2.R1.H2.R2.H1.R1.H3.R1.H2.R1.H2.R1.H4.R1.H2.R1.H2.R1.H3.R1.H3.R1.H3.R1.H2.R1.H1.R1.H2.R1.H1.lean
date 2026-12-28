import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s1538251 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8707709976289488486564) (lf 704517) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027432133) (lf 105565599039546) (lf 14027432133) (lf 14027432133)) (lf 136905372803241)) (node (node (lf 1417373) (lf 3424567) (lf 1417373) (lf 1417373)) (node (lf 93696104703966975552176150) (lf 12214255640) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120885321) (lf 704584) (lf 8120885321) (lf 8120885321)) (lf 62129856929895)) (node (node (lf 29139004497941) (lf 3457381) (lf 29139004497941) (lf 29139004497941)) (node (lf 136902151184567) (lf 100066832859176) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564941984) (lf 17047388244) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 679987)) (node (node (lf 1351717) (lf 3506547) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697948) (lf 12080300084) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 127558852591782) (lf 128657893703776) (lf 127558852591782) (lf 127558852591782)) (lf 2089147))) (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 8855301943827497287824) (lf 12080021511) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16040845519) (lf 128655343566906) (lf 16040845519) (lf 16040845519)) (lf 62129722712165)) (node (node (lf 9961593105864873607174) (lf 3391803) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1515577) (lf 14227767320) (lf 1515577) (lf 1515577)) (node (lf 6510157849) (lf 15435874376) (lf 6510157849) (lf 6510157849)) (lf 140203773452495)) (node (node (lf 50031738724379) (lf 3457383) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184553) (lf 11274993704) (lf 136902151184553) (lf 136902151184553)) (node (lf 7181492323) (lf 15435874390) (lf 7181492323) (lf 7181492323)) (lf 8389566517)) (node (node (lf 55528894308389) (lf 3219847) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551833775) (lf 128654940913716) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731273498665) (lf 136354743648356) (lf 57731273498665) (lf 57731273498665)) (lf 14020088509751603462204))) (node (node (node (lf 873787397950718084) (lf 3162411) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3959873587) (lf 1187864) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 12885606464) (lf 6107586627) (lf 6107586627)) (lf 68727060930661)) (node (node (lf 927837191354318982) (lf 3522881) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 35737953558569) (lf 15301640216) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 16912449608) (lf 1810525) (lf 1810525)) (lf 132507192107241)) (node (node (lf 2080595991) (lf 3375473) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026805) (lf 128654135607336) (lf 35738222026805) (lf 35738222026805)) (node (lf 107598678058756990325784612) (lf 16912449622) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 7986798647)) (node (node (lf 56628540203047) (lf 3441021) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 105565330604086) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 131957099724906) (lf 62129454227529) (lf 62129454227529)) (lf 141304358969569))) (node (node (node (lf 1368199) (lf 3506485) (lf 1368199) (lf 1368199)) (node (lf 103916265447573) (lf 704529) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167561) (lf 131954281152576) (lf 5839167561) (lf 5839167561)) (lf 68726792429613)) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542169) (lf 16643981336) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 126458065109076) (lf 1826911) (lf 1826911)) (lf 958515)) (node (node (lf 123708011454623) (lf 3359091) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311925) (lf 102266661453876) (lf 68723839311925) (lf 68723839311925)) (node (lf 108203214782563847118798886) (lf 128657491050586) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 2089213)) (node (node (lf 89464347826474012186542088) (lf 1089560) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 56629748359235) (lf 126456051843126) (lf 56629748359235) (lf 56629748359235)) (node (lf 136905372803303) (lf 138555109113976) (lf 136905372803303) (lf 136905372803303)) (lf 141303956119745)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 16040583343) (lf 1089622) (lf 16040583343) (lf 16040583343)) (node (lf 14832771277) (lf 12482838586) (lf 14832771277) (lf 14832771277)) (lf 1080992019110461608)) (node (node (lf 1679517) (lf 3473719) (lf 1679517) (lf 1679517)) (node (lf 104465954168998) (lf 12482723864) (lf 104465954168998) (lf 104465954168998)) (node (lf 5839069209) (lf 14630469704) (lf 5839069209) (lf 5839069209)) (lf 140203907735783)) (node (node (lf 47830433718291) (lf 3359079) (lf 47830433718291) (lf 47830433718291)) (node (lf 136901614297257) (lf 105564391079976) (lf 136901614297257) (lf 136901614297257)) (node (lf 1153045214564843680) (lf 14630469718) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 13651122103079349665842)) (node (node (lf 55528088969251) (lf 3539315) (lf 55528088969251) (lf 55528088969251)) (node (lf 1564735) (lf 119858847760436) (lf 1564735) (lf 1564735)) (node (lf 130857387475110) (lf 126459138850916) (lf 130857387475110) (lf 130857387475110)) (lf 2072701))) (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 1105992) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823360118928) (lf 138550948364346) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 68727060930667)) (node (node (lf 1433759) (lf 3440955) (lf 1433759) (lf 1433759)) (node (lf 35737953558581) (lf 704536) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120770585) (lf 15704342600) (lf 8120770585) (lf 8120770585)) (lf 140203773452463)) (node (node (lf 50031738707987) (lf 3539303) (lf 50031738707987) (lf 50031738707987)) (node (lf 864792845495992488) (lf 119858042454056) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 107598678076773038304280644) (lf 15704342614) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 7852564565)) (node (node (lf 55528894341157) (lf 3375485) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 131953475846196) (lf 1581121) (lf 1581121)) (node (lf 62129454243913) (lf 138553766936676) (lf 62129454243913) (lf 62129454243913)) (lf 17114718431))) (node (node (node (lf 303109) (lf 3375413) (lf 303109) (lf 303109)) (node (lf 1482805) (lf 11274616849) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 119859653066816) (lf 6107586579) (lf 6107586579)) (lf 68727060930637)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (node (lf 35737953558553) (lf 15435874328) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 2080840) (lf 68725718605909) (lf 68725718605909)) (lf 132507192074449)) (node (node (lf 10805829783) (lf 3408241) (lf 10805829783) (lf 10805829783)) (node (lf 68723839311931) (lf 131952670539816) (lf 68723839311931) (lf 68723839311931)) (node (lf 107598678076773038304034852) (lf 2080854) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 7986667575)) (node (node (lf 127005875314855) (lf 3473789) (lf 127005875314855) (lf 127005875314855)) (node (lf 55530236715075) (lf 12214403126) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129454227497) (lf 136355146301546) (lf 62129454227497) (lf 62129454227497)) (lf 141304358969537))) (node (node (node (lf 1630343) (lf 3522869) (lf 1630343) (lf 1630343)) (node (lf 1499191) (lf 1187926) (lf 1499191) (lf 1499191)) (node (lf 5839167513) (lf 138551351017536) (lf 5839167513) (lf 5839167513)) (lf 9298240007368016167116)) (node (node (lf 1812127763) (lf 3375461) (lf 1812127763) (lf 1812127763)) (node (lf 31339638497305) (lf 16912449560) (lf 31339638497305) (lf 31339638497305)) (node (lf 140202833862863) (lf 128657088397396) (lf 140202833862863) (lf 140202833862863)) (lf 974899)) (node (node (lf 864779649745649808) (lf 3391859) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 68723839311917) (lf 105565196386356) (lf 68723839311917) (lf 68723839311917)) (node (lf 108203214755541699262988326) (lf 131956025983066) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 2072763)) (node (node (lf 1400875) (lf 11274616837) (lf 1400875) (lf 1400875)) (node (lf 56630151028807) (lf 128655075131446) (lf 56630151028807) (lf 56630151028807)) (lf 136904835915945) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 62126769446957) (lf 1105944) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 12482953274) (lf 16040730831) (lf 16040730831)) (lf 13355938164705535475786)) (node (node (lf 1679533) (lf 3522871) (lf 1679533) (lf 1679533)) (node (lf 101167352037526) (lf 12885426200) (lf 101167352037526) (lf 101167352037526)) (node (lf 8120885273) (lf 15033172040) (lf 8120885273) (lf 8120885273)) (lf 140203907735759)) (node (node (lf 47832447000599) (lf 3408231) (lf 47832447000599) (lf 47832447000599)) (node (lf 136902151184565) (lf 11274879016) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913040483) (lf 15033172054) (lf 6913040483) (lf 6913040483)) (lf 8389566565)) (node (node (lf 55528894275619) (lf 3449251) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356244535) (lf 125356405981236) (lf 35738356244535) (lf 35738356244535)) (node (lf 1908841) (lf 128658162139236) (lf 1908841) (lf 1908841)) (lf 14020102025498824900668))) (node (node (node (lf 1597575) (lf 3490067) (lf 1597575) (lf 1597575)) (node (lf 3959857203) (lf 704519) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 12885491776) (lf 6107603027) (lf 6107603027)) (lf 68726792478821)) (node (node (lf 1695903) (lf 3522875) (lf 1695903) (lf 1695903)) (node (lf 31339772813353) (lf 14630469656) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398278219) (lf 16107044936) (lf 51133398278219) (lf 51133398278219)) (lf 8855513644349823500462)) (node (node (lf 2214830101) (lf 3391851) (lf 2214830101) (lf 2214830101)) (node (lf 11584834534455804051498) (lf 125355600674856) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 107598678076773038304280612) (lf 16107044950) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 7852564533)) (node (node (lf 56628540153895) (lf 3391869) (lf 56628540153895) (lf 56628540153895)) (node (lf 96718788228421268288241712) (lf 138550545711156) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129454243881) (lf 128658296356966) (lf 62129454243881) (lf 62129454243881)) (lf 1153061708313116862))) (node (node (node (lf 319495) (lf 3424565) (lf 319495) (lf 319495)) (node (lf 93091568025198314593337380) (lf 12080021521) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14765695172) (lf 126456722931776) (lf 14765695172) (lf 14765695172)) (lf 68727060930605)) (node (node (lf 1450129) (lf 3440987) (lf 1450129) (lf 1450129)) (node (lf 31339772715033) (lf 15704342552) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709890928845) (lf 14227783764) (lf 123709890928845) (lf 123709890928845)) (lf 132507192074417)) (node (node (lf 12819112095) (lf 3441009) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860085) (lf 138549740404776) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 125358956118106) (lf 1892455) (lf 1892455)) (lf 17181909224)) (node (node (lf 127005875364007) (lf 3539325) (lf 127005875364007) (lf 127005875364007)) (node (lf 55530505183301) (lf 12214517814) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139051561) (lf 138554169589866) (lf 57731139051561) (lf 57731139051561)) (lf 141303956250849))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 40134926082057) (lf 40134926082057)) (node (lf 93696104730989123407855654) (lf 11274616856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510272585) (lf 17047224384) (lf 6510272585) (lf 6510272585)) (lf 9298240007368016167084)) (node (node (lf 82814444134824463330082835) (lf 3391845) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953443865) (lf 2080792) (lf 35737953443865) (lf 35737953443865)) (node (lf 140202833862815) (lf 131955623329876) (lf 140202833862815) (lf 140202833862815)) (lf 811091)) (node (node (lf 11208532131) (lf 3424627) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810925) (lf 12080185396) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407277777063) (lf 138553095848026) (lf 131407277777063) (lf 131407277777063)) (lf 2089195)) (node (node (lf 10994736874783114616866) (lf 12080021509) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 56630687899719) (lf 131953610063926) (lf 56630687899719) (lf 56630687899719)) (lf 136905372803301) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 62126769446953) (lf 11274616839) (lf 62126769446953) (lf 62126769446953)) (node (lf 16040714439) (lf 126456320278586) (lf 16040714439) (lf 16040714439)) (lf 13355938164705535475754)) (node (node (lf 918828892453732484) (lf 3359035) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 104465886920854) (lf 589848) (lf 104465886920854) (lf 104465886920854)) (node (lf 5704851481) (lf 15301640264) (lf 5704851481) (lf 5704851481)) (lf 140203907735727)) (node (node (lf 86871553228934) (lf 3424615) (lf 86871553228934) (lf 86871553228934)) (node (lf 136901614280873) (lf 116559507521576) (lf 136901614280873) (lf 136901614280873)) (node (lf 7181475939) (lf 15301640278) (lf 7181475939) (lf 7181475939)) (lf 8389566549)) (node (node (lf 55528357437477) (lf 3187075) (lf 55528357437477) (lf 55528357437477)) (node (lf 140200686117039) (lf 126455917625396) (lf 140200686117039) (lf 140200686117039)) (node (lf 57731273498697) (lf 131956697071716) (lf 57731273498697) (lf 57731273498697)) (lf 14020102025498287898684))) (node (node (node (lf 1597587) (lf 3457321) (lf 1597587) (lf 1597587)) (node (lf 3557187603) (lf 1106006) (lf 3557187603) (lf 3557187603)) (node (lf 6107619411) (lf 116561118134336) (lf 6107619411) (lf 6107619411)) (lf 59930565189677)) (node (node (lf 1695919) (lf 3408193) (lf 1695919) (lf 1695919)) (node (lf 31339772813337) (lf 15033171992) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765570287955625000986) (lf 16643981384) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 111225898279995991999184944)) (node (node (lf 14832378013) (lf 3457387) (lf 14832378013) (lf 14832378013)) (node (lf 11584834534455804051482) (lf 126455112319016) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 107598382910851810972958756) (lf 16643981398) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 7986798679)) (node (node (lf 56628540137507) (lf 3416479) (lf 56628540137507) (lf 56628540137507)) (node (lf 96718788228421268288241696) (lf 102266795671606) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 57731273269289) (lf 138553901154406) (lf 57731273269289) (lf 57731273269289)) (lf 70926889525313))) (node (node (node (lf 1237127) (lf 3473717) (lf 1237127) (lf 1237127)) (node (lf 93091568025198314593337364) (lf 1187912) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295793812) (lf 128655746220096) (lf 14295793812) (lf 14295793812)) (lf 68726792429645)) (node (node (lf 1712273) (lf 3490139) (lf 1712273) (lf 1712273)) (node (lf 35737953542185) (lf 16107044888) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709890928797) (lf 119860995244116) (lf 123709890928797) (lf 123709890928797)) (lf 958563)) (node (node (lf 12819095703) (lf 3482023) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860077) (lf 100067638165556) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563847118798918) (lf 126458467762266) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 17181909176)) (node (node (lf 8486285992611741450374) (lf 3383707) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 119858981978166) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835916005) (lf 138554572243056) (lf 136904835916005) (lf 136904835916005)) (lf 141303956250817))) (node (node (node (lf 9887797121271134814212) (lf 3408183) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 93696104730989123407855638) (lf 12080021528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272537) (lf 14227767368) (lf 6510272537) (lf 6510272537)) (lf 1957999)) (node (node (lf 29138736029715) (lf 3424613) (lf 29138736029715) (lf 29138736029715)) (node (lf 136901614297269) (lf 98967321215016) (lf 136901614297269) (lf 136901614297269)) (node (lf 1153045214564942032) (lf 138552693194836) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 811059)) (node (node (lf 11476983971) (lf 3473779) (lf 11476983971) (lf 11476983971)) (node (lf 9298023808194401697964) (lf 116560312827956) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130857454854310) (lf 125359358771296) (lf 130857454854310) (lf 130857454854310)) (lf 2089179)) (node (node (lf 3020251173) (lf 1089608) (lf 3020251173) (lf 3020251173)) (node (lf 113263053914246) (lf 138550679928886) (lf 113263053914246) (lf 113263053914246)) (lf 136904835899561) (lf 3416479)))))
set_option maxRecDepth 524288 in
private def p1538251 : Prog := (q (q (ReplayFast.packedGroup 6 0x34404440dd86160cc416a831b01ba0bfa0cec0d3046206740f341378122034c0f280e5026d06b61a5820b056900b61a481a1069900ae016802b035906160a4818481bb03f4041c2430492005a028c09101aa020a01dc06b04020372000c091042a0824028803b0001038606980e08063048c018415985920d241a582f500da05620a7c14f04720ba20a7c239029e0b42137c11b054d09b616e82e102460a7a12dc30d0622048c152424380da0bba11ec243047a0b620d7c18b035d092e125832c847b03641804225847a0892129c32d069a092e09182b683ff06840ff424381aa034c16d4241810e07bc0d0818b0485089e182830302460a8a10ac08d01a2033a108c0ed06d60734176420d864e0d1c09182b083ef0bac0f782da825701b4095417183ee0e1208cc341066604641a9416f846e05bc1b540db838a036a0b7c37503120dda0acc14902b1059e19d81490671058e09182ba82c30db41b2814906c5057e0af81d303a20d220afc2f5039e0be20adc14904290506024825a801f058c00780a6826f083406740e1810e0382008c00d0012002c0084135840a085c02d412982d207340a2826c82070aac094832081db07140e482e480170a5c0054009852e0022006c2970019000e14b800281b7051c0b840a58282050c0818036808f07d40f2402f852e02940b0804702bd006e14b8135026e000a00bc06d02de056a007c02b005e006c0078016810b036c04280ec803f084400f40f7806e04fa00ac0f701fa059c00a422585b2024416b42098156082210ac265070d07e61a880578576048c198404780ae011a0c7c16d03f101ae0c7806a840b073412041f983a207e20fdc01303f507fe0f781fe812b073404a40b183de02c20fec0b7042901ae0e6806a82d705ac0fe409f828e027a0b4c1cd02d102c606980b08143028412541e581a607920b8c18d0299027e0e58171013d020e056808282eb08b410f837c81bf05d403480df02d1065e10280ec81c307bc129409f8312038204ec1c5032e0dfa018c291001600340048030804f009c0e9809d013e01b402282b2804f0d2418281d104dd000e001802683f7019c03181fa842b0344046808283ff072404380d904a507d6113822e82f304c409f40ef83ea05e203fc07f03f5001e05580e501dd00160c080ca8007001c002800300620a0c091827e82a707240a981e48143089405041f9834205240ff40b1810e02c2062c1f9018907f607e814903f9082e0e9837c83fb06840fe406b80d60a6a0dfc1c90415055e112815683330d4c15e81230665025611f8215029a06fc04a4195832a052a06ec1c501ba06640f24243848606ba047c03f011e025a13cc0f303f504ae0a4837a824b049415382b902420aaa092c1250256048c1a74125865e04941904277867e049e15d8127066108361068274848305cc0348388832b090408340d781ae06540f2426f80da0962134c2af064a048c1a2415382a6025a133c0bb05410996014810684c7051c1744261821608ec0a6425f8152075a0a7c069029d030618680c105e505de0bb81d484bb075c06082a484b7012c0fd416981a205a212cc0910139095e07280d301d906160d081848473051c0a54237846e0dc40c68366846f062c0c8836480b701a402d4169811a02dc03480948163039405880ec81ff072c07f408382d2020a03bc1ef00ed00461418010846709fc11b403184f208ca006c00d0061002e0058030801300240184011851e004211bc28b002108ce14280108423099c108410d84ca0432116c26f04b508a61378228821709dc085420d846608b201ec2390079070e11c823682af098c0e1415184c2070a086c25d0385042e12c81c2820f097c0e1403d841a00f207fc147020d02260ba8150810707340864015828a055a000c015000101de0e2826880b707241c0401b803603fa01bc037021500d601a8088806700cc02d40478036020a00bc017008d006600c8076849f095c127421584ca0852126c26f049909460c5833a8487094412142a9866a0aa4091831e84a706bc0f2819d844e094a0cdc19b004a0672051c07301450bbe058809101ca027212dc25b038508f6046808b05dd041e07b81070296090412f410d80d208f4086436d828a051c1b6423d842e02520abc157047a052a11fc265047d089611982248713062414dc14702990a5e14d829102460a5a10dc27504360252128c27704a10e1e0d0814902ad04360e68069021907fe03681c302b207fc12d422184ca0882123c265048d05460e58069012a085c0a84231810e06ba102c20504610806100823e86ff03d40a5420981ca027a077c0d101dd007e104801e81c303dc0a540df842e0532010c0e10042037a11ec37f047506de07e815682a7080410a414f829e06dc0a9417982f2075205fc0bf03ad031606281d6841f09bc11e42038406083a136c1c3042609dc12c422784de09b20ffc1ff0489086e102821a842f090410b4207840e089a1c2c0c103ad0e0e0fa81d48703023406a809486ff09dc1214151839603dc0a8410d828a0532083c10d0385020e083808300610926111802984ae0922000c06f00e200a40004241840609021bec045013d0dee0d0815883f7000400f81fb04ce082210ec277043909a60c8820b81b207920fec1cf02ad00a601481fd04d2082a100c20104e1) (q (ReplayFast.packedGroup 6 0x1c07d80fd01f20a64140810d045a06f4115821f0001001e07280d1039a05140f881d7015202bc0b2804d05320a040ad800700d707641a8404d81ca073408680ad04e201dc0ec82ba807b07c40eb80cb0077003c0f881e1041a077c0ee81d903ae089c1c280c3007e0584136803b007900fe1a4834b06a2063404f403b821e00ea01ec3230626081406f82ca80770e140b0822700760dbc18a82cf0652042406f403b870a089c0e781290246049a017c1e1044a07640dd81c1001e08340f881dd03c2089c04682e705d20bb40eb8385031a030c14f81270246027a007c1f103ba0784113803b037202341128385005e076407782db01460afc0b7800e8077077410681f1009a00ec077803d070a076401f82e906ea01c41b8403f809a07c401e838503ae02a4077820d0076078411381dd042205bc01f82db063204d418d403f828e0784113800f02d2037c196400f83c2089c0f882eb05da003c04381f7047a08240f6827501c6065a01ec1f1009a075c05480ef041a00ec0f0822703ba0b5c17d82fd026a076417f403b83ba07c405781d701de05940bd80a9007e0b4c16282c1070a0b0c16481e1044e0afc068829d039a06240a381df05960a1c149827b03ba00f40ec82d5041207bc1388153007608fc04a8041029e02740328278809b08340f8804d015e075c0bd82bf01520774057817b05a2051c07782d30312077c1658287052609ec0f882c502ca078411381cd0592074c08780ff021605440ca82c70476070c07880f301ea05340358065028201bc07181ed0272029c08a406f815a0a72034c1d301fd013610681f1009a097c17081e1044e077407781d900e5013604d8075009a038c0ee81df00d20b8c07b810f03b20844056829e80d301340ec80e303a6078411381dd041a077c05780ef02ca05bc037810f00d2035c0a3805b042608740d6404d83c2089c0ee820d03e207b40ec80af03ae03bc0b280a9001e01cc0e9804c80e70d441a68135069501360ef820d03ba0784113806f02de043c026820700d101c605b831680df0d741ad813506b1003e00782ec809b05bc034801f828e01ca003c1d1015602140f78157045a0434085807100de08bc11582710426001c06681bf012e013403e8193003d02b60e981748087046419c831f066e059c16f808d0085023e0a4806680eb02b414f80b505ad019e105832a80c701b40de404f811e063c17a403383e2075c0578183004602940648032801f07c40bb80ed015e05ec15f81dd01ee037417281d7015205940f0822705ba0ba40ef82e3052a0a2413e813900aa0b840d5810f0172003c11282d703a604340858195046a08ec07880f501e6036c027806700c604540a080a6801f01d400740b985d6039c07482db03ee02e416b411f82e2067203cc1fb00f104760b6811d046e03bc0f18120823b05cc08e811e821304240b68123023d04860db8121023d05ce1af818d06c105b61a5818d068d047e195818d064d042615a818d056104160be8382812707bc0f2401181260042034c1cd00d1040e08c81f4810b07bc04240d982da07fa05ec201062501161348103023e011205dc1f3070902e6043804681170a8c15b80e1053901fe03f82b280d3022c0348260802306fc06c8011043502de05b807701b205cc138404b8212041402540a381720a94051829e817302f405d80b9058502f616d80bd057d022619c8089065100160ea800503ad013e175804f05c904a6158829d04ba04a414f41e7858a079c16441c780620b82044c2e706c60c541678307016e02220dec0e502ad04f60e081bd021e0c8c16582ad05ee00c41ab413b85ea043c17b4131821e0c8c09182ac825f07640cc4127864e0b7418182c5061a04a419440f784c60b9204fc2e1059207f4188404f85ba027c16f4023814a008c02780f682330aa408c81c7024d04660ec8118814f04c40974055827604f4004405380aa014c05341578122055c12c4215863a077418b4207828e077415a408f860a024417a404b840e04fa021c10f02b100fe16880c305f500f6046810f0096010c01f808f007a0862094c08d0251011e0238256840f013c019420586aa0d740c6835884030c6c099830e82e701a40b98191012900be0bd802e82130414084814283cb0794070827105a20b34162823f013d07d619e8201067d072e18480e505f502ce12380b281af0dd40a3836a810b035c0fa8084836f0dcc1b4818d06f105a60b482170409028e05b829c81430acc1a4807f82460ca2039c1230655011608e82a680730c541528311061a0b0c01882f08017002c1b7403181fa073c03680b5008a028400b402f80e6030c01780a2802301fc01c4009802200c4004419d85ea0bcc09182a081bb0854175400d848e04aa005c0dd06a10026004800d001608ca01cc0b90541004e0098038816705b40594039812200e2000c1d1000105660e781b6826f07bc0ce40dd839e0372095c15f02b1020e0e8808281bf073406f401583960052059c1d1025502160f78084802f074400b407f81d601fa057c1f103a901fe05780b3053d00e60f2826b040e034c0728137019a00e403f40af815602bc152421585ca062417440ad815a099a100c251040106de13281b6800303940004015839e0052105c123056908260f781e484030b1c070830e83cf048c14e4089811a) (ReplayFast.packedGroup 5 0x240f782e1035e02fc006825480070004057816503e204140338003065a00140ec8330800b0684043800903de0b740d780bf04aa02cc179400380ce00040578165020a000c11381db03f2002c129400381fa000c033808303be07c40008105015e059400281d902c5001607e800500160bac05f82fc801709040b54005811a0724002835b0013062c06c4005839e043c0ad824a800707c4000817701420524047834a800307c40ef820d0002067c00280c5017e02bc0eb81650152031c00481dd03c203bc0d581a9044e00d402a81d902de066c00881c50016000c0a3837105a2038418b400b838a05bc11381030016003c0e282270122004c10a830d062601a41884013844e022c08d80128017040c0b780bd0266024c1ad40038046000c012800b006e05e2008c1d903f1002e005800e8007000c00d813f02020452007c2f105fa04dc160400b838a024400581e901a6096a005c0a904e209cc11f8221049e05340a5806101e2045c04c808100f6061c18b81cb0359002600281f103ae031c05480af017e031410681df03c2067400580a0800b00040cf820d03e2077c0f081dd03b207ac057822702ca003c0b08011034e06940c081b1036606d4004813f028601640028021007e014c00c805f00ba020400d82770112010c084801504dd004600781f103ae02bc00081eb03ba060c01580c9009600ca007c1f103ae02bc00081eb034606ac0d4815d02f60294004805300b2032a000c1f1000202fc0ce8001018a096c007806b001e076402b400f83e2078400080bf018a083405781d7018e077c054800b014203bc0ee8227038a0474009800f021e0d6c00882ca80270b241a68011810e07bc023400f838a02440e9800f040e0a7415b822d045e02c2007c0e50122007c056400b844e02440b28155028a00e409780e50016071400782cb053a0b2408780ac801f034c0e280e503a205140aa809100da009c031821f044604f4107822904060d0c1908299051a0aac04e80cf0222044c00e804900f1000600780010692003c03f800183e2075c05480af007600bc00781e1044e08340ef8145000203240c1812f04220774003811f02be0044164835102120142008c145027a041c085802904260044162805b0661004607e8123002e0a72003c2d705ba0a7c0e382be800309b4106814503e2075c05480af02ca00ec017800f03c2089c0ef81cd007a060400081d9027604c41a1834d05560c441908299051a0d4408880d1032201dc0f7827102a6004411f804100ca0274009400182be089c129819d028a073412d81f103ae02a40728001064202b41534001839a05140f881d70152))) (q (ReplayFast.packedGroup 2 0xd2416482e10256062c06a81c9048a0014027824d025a0612003c24b044a01fc03381490342001c0e48149027a0564162818f018100160af81490316001c0e481e904e2091c086813d0255000e0ee81f1000205dc050825b000202bc0bf81e7000202bc0bf816503e205dc082800306960d34016808700d6) (q (ReplayFast.packedGroup 1 0x7740ec80eb03ae05fc0b2817703be00440028007005a0d2a002c225000a0dd4198835105aa0dbc17f82bb029200c2002c225044e001c1a1834b069a) (ReplayFast.packedGroup 0 0x928045033207c40008105015e000c05d80c503c2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1538251 : (runProg 5 (evenMask 217) (s1538251,get4 s1538251 0) p1538251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h63 h76 h100 h107 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1538251 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3333,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1105,(R Z3919 u107 107),Z1105,Z1105⟩,⟨(R u70 Z1944 70),Z4077,(R u70 Z1944 70),(R u70 Z1944 70)⟩,Z2691⟩,⟨⟨(R u70 Z277 70),Z3575,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1346,(R Z4017 u76 76),Z1346,Z1346⟩,⟨(R u44 Z2231 44),(R (R Z4103 u100 100) u107 107),(R u44 Z2231 44),(R u44 Z2231 44)⟩,Z2807⟩,⟨⟨Z433,Z3780,Z433,Z433⟩,⟨Z1408,Z4033,Z1408,Z1408⟩,⟨(R Z2484 u108 108),(R Z4122 u63 63),(R Z2484 u108 108),(R Z2484 u108 108)⟩,(R u57 Z2928 57)⟩,⟨⟨Z845,Z3840,Z845,Z845⟩,⟨Z1530,(R Z4053 u107 107),Z1530,Z1530⟩,⟨(R (R Z2644 u113 113) u123 123),Z4142,(R (R Z2644 u113 113) u123 123),(R (R Z2644 u113 113) u123 123)⟩,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1214,Z3947,Z1214,Z1214⟩,⟨(R u71 Z2004 71),Z4085,(R u71 Z2004 71),(R u71 Z2004 71)⟩,Z2754⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3591,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1375,(R Z4021 u76 76),Z1375,Z1375⟩,⟨(R u44 Z2241 44),(R Z4107 u100 100),(R u44 Z2241 44),(R u44 Z2241 44)⟩,Z2849⟩,⟨⟨Z590,Z3789,Z590,Z590⟩,⟨Z1419,(R Z4038 u107 107),Z1419,Z1419⟩,⟨(R u57 Z2499 57),(R Z4126 u107 107),(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R u57 Z2953 57)⟩,⟨⟨Z860,Z3868,Z860,Z860⟩,⟨Z1578,Z4058,Z1578,Z1578⟩,⟨Z2651,Z4150,Z2651,Z2651⟩,(R Z3183 u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3517,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u57 Z1229 57),(R Z3980 u76 76),(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨(R u57 Z2081 57),(R Z4092 u107 107),(R u57 Z2081 57),(R u57 Z2081 57)⟩,Z2764⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3619,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1380,(R Z4025 u76 76),Z1380,Z1380⟩,⟨Z2329,(R Z4111 u100 100),Z2329,Z2329⟩,Z2886⟩,⟨⟨(R u7 Z697 7),Z3826,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1482,Z4043,Z1482,Z1482⟩,⟨Z2565,(R Z4130 u107 107),Z2565,Z2565⟩,(R u57 Z3014 57)⟩,⟨⟨Z916,Z3876,Z916,Z916⟩,⟨Z1693,Z4064,Z1693,Z1693⟩,⟨Z2659,Z4158,Z2659,Z2659⟩,Z3296⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3569,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1307,(R Z3995 u107 107),Z1307,Z1307⟩,⟨(R u44 Z2225 44),Z4098,(R u44 Z2225 44),(R u44 Z2225 44)⟩,Z2771⟩,⟨⟨(R u1 Z373 1),Z3763,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1387,(R Z4029 u76 76),Z1387,Z1387⟩,⟨Z2382,Z4117,Z2382,Z2382⟩,(R u57 Z2918 57)⟩,⟨⟨Z775,Z3833,Z775,Z775⟩,⟨Z1494,Z4049,Z1494,Z1494⟩,⟨Z2616,Z4135,Z2616,Z2616⟩,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z975,(R Z3904 u76 76),Z975,Z975⟩,⟨Z1749,Z4071,Z1749,Z1749⟩,⟨Z2678,Z4165,Z2678,Z2678⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1156 71),(R Z3920 u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R u70 Z1946 70),(R Z4078 u100 100),(R u70 Z1946 70),(R u70 Z1946 70)⟩,(R Z2696 u100 100)⟩,⟨⟨(R u70 Z278 70),Z3577,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4018 u76 76),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,⟨(R u44 Z2232 44),(R Z4104 u100 100),(R u44 Z2232 44),(R u44 Z2232 44)⟩,Z2837⟩,⟨⟨Z478,Z3784,Z478,Z478⟩,⟨Z1410,Z4035,Z1410,Z1410⟩,⟨(R Z2486 u108 108),(R Z4123 u107 107),(R Z2486 u108 108),(R Z2486 u108 108)⟩,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z849,Z3841,Z849,Z849⟩,⟨Z1534,Z4054,Z1534,Z1534⟩,⟨(R (R Z2646 u113 113) u123 123),Z4147,(R (R Z2646 u113 113) u123 123),(R (R Z2646 u113 113) u123 123)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1220 57),(R Z3956 u100 100),(R u57 Z1220 57),(R u57 Z1220 57)⟩,⟨(R Z2060 u100 100),Z4088,(R Z2060 u100 100),(R Z2060 u100 100)⟩,Z2755⟩,⟨⟨(R u71 Z311 71),Z3593,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1376,(R (R Z4022 u76 76) u107 107),Z1376,Z1376⟩,⟨(R u44 Z2243 44),(R Z4108 u100 100),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z2850⟩,⟨⟨Z599,Z3792,Z599,Z599⟩,⟨(R Z1422 u76 76),Z4039,(R Z1422 u76 76),(R Z1422 u76 76)⟩,⟨Z2562,(R Z4127 u107 107),Z2562,Z2562⟩,(R u57 Z2954 57)⟩,⟨⟨Z863,Z3873,Z863,Z863⟩,⟨Z1587,Z4059,Z1587,Z1587⟩,⟨Z2653,Z4151,Z2653,Z2653⟩,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3563,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1269,Z3981,Z1269,Z1269⟩,⟨(R u57 Z2083 57),Z4093,(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z2767⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3620,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1381,(R Z4026 u76 76),Z1381,Z1381⟩,⟨Z2335,(R (R Z4112 u63 63) u100 100),Z2335,Z2335⟩,Z2891⟩,⟨⟨(R u71 Z717 71),Z3827,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1485,Z4044,Z1485,Z1485⟩,⟨Z2567,(R (R Z4131 u63 63) u107 107),Z2567,Z2567⟩,(R u57 Z3015 57)⟩,⟨⟨Z933,Z3877,Z933,Z933⟩,⟨Z1696,(R Z4065 u100 100),Z1696,Z1696⟩,⟨Z2660,Z4159,Z2660,Z2660⟩,Z3297⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3570,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1322,(R Z3996 u107 107),Z1322,Z1322⟩,⟨(R u44 Z2227 44),Z4100,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z2800⟩,⟨⟨(R u1 Z379 1),Z3775,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1389,(R Z4030 u76 76),Z1389,Z1389⟩,⟨Z2416,Z4118,Z2416,Z2416⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z786 u76 76),Z3835,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1496,Z4050,Z1496,Z1496⟩,⟨Z2618,Z4136,Z2618,Z2618⟩,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z1004,Z3905,Z1004,Z1004⟩,⟨Z1752,Z4072,Z1752,Z1752⟩,Z2682,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1178,(R Z3944 u76 76),Z1178,Z1178⟩,⟨(R u71 Z1994 71),(R Z4080 u107 107),(R u71 Z1994 71),(R u71 Z1994 71)⟩,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z279 70),Z3579,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4019 u76 76),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,⟨(R u44 Z2233 44),(R Z4105 u100 100),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z2840⟩,⟨⟨Z484,Z3786,Z484,Z484⟩,⟨Z1414,(R Z4036 u100 100),Z1414,Z1414⟩,⟨(R u57 Z2490 57),(R Z4124 u107 107),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u57 Z2951 57)⟩,⟨⟨Z854,Z3861,Z854,Z854⟩,⟨Z1535,Z4056,Z1535,Z1535⟩,⟨Z2647,Z4148,Z2647,Z2647⟩,(R Z3180 u61 61)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3408,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1223 57),(R Z3959 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨(R u57 Z2070 57),(R Z4090 u100 100),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2758⟩,⟨⟨(R u71 Z312 71),Z3596,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1377,(R Z4023 u76 76),Z1377,Z1377⟩,⟨Z2281,(R Z4109 u100 100),Z2281,Z2281⟩,Z2855⟩,⟨⟨(R u6 Z644 6),Z3803,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1450 u61 61),Z4041,(R Z1450 u61 61),(R Z1450 u61 61)⟩,⟨Z2563,(R Z4128 u107 107),Z2563,Z2563⟩,(R u57 Z2955 57)⟩,⟨⟨Z907,Z3874,Z907,Z907⟩,⟨Z1609,Z4061,Z1609,Z1609⟩,⟨Z2654,Z4153,Z2654,Z2654⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3566,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1291,Z3983,Z1291,Z1291⟩,⟨(R (R (R Z2164 u105 105) u108 108) u122 122),Z4096,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,Z2768⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3737,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1383,(R Z4027 u76 76),Z1383,Z1383⟩,⟨Z2366,(R Z4113 u107 107),Z2366,Z2366⟩,Z2892⟩,⟨⟨(R u71 Z720 71),Z3828,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1488,Z4046,Z1488,Z1488⟩,⟨Z2594,Z4133,Z2594,Z2594⟩,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z942,Z3879,Z942,Z942⟩,⟨Z1705,(R Z4067 u107 107),Z1705,Z1705⟩,⟨Z2663,Z4160,Z2663,Z2663⟩,Z3307⟩⟩,⟨⟨⟨Z161,Z3572,Z161,Z161⟩,⟨Z1344,(R Z4015 u76 76),Z1344,Z1344⟩,⟨(R u44 Z2228 44),(R Z4101 u63 63),(R u44 Z2228 44),(R u44 Z2228 44)⟩,Z2801⟩,⟨⟨Z391,Z3776,Z391,Z391⟩,⟨Z1392,(R (R Z4031 u63 63) u76 76),Z1392,Z1392⟩,⟨Z2418,Z4119,Z2418,Z2418⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z821 65),Z3837,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1499,(R Z4051 u100 100),Z1499,Z1499⟩,⟨Z2627,Z4138,Z2627,Z2627⟩,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R Z1027 u5 5),Z3907,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1754,Z4073,Z1754,Z1754⟩,Z2684,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1181,Z3945,Z1181,Z1181⟩,⟨(R u71 Z2003 71),Z4084,(R u71 Z2003 71),(R u71 Z2003 71)⟩,(R Z2722 u61 61)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3589,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R (R Z4020 u76 76) u100 100),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,⟨(R u44 Z2238 44),(R Z4106 u100 100),(R u44 Z2238 44),(R u44 Z2238 44)⟩,Z2841⟩,⟨⟨(R (R Z522 u76 76) u107 107),Z3787,(R (R Z522 u76 76) u107 107),(R (R Z522 u76 76) u107 107)⟩,⟨Z1416,Z4037,Z1416,Z1416⟩,⟨(R u57 Z2493 57),(R Z4125 u107 107),(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R u57 Z2952 57)⟩,⟨⟨Z858,Z3866,Z858,Z858⟩,⟨Z1569,Z4057,Z1569,Z1569⟩,⟨Z2650,Z4149,Z2650,Z2650⟩,(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1226 57),(R Z3960 u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,⟨(R u57 Z2076 57),Z4091,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2760⟩,⟨⟨(R u71 Z313 71),Z3615,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1378,(R Z4024 u76 76),Z1378,Z1378⟩,⟨(R Z2299 u61 61),(R Z4110 u100 100),(R Z2299 u61 61),(R Z2299 u61 61)⟩,Z2881⟩,⟨⟨(R u70 Z674 70),Z3806,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1451 u61 61),Z4042,(R Z1451 u61 61),(R Z1451 u61 61)⟩,⟨Z2564,(R Z4129 u107 107),Z2564,Z2564⟩,(R u57 Z3013 57)⟩,⟨⟨Z913,Z3875,Z913,Z913⟩,⟨Z1610,Z4063,Z1610,Z1610⟩,⟨Z2657,Z4156,Z2657,Z2657⟩,Z3279⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3568,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1292,(R Z3992 u100 100),Z1292,Z1292⟩,⟨(R (R (R Z2167 u105 105) u108 108) u122 122),Z4097,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,Z2770⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3739,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1386,(R Z4028 u76 76),Z1386,Z1386⟩,⟨Z2368,Z4114,Z2368,Z2368⟩,(R u57 Z2916 57)⟩,⟨⟨(R u71 Z729 71),Z3830,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1490,Z4048,Z1490,Z1490⟩,⟨Z2615,Z4134,Z2615,Z2615⟩,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z947,Z3881,Z947,Z947⟩,⟨Z1707,Z4068,Z1707,Z1707⟩,⟨Z2675,Z4163,Z2675,Z2675⟩,Z3308⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3574,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1345,(R Z4016 u76 76),Z1345,Z1345⟩,⟨(R u44 Z2230 44),(R Z4102 u100 100),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z2806⟩,⟨⟨Z424,Z3778,Z424,Z424⟩,⟨Z1405,Z4032,Z1405,Z1405⟩,⟨(R Z2482 u108 108),Z4121,(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z830 65),Z3839,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1529,Z4052,Z1529,Z1529⟩,⟨(R (R Z2642 u113 113) u123 123),Z4140,(R (R Z2642 u113 113) u123 123),(R (R Z2642 u113 113) u123 123)⟩,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u6 Z1063 6),(R Z3916 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R (R Z1794 u100 100) u107 107),Z4075,(R (R Z1794 u100 100) u107 107),(R (R Z1794 u100 100) u107 107)⟩,Z2688,Z3331⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1538251 ok1538251)
