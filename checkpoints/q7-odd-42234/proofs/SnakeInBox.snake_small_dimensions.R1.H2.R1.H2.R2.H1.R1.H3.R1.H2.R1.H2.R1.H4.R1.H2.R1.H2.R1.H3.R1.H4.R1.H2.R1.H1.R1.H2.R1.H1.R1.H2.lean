import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162391) (lf 155653) (lf 155653)) (node (lf 104465954168982) (lf 16643981352) (lf 104465954168982) (lf 104465954168982)) (lf 53331750395977) (lf 16175145191)) (node (node (lf 14228324501) (lf 3424579) (lf 14228324501) (lf 14228324501)) (node (lf 95509714816837451367415836) (lf 119860995244116) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 66526426882133) (lf 132507192090855)) (node (node (lf 2214830107) (lf 3441009) (lf 2214830107) (lf 2214830107)) (lf 141300197744829) (lf 53332555816989) (lf 17114783975)) (node (node (lf 56628540153895) (lf 16912449543) (lf 56628540153895) (lf 56628540153895)) (lf 8560226109437932765320) (lf 9371954918371161129118) (lf 141304358887615))) (node (node (node (lf 13422952585) (lf 3408159) (lf 13422952585) (lf 13422952585)) (node (lf 66524279136281) (lf 17046683700) (lf 66524279136281) (lf 66524279136281)) (lf 8855378520966094717072) (lf 1630363545496281162)) (node (node (lf 118209782161559) (lf 3162443) (lf 118209782161559) (lf 118209782161559)) (node (lf 35738356211743) (lf 123159932829786) (lf 35738356211743) (lf 35738356211743)) (lf 66526963769369) (lf 9372026984762366017742)) (node (node (lf 14832607389) (lf 3187075) (lf 14832607389) (lf 14832607389)) (lf 4765294659) (lf 123709890928845) (lf 141303956185273)) (node (node (lf 1342104577880981547) (lf 14227767313) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 128657491869899) (lf 141302345490653) (lf 141304358904001))) (node (node (node (lf 647215) (lf 3260715) (lf 647215) (lf 647215)) (node (lf 136351858475160) (lf 116560715481146) (lf 136351858475160) (lf 136351858475160)) (lf 121510330785941) (lf 68726792478765)) (node (node (lf 84628054252200188107194376) (lf 3391835) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 140200686117051) (lf 138553901154406) (lf 140200686117051) (lf 140200686117051)) (lf 136903762026649) (lf 13577312605488242360368)) (node (node (lf 14966595743) (lf 327685) (lf 14966595743) (lf 14966595743)) (lf 56629748359235) (lf 53332690034719) (lf 16846250171)) (node (node (lf 7449468967) (lf 16912449553) (lf 7449468967) (lf 7449468967)) (lf 15906480331) (lf 9445746396616225063072) (lf 3187075))) (node (node (node (lf 1450129) (lf 3440955) (lf 1450129) (lf 1450129)) (node (lf 1126004373065261210) (lf 128655746220096) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1540282755446259734) (lf 62129856929895)) (node (node (lf 32437539397651) (lf 3408231) (lf 32437539397651) (lf 32437539397651)) (lf 9371810785588751483038) (lf 122610379350219) (lf 9445818463007429755056)) (node (node (lf 87045020344130017658339344) (lf 1187847) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 126458200178887) (lf 140202833862875) (lf 1153060609606910140)) (node (node (lf 91882494649641645491191824) (lf 131951596797976) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7449731143) (lf 135255904026855) (lf 3178765)))) (node (node (node (node (lf 172037) (lf 3375385) (lf 172037) (lf 172037)) (node (lf 1107989974287310998) (lf 12482723892) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 101553310987325458780586000) (lf 132506789404873)) (node (node (lf 30238247673875) (lf 3260741) (lf 30238247673875) (lf 30238247673875)) (node (lf 139100906021021) (lf 131955623329876) (lf 139100906021021) (lf 139100906021021)) (lf 53332287348761) (lf 140203907735783)) (node (node (lf 4093878293) (lf 3539313) (lf 4093878293) (lf 4093878293)) (lf 141300197744801) (lf 68725987057741) (lf 16577781943)) (node (node (lf 10847144912193109417990) (lf 327697) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1663051) (lf 53332690051105) (lf 9445881521099734106302))) (node (node (node (lf 237573) (lf 3162407) (lf 237573) (lf 237573)) (node (lf 31339638497305) (lf 116560447045686) (lf 31339638497305) (lf 31339638497305)) (lf 14430150867) (lf 138004750246123)) (node (node (lf 117659959230615) (lf 3490127) (lf 117659959230615) (lf 117659959230615)) (node (lf 34638576148527) (lf 136354072559706) (lf 34638576148527) (lf 34638576148527)) (lf 136903762043093) (lf 9372026984762097385646)) (node (node (lf 2214846487) (lf 3441021) (lf 2214846487) (lf 2214846487)) (lf 1613893) (lf 139103322218653) (lf 1153058410315186360)) (node (node (lf 4094042157) (lf 14630469649) (lf 4094042157) (lf 4094042157)) (lf 6241755211) (lf 141302345490641) (lf 141304224751809))) (node (node (node (lf 1695889) (lf 3375413) (lf 1695889) (lf 1695889)) (node (lf 34638710399003) (lf 126456320278586) (lf 34638710399003) (lf 34638710399003)) (lf 121510330671253) (lf 16175177963)) (node (node (lf 101715631349911) (lf 3178845) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200686117039) (lf 138554169589866) (lf 140200686117039) (lf 140200686117039)) (lf 136903761928345) (lf 141303419363561)) (node (node (lf 12819095703) (lf 12885426181) (lf 12819095703) (lf 12819095703)) (lf 47834057990211) (lf 69825498701903) (lf 1711436585126035516)) (node (node (lf 16040583343) (lf 10200875032) (lf 16040583343) (lf 16040583343)) (lf 14832738501) (lf 1941701) (lf 3252619))) (node (node (node (lf 1234000593027235859) (lf 3277117) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 35738222026805) (lf 139650862661696) (lf 35738222026805) (lf 35738222026805)) (lf 122610110881943) (lf 69826572574823)) (node (node (lf 50031738707987) (lf 3539303) (lf 50031738707987) (lf 50031738707987)) (lf 35738356260913) (lf 122610245066907) (lf 16779231442)) (node (node (lf 106113677910169) (lf 12214255623) (lf 106113677910169) (lf 106113677910169)) (lf 99135754527523827993837576) (lf 123710025162911) (lf 2089087)) (node (node (lf 131954281685136) (lf 426024) (lf 131954281685136) (lf 131954281685136)) (lf 14027448519) (lf 135255904018630) (lf 3293453)))) (node (node (node (node (lf 319495) (lf 3490073) (lf 319495) (lf 319495)) (node (lf 31339772813353) (lf 14362001460) (lf 31339772813353) (lf 31339772813353)) (lf 123709085573325) (lf 16712016073)) (node (node (lf 47832447000599) (lf 3260743) (lf 47832447000599) (lf 47832447000599)) (node (lf 138551150198940) (lf 119861129461846) (lf 138551150198940) (lf 138551150198940)) (lf 53332287332425) (lf 140203907735727)) (node (node (lf 10537361557) (lf 3252619) (lf 10537361557) (lf 10537361557)) (lf 106115557105825) (lf 123709890977997) (lf 1693419987324829752)) (node (node (lf 10920724719606218145800) (lf 12214255633) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12175256455500821782594) (lf 53332555735073) (lf 9408965512754617893054))) (node (node (node (lf 1286289) (lf 3309863) (lf 1286289) (lf 1286289)) (node (lf 66524816023577) (lf 126456051843126) (lf 66524816023577) (lf 66524816023577)) (lf 1744981) (lf 130857723322570)) (node (node (lf 18143619768329) (lf 3424597) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705567) (lf 128657893703776) (lf 69823216705567) (lf 69823216705567)) (lf 136903762043081) (lf 62129856913457)) (node (node (lf 4228112411) (lf 3441023) (lf 4228112411) (lf 4228112411)) (lf 117111747322053) (lf 8265136760400524181660) (lf 17114833147)) (node (node (lf 1433647) (lf 15435874321) (lf 1433647) (lf 1433647)) (lf 7315529805) (lf 141302345474209) (lf 141303956250849))) (node (node (node (lf 113261375897744) (lf 3359031) (lf 113261375897744) (lf 113261375897744)) (node (lf 1414164371881812010) (lf 138550948364346) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 990909030104334484) (lf 15906726093)) (node (node (lf 101715094446217) (lf 3375457) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551866551) (lf 139654083887216) (lf 140200551866551) (lf 140200551866551)) (lf 1794139) (lf 141303419314385)) (node (node (lf 1318945) (lf 14630469637) (lf 1318945) (lf 1318945)) (lf 98530627489893313900199942) (lf 52232909938719) (lf 139105067180253)) (node (node (lf 35737416622121) (lf 105563317338136) (lf 35737416622121) (lf 35737416622121)) (lf 1695823) (lf 1612349146718330950) (lf 3449251))) (node (node (node (lf 46731190509587) (lf 3350935) (lf 46731190509587) (lf 46731190509587)) (node (lf 33539064504365) (lf 123158724870216) (lf 33539064504365) (lf 33539064504365)) (lf 8191327264458147414166) (lf 69826438324327)) (node (node (lf 120407194837147) (lf 3457387) (lf 120407194837147) (lf 120407194837147)) (lf 35738221944865) (lf 9224371956933029675162) (lf 1024085)) (node (node (lf 123705863938201) (lf 14227767303) (lf 123705863938201) (lf 123705863938201)) (lf 119310502125765) (lf 122610245099679) (lf 1720444884026638398)) (node (node (lf 34638441930775) (lf 13422362664) (lf 34638441930775) (lf 34638441930775)) (lf 14966972619) (lf 62129454243881) (lf 3244303)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3244315) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737953558553) (lf 15704342580) (lf 35737953558553) (lf 35737953558553)) (lf 132505178579145) (lf 61030211084363)) (node (node (lf 84022336846697872777953286) (lf 3424585) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244527) (lf 131955757547606) (lf 35738356244527) (lf 35738356244527)) (lf 48933972287513) (lf 140203773485263)) (node (node (lf 12684894365) (lf 3449251) (lf 12684894365) (lf 12684894365)) (lf 9445602264933595545760) (lf 139103053766869) (lf 136905775456473)) (node (node (lf 89464347826477860678582280) (lf 12885426193) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 129207314784459) (lf 12986944728738600517664) (lf 141304359002305))) (node (node (node (lf 253969) (lf 3457321) (lf 253969) (lf 253969)) (node (lf 136901614297241) (lf 138550679928886) (lf 136901614297241) (lf 136901614297241)) (lf 121510599237843) (lf 68727060930667)) (node (node (lf 48932092846103) (lf 3473751) (lf 48932092846103) (lf 48932092846103)) (node (lf 96114251527134608588390430) (lf 139653010145376) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 136904298930389) (lf 13577312605488510992464)) (node (node (lf 86441664369572614550798358) (lf 57349) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 116561924391109) (lf 1826911) (lf 17114816747)) (node (node (lf 7449485359) (lf 16107044881) (lf 7449485359) (lf 7449485359)) (lf 100344827939109294114947140) (lf 8302034753247350751392) (lf 9482770506746634698944))) (node (node (node (lf 401425) (lf 3506487) (lf 401425) (lf 401425)) (node (lf 105016045559963) (lf 117660629778496) (lf 105016045559963) (lf 105016045559963)) (lf 12617996333166656798742) (lf 139104396091597)) (node (node (lf 7969822186296669536392) (lf 3490145) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 140200551833759) (lf 52232909840411) (lf 9445818464107210014896)) (node (node (lf 35736342732825) (lf 16107044869) (lf 35736342732825) (lf 35736342732825)) (lf 127008023060679) (lf 69825364418591) (lf 141304224653501)) (node (node (lf 62125695672361) (lf 119856968712216) (lf 62125695672361) (lf 62125695672361)) (lf 5302214727) (lf 1612349146650951718) (lf 3383707))) (node (node (node (lf 46732801155093) (lf 3473729) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738221977629) (lf 136352864600136) (lf 35738221977629) (lf 35738221977629)) (lf 9076798001593970114710) (lf 69826438324271)) (node (node (lf 119857371906203) (lf 3285391) (lf 119857371906203) (lf 119857371906203)) (lf 11806208975238779502624) (lf 1810525) (lf 17114800375)) (node (node (lf 8265006124671624773776) (lf 15435874311) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 128107132035269) (lf 140202699579551) (lf 141304358953199)) (node (node (lf 1396149973103861782) (lf 15033172008) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 16040845519) (lf 66528037642313) (lf 3358995))))) (node (node (node (node (node (lf 548869) (lf 3211543) (lf 548869) (lf 548869)) (node (lf 135252682408119) (lf 16912449576) (lf 135252682408119) (lf 135252682408119)) (lf 62127843418185) (lf 16712016103)) (node (node (lf 14228357269) (lf 3178821) (lf 14228357269) (lf 14228357269)) (node (lf 95509714830349899516968988) (lf 123159530176596) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 48934106603545) (lf 140203907735787)) (node (node (lf 6241361947) (lf 3457393) (lf 6241361947) (lf 6241361947)) (lf 106115691389105) (lf 68725718605909) (lf 17114783959)) (node (node (lf 56628540203047) (lf 17046683655) (lf 56628540203047) (lf 56628540203047)) (lf 8560262138234951729288) (lf 9371954918370892693662) (lf 141304358756543))) (node (node (node (lf 237585) (lf 3178785) (lf 237585) (lf 237585)) (node (lf 35737953542185) (lf 102266795671606) (lf 35737953542185) (lf 35737953542185)) (lf 8855446076609906966672) (lf 1630363545496281130)) (node (node (lf 118209782210711) (lf 3342667) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823350956087) (lf 126458467762266) (lf 69823350956087) (lf 69823350956087)) (lf 66526426767385) (lf 9372026984762366017710)) (node (node (lf 8117414157133615939732) (lf 3219847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 5033730115) (lf 139103322218709) (lf 141303956054201)) (node (node (lf 1342130966160048171) (lf 14228267092) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 1679437) (lf 123710025212065) (lf 141304358772929))) (node (node (node (lf 9961593105864873607174) (lf 3375405) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 136352328261784) (lf 117660227125306) (lf 136352328261784) (lf 136352328261784)) (lf 117112149942421) (lf 68727060930605)) (node (node (lf 88520954929301) (lf 3440987) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691372719) (lf 139653412798566) (lf 106115691372719) (lf 106115691372719)) (lf 136904298930377) (lf 13577312604388730732592)) (node (node (lf 10671579287) (lf 425989) (lf 10671579287) (lf 10671579287)) (lf 47834058006599) (lf 53332690001999) (lf 16846119099)) (node (node (lf 7449600047) (lf 16912621692) (lf 7449600047) (lf 7449600047)) (lf 14027432133) (lf 15906709701) (lf 3195139))) (node (node (node (lf 1712273) (lf 3506491) (lf 1712273) (lf 1712273)) (node (lf 137451571470490) (lf 131954281152576) (lf 137451571470490) (lf 137451571470490)) (lf 119311441748167) (lf 69826572574827)) (node (node (lf 50031738724379) (lf 3424615) (lf 50031738724379) (lf 50031738724379)) (lf 9371810785588483047582) (lf 121510733439179) (lf 2056439)) (node (node (lf 87046200935750735069642768) (lf 10200743943) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1646665) (lf 123710025195679) (lf 1153060609606779068)) (node (node (lf 132504104607919) (lf 136349643374616) (lf 132504104607919) (lf 132504104607919)) (lf 7449862223) (lf 130857454854342) (lf 3195149)))) (node (node (node (node (lf 565253) (lf 3408153) (lf 565253) (lf 565253)) (node (lf 135252682399894) (lf 12885426228) (lf 135252682399894) (lf 135252682399894)) (lf 101553901283135817486237712) (lf 136904835915977)) (node (node (lf 47830433718291) (lf 3342661) (lf 47830433718291) (lf 47830433718291)) (node (lf 139101174472861) (lf 136353669906516) (lf 139101174472861) (lf 139101174472861)) (lf 66526426882121) (lf 132507192058063)) (node (node (lf 6241361941) (lf 3277173) (lf 6241361941) (lf 6241361941)) (lf 106115557171377) (lf 68725987057693) (lf 16577650871)) (node (node (lf 26940786663433) (lf 1187880) (lf 26940786663433) (lf 26940786663433)) (lf 58829979623499) (lf 53332690018385) (lf 9445881521099733975230))) (node (node (node (lf 368645) (lf 3211559) (lf 368645) (lf 368645)) (node (lf 66524279119913) (lf 117659958689846) (lf 66524279119913) (lf 66524279119913)) (lf 14698586323) (lf 131407546245323)) (node (node (lf 117659959279767) (lf 3178833) (lf 117659959279767) (lf 117659959279767)) (node (lf 34638576148511) (lf 138553095848026) (lf 34638576148511) (lf 34638576148511)) (lf 119311441764505) (lf 9372022478413690945710)) (node (node (lf 4228128799) (lf 3359103) (lf 4228128799) (lf 4228128799)) (lf 42336097181763) (lf 139103053717709) (lf 1153058410315055288)) (node (node (lf 7315267629) (lf 14630920282) (lf 7315267629) (lf 7315267629)) (lf 7315497035) (lf 141302345490593) (lf 141304224686305))) (node (node (node (lf 1433759) (lf 3391797) (lf 1433759) (lf 1433759)) (node (lf 33539064422427) (lf 128655343566906) (lf 33539064422427) (lf 33539064422427)) (lf 990910679573217476) (lf 139104396091627)) (node (node (lf 119309428007063) (lf 3342685) (lf 119309428007063) (lf 119309428007063)) (node (lf 140200686117023) (lf 139653681234026) (lf 140200686117023) (lf 140200686117023)) (lf 8265118743802991411352) (lf 141303419363537)) (node (node (lf 14966579351) (lf 13422362629) (lf 14966579351) (lf 14966579351)) (lf 56630151012419) (lf 69825498701855) (lf 141304224768237)) (node (node (lf 130854635831471) (lf 10200973336) (lf 130854635831471) (lf 130854635831471)) (lf 15906480325) (lf 15839592644) (lf 3285391))) (node (node (node (lf 1220629) (lf 3309885) (lf 1220629) (lf 1220629)) (node (lf 35738222026797) (lf 116561655005256) (lf 35738222026797) (lf 35738222026797)) (lf 122609976631447) (lf 62129856897071)) (node (node (lf 10404224882845128286226) (lf 3359083) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738356260897) (lf 120410684874907) (lf 1024121)) (node (node (lf 123705863954585) (lf 12482723847) (lf 123705863954585) (lf 123705863954585)) (lf 99135754527527676485877768) (lf 140202833862863) (lf 210015244632158)) (node (node (lf 1387141674337476628) (lf 12214255656) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14966989007) (lf 1908841) (lf 3326221)))) (node (node (node (node (lf 581639) (lf 3522841) (lf 581639) (lf 581639)) (node (lf 31339772813337) (lf 14630469684) (lf 31339772813337) (lf 31339772813337)) (lf 123709085573321) (lf 136905372803273)) (node (node (lf 47830836371475) (lf 3342663) (lf 47830836371475) (lf 47830836371475)) (node (lf 138551351550108) (lf 123159664394326) (lf 138551351550108) (lf 138551351550108)) (lf 66526963769429) (lf 140203773485287)) (node (node (lf 12684861595) (lf 3375481) (lf 12684861595) (lf 12684861595)) (lf 141300197728433) (lf 139103322218715) (lf 141303956300009)) (node (node (lf 10920940896786848227366) (lf 12215001142) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 12175328513094859710530) (lf 53332287299617) (lf 141304359002361))) (node (node (node (lf 1679505) (lf 3375401) (lf 1679505) (lf 1679505)) (node (lf 66524279021593) (lf 128655075131446) (lf 66524279021593) (lf 66524279021593)) (lf 6241820693) (lf 137454793089226)) (node (node (lf 31338296188951) (lf 3359063) (lf 31338296188951) (lf 31338296188951)) (node (lf 69823216672815) (lf 131956428636256) (lf 69823216672815) (lf 69823216672815)) (lf 119311441666201) (lf 62129722695729)) (node (node (lf 4228112407) (lf 3473791) (lf 4228112407) (lf 4228112407)) (lf 13758963909) (lf 9298167940976811344028) (lf 16980599019)) (node (node (lf 3288719403) (lf 15436226662) (lf 3288719403) (lf 3288719403)) (lf 6241755205) (lf 141302345441489) (lf 141303956250817))) (node (node (node (lf 1187857) (lf 3408183) (lf 1187857) (lf 1187857)) (node (lf 1414164371881811994) (lf 139650460008506) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 990910679573102740) (lf 139104127639757)) (node (node (lf 101715631349897) (lf 3408225) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200551866543) (lf 138555109113976) (lf 140200551866543) (lf 140200551866543)) (lf 52233044189259) (lf 141303419314353)) (node (node (lf 35736342749209) (lf 15033171973) (lf 35736342749209) (lf 35736342749209)) (lf 98531217821735768159698950) (lf 69825364451407) (lf 139105067180221)) (node (node (lf 62125695688745) (lf 109961363914776) (lf 62125695688745) (lf 62125695688745)) (lf 5436465227) (lf 1612349146718330918) (lf 3482023))) (node (node (node (lf 46732801122323) (lf 3375425) (lf 46732801122323) (lf 46732801122323)) (node (lf 33539064504349) (lf 126457259802696) (lf 33539064504349) (lf 33539064504349)) (lf 9076798002144061571222) (lf 61030076833871)) (node (node (lf 120409073885339) (lf 3539307) (lf 120409073885339) (lf 120409073885339)) (lf 35737953509409) (lf 9224371956933029609626) (lf 1024053)) (node (node (lf 123708011454621) (lf 14362001415) (lf 123708011454621) (lf 123708011454621)) (lf 110514274869385) (lf 140202699612367) (lf 1720444884026638398)) (node (node (lf 31339772698647) (lf 14227767336) (lf 31339772698647) (lf 31339772698647)) (lf 16040714443) (lf 66527500755017) (lf 3260687)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3277083) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 66524816023607) (lf 16107044916) (lf 66524816023607) (lf 66524816023607)) (lf 132506252353741) (lf 61030211084331)) (node (node (lf 84023517546408279781031942) (lf 3457353) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244511) (lf 136353804124246) (lf 35738356244511) (lf 35738356244511)) (lf 66526426865689) (lf 140203773485231)) (node (node (lf 14832378013) (lf 3473785) (lf 14832378013) (lf 14832378013)) (lf 9445602264933595480224) (lf 121510733455517) (lf 136905775456441)) (node (node (lf 10920940896786848227336) (lf 12886089792) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 129207314800843) (lf 12986944728738600452128) (lf 141304358969585))) (node (node (node (lf 385041) (lf 3506473) (lf 385041) (lf 385041)) (node (lf 136902151184537) (lf 139650191573046) (lf 136902151184537) (lf 136902151184537)) (lf 119311307530437) (lf 62129722712141)) (node (node (lf 84628054252200188107210772) (lf 3490135) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115691405495) (lf 128658296356966) (lf 106115691405495) (lf 106115691405495)) (lf 123709622493337) (lf 13577312605488510992432)) (node (node (lf 10805829787) (lf 139269) (lf 10805829787) (lf 10805829787)) (lf 1630279) (lf 53332690034775) (lf 17114816731)) (node (node (lf 3154468903) (lf 16107315312) (lf 3154468903) (lf 3154468903)) (lf 14027432139) (lf 9445746397716005191840) (lf 9482770504547611443392))) (node (node (node (lf 663569) (lf 3522871) (lf 663569) (lf 663569)) (node (lf 104466222637210) (lf 119859653066816) (lf 104466222637210) (lf 104466222637210)) (lf 1540282755513507862) (lf 16980484301)) (node (node (lf 7969822190145161576584) (lf 3514795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7084410014100092207262) (lf 1558297154291458122) (lf 8892402629997261095088)) (node (node (lf 53328528777241) (lf 16643981317) (lf 53328528777241) (lf 53328528777241)) (lf 127008023109831) (lf 105784551419033653416149022) (lf 141304224522429)) (node (node (lf 62126769446957) (lf 123155503644696) (lf 62126769446957) (lf 62126769446957)) (lf 6375989323) (lf 131407277777095) (lf 3178761))) (node (node (node (lf 83418980732527781374738436) (lf 3506497) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723839311925) (lf 138551887888456) (lf 68723839311925) (lf 68723839311925)) (lf 1777753) (lf 69826438291535)) (node (node (lf 119859250954395) (lf 3342703) (lf 119859250954395) (lf 119859250954395)) (lf 11806208975238511067168) (lf 53332555817045) (lf 16712130791)) (node (node (lf 8265006124671624741008) (lf 15704342535) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 128107668971721) (lf 9371954918371161194702) (lf 141304358953183)) (node (node (lf 1396146674501730326) (lf 15435874344) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1712209) (lf 66528037642281) (lf 3424531))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3227927) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 1107989974287310998) (lf 17046683688) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 62128917192781) (lf 15638257865)) (node (node (lf 1237015) (lf 3195205) (lf 1237015) (lf 1237015)) (node (lf 106115557187741) (lf 126458065109076) (lf 106115557187741) (lf 106115557187741)) (lf 53332287348809) (lf 132507192090831)) (node (node (lf 4093911069) (lf 3482023) (lf 4093911069) (lf 4093911069)) (lf 106115691389089) (lf 51133398294557) (lf 17114783927)) (node (node (lf 10846928735012546469894) (lf 10200743953) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 8560262142083443769480) (lf 9371950412022486253726) (lf 140204578824415))) (node (node (node (lf 368657) (lf 3211553) (lf 368657) (lf 368657)) (node (lf 35737953542169) (lf 105565330604086) (lf 35737953542169) (lf 35737953542169)) (lf 8855446076609906933904) (lf 13355938164705535279146)) (node (node (lf 100066162573463) (lf 3490125) (lf 100066162573463) (lf 100066162573463)) (node (lf 69823350956079) (lf 128657491050586) (lf 69823350956079) (lf 69823350956079)) (lf 123709622509781) (lf 8855513644349823500462)) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (lf 5033746499) (lf 123709890928797) (lf 136904835801273)) (node (node (lf 3288703019) (lf 14362001425) (lf 3288703019) (lf 3288703019)) (lf 5436448843) (lf 123710025179345) (lf 141304224751857))) (node (node (node (lf 1302673) (lf 3211569) (lf 1302673) (lf 1302673)) (node (lf 1531963) (lf 119859250413626) (lf 1531963) (lf 1531963)) (lf 121510599237829) (lf 13429788191944845393964)) (node (node (lf 84122774184073) (lf 3490139) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372703) (lf 131957099724906) (lf 106115691372703) (lf 106115691372703)) (lf 123709622395033) (lf 141303419363565)) (node (node (lf 12819095707) (lf 12214255621) (lf 12819095707) (lf 12819095707)) (lf 56630151028807) (lf 69825498701911) (lf 9372081034554964132026)) (node (node (lf 12819243183) (lf 17046683665) (lf 12819243183) (lf 12819243183)) (lf 14832771277) (lf 1941737) (lf 3219847))) (node (node (node (lf 1543675923) (lf 3522875) (lf 1543675923) (lf 1543675923)) (node (lf 137451705688218) (lf 136352327729216) (lf 137451705688218) (lf 137451705688218)) (lf 122610110881991) (lf 62129856929871)) (node (node (lf 50029859659795) (lf 3457383) (lf 50029859659795) (lf 50029859659795)) (lf 9371806279240076607646) (lf 121510733373595) (lf 2023635)) (node (node (lf 87046201075363972919820304) (lf 327687) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 99135754527527676485877828) (lf 123710025162959) (lf 1139548160517701820)) (node (node (lf 105564995960976) (lf 138548666662936) (lf 105564995960976) (lf 105564995960976)) (lf 100949364644900102929465414) (lf 135255501365446) (lf 3244301)))) (node (node (node (node (lf 73735) (lf 3424537) (lf 73735) (lf 73735)) (node (lf 1515577) (lf 13422362676) (lf 1515577) (lf 1515577)) (lf 101553901350691461298487312) (lf 16712081641)) (node (node (lf 30238650343447) (lf 3162439) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565801365660) (lf 138552693194836) (lf 105565801365660) (lf 105565801365660)) (lf 48934106505241) (lf 132507192058031)) (node (node (lf 85837127663781805736280084) (lf 3309941) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557171361) (lf 105181121517887267174711324) (lf 2039929)) (node (node (lf 57727649128487) (lf 426001) (lf 57727649128487) (lf 57727649128487)) (lf 58829979639883) (lf 53332555800657) (lf 9445881521099197104318))) (node (node (node (lf 630789) (lf 3227943) (lf 630789) (lf 630789)) (node (lf 35737953443865) (lf 119858981978166) (lf 35737953443865) (lf 35737953443865)) (lf 14698602707) (lf 1126030764565946570)) (node (node (lf 1253401) (lf 3342673) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 139652607492186) (lf 69823216705591) (lf 69823216705591)) (lf 136904298930391) (lf 1974385)) (node (node (lf 6375612447) (lf 3383707) (lf 6375612447) (lf 6375612447)) (lf 46734143692867) (lf 139103053717661) (lf 1121531562716496056)) (node (node (lf 7315365933) (lf 15033171985) (lf 7315365933) (lf 7315365933)) (lf 5436448837) (lf 141302345474257) (lf 141304224686273))) (node (node (node (lf 1695903) (lf 3424565) (lf 1695903) (lf 1695903)) (node (lf 34638576050203) (lf 131953878499386) (lf 34638576050203) (lf 34638576050203)) (lf 990910679573217428) (lf 132507057873101)) (node (node (lf 88520954912905) (lf 3318163) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911309487) (lf 136355548954736) (lf 105015911309487) (lf 105015911309487)) (lf 9150593986187843240088) (lf 141303419347153)) (node (node (lf 14966841503) (lf 14227767301) (lf 14966841503) (lf 14966841503)) (lf 56630687883331) (lf 52232909938767) (lf 141304224768221)) (node (node (lf 1450033) (lf 100065759117336) (lf 1450033) (lf 1450033)) (lf 15906611405) (lf 1892455) (lf 3350935))) (node (node (node (lf 29138736029715) (lf 3277119) (lf 29138736029715) (lf 29138736029715)) (node (lf 35738222026781) (lf 117661166649416) (lf 35738222026781) (lf 35738222026781)) (lf 122609976533143) (lf 69826572574799)) (node (node (lf 10404368998033204142098) (lf 3391851) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738356162593) (lf 9224371956933029675210) (lf 991317)) (node (node (lf 123708011454623) (lf 12885426183) (lf 123708011454623) (lf 123708011454623)) (lf 99135754527527676485861384) (lf 140202833862815) (lf 210015244632126)) (node (node (lf 1499191) (lf 12482723880) (lf 1499191) (lf 1499191)) (lf 16040730831) (lf 66528037642343) (lf 3162383)))) (node (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (node (lf 66524279136309) (lf 15033172020) (lf 66524279136309) (lf 66524279136309)) (lf 132506252353743) (lf 1117024664621465800)) (node (node (lf 47832446984211) (lf 3375433) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564735) (lf 126458199326806) (lf 1564735) (lf 1564735)) (lf 53332287332377) (lf 131407411994831)) (node (node (lf 14832345243) (lf 3408249) (lf 14832345243) (lf 14832345243)) (lf 141300197728417) (lf 123709890977949) (lf 141303956299993)) (node (node (lf 10920940892388331929608) (lf 12482723857) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 120410416455883) (lf 12986944728738600517712) (lf 141304359002353))) (node (node (node (lf 1679517) (lf 3408169) (lf 1679517) (lf 1679517)) (node (lf 106115288719513) (lf 131953610063926) (lf 106115288719513) (lf 106115288719513)) (lf 5704818709) (lf 137454927306954)) (node (node (lf 48930482233367) (lf 3408215) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216672799) (lf 136354475212896) (lf 69823216672799) (lf 69823216672799)) (lf 136903762043033) (lf 62129722499121)) (node (node (lf 6375596055) (lf 3506559) (lf 6375596055) (lf 6375596055)) (lf 14295834821) (lf 9298167940976811278492) (lf 16980599003)) (node (node (lf 3288719399) (lf 15704342545) (lf 3288719399) (lf 3288719399)) (lf 7315497029) (lf 141302345375905) (lf 141303956119745))) (node (node (node (lf 139273) (lf 3424567) (lf 139273) (lf 139273)) (node (lf 1414163272302936090) (lf 109964048269376) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1761367) (lf 16980517101)) (node (node (lf 6789122479188201341064) (lf 3440993) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200551866527) (lf 139654620758136) (lf 140200551866527) (lf 140200551866527)) (lf 52233044189211) (lf 132506789224625)) (node (node (lf 53328528793625) (lf 15435874309) (lf 53328528793625) (lf 53328528793625)) (lf 118211393167559) (lf 69825364451359) (lf 139105067049149)) (node (node (lf 62126769446959) (lf 116558433779736) (lf 62126769446959) (lf 62126769446959)) (lf 5436465223) (lf 1612345848116068390) (lf 3514795))) (node (node (node (lf 29139004497941) (lf 3408193) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860085) (lf 128656283091016) (lf 68723570860085) (lf 68723570860085)) (lf 9076770979996205891734) (lf 61030076833839)) (node (node (lf 120409073901723) (lf 3309933) (lf 120409073901723) (lf 120409073901723)) (lf 11806208975238779568176) (lf 9224362949183415074970) (lf 696373)) (node (node (lf 123708011454617) (lf 14630469639) (lf 123708011454617) (lf 123708011454617)) (lf 128107132035271) (lf 140202699612319) (lf 1720444884026638398)) (node (node (lf 34638307581975) (lf 14362001448) (lf 34638307581975) (lf 34638307581975)) (lf 14966972615) (lf 66527500754985) (lf 3293455)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3391773) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772715033) (lf 16643981364) (lf 31339772715033) (lf 31339772715033)) (lf 132506252353737) (lf 59930564976683)) (node (node (lf 100615985504407) (lf 3490121) (lf 100615985504407) (lf 100615985504407)) (node (lf 69823350956091) (lf 138552827412566) (lf 69823350956091) (lf 69823350956091)) (lf 66526963769417) (lf 140203773452495)) (node (node (lf 12684861589) (lf 3506553) (lf 12684861589) (lf 12684861589)) (lf 9445602264933327044768) (lf 139103053766861) (lf 136905775325369)) (node (node (lf 58827831877675) (lf 13422362641) (lf 58827831877675) (lf 58827831877675)) (lf 119860593524939) (lf 12986944728738332016672) (lf 141304358969569))) (node (node (node (lf 647185) (lf 3522857) (lf 647185) (lf 647185)) (node (lf 105565532897432) (lf 105565599039546) (lf 105565532897432) (lf 105565532897432)) (lf 119311307530389) (lf 62129722712109)) (node (node (lf 84628054252196339615170568) (lf 3539287) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115691405487) (lf 131956831289446) (lf 106115691405487) (lf 106115691405487)) (lf 136903762026697) (lf 111225344864161882050265136)) (node (node (lf 10805829783) (lf 1187845) (lf 10805829783) (lf 10805829783)) (lf 43435608825923) (lf 53332690034767) (lf 17114816699)) (node (node (lf 4228243499) (lf 16643981329) (lf 4228243499) (lf 4228243499)) (lf 13758980293) (lf 9445746397716005126304) (lf 9482761497348356702400))) (node (node (node (lf 1187977) (lf 3359035) (lf 1187977) (lf 1187977)) (node (lf 137451705696443) (lf 123158187999296) (lf 137451705696443) (lf 137451705696443)) (lf 1540279456911376406) (lf 1135039063399416012)) (node (node (lf 7969822190145161560200) (lf 3539297) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9371810785588751548590) (lf 1558297154291458074) (lf 9445818464107209818288)) (node (node (lf 53330676293661) (lf 16912449541) (lf 53330676293661) (lf 53330676293661)) (lf 117661570236615) (lf 123710025195735) (lf 139104127525053)) (node (node (lf 62126769446953) (lf 126454038577176) (lf 62126769446953) (lf 62126769446953)) (lf 7449731147) (lf 135805726941383) (lf 3211529))) (node (node (node (lf 117108525703317) (lf 3522881) (lf 117108525703317) (lf 117108525703317)) (node (lf 68723570810909) (lf 139651399532616) (lf 68723570810909) (lf 68723570810909)) (lf 53332287348821) (lf 69826438291503)) (node (node (lf 119859250970779) (lf 3375473) (lf 119859250970779) (lf 119859250970779)) (lf 11806208974138999439392) (lf 53332555817037) (lf 16712130775)) (node (node (lf 30239724216359) (lf 16107044871) (lf 30239724216359) (lf 30239724216359)) (lf 8560262142083443769540) (lf 8265145767599913156766) (lf 141304358953151)) (node (node (lf 11437260579666835849238) (lf 15704342568) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 53331750412361) (lf 62129453998121) (lf 3522835))))) (node (node (node (node (node (lf 73733) (lf 3277079) (lf 73733) (lf 73733)) (node (lf 135252279746710) (lf 12214255668) (lf 135252279746710) (lf 135252279746710)) (lf 62128917192777) (lf 136905372803303)) (node (node (lf 17044108140563) (lf 3227973) (lf 17044108140563) (lf 17044108140563)) (node (lf 139101174472891) (lf 128657088397396) (lf 139101174472891) (lf 139101174472891)) (lf 66526963769431) (lf 132507192090799)) (node (node (lf 6241394717) (lf 3506545) (lf 6241394717) (lf 6241394717)) (lf 141300197744825) (lf 68725987057749) (lf 16577781975)) (node (node (lf 10847144907794660253702) (lf 10201735192) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 8560262142083443753096) (lf 1843297) (lf 9445881521099734106334))) (node (node (node (lf 630801) (lf 3277089) (lf 630801) (lf 630801)) (node (lf 66524816023605) (lf 109963377180726) (lf 66524816023605) (lf 66524816023605)) (lf 8855446076609772716176) (lf 1630363545428901930)) (node (node (lf 117658348617879) (lf 3457359) (lf 117658348617879) (lf 117658348617879)) (node (lf 69823350956063) (lf 131956025983066) (lf 69823350956063) (lf 69823350956063)) (lf 119311441764553) (lf 9372026984762365821102)) (node (node (lf 2214846491) (lf 3416479) (lf 2214846491) (lf 2214846491)) (lf 1450199766641705027) (lf 139103322218701) (lf 1153058410315186392)) (node (node (lf 7315234859) (lf 14362484822) (lf 7315234859) (lf 7315234859)) (lf 5167996997) (lf 141302345490649) (lf 141304224751841))) (node (node (node (lf 1433745) (lf 3309873) (lf 1433745) (lf 1433745)) (node (lf 34638710399019) (lf 123157785346106) (lf 34638710399019) (lf 34638710399019)) (lf 119311307415701) (lf 13429788193594314162220)) (node (node (lf 101715094462613) (lf 3539291) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200686117047) (lf 136355146301546) (lf 140200686117047) (lf 140200686117047)) (lf 136904298930329) (lf 132507192107217)) (node (node (lf 14966579355) (lf 12482723845) (lf 14966579355) (lf 14966579355)) (lf 56630687899719) (lf 53332690001951) (lf 2072701)) (node (node (lf 16040468655) (lf 17046839422) (lf 16040468655) (lf 16040468655)) (lf 15906513101) (lf 1908933) (lf 3227907))) (node (node (node (lf 1812127763) (lf 3178813) (lf 1812127763) (lf 1812127763)) (node (lf 1548349) (lf 138551351017536) (lf 1548349) (lf 1548349)) (lf 135804653084887) (lf 62129856929839)) (node (node (lf 50031738740763) (lf 3506535) (lf 50031738740763) (lf 50031738740763)) (lf 1581121) (lf 122610245066955) (lf 2056403)) (node (node (lf 123705863954589) (lf 425991) (lf 123705863954589) (lf 123705863954589)) (lf 99135164195684672269221896) (lf 140202833862871) (lf 1153060608667254972)) (node (node (lf 131953275027600) (lf 139648178307096) (lf 131953275027600) (lf 131953275027600)) (lf 14027448523) (lf 1108016365787996358) (lf 3260685)))) (node (node (node (node (lf 188423) (lf 3473689) (lf 188423) (lf 188423)) (node (lf 35737953558581) (lf 14227767348) (lf 35737953558581) (lf 35737953558581)) (lf 114912858317001) (lf 16175145161)) (node (node (lf 47830836387863) (lf 3227975) (lf 47830836387863) (lf 47830836387863)) (node (lf 138551351550138) (lf 139652204838996) (lf 138551351550138) (lf 138551351550138)) (lf 66526426882073) (lf 140203907735759)) (node (node (lf 10805813403) (lf 3342709) (lf 10805813403) (lf 10805813403)) (lf 141300197728441) (lf 123709890978005) (lf 8121032793)) (node (node (lf 57727112241161) (lf 1187892) (lf 57727112241161) (lf 57727112241161)) (lf 58829979607107) (lf 53332555800609) (lf 9445881518900173848766))) (node (node (node (lf 9887797121271134814212) (lf 3260711) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 66524816023593) (lf 123157516910646) (lf 66524816023593) (lf 66524816023593)) (lf 119861130461395) (lf 137454927315179)) (node (node (lf 18143619768341) (lf 3391829) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705583) (lf 126458870415456) (lf 69823216705583) (lf 69823216705583)) (lf 123709622509721) (lf 62129856946225)) (node (node (lf 2080595991) (lf 3408255) (lf 2080595991) (lf 2080595991)) (lf 11953868503918561476612) (lf 9298167940976811344076) (lf 1153058409375531192)) (node (node (lf 11068532865974057410602) (lf 15033573472) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 6241787981) (lf 123709890896033) (lf 141304224555201))) (node (node (node (lf 1695919) (lf 3473717) (lf 1695919) (lf 1695919)) (node (lf 11584834534455803985946) (lf 136351925076026) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 972894631594852500) (lf 16980484331)) (node (node (lf 101715631349909) (lf 3342687) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911309471) (lf 138554572243056) (lf 105015911309471) (lf 105015911309471)) (lf 9150593986187843141784) (lf 132507057660081)) (node (node (lf 8191210140627843104918) (lf 14362001413) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 56630687948871) (lf 69825364451415) (lf 141304224768189)) (node (node (lf 62125695688749) (lf 102264782405656) (lf 62125695688749) (lf 62125695688749)) (lf 8707854109071898132676) (lf 61029808136231) (lf 3416479))) (node (node (node (lf 29139004465171) (lf 3309887) (lf 29139004465171) (lf 29139004465171)) (node (lf 68723839311931) (lf 119860189937736) (lf 68723839311931) (lf 68723839311931)) (lf 9076798002144061571270) (lf 69826572574767)) (node (node (lf 102815008792731) (lf 3441003) (lf 102815008792731) (lf 102815008792731)) (lf 35738222010417) (lf 8191345281055680184474) (lf 991285)) (node (node (lf 106113677893785) (lf 13422362631) (lf 106113677893785) (lf 106113677893785)) (lf 114912455614661) (lf 140202699612375) (lf 210015244501054)) (node (node (lf 34638441930791) (lf 12885426216) (lf 34638441930791) (lf 34638441930791)) (lf 13893198023) (lf 62129454243913) (lf 3211535)))) (node (node (node (node (lf 40134926082057) (lf 3195163) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737953558569) (lf 15435874356) (lf 35737953558569) (lf 35737953558569)) (lf 123709085556937) (lf 1925227)) (node (node (lf 47832447049751) (lf 3408201) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356244535) (lf 128657222615126) (lf 35738356244535) (lf 35738356244535)) (lf 66526426865737) (lf 131407411994799)) (node (node (lf 10805813397) (lf 3424633) (lf 10805813397) (lf 10805813397)) (lf 7121298999747529801888) (lf 121510733455565) (lf 141303956299961)) (node (node (lf 10920940896786378440712) (lf 12483436602) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 129206509478091) (lf 106389051217826615441096736) (lf 141304359002337))) (node (node (node (lf 13691486352) (lf 3424553) (lf 13691486352) (lf 13691486352)) (node (lf 136902151184567) (lf 136351656640566) (lf 136902151184567) (lf 136902151184567)) (lf 12544200349672429617172) (lf 1941613)) (node (node (lf 48929945346057) (lf 3424599) (lf 48929945346057) (lf 48929945346057)) (node (lf 96111964126363120197550110) (lf 138553498501216) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123709622493385) (lf 62129454063665)) (node (node (lf 6375858207) (lf 3539327) (lf 6375858207) (lf 6375858207)) (lf 14295867589) (lf 9298154428528259072156) (lf 16980598971)) (node (node (lf 4228259887) (lf 15704662122) (lf 4228259887) (lf 4228259887)) (lf 7315628109) (lf 9445746397716005191888) (lf 141303419248833))) (node (node (node (lf 270353) (lf 3473719) (lf 270353) (lf 270353)) (node (lf 1414164371814563866) (lf 116561118134336) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1540282755513507910) (lf 16175177933)) (node (node (lf 7969714099905612644488) (lf 3473761) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551833775) (lf 139654889193596) (lf 140200551833775) (lf 140200551833775)) (lf 51133398212635) (lf 9445818464107210014928)) (node (node (lf 53330676293663) (lf 15704342533) (lf 53330676293663) (lf 53330676293663)) (lf 127007486189767) (lf 69825364418639) (lf 141304224653533)) (node (node (lf 35737416605737) (lf 117657945423896) (lf 35737416605737) (lf 35737416605737)) (lf 6376005711) (lf 13208364209916567142438) (lf 3547567))) (node (node (node (lf 46731190542357) (lf 3440961) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738221977645) (lf 131954818023496) (lf 35738221977645) (lf 35738221977645)) (lf 9076798002144061472918) (lf 69826438324303)) (node (node (lf 102265185861787) (lf 3342701) (lf 102265185861787) (lf 102265185861787)) (lf 11806208975238779568160) (lf 9224371956382669815962) (lf 1675407239156498484)) (node (node (lf 7084274890716363292816) (lf 15033171975) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 119311039013061) (lf 140202699579599) (lf 141304358985967)) (node (node (lf 1396149973103861798) (lf 14630469672) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 16040714439) (lf 57731273269289) (lf 3326223)))) (node (node (node (node (lf 10201727113) (lf 3522845) (lf 10201727113) (lf 10201727113)) (node (lf 66524279136297) (lf 16912449588) (lf 66524279136297) (lf 66524279136297)) (lf 8265082710607389065360) (lf 61030076604459)) (node (node (lf 118208171548823) (lf 3539273) (lf 118208171548823) (lf 118208171548823)) (node (lf 35738356211759) (lf 139652339056726) (lf 35738356211759) (lf 35738356211759)) (lf 53332287234073) (lf 140203773452463)) (node (node (lf 14832345237) (lf 3539321) (lf 14832345237) (lf 14832345237)) (lf 9445602263833815416992) (lf 139103053766813) (lf 141303956185305)) (node (node (lf 58827831894059) (lf 13422960712) (lf 58827831894059) (lf 58827831894059)) (lf 128656686547147) (lf 12986944727638820388896) (lf 141304358969537))) (node (node (node (lf 385055) (lf 3195179) (lf 385055) (lf 385055)) (node (lf 136352328261814) (lf 109963645616186) (lf 136352328261814) (lf 136352328261814)) (lf 121510330785989) (lf 68726792478797)) (node (node (lf 84628054252200188107210760) (lf 3359067) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115691405471) (lf 136354877866086) (lf 106115691405471) (lf 106115691405471)) (lf 119311307448473) (lf 13577312605488510795824)) (node (node (lf 12819112095) (lf 10200743941) (lf 12819112095) (lf 12819112095)) (lf 47833655337027) (lf 69825498701915) (lf 16846250203)) (node (node (lf 4228243495) (lf 16644186232) (lf 4228243495) (lf 4228243495)) (lf 14832738507) (lf 9445746397715736690848) (lf 3162371))) (node (node (node (lf 1319057) (lf 3391803) (lf 1319057) (lf 1319057)) (node (lf 1126004373065261210) (lf 126456722931776) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 12617996333166656798742) (lf 1957999)) (node (node (lf 1269787) (lf 3359079) (lf 1269787) (lf 1269787)) (lf 9371810785588751548574) (lf 1558297154224209946) (lf 9445818464106941382832)) (node (node (lf 53330676293657) (lf 17046683653) (lf 53330676293657) (lf 53330676293657)) (lf 126457663258823) (lf 123710025195727) (lf 1153060609606910172)) (node (node (lf 91880723694654925561987088) (lf 128653061865496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6375989319) (lf 1108016365787996358) (lf 3227913))) (node (node (node (lf 10470228117) (lf 3547567) (lf 10470228117) (lf 10470228117)) (node (lf 95509714830349899919622172) (lf 117661971955796) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 48934106603593) (lf 110621361574202983892762670)) (node (node (lf 1286173) (lf 3408241) (lf 1286173) (lf 1286173)) (lf 106115691421857) (lf 68725987057755) (lf 16712130743)) (node (node (lf 56628003282983) (lf 16643981319) (lf 56628003282983) (lf 56628003282983)) (lf 7969930299079227113608) (lf 9371954918371161194654) (lf 141304358887647)) (node (node (lf 105015777091735) (lf 16107044904) (lf 105015777091735) (lf 105015777091735)) (lf 62128917192783) (lf 66527500509225) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25245acc7a9167f08dc394440d928a206c4ad86fd0bd624e402083d1031208242f885f7129225644a5815f09622cfc4a9402d9036256c37e85eb016a054449e802d1276002c003893903ea06040be89551676252c2fe89590bca178419d835b0cbe1a24346895f00a21db449587d9112a0d9c5ac80430fda1f04455840d02be25243d98b878e4e2e0e2548b57969a250a40dc5f516ae2552178c1a1016604bc04280291276001c0008939103602444a28b4912b61bfc178819b106620d43ec87cf1256212c5bd894701d62d9c40b820b07a21f1414a82d10fde257c02181c10ed92dee4a186ff001207ac1348b7792922d4e11b820685e325145bd81b5128600a449d800112720bc402187ef0f8a205c0758b7717062d4a5c2c7d910b92dee37f8b7a85e31bfc1e88b6705e2251a5b3cb8504150bc61e8820912920bc41768b53125a2d9a104c6ff127a08dc10482c5058601425c2c93d059e0b340284b838fb2217412845e78d12179a5bec7990ebd206e0d080b3025e02140148007000224e44a7881b128a026c3858803100a1f143e488170fe203ac5a4895b12862e0442587cf106a2df40cd4b818e1600240f586f50de609a44a6895d129212a43d48b7f846e1caa5bec943127624e40da804316ee2d4c3ec8b6716f70a541768b79841208dc4a44b77839a054413382f104ea25244ae82370f520c7a5b3c1cd02a22174495825104ce0bc44a4823716ce0c7a5bac94d16e7252c5b8c359168d2dbe19a838696db0da4447cb511075206e4a781a1016a02cc097808503ea06040be895510362d244ad8b3b1296253c4aa8707005224ec00580070006000449c8b6f00861fbc3f887c50f92205c44780eb06a60da444a87d910ba09441788949128609d44ae86f50f522db25b7c0091672225444b87d90f9e24ac4258b3d0e0e0bc44a48b6712861bd45b6c94d16d712a45b4c6030e4d2d9e3cf87b312be2564336876c96a31f5444e41bb8c9e1ccc3b041a38e0e0d645a241a18376068c5a88181128a06842f585f10bee17d44ac894b12b61bfc4a186f50de625344ae84bd0f4a1c9a5adc4bd0e4d068609781a1049602cc5ad4b65869e115c1f185d096a3068c09781bb0342092c12680b5016600a449d8009000224e44aa8b51128a0624384882b105a20bc3e287c90f96205c3f8880701da010c04d854d16b617ac4a181eb10921f64459883e96c725240af895296c317ac2fd89590bc2179432f86890676257c22b8b5f8eea2d7645b891912612d6e004800703362d0441a4b5192aa02d40598085001202444a78707103617ac5ab895b1676252c2fe89590bc2197c344895f0eda24ac3ec8b5096b30fec1fe8953095a1ec42b485be96af17ac38385ff12962d3e1ac85e49037253c4aa893b0016001c0018939033620ec3ea889d1036252c59c836900860d4c3f88b439222223a40dc70706b22cec5a3895b0dda25320d1c12f0376068412580ad127a007c05a80b30052002c00480070002063440d80ed168625140d1894f169e2d4c3ec88b31692256c37f894303d61bd4379884b129a25743e7889716ae252c1a3836896af0cd425e861107061c9c19d87a708ae14ec4a94b558a9a0d3c22b4b5380122d464248b3c969f25140dd893b001224e44aa81890e1220b43e487f1008615345a4895b128607ac424884b0fb21f3c459889716a2182c41fc457067617920d1c94503760214015893b0012000449c84550e16026c4018805100e1f143e487cb107e1fc441781a300860624339894303d6212442587d90f9e237c44b8b4f16a32ce44a54b4f969e0cec2e84b4f968e2d3637a894c968704bc0dd818d016a02cc048818116862d2e4ad8b498dde250a5a3c429094e11d25a2c6050bc92d0e4a789550342092c49d800b0012001c00189391676252c5a280430fe21f24447835316860da25a2c00916722d0e44b8b418f9e212c59ec1eb12852ce60058007167921063838b40903706340dd802b127624e440b881b0f8a1f2c3f788031056210402181a31672250a5a0c15f03ba254c4ac84ad0c0e2cfe3d88726967302d4059800b0012001c0f5884910961f643e788df112e2ce40488181129e2554377895b1676252c59ec36907aa0db259dc70706b2182c2f24b39800224e404d8189069e19cc2e841a1805600a400080eb0342206c47c8840966f24b446f4b35824214d41df83cd0c652cce37c879d098e1caa58dc3bf16352cc621484a908e52ca61fb8b28965f1a7c1fb8050965b1bec3744b2b925a23aa594c1c900a12c9e37c879b0f0d2c963bd86e8964719845574b218cb61d7a58fc193163b237c496883296370f043af4b198a3a147c01b4b1785aa0b4c0284b158d1e1e543c34b13812e02545864b1190ae2c3e48288e4961b060c574cae900092c2e04881f8961306040fb4b0785122bc257ac62f15ea18d2582c64f0c5d2c0e34d869900a12c063f78aff805e1f8e3e287e295fb19842e947bf8f7e001257dc005005e1efc49087e095f324b44284af78cb600da57ac3c1006d2bce079803695e3194c01b4aef873615cc2764aed855a1db2575c35908dd2ba602187c312461fba573c7ef00852b96050847495b7086c56d4ae3942e17b450d4ae1844e289256fcadf152612745364adf890e122c5384add95b2289456dc227140d2b6610a821b1415) (q (ReplayFast.packedGroup 6 0x253421b82f709f213ec13389510e6a1d8a475c80d0fa221dc40587cf115e002c00487030e6223ac4ad8beb095a12a44a9894d086e13e427d8951085a15bc27848eb8e6224f417b82670dda1d8c5df894c805b20443ea891d101a1f4446a887710161f3c42588090fb224ac4758851025e2fc4016895d10161f3c425800917e62cf20c6c73d04bd00b6016818d12be2c0e15181f6831b037c004873116060a5c5c88946805b06344af82a30eda0bec0dc802c831b1e4c3ca895b12b206344a04bf1825e07d45f88bf712b92fe63c586e708e52fde40687d110ee2fd617b8bf384f6250a5f8c8110faa247440687d111aa21dc40487d9125623ac014893b000224e45e78b0312be1ac44ad86fd17d612b44a982fb0ede1db40da83e30a7e2fbe02180ed0fde2fb6491881697d7203c3e988390e4e2fa64a08be38bd6001c0c0819b12aa077430389588d630bec3b68711039a197c2f586b112b2195436c4b03927a1c0c39887890f16197c29c85670af215dc2b78953160601444a889570d22256417d859d0b321ad426b8620979f0bec0da802d12be1e4c5a5402d805224ec00089390ede1db41f180430fde1f1440b80ed0a7e254c3d387ab12b625643588710800702cc05a802d000602445e78949128a2f8c4a98b4912b62f1c11b86ff0016001c3d487290e5617ac4a186f5129a12f4306894b128225642038197111e0db25f3c6eb12b92f961438bc897c725244a28b4912b61ed411b86ff0e562f864a184b916992f7e336876a97bb1f64495876e832306444a04bdb8f4e2f1a5ecc27b03d52f5e2f58bd5832e25025e9c83905ea2f463e98878979f057c4a98003012225140a8893d1692256c37f89430de61bd44ae894d0f4e12e429187270b761704308860d07d6108419b865b179b112c373875e97970cdc01b418d800e07742fd818d03212f2639b825e978f25743798942978b1f4c41c4baf8e0a082a5c8c25f04ce2cf2001c94f010a000c5a4895b0dfa2ebc4a48bc512be2f1c4a382ad128a08dc4a186f30dea2e425e3c93d12861bcc37a895d129a1ea439b828717812f1637e879f12861bd44a68b31095210a42bb872708ea1844301835e978724f4398879917831d8c5dfc52b0a5a00da5dcc703173d2ec63d9876b0cda25625d7c94f02a2021449e815f12a62d8c4af8bb106e92d8e0978029000224e414e82a301d6026c40b8923100524963448788908314ac3af4807924e2492001c94f005a02cc0978029000224e45a4895b0dfa000c4aa8941100e07dc4a2809b10061f1440b80eb1082252411b89430dea2eba420c0071082064441a889192861f3c4258b80900f2504003885110aa1f643e88833126206440cb81cd108217ac4a4880712be1db432f86b11286256437987b30db219544ae48079282001c0c888411292065c2f586fd0f3e2e1a3e5c6fd095a0d463da872680072d244ad894f005a02cc09780850052000449c85cd16c6251404d8bb910062014403895f0f8a1f243e588170fe2224407580ed12820d444a9815f0a7e252411b8003128619ec5c08775175b0bc442443518dfa001c256894317021bcc425895d0f9e1e9c41a87270bd6065a001c94f0dfa24ec0018939008619f43ba89310fa2238c2e985d90bd60d4439485ef17592d8e37e800703ee21443ec883312822d8c0cb4bbd89521cb25ddc4a90e552ee637e815106ea254c0af8bb7929208dc163820486eb1bf4256879d0ace16fc23b83e90e4e0dd41af4bb58f621db45d9c66912b12ec637e84ad0f3a159c2df84770b760fa41ac83c50e4e181c2104baf929a12a4301872c975b1ecc4ac4b638bd617c42fb8959129612c439387b10f662d8a5d5c42908e92ea637e85eb0be217dc4ac894b0f362e9e2588726974b1cd42784ba38a7e1dba5d0c53908e52e7e21484a5173b159c239418d90721f4c0c64b9b832e20cc5ccc7d910a207da016c02d12812e5e1348250972b15e43488050972719543704b91929a25742548b8f8f521caa5c6c2f111292e2e2398b8988ea15941af4b7b88522d8619a8523089520be33487110eda20b648982f1925a24aa0d0c917123224020c6c91b0e2101061a285d0805b02d4059812f010a0684178818d005a02444a2804112b620bc1e889430dfe037c014893b0012000449c882d128e03ac40b820704161f1411b829505a21fbc4a4895f008607043b6892b0fb221240f5826704f6257442ec73704c520b64a18b7b10921f6442e8b61129209a4416825096c31bfc5a9482f92861bfc1048b671292251c1348b7b10961f3c43a82f5105b1bfc411c295041501064a2818d0bd6054449e85fb0bea17fc4ac895512961c242f285e106ae197c344868d16ce01444af8947008210340df820b058a25240af89530eda107449587d910e60bd413786ed12ba25343d58523103712dc2e0440d927624e402181890fe20596488882c808317d44aa85fb12b2251438485eb0bc21a244af85ff129617941ab8b67128e24f4346805108aa054406f80291276000449c80410aae0624414882b0f821f14411881701da13445b08295053a053c0b285870af500b617885eb034202cc0978085005224ec0008939129e206c4ad86fd005a251404d8803100a201c4a187c50f921f2c40b87f1105e03ac5c088490fb221742068043037e094413a826912ba) (ReplayFast.packedGroup 6 0x252c5ed8b498dfe2fea015cb49005530ae1fb86de97ef15dc5ebc69d0f0d2e561ac85de970309a44a14b6397ee253a5a9c76b102b0bc446841f18012001c06081eb17ce202a015c085005607c414a894f0e16082a401c789172a1e2a0f8c95b005204bc0008939005607b404d88030f8a205c075894f000602140f88815041a2246385820690cf1f4446a48158012001c0608891101507c64ad8029025e000449c802b03da026c40187c5102e03ac4a7870b0006021405c8b5312b607c44a7427f8c1a1c9a0f9c6070e4d07c64a48943170209a44268c0f05ed00b65f388748057253c001812f010a2514016894903e607c40fa8b631696002400386fd0056030440787d310722f5c5c3402b8012250c61488350f9e212c0f586f3049200ac014800101d620543e0886704fd30a623d86fd0e4e30960038bd698131bf45fdc6110e4d2d8e5b18b4a97cf249c4254b6381be00a449d8009000e000449c86fd0f6a1ea43cf87b312a625744af895905660ab44a380eb102e1f143f780430a9219b41ff8bb1125624cc3ec87d31012234445380c10b362d041ba84f909fe252c4a6895108522d1c3a1833b09ea0e241f241f3800604bc0428009000e2f9c5b181f317660304404880f0fb21f4c495889b17f6257c5a587030016001c5fe894b170e17ac604836912a60cec2b384ad08ed302600580070bd630241b6840712b12fee5fd8b4a980f15742394bfb97fa252c37e800b000e30a43b789530a7212b43e584770bd60cec1b44bb39766256c24d84a3129a252c613870717f52ece23d8b998dfa1c9c4a081810c0625525c8c47b176611ec2148b9f08ea254c1ac8c0696c7000c5cc8be7010a11ec05c8b9b12b6126c25084a3129a254c4a58b631722257a5b1c47b085224f45b1870712aa30543b7876d0a7219a44ac841d0b6e308e2908525006d2e6e00386fd0e4e17ac5cd8940982f2be44194be7800604bc0428009000e305c0f98be7018220243ec892b1846254c6128c29805224ec00089390ede1db42a4853f03822fba611c7af0f6a308a5f3c375129a2d044a58be7184f2d1c1ac8bfa982f000c60b8b98984b257c3cc879f18472574375895a9023236c4084b999732308610e89409733002400380c11732202260fc6fd1661305e04280b9182e257c3cf8b9112b5305e1ba894d085211ec5f38b6286eb126c24a837497cf1bf44ad84a112a61ebc5f34b63982e11ca5a0c49f09460dd64a987b512b500b64a2894f0006037c042802d16820dd414a8b63052e257c4a38c198e7a09925fcc79d12a612544a68bf388521ba21bac945129e2fcc1ba4bb3929a125424c89531296159c60c437588f6086449e8bf91766257c3818b9117ea256c4a6849509321c9c4a9894b0c16159c1ba847308ee04fc3738b290f0d2f5639385eb0c26182c5ea895912aa19a43b64bf988f608645d9895f0e062fd44a6849512a6159c5fc4bf59722256c381847b000e2e7c39389530bd6127c4a5861312b225045e8c19703ba20e45e882fa97670b9c5d98bf512b52ece23d82191836253424c8bb312953076309872697671bf460a876f0eda14e423b83590e4e25543098bb298371bf459887270a7217ac3b78bd5800e24ac3ec883317a92fce4a28bf3129d2dd624f849516e930661ac8476981719c42ec4bf384322fdc4ad8c1912ba2fcc6054c198dfa1ac43d3895f12a612544a68b31182f14e43b78c1592621f4442a81f698271484606c3310895302e0fb82f718072144600c92d10e52dee2d08bf09683253c016847b128a0864001808503ea2d045bd8c0312b62ffc5f4895e97ff30044a6849917fd300637e8b9f1801301e24f894a98070b9c5facc0317cd2fae3e8891696f7253c06f8b7b12ba2fac4af8c0b12b61bf4603894f01be2dec4ae894504322fd2605c0df16f62f9a5f5c47b0e061e0c5c8847312b610a43ce894d092a254a5bdc94504320b9c358895f16f6256c37e87a712a612544a68b310a7205343b782df12561cdc3ec826310e6099c17b4b7b88f6126c25084a3129a254c5bd894a968311ec10c8beb1682257c605895d0dd6256c37e8c0d08523012608c917181f246443b4c0d97ea11cc439853917b9302e23d821905ce300c4ad8be98dfa1c9c5f487d9125630244ac876f0eda14e43348b3112aa253459d8499129530263038bfa97d320cc5f44c0388f602b449e849b0942128c4a68953129610a4291844b089a0cc460186e30ec6047401b4c0388522d1c239836f0ad2170408b8176968308640048b410e0624f439887890f160fe42bc80510d3e2fea5f5c21917d6257c5fb895b0dfa300c4ae8bf5180f21cc3ec892b0ede14e45988c058de22532601c7a71803254c24f8bff92962ff659d8bfb92aa06044a04bf788f6126c25084a3129a254c4a5842916c22f9a5f8c33508952fae10c8009179f1ac45a0c95d17e60bdc5a0887497231c0c24d84a1129a2e7c4a946b18f2e1e4c4a984a112b500b64a282190006002400380c110121f64428802d052a07dc14a880d0fa221dc40487d9125604bc358895d052a24f4014893b000224e417b82fb04de06d44a380eb102e1f143f7804307a22c5c4af88eb8ede0f8c3b646b190221f5448e880d0fa221dc40587cf115e20243ec892b01be002c0048bcf11d6257c358895b0dfa2fac25684a912a6))) (q (ReplayFast.packedGroup 6 0x81414a82f7185e257c3c982d112ba09bc4a3419183220d9e0af82e992921ea45e34191800e0024060880f0fa620e440487d91256251437f819112921e7c3d9823712be256439687c50a8a251c3b7876b17620abc334840d1849064600380090182203c3e98839101a1f4446a88090fb224ac4a181f104f625743d2879312b2257c2a2876f0b3a1dac15282e907fe19a4206819085d710b46034209929e0214104820d112230844a24209929e2e0c104894f0002021417589491272250c4a2836703ea2d3437e800b000e10a460484750e4e252c19d85eb12822db40cb4367927225145cc8b9a85d70214000894f04122d5c37e8009000e10a459884750a721ac43e9880f109e03040af8953173e257c1b382eb16791ac637e87270bd610a423a833b0016001c41c889b06d2252c5a48c2517fa25121b3c33b0e4e17ac005800706ce252c5ba836886cf1c9c3058b4912aa25044a2818117a908264a786fd000202140058009000e1ac410484ad095212c43918953129a252c1b389490f521e7c3d9895d12be2dec4ac4367852a002c004800702be030440587cf115e10dc283895d0f26257c151820512890826358894f0002021441b89490f52257460287b312b21e7c4af87a912ba1ed44a986fd0016001c2148b3108ea14e419d83f5100a252c203836711321f4446a859509fe25445c3820912892e1e15689470e861ba2402c6fd166210a423a83f5067614e41ac880512a920de4a786fd000202140058009000e20dc4af879d0f26254c4ae815f0182202c40687cf0fa222bc46a8b87166225342838436970f14e42b7859909fe254241bc6b1052a253c37e8085054620da5a0c67b0ed51ac64a786fd000202140058009000e2d044a487b50f521e7c3d9895312ba257c4ac86b1095212c44a6894b16f7141c2038437115e1f3c44b88d306ce165419d85390a7e2f2423c46b18dfa002c00480070d62252c2038b7b129a141c21b88af0f9e225c46983670b2a0cec29c847696f7101c37e800b000e10a459884750a720cec1b38b7597ba22525b3c73f0dd11ac660286fd16622d1c29c83f50ede24c43e8885504121ac44a24b41929e1bf40008085001600240038b41095a12a42588953129a252c0af80c11016203440787cf0fa21f4c45788d5113610dc28384fb12ba25443d2842d12b2101c2ce83670a720cec23c4b41800200240038b4112be1e743cd895312b2057c060880d0fa221dc17d81dd12812d064a78001010a2d044a686fd16ce254c3d386f112b92d9e0058009000e057c060880910161f643e7892b115e10dc27d8951085a11cc5b1c5390edd2d064a786fd00020214004800708522cc423a853906762d044a58b630182057c4a987b112b2002c003876f12561f6444a83690bfa25025b1cbdd10112d0629c84290012001c3b7892b0fb22024060815f16f6254a000cc2d000124ee21686e8907b195c01b483784162512000c00116c6256a1bac19701731f5c41e4001929e02e423d808500121bf4000894906ea250c49c8945106e07d46148833106a1f643e788df10962e1c0f582670de61bd44ae894d0852180c3068bc308ea25544ac895f0676176633485d8927308dc448483788f6021405c837517662e6a1bac6fd0f6a1e7c3d98b4106ea254c4af8959129625345ba8b4706aa2cc44aa833b0a722016334876b12621f444718209128a309c2eb85f112811ac637e8c2703ed00064a786fd017202d40428b91128a000441189410d621bf423d8727000e17ac303895903ba0bec607819a8f93246441b46b18d62254c37e847b1692252c24c894d08522e2459846b188f6127c5a4894a80032e444a2894f017202d40018085000224e45d481330136250c40287c90fe224ec4af86b1186524ee37e893b12720a9414e8043128e0f445b34ba980122ea45e7895e9753250c37e8941175225545ba8c349753250c5da8c3112a52e464a786fd010a24f45e88be9052a07d414b82a3128e257c39e8b910f161e244aa85670af215dc4a98051093e1254348894b129a25645a3833b175225025f4c6fd017202d423d808517d2257c5ff8bf5129a12645fd894a97d302e423d808517d21bf423d8bd51836252c24c894c97a3253c37e80b9016a000c0428bd1052e0a8c4a3895f0e7a2fe25d4c007175207740ca8b1d0ba92f4637e8c3712be2e443cd895512b225040038ba903022f42607cc0f106d30de4a18c31186b254c3d38c338de62572618c6fd08f6127c24a894b129a10a459885390ede24bc3e788c10de6257419a844b09f2146426e8950976b2ed43d8892b12b21f640ee887305f52fbe2a48772979310b44a8400380062d2a5dbc3350b952de632b86e0849319543b0402b8cb200da014c6890bc1000e001802b185a02444a280850dfe00a414a894316f20a5406f822503e2099c124827b128e2f244ae4029810a04bc001802b0122251461680291703250c1148940902f12f43f7c6110e5900a637f894303e200a44af8b81176d00a600380090182203c3e9883910121f6449580288f8b0aec1024029805224ec003800112721dbc5f7876d0aae153c07688170f8a1fbc02181c103212e0606f8267031a2e044a3418d85a20632617c5450edd2fbe014893b000224e43b7876d0aae153c0dc8bee985b02444a2847b091e1224246895b12a6) (q (ReplayFast.packedGroup 6 0x17f44c548e58cbe018c030868913660d1c22b88b9120a23945c985d0984b19546124b938bd62e4a658c5ff0e2132be63e89be995b20542cc4cab82be1664433c8670e212dce3cc8b729953236c46c4aeb88522baa653c70308e5329626084b9130e26bc651c15f1882328664e859898f731ec6484c05841a08ec60281f8993f1e7c030805f058e08dc18e4c9d906e234264dc18103f531ee63d8c430092011428c85230af92eee37e8bba99331ae464bc92b192b24b447e4c938dd6270a643c70b17e531ee63d8c871923270c647c6f3131d32363a086e899171cb411b87b8991308e406d4c879886012402285190a461602642c7310dd1320e33085d09903101c24e859496d71e4c3818b6a8fa71f4c31b890317f91f563ea88d898ff0a5435d865f0f1131f6377898e969702845a54c7b806200cc2b3856f0a6a1cc46218c798e062fca63bc607172531d603180610dbe1d5c36d4c738e0e1ba2638c70b0dd131be32f876a98db193c3194c6b8dfa1ba2634c3590c1612c41c24c678dfa1844632c4b10e59318e0c085d298c3124462fc4070b2931761518c151121316e49888559232215262cc93118af24644714c558dda268a3eacbfd0faa241a629c8bb18a3236c42c4c4f8302262a433c867122d31360ee819898970cec1bf4c498dea268a623c15f0b31311611b899a9887268c37a898e9883024422d4c3f8e7218ba61ec1dd0d7530ee2b085bc9873198c3b54c378a3213b261ac237132530ce37185e898631cd42898762985b057c0c84c298e6e1cd44cb89ab184f0a745d14c258e621e543b04c218e621e543af4c1b8e621d7a43ec93705ee1f5e3eb887c981f19c42e84c098a8a1daa603c73d0f113016048898697ff101c35c4bfd880e1b0a5fcc295055a0c6c143899697eb19c42e94be9852e07e25f1c7350b092f8627c832908a12f6e30387a50e512f5639b825c97a3056403a80ba8f87248c3e14bcf82be0bf25e4c15d16032c040214bc7812207ea5e1c15705420bea3f0c26905ed1f063f0802e8f7f1f043df4bb5868e115a5d9c5ff13152ec60ce84dd09b6038c074838f07162bea5d5c29d0ee1228649088a0975310ac27848418f5a2ea45b6865910812ea63b187610a5a00aa5bcc41b16f12e7e1e383c30b952e6e34685e0973300dc590c52716412e46294803697131e1c3c582cb165121b61ad886c970f0f2419c4b5796ae27fc4f880510bde1a744fd4b57970e17f42fb8b5715792e1e53b80510be21a745394b8196f6196c5c04b8396f619645c0cb19006e2dfe145876296f72c643af4b77953e12a45474b758e621cd456a853f15512dce16387310f152db6145803696af1a740284b4d846a081a5a5c4ab17552d2630485e092bf1b840e386d69283241444d486d8d16177a428c6370b95212606d80d9022e020a3ecc5ab01b5164e151876c8413256c10488490b260834000893f0fb21caa2c9c6ff128a164c4a1484f841a1caa424c20912b6250c379895d0f52250411189488fb313045ab459384222502104c95b000224fc4a182090dea1bcc4a6895d0982164c395872f0dfe1bec37c85eb0c1a18444a2895512be25644a58941030219a443687cf963a174a2c9c001127e13040428009047208ec4a2894912822d244a785930e4e1b8c37d86f912aa257c0c082a303ee21443ec883310921f3c0f5895904ce09222c9c5eb0c22180c2c9894b12aa20cc1a3884e96931bf4214872708ea17ac301859306762554419884f830220163ec88df0ba91f463418b268b27001c2f588048413256c4a18001127e1bd4379894d12ba13043d287930f4e1ea44ac895f12a62524104894f0a8a164c3e8872d0dca2cf419a894b090a213a59ec5cb0eae112a3e8c6110c06252c4a08955090a0d1c3e78457106e20ca2c9c545000e08e438b8721128a250445782a303ba24ac49887d90fa220cc43988fd116e066c3e782fb0bfa25544a5883f0bc20cd42c9865f0b962ce631b86be84132524000893f0982021449e86fd1662082439686110042036c06c8117028205e2104c0850dfa2cc429c8001127e001c11c8945128222440ee892b0fb220cc0cd87cf0bfa082249cc085040d233e215873b0dd122be2a2889185461dba436c007030217dc0cb484f8dfe1bec37c894512aa257c151884b868e1514617883b96ba115a41cc919116d20de49688b2900b2f8c0cb47cf800e17c43e6c1dd03351ac602182b70fe623e4436440d868e17421b3c42b0dd100060008b4a84132dcc4aa41f1919e074602187cd0fed00065c080008323101c2ce400391be24b444a4001841202444a286ff011e00040018085032207445bb81f102be2f844a942e9879a00da0f8c00b0012001c060880910161f643e788bf115e250c0f882e904ce09a44ae89470e6e1d8c27c8437129a12e428c895312a214ec26e41d1928a1bfc0e8836702be254c0a886ff1286002c00480070e4e2d242f5894b128210340cd883510761f3c3ea884b115e22740f5836d04f60fec4ae85c109f2148c21b894c881b0774306895883a3251437f81d106cf2dfc4a441d1800e0024060880f0fa6226c41c89450dfe002c3938b490bd6252c4a08b3906d2065c0cd81d1068e10320c8c19117b6254a174c27b03e106464a281910e460d9c17480070012030440687d110ee20243ec892b0dfe) (ReplayFast.packedGroup 6 0xbc3f18844910f24444434885924622126aac2870ec1354e08880829aa30cec2ef4d4f992e1aea6a6c09113a9352e5ae8c409a93105c2dc4d478dce1b8c2394d458ce21daa238c6e508e1319637e8c649a871bf43964c958d72237e64a88de9a83201c47f4d3f8666172a57ac26504ba044c57a4d3d80861fb43ed488d9242223269dc73f0c5d34e6576876d1a6f0a745124d35885614643b18ba9180313b40898b1b006d2e4e1ab85e4966302445c98d2c85bf05240a68b3085bb0b7c02582dc916708640af8c4105ee30044594d338ab21dba698cc9915d934be38485e49a5b0244246845c9a5731443b64d298bae238e471891912621db25c8c5271721349e18783010405349601a828c9a471bf411c8d218142081a68fc4070cc217bc31c86b89a3b0b1404e82049a371cec3a18a529a2f2ab439e8a449a130f1c20f4cf9842e0a5c0fb4b17830233e42e848038dfa345c3fb87310f36200c37e8d170fee2c5c6844d198d220b4c3c44d178e6215dc58a4d099a123092689c6fd09623072684cd1102423424348868f0fee0a346898d158af20142689c6fd0f361cc43fb868f0d221e2c16580509a2319546104d0f82420a32684c7f70e621e6c37e8c770f1215dc2bc8d090c1a1ca439384b5047a343616b80509a1710a4254844c9a130b240284d0785b215e43c54d058df21c0c54d4d03873e13ca680c38d0716067c58047ed92421fb267fcaa9097a29ba67ec11d005533ee663845699f32c440fb4cf78f261be46274cf58df21e6c3934cf38e7e0d9a678c1dd0d8533be37f86e899db1bfc1054597897a165a458c919116133ae1ae85de99d31a4c3c34ce78cba172a671cce319213396261835c99c70f5428c8c4299c30d742f2480d92322032649c3d5134e324c4df8c9119a710b437e8cd698a3334c499489d98a2227266fc7b303e5337648c884d03d5336e306872c9133246444c4aeb894e2baa66cc65f0bd1216e43f885a99af1cd43744cd58e6a24ea669cb0f0ba1334639d893a999f1c2c49d4ccd8cbe18ba649cccd19251396272825e999b0f5428c8c5495d71c1c5754ccb8f2a1a243808c4e9993115c2e88cc7961e22e2662c361070930d665f887897f3018402f829517f230d418e41f38df607ca5fcc06100be2fe262fc48518bd330e62c876a997b2fac3884cbb873a18b265cc6a70bc1311630185e0922f128c38843d587aa32422cbc6110b2d0f561ea8cae8b2f018c02e8b6e87ab0f542cb89ab18f6018c02f87f71376245c4db8cbb197217ac3088603133e26cc4c58661197a26bc2038cc30e563114627c7310f0d31164dd8611133e101c4c58603136617ac4e3853f0ed624c44998919120a238c4818c4f0d82264c0ee8c4499871e4c3d489c7133614fc3b581dd198324cc3608cbf920a240a65ec7a70b7d32e665d83d5122e26dc3fb89bb0b2e26ac63d803100661c9c3c987570f4e271c4d785310a7e172c21f85e1066a01244d9835f08de30e465c89a699770f5448b89b70fee26ec2cb89ab18f6018c02f805d006200cc37c86fb0dfe1bf44e389b31326269c331854f197616fc4d78531187224c448c889911c632f46278387133e17bc2064c4f8bd6313c2e94cbd86520cd465a899e99771be44e389ab0dfa269c2a786fb13660f5448b89b70fee26ec01880330eae1c4c3d38c390b9626bc2988cb992620ca419a8919133e226465ac5ef090a0d1c2038364922f1ccc58243d58b2e0f5463e89bf196a32e439989169973011c02486a70d4a32de380879316d132d602380490eae193c35386a50e022da2659c605176d24ae381846e922f0124019839d0c650f5632f8597135631ec031805f006200cc27c8655122e185c3418681138e26cc3fb89bf125626bc29883d5093a267c5d9c60f176d24ae3d585be8fef195403180610f4a183437043d58a7e2584029876b126224bc4958919124e24b447188c111a216542cc8bb30ba6174426d84dd07aa0c941d281270726228c43887f7008605fc4c54bb38bd617cc2e58335133d245e32a865f0b2e26ac031806100be0174018803309f232cc30086890b961b844e387a50f5a1eac4df899b135e14c429f833508921dac4cf89311256127448c892d122e23442cc815f130e03741068bb30e2132ce32a806300c2011c02486ab0f2a1b843068cae994b10a42374c9f853a1db263bc7030f0d22de399862c8b2f22dc4df85970972310a63ac669068e31be41d876a980b024410c8c4105462e4e62981f8916f22dc2cb49a383f22c4c0fb47f18fe2010a3c7c6150b951e363c686e30f1d239630085ca91b3021406a48b78dd61bb44e185231345165e4d58031006614c429a8597098232ba2cbc9af087211ec63d84f9130e31f44df84bd0952267c4d3853b0b2e22dc46c847b13660d1c22b88bb11b624d4472860d18e9239663789c691b31e94031806118ed22de4e3853b1376101c2ca88d511b2246446d88b7126a310461c8993136e1bfc44dc7330dd1165e25489a7097a267c23d87310f261be43c3878b11ca26ec2038b930b2e30144d9834708ae22e4482889b06d6005c4c54c058df21e4c4cbc6030e51165e14a84a9134e11ec2cb899b193e264c62088bb18a230122cbc20d097a267c20382950952269c23d815f0b2e329446c899311b60b4443d89970fc2263a5c9c4bd133e)))) (q (q (ReplayFast.packedGroup 6 0x1bf470c4e3b8e6a2e0271ccb190ec538de2648dac9c6b12c41c34e338c1a1ca2718c26902ae0bda717c6011bd538b600b836c9b030a2c5b68b1b1b0213d2715c02f11961432600c7350ec630042784e2995e21d8269ac7350a321d8c3af842b1a6a193c32d80370226047427a84511c4f0fc468d4e259c36094a711c3591a5d388605082009c3f1a042ef4e1d8cc62bb270dc821126d386625a872a9c2f2abc3348ab2969f1c1c5a74e158cd22bb2709c73318d938463018a5e9c1f101c24f85949c1b14e40428c1e9c170c841974ae58e162b92704c4070cc61ae2703c4a90dfa1c9a702c9b112f22c02701c4290956380605084729bff05fc5744dfd8956112a6fdc4fd1bf310042ca4df78caa1b5a20fcb9f083d37d60ee82f4839b07340cd4df383ba23026f8c18117e9371e6f884071b8e28d26f8ca55046e289a6f7cac5080e29d26f6c6030c1a37442038abc9bd71c242f04de9995216526f3c86111862ec4128483f926220e441f4531824214c26f2cc9d18bd378e6f08a8308fe29c26f0c47d090a29aa6efcb5d0ed537766178d791bb71f5c49b4dd98e66193c5df875e9baf0d1c6644dd58b9623e457b4dd383ba088c17a4dd18c0618445394dcf84761cba59fc6ff167d373615681f89b9724bc3b54dc987ee0d726e3c23714c5371653a899f1b55370e30186fb0bbd370603e84529b7f1bfc3954dbd83a61b02158c2b1055e2c026ddc6070e5136e637f8db49b5b1bec6d64db78dfe13046dac2390e5536ce0748afa9b6313045f64daf880e0daa6d6c60b0e4d36ae3998da70a5a14ac5788b6d0ec126ae4d58050917f077445f4bed84761caa421c84316562ec431140eb97da03aa40cc005103136a611c87289b4f1ccc3af876305162bc26d2c1610f8e209a6d1ca130a7628425f6cbed15cd089e6d1822f044e27a26d1c9ef0456282a6d0cda1043e08ac5034da193d208544f54d9f9b3e3684550854f1525368629f85451521367e55c8a9f0a762ab25bacb75156932ee69b8cba9b3b0fac1fa83849b3710141ff8b009b33024422f4d979b2e27ac11989cc9b2f088410f89c89b2b051c07c4d93957213fc556464d8c9a18ba6c8c64d0c59363e4f089dd1a3e274a6c6c3eb0849362e4f08cf1139136261fa83609b0f0a741568a249a6f1dbc5cc8d369b0b2e6451a8c391465360e33086209b03051c07b4cbb947a22445114be5809616025ccc2ad0edd2e0e203801706d52c8e2bd83f90b02012c0a586a90bb611d2496c3f90d5215fe02585828af715fc026857a924f052c05349219242249c24e84a313b5249e53884a113a5248655a89e3093e29e2487c33106fd2436487890c92332c8c558402180ba008207ec07d01fa048a488c9d9012228b2487c90f1526123c4ed48f9889e047c22545178a2e23e2487c4870942275a486cab5153612244f1490b942a28442438a1c920b272c11c8a0691f3146c01b48db897a2336305872c918b0a5c10b82f49183057c11682fc917f0a5c10b818103ee22ee60182f491530cdc65d401b842e06040cc801b09123102453c59b12061b0a452c7af173120be2f6882e91131cd45c148818e12082a438c2bb17c9006e02a801a8033015400c401d80aa007200dc00d003500660068018803b003400e402f90e200ba021c8cd00851f9e47c87e68f8f23e43e3487f91f22222002c91100091ffe48887fe8fbf24443ef4829924220a2400c92110010c9e48c832680d32464034410d924e0432432c9271181217e493885e8fd724b43f54843925a22fa3fac87f0fe91fce43f87f2904321fc432481390fe204a3fcc8db0ff10ee646d83b8903f236c462481d91b622ea1f2c90507c91bde48586f68ffb243c37b47fb921a1bda1f2c8a707c91fe645483e4877322941dc432791020c9a0d7c843035d04e64108138821b207408647f5903e0432034c7fb00d11fce3fe80688fd71fe403440438fea010a3f3c7f3008500be3f5802e8fcb1f9401747c78fce00ba002c7c7000935fe3a0863495eb1d0457a4b13801e2c4a586c01116192e0e3d68b829a3b1d0412e4bd1844a2f425c9c60517250d4e11a8d1c83c301640f0416180ae05820b1c05702c501ee004807a8137003c04d4099801e02620c3c011030d06160088184831300440c4432f80260d4a005c00b065d102602d8408962b1cc458a4aef8e7e2bba00dc0070035006600380188817016c205401d800e007216fc6fd05bd35f63d48d549a13018c68447d18e721f425b9c70516e52dc63838b70884b018c212442780c6109a20fc063083d108e03184228843018c21041e780c2079a0f2c06103c907a603081e882ef017c0bb417b80be05ea0bcc05f02f1346e1de839e9a2f346c68b4d7b891e31026bcc15f044a0bda6bbc121052535d61ad85e89ae7325c3b64d71873618b26b7c3f907d61b7a6b6c6d907da1b826aac7371aa935ae1cd86950c5923c648288f090db1c1c4364b958e0e2e52426c919109923b649388ec9ad3043c18c4d678e02301a6b2c6510c5a0ef42e54d63883616f2326c64d006d1fb63f680429ac31c0c2b3878a9abf0dac1b68321065d07060e181c103ed35762a5876e8fd300bc46687e89ab7153c22b4d5989fe2a026abc59d1207240c48288d69247024410981fb18a6117a422c08503f51f8e0b9831a8f871f0c00241df83be) (q (ReplayFast.packedGroup 6 0x1cdc3b14f9183020d1c4914f8f8f66184c3974f8d8cee1fb27c5c2b5011a07e27c4c42b08a121a629f876f09ba0a5406f825e8f8f1f1c4344f8790b607ea7c2c6f90f113e0e04b845a9f0303d41324e31853638c25f7c66d17dd3dfe17d810505e93df63cb8c4e9ef71e643b04c6f8aae31ba7bcc53b18bd3dde3d787629eeb15ac58a4f7396a221ea78ccf1901793dc60ee88c49edf0d1c6414f6d827a05e2630cbb5193a31827b5c3831d6e0e1a7b4c3f109e93d9e0a081789e0b12947824f658ca200da7b1c45d1ec3331c2ea42ed80060daa0fec18101220d1c2fb80171a5a22e445e8bc51026216c0cc80bf05da07f2598c613070d22761f483608e370d341a78ae88e2f1bec37f86fd153e1c5c371820d0e363d5444e89e7047629a459886f5151d3d763b0875f1783048401b4b31958628ec5028181138e3d7453e83470bee1754474885b178207da44ecf550e361bec56186ff14761bf454f87170dc608344e3889d14d21bd47ae8a8f14fa0d1c5988bc1852e294c5e08f5f85122efc01b83cb0ebd227638d889d14fa3d7637a8335151d3d6e324862e913b1bf454f86fb15860d1c38d83290dfe28ec106823b13ce2814048848d030217dc00b81fb113a0da27acc41d07093d5e20e85c08e371c6c7aa4dd582260a4a38dc71b0e3a1b944e386f51baa2a3a7aac6f315ad3d4e13788be9ea307742fd86c09e8f07e47a382a10fd90de6291875f0ec60de401b83c70b6e17041868f4f828205da1bcc119023a0de27a6c73d05a209727a5c4a908dd3d2646f86ba9e8f07e40df81fa9e8b0cfc22e4e638f66398a5e5c44d089e04845e54f438b8a171c1e74f418a4616da79fc44d1e7b047403f42058d021782062c33517e2114c37280d1018a081279dc4751e730fd41af4f378946123454d4f35897236fa799c6ff04fd3cc619b88e49e5f016c02a836d13393cb629185270a260f545b68a569e57144c1ea8b909e53106c2e04f27861a080a792c6e71e471eac3b14c6f8cda0d0c6374f21885a2d9a78fc6ff19e53c763da8db09e3702fc78cc81311793c5e3da8dbe80f703a4071807a9e2b05d42dd43798f4e148c229844d0b8216ec37283eb07861c9c1bc84209beb0a746fa455b8856143c22641f183e2156a5b4c6fb16d13c4e1f7835c9e2314a43b14f0f8b7617041f584209df3088c77c4f0d98ae1032785c7b5098631ec30887270dc622942948b7e9e13016c02c86c0855f0abc781c66f0ed931ee781805f00c631ec2e04f078a463c16214844c9e07017c03185be9c531ccc7144f018026003c22e41e18336065c0da81e09dff1ccc0dd828b11493bf6373844c9df71c242f44ef9853a37d477bcddb0edd3bd6115822314c937d61348df49de710a45f84ea5896e143c7524ef18c0a1782777c3ef06bd39ce1168e729ddb1bec2f04eeb89f23ab2705c49f1c153ba611b82029d77101c24f8e0f1bf216742858eba910f002c44387e49d831bec76046098c12388a773c22d02be0bea734c29d1cd13b0e76183091c413b960a180f68fbf1f7c3f24ee3867e115a770c3351dbf10a4253844a9dbb12ac2264edb8e6a3a042784ed9836e066276bc42b0a3211323f3c42b0a322fc20b1c7e702c53b5626487ee98a310a42158d9e968319ec1a28c5116813b4e37f8b668c87076432186ba9da332fc35f4d9b80b6366a767c45f106e2252766c6fb0dfe28c2765c60314613b2639f8c6a9d8f12a43018d429d8b12d46a14ec3814212d406d48cd89922332644c0a1096a3222760c60b0bc1236e37d88da9d7f0a746e9c2691ba53af614e876e9d7312f43088eb89d7705545804eb9866a0e1c2e58383078e3ade1f484229d6b1cfc759c42b16593ac613387649d5f008406e4ead897a2fc2755c6ff04053aa62158d0b1d0201fc5d484ef006a1cfc1f7839e9d173a2c2764ea78c92172a752c42b17e13a8e19d8b4b8e162d2a74ac5011d293a8619a8b3c9d3f0a7474ec2691af13a6e2428e99880e317c083859c9d2f193c5634403880618ec35c4e9581c61372749c4dd0752137a748c86509bd3a3e00b83689d1b197c7334e8b828e13d2744c7090dd1209e0b087e78fce209a1d7c59d075e166273fc7331cfd3a1e1298e8590be21d2705c01706d6382c1b64daf802600346d7896e9d071144740c11100fd2e563028b949cff193c3b24e7d8c9e34ea73dc18b0bad39e658785d69cef19bc6de4e7587fa0d0c1b54e73853a39aa738c0a3110139be25f8bf09cdb17ac2ff8bb7141939ae1378e6982be0bda4c7c98f00a1399e30085e09ab3141c6ac4e65826604ac05f4e5b946e396c4f14df98a1237e2731c60d167d39863388abe9cbf209457381611cbb0ff42ce4e5b8a7215147018a9a9b7f08dc6df4e59895213044eb4e578012001c00080bc9cab02141054e038e16380a40cc06708b503b640c80ec9c031bfc21684b51c0120ee2ab883b1681394e32a8a1a9b031cd428c8763085636046004e51943619a450b4e4f9432198c50d407780ee030271cc7351c7139362a2845a9b531bfc6d44e4b9566198c558409b80ce026a5d0c853125e07e43b7808517412dee71e8af116f539262648bfa9c8f29a414b8a3a9b6b1bf425a8db49c8b015402c819a9c871c2c7004e41896236b271fc66914bd2dee39a8b7a9c7b1cd428f8b7e974f1bf45d34e198476) (ReplayFast.packedGroup 6 0x18e0308c8f1386018c65743b582ae2f22031c73119c61e4c3af40618b92014a019c05306c600cc19c403180a60d8c1ea89af008e01240198caf08760ce4018863720ca41a42e189bb0cba26dc35384070f52381c4d3835d076a370c2f789b2806332bc0318061006218343d986e08063014c0198363067210ec4e38caf19c60ca41ea89af008e011402489bb080e00c44db8663191e270c3d48bf9127a1b8c39a8db11356262c4c3853f0bfa127c3b88b8d1c5900c6029843b00660d8c19c8049008e00c43548961138e26cc4dd86690bde0d7c1ea89af080e011445486e70e7e1ccc4d589c30a7e1dac498893518ae32a420681a1134e11ec82248a9809222a437449618dc618ba018c05300660d8c19c8031195d24f63d4875e80631bec3018ce3006241642548d0b1a8608ec03f443b80a600cc1b18339195e1e7c37c893d0e4e10ec3748731192124f60298ce30b862df464848a9885622a20d0c53f09fe1652095c1a10e21014e65780531926310c4d3405f802e08b40cd405386c6014c22a805f136604ac37d9058876b26ec1ea83b5135d04ae1ea89af00a6172c83289bb080e41a44db863700be26cc22a8363137e17e409583b5938e198c64c906a82571c0482c405f80a60f544d785cb0c6e419483489bb136e017620385ef0cc232547b7405398fa26fc83189a70bd618344dd898b0c0626cc02989c7068e171402e8b371ede26dc39c862f0cbe174202ec3d5135e121430189b3068e17ac30689bb1316014c4e386f90092011c02285c5080e017c02e8031112a0dac00b89870256239c40e845708ba14ec04289ab0e761ba4215808301aa1c9406b412b87aa26bc2428347080e22541b588fd00a6271c7b789b70e7218bc32f8e7b0d81014e1a383d5135e101c242896100a624f42a28669201e234447e88951d32167436086b906d60d940e981dd03b20ed400b818b15fe175c72f8b0f025624cc3b9506d8d2630fa835c545187141a63278c90a0bf1c1482f506788961144255807ea0cb1954648506388aa324c63e89bf1887402462150618a922f7a5bec73116f938262fe8e08a0bf0b44101505d84de3dc282dc701206541660248ce0a0af0a8c7fd50558352064a829c6031dd93e1e7c388e8a0a3180c37d872ca09f1ecc6e7504d8df21e7c6d847c78e0a081a140c7c70501412e69e801891f712fc22641df8a16077a33fc8fb0cfd41263cc87310ec52d2638086891691411e0fd8c17982e065a822c3d5008a0124374846f0e7e1602821c1ab035a0bf2820c3b70762167a72ec5491cb940fe29f876aa07b1cdc6384e4d88fa393281dc9311072116a81cc719089540de29f8890a06b192c3af50338e7a1ba21eac3d5192140c62a78bb4a05f029c1054fe984721cb263fc1d51fd131ee38282c70f151566047855908b521462fe87cd802e08b43e643e3865221421ebc3d707c61ae262ac663193d0f561ea87a7195d30ee63f82f497c7077417e43d5995e0f5463d84ad09722f8c61d87310df210bc3744be398f612b4263898709862f8c031805f07aa16f429c89c7133e269c02380490fee193c4dd86a7136e198c62a902d1dda26ca816c5ef201531562f58603201626ca5f1c06300be0f542de8c7b008a012462a89bf095a1d7c60d8be298ab31541ea8c1a98ab0f54031805f0b7a31ec02280490ebe1cd462a8584a0570a8c585502986ba17a21eac51307a931562528c54a04f06ac17a50258f2e1d8a357c6370d5e1d9413382f4a04714641ea50219ea207742c882fca03f122c6eb501d961e24cc604501b82be32b280cc5ef17fd0ace159866f0ee5405e41b8f9ea02b02ac06d4fcf8e021ce47e750139446294c6f88a4a918b0a5c4628e859d0a0942808c7410c6523ee0e888fa9e071a6c31741b7836e3c0a807cb370ba1403637a8a069b2b044c6ca500b891a375a804c4290952112a5e0c3cd178104c65c8900681d7137c26d8131020603aa803c7370ec61d7c144802aa00b18ec1c58620a007107425b85b693271cc43cc8bf71ffe264c2bc900185961e2a7ffc7990e621a7c16487889327264c0284ffd927e26143f44f6988563da45d44ffb841e07da7fcc6e51fef080c1038149014d22761c3889d07053fd65068a1b142217bc1a38cc91fe7198450c4ff19532290c6e98a589fdf3fac0fb81f9030202444ee4fed93d2285c5038a1b141622fc5044feb96122a5261dc79718753fa60ed8b009877018c02f8c3a9fcf099c0f54261824204541304fe58a9e1daa7f1c4bf00fd3f861de839c9fbf148c7eec7ab0ebd3f6e08a80f89fb315142ca4c1b8f2e306a77fc7af1dfd3f5e3098fd589861c9a7e9c4c31b593cd63da8f349fa31d0434b862e9f9f1a4c3c44fcd8f2a1e227e5c143014d3f260a180f89f8f153c61c4fc58a76115a7e1c0a30ae315c42394fc18146082a13ec27d00ea07aa7dfc54f08b53ef620a86d69f7712e43ce872a9f73153c3b74fb78e621e543c54fb58a76116a7d9c7a90e513ec627683f90c59201e4038874837f06fc0da82f49f5f1e940f94fad8f6207ca7d5c1dd1f53101c360407380e61fca3efc7df00313e9e0e482e29f4b09ec17a4fa3841e0a8404b81f89f43304417b4f9f8aae0d0c22b4f9d8e6e1d923f0c20f052e1f827cdc6630ed93e6606c80dd027a02aa7cbc81110f53e5611e872a9f27))) (q (q (ReplayFast.packedGroup 6 0x27d2734c1dd1dcd37d62148a11041a10a421c8a590ed210ac8578a9b04d237d486384b91cb22a4c6cf8ef71cd137d610687690f4a1e9c54c8d9f0ede24dc3eb8df513e9431e21490af15361b94393860d041a10a421c8a590ed210ac8578a9b0dce2a648638a2b047227d41bc8df51b3e3bda863c429215e2a6c21c8a59153209a44fa88bf218b2da454a4439885242bc54d86e70dca10e454984b90f6a3c748628a110de62a744208378887310a4861842908562a4429f876f126632fc4988855218e42bc54d86e70dca1ea44208dab15322a5c3318439046e28ac4fa8feb16d2180c25e8dc98bc237242f2443988521b9c4208a99215e2a6c3d486e51f661cac2f58439097a4322863c769085210ac8578a9b0dce1b9410690c51526367c3b782f111fa431c54e87a910823ecc6d5872b153217ac54b8439097a198c864c75f14da18dc5ff50c7885242f2862c6e509721ed439550c3a17a2a72860c2c7040542fe34783d4a17b1bcc50850bb9c0a0dfa85cc523183542de3b190b585162bda859c5e90bc218141ae50b18d3e1e22857c4290dde2842856c56d07a942ae0a280f8a1530a1401b50a7851200da852c7630ebe428e1448af6a1431b9c582509f87162c0284ec7f30bd1426e3ca900682631eac098509984ba425e132909582263f22849c6e70dca1a743c883f50bd1424615d8202a04f0d1c2a78a6e978306b4813403180622f02098c0310261401e01890069dff00c477f4f5f80623d7a57bc03115ed3d960188f649c5300c47144dab806236aa7aec0311eb92f2e0188bca86f300c41bc4c018062300271cc0311c7134d60188d3496f700c45bd4d81806236026d3c0311b4d37660188dd88c9b00c43264d91806236425dfc031177d20f6018883c9c7700c471d4cfd806233f2015c03100552d5e0188b56908300c44204b8180622e02452c03111492e260188b8896db00c45b6488980622222597c031165d2ca60188b28806f00c401b4af180622bc2583c031160d14be2d0852e8a2f00c428b508f8a762ed2846c4290956113a845c231091e1c42844c7310e6a2ab2619c3f507f230ca843c73f0c59421629c853b1a0a1e2a028c0310af215dc028508380622efc32e508195a20a8c531507f945e0604557507d854607e2695c6690bde34aa83dc6e505d141e62dd85bf078a108283bc0310ace1cf46b08c7705aa2ca40528476a0eb1ec46894d658e66359200fc0310c160e041be84c9003d343601887890f0e262c0a68d0c963300c439b828904b200dc58c839909e52e360188709040e17945c685e0a0e708c4388507185ae082a837cd410d7141a608a8ee4a0cb0d141fe836a973b12b45ce4c238062308a831c48517694166151877293470a5c10d89a2a08b00c432a8d3f1eb90ba6018833517e2172c47c82e8a05b239c40e84850a8a2ed2815c54518e9408e0c085f70ba9407e1a3848d130e3fce663845e8fe70fbc1ce40e180620e6401b851501e213c2038caff0f8601c407087f29fdb1a7c3c84fbb822e05da7c9c63914313d2e0a6814517493cc60188b189e0f045c2dc4e9986aa11ba73dc671143139d616c82d7131d39ae2fa89e89cbf0b2c164898e972300c436b841b17222db43b34e058062007a6ffc4210b6d35ae65f86ba9ab30a74505440b874a102a68cc1571b353456256846e95e700c41cc8af299c7184c261837c99730efc1cf4caf88fa14ec2ca4cab841e2fa264cc20f044627aa649ca0b141209bc7f64c9180621e2c5c68786991f086414b8e6a98fb286c7f98a168a073564541850315410eee1f383bb084531ae04f847295eb00c457a4c49823a0a4a621c2d717ed30a62bb8bf98d321e1a5fbc69b0f112f260e486a4971b052459449c780620b6468649c3814611ca4dfc0311a2907f624681fc9377086481549a78942269a351c21316151a860188111006d14ce350804f0d4514be29780350a6522ce24488b283fb085c0fe471b80261c6a4dbc0111bfd26ce2f9901e935f198481640c5897e0312413c057104d26ae4aa8e04934f08c4655499f8cae3cc24cdc4851ce9262e3818bf6930f17bc7b749618ce21db2466c6fb119922a639e8d188fef1cfc6b547718df23eea38bc4a51e0d165e37c8716813704bc04d43d580620142024c7050dd1011e3858cd4808b1bfc11c8ed4806301240238045131e00c44cf8c7d137e165c62442f3850e3e4a031c2ad03ed01862f585ca806300c46484053854606047fd403388520ce2018c0310fee32ba018c03113360d8c1ea89af008a01244dd8063138e00cc02986e70dc60bcc4df806113660d7c2f78669191e270c39a8c290b0224c462b840d1e96269a179c05300c6271c1ea89af1376101c018899b093a17e464883d5135e011c02280490e661cd461489b7135624c449989350cc614fc5f58cbf19521c4436082f30b39018602986e300c600c41ea80470092180c03087b90e6632e2030c0330c06014c37183631c0e4162029c03300c60184018836307aa3244811875f0f76014c37d86030dd210a482c40538066018c4e383d5135e26ec2038053065226cc2f786690ee210a44d3848512c11dc64dd8063138e26cc33485ef00a60f540188061192200cc811875f0f7626bc203832911521dc44b0c34706ca403c44a48a987aa26bc242877198d6269a21dc73918f1) (ReplayFast.packedGroup 6 0x25438d520fa41e19a451a8b991499483e5248b991461483602586a8a4171bcc50a520987e6346a903ca3d0546288a902c0f1006d480e27691f909e9480654e8ac1176a29ea8ffca97156247ac61751fd855a28a28fdc735225a3b5c8fcc14722dd45c64eb848b13a51a3634681e322e147de3858474a3eb2ad44f18495151547ce52882ad147147c65288ac1159228e43388aeca3df13bc2dc813b231947b6528829d14cd47ae525829d14c147a68f486690cc62aea8f4cabd0ce22b128f3c70708dd479654b8545156146fe0a691bea3c72a7450f8a390d4627928f0c14907a9477e5108a1b142e28348ea8a10a3bb324c50f4b818f522e028edce0f13a9476654786f51441475e28a8036a3ab0d1c69551d3950e2a3c4b08a84a38701348e151d1a2ca286a8e7cac914f62a745608987159d47360e48786a3971bbc8e4c6ed141d471e39d8799170130461188c10a38309a48e051c584ea09bc50551c3809e0b928e0ca511472299c5608acf117e280a8dfc04d028a346c27b51bd8f5236fa8ddc7a91c3146e673f8289006e0ef431951b78de6286a8dacc5912c13d260ee86610c723d228d9c743199d46c68c18ad2a35f2b2451c8ac11be2280a8d5d1ab235b2a3437a8a1ea3571bcc8ca50139492404c4f651a989161204535519fa33e2a3a727ce4f1441469e1de8338a34b29243348a4c9fd728ac7f589f4a3472acc5578ab1145e2b844fc51a184a6293a8cfca7d08fe2a7a8cecacb14fa2b4454f8ac3068e1984664519b95aa2b1c53c8a9b157e25841a38c59181d395e72b893ea333296452a8a5f130e298a8cbc26904a546563788a0ea327013c16d51918ce21dd28c6c42b231a13ba73dce7b142d463e3518c5b0ee946368b7844ca3171ecc6df517fa2fe3af28c4cac90ce22b028c3c49115252b860c08afc95b32b6451b820f14c92b6656c8ae0a03f29ec5648ac1153a2b3c4f2901f14713e4655e89ff14ee28d44f08f911531407e048901ea30346048c2c6eb23071bcc50e518195a61bbc50f517f9bb639ca8bec2d305aa0f528bdcc591be145e63b7876d229e19a48a851778dea29028bac1c90c5d45ce37586f1151545c63db86dc89df13bc37384f2a2df044407b516d8c1a45368a6916b8de645a650b8a11142a288450d8a0d205a459256fcadf14f22a6c2428ab49d533aa4867516795ae2b247f88ac0a2cb285c5088a19130e28328b1c9fb1492297c6e98a16a2c32abc5248a5f142e3a744ee515f95a645763768a8ca0ff41fc4fc50dd8e0a0b1c86e515b8e6a2db43b251598e7615cc2795157868e303a730ce61158d45561138710a29b29ec8a68acea2a72b5c54e8545156d454655785451529453e5688a990a8a2aca8a6cad7153a2b2455b8ac1229740b44c3514995322b4455e8ac52286451e3388cc8a28b2b4455e8ff11589363e6c789dea2872af41a38a76a2832a6c2a28ab4a27f1d943af82870f7544f689e913f13aa1224541513f88fa120c4ed513d952629fc24a89d697af1c045eb513b86ee44e61e18338a26f42bc5f851358e0e11d2899c0f3023a098a788cb0d03ed19360a180aa8bcf1b8c30385e6852300d414842ab8e821932154c2a905562b9a452c7af1e222292898c17f0cea174a794c7b71e5144be1e183c90b8144b62158f691a3613d2895c6850d0e0f52894c53b090e115a893c4b7223d0f8e2fc822f03ba04aa1b2ccbf12821ae41f18364a24b24ac239835b013e0f523efc15d02be1f7a15cc04310de0ae2891cda10e21346668c82fa825712740958bfc9b67038c6d951218d12399a88fc60505d1446e1ea82d902962202686c9e5159e2e0c55b4783a23634343c1877f223b082c23685e89a1b343488d85770d3e26fa88dd11b0f224434440511b85ae0b646ba511981ea0f5288bc5ff122d44567db8b1522270b641ea4fcd8e621a447e64e99894e3a62227c44f11f201fa888c5a70b42112a887cc23089a439403f510d8146437a885c2d91f81442601080d6a20f0b3416783d4a20b18042f242c5858a0b0c1ea510399521672880c5c10aca108287fc2bb04bd43f608e828ca1f743d473350f987f205340e483d4a1ef075c0cd407782b201da87ac68b0d1a0f52879c1e50dbd43c634487a10f1935d61ea869d1ae943be08c81769ad718e46b550ed84da366a875c7db0039304625085fb182239a2874c7390d321e42873c037066e112a872c035022e10842dc50e387d20d72870c4bb1846113286fc69d0d3e0f5286ec7bd0f0d30466088710a1b70b4439e879081c3158c070475196a6166a130c3cd0ea2098401b4f8d8cf23e3285fc671136511de45490bf0f1111c62388476a1b3342c804811d079600da86bc07d006d2bce57984f0a1ab10ac5d48af395e613b2869c399006d434611c8e04a19f1bf42548ca4a04b148c3989024a19b1cc43cb8d6091672a6c4f18aa914ca293c51b8ab5052e14ec4594f4f8b823d3c2db50cb95ee170c08e8452a19312f43098cf4a18f1cdc3744439885242bc54d86e508720a5414e82ad14b23ba45154ff18ce2330c5fa4ef78f5236aa72cc7b104fd10e62148439218537d630185ca887310a421c8a590ed210ac8578a9b1bea12e472c8a931b3e1dbc49b87d71d3e28426facdf5085210e43b4842b048a42bc54d86e50e561e943d38d9f0ede24dc3eb8a111fe2)) (q (ReplayFast.packedGroup 6 0xaf484350d58a2e4352967c73f04b902ee04280baa59b004c00885d4a5970e641e752c382ba167a95dc2870ecd4ad63d58766a2a33e2425f8e80a283021405f4d6b993e07746b589328a6714cc71dc735230114ce88c91810a664aec71d9141157e2b34334864f1402454450e86f50c662a2c1cc851922b545465278acd14ca327c14e8937249a28728a0d1811c7614cc30a91410c9e18cc1cc8f3122b545063278f310ebe45443dd4e3ba56a46049658a1d1c761ebc5638abf137a256c29991e90b8e17ac30a8a010dea2a2c21585190fce3b7c228847b097e450454d8e8113c64a0c7f88cc917523da4498817f0b0620e409292c2a5974ad495d8a4f0a662b348f48a65053a327c49b87d7143a374c50052c9958a2ac46f786b8a3e347c450452b58a6647a495d91810b8e17ac30a92b50c6e2bdc28f92c9125e23b48e5842b08a2480c1c486ef0c422862964d2830a72472c215845102222ea2963c6ef046627a295ad2c71e621d9414592b52395466e9238ab49957465c655812f00ce2c32444c22113951b4647889328a67460496286550a66222430785c70bd61b449638abf149e299450e8ac7156a466c14e86f50ce210b43b68a8b126e146422584ab0fae3a7c4f152c7844e472c377842b0a32112c5048a0b1cf611ec9208c9e8da319543689250a58b19542898fdca587116c960c08b0e350f7e1eb83df1202315c60752a7a54e4a5209aca0d042a289a096c13502594afe03689b6846708ac11989ca9db305fc76c412d825a02fa95ec22901794aee2e28532a57342a487f52b78ede1dac93c866924ed4aae4768620a51f4a3c56a51e594f60d1c54e4533a30214cc79891b39cfe0a2401b8bdd87324042368c6c91a7514ce88c91b3158e2afc8c085c70da214cc2f5861517ba3cc489f4bdd94022874289875f0eca1ebc14481e914ca3bd401b86d3082e2f7451b51b3a3021b4430a8f31227e454675291ca8da31b4488cca210dde2b525eec3cf072a441c88c46d1a30204c4444860f0bd61b4455f8ac7140229e45328a1d0ce23bd43698a37236645049558a9a8da706046f88b1116051b462e391810262222430785eb1e621d7c3b286d10d921b4c1448037079e0e5488c829504b22f740a684e70b061ba4233844b23952f765d28ba9085a4a348aa891305e22f748a8896123c9446613281cb22314ad6215851708a23f8c22552b3829a0992958cf8107a91a1e3438d3aa55f45d412e5087857e0f52342c39b0d0a421a956cd3b0c660fcc34380e107a94aae661840ca55324cc3b552a79d02145c22852958a2e2ea2946d29509264a32952ca8b0dea28728ebc3d5072a00da288c51123ad1c6653e8ab91f522b42389c7190e2641e26c3cd871c8d035601080d4a54727d454a8c6314554a86541840714d5345637e8d148b5f16bc18d410982121f0294fc9f3030228a28edca8323b629aa94ecac3140a2b2c5348a3b14a62b845888cf8a5373fd450b4ff3881a0d1c7f95299947e27c45398a2719f2295294bc3f90d4d46668cc8a60a52b29ac24e8a82a1631c048584bc794522f1c4ea5293868e11fc66452918ede4a2461c9278a51f28dc1518a64a51b125c538528b87d60fe436e528994c2224451952878df21e2a8cfca1b0dea2a228ced19f23393306660876aa50b1be43cd88a895e71d0c5795283a3d21daa940caf903f549fe0798036a4fb28cc1518a609a9f30e43318d4ea4f70fd41fc85e8a4f3420451a527794be0a8c518527591da188a939c0f50ac613ba938c93118ae473a2bfc04f0afd49be62d8ffaa4db28d4935c9eb1ba62892934ca5315862b445028a69117e28ea933ca5115822b3c5018a1f147247cc0c0866915da084460a51d58de6286c50b89e91396281c0c08669043a0ab460a8aeca057498c8158ac114f62b3c54e91f323a940ae85e86f3205628342428a14a4cb1bcc5068a1b142e285450c8d1f11be1742931d25f15ad40ae85e86f3141a286c50b902b14293e4653b8a99143627842468f90a4c327a46318a06a4bf1bcc51051afa35e2b5a92ec42b240644b468d925b809a45ba92cc9e9141633e4503518d884201341f5918ca4af29845198abb117e27f292ac73f0c65494e39082391e9d4946798875ea49f29d457089f0a30f1a6c1ea4de39bc629b48c38a7ea3834704533524d8fae374a90fc669193d33e60c08cf8a38b471490f8a08a497376c64f52498dde2882923c42d0aba13b2922cebd1c7e1daa8f8cc9f141546be8d78c5923e10c7636a831ca2e3080c063820a9e6f45c479b848f14d9490e3798a16a46718e435d4d859b0a48cc5255241997a24c291fcfbb0b753e4e7c98a1aa47b2d444834e479c8e294a8cdca4f23360a74532523b928238b291cc2a3147948de8a08ad4a463158c91884eea46b483c3b5523398722932918c13b0b793ec639f8fb0a45f01f42264fb187363ec2916ca470a8a290a71fce3f14c548ae39f839b0abe13b2914caaf081a29c2913ca9518822772912ca971882277a911ca7713c228d48a18d2c83571b040d586b8a44327544f98df314ad2f8e52f8be313f5487e13d8a3c9ad3044c6b440d5847e035290eca431456296414b8feaa437289c5da8a30a4331b941055173950a28a464d89f2a2bf45cc8af52179a3648242b9878ca42b45dc504521394c60a5c51a52118306) (ReplayFast.packedGroup 6 0x133437f872d099213cc3d3935922b21ea4056847b0e32467c9188a471486292c8a58a3e9c370a7464f8e1b232d1c6654f8ac3130627145658a6915722b4453e86610bde0d1c4c38407233a0bb462b85430a8e240438c81dd03aa412a94ecac3253a17c4502536189e646ac3d4915926b247648f4902f233d4d7e8d58cd3242a4d6427991ab0f521e9c9ae919f22b24d1c9af936522f224dc3eb9360a6cb0a749b1c6f514154d8637a8a15141639a44f4535f8dea272a9aed15923b14b4e50a89cb140e02447265227a44e28c280dd13d150629fc52b89d5150e151480d906aa4b348c48b1c6f5150940be90a8d871a7224c449b88550fae458c64c86f524b1326652b8a0f19324bda279d15923561cd426680f725a61bfc59f8da91e6230043b1842d1a4a0a340898d03009a013c170902e81ef1cd42898c310ebe03dc69284f305194b4e8ac935923561cd4266935d18021b942168729170208f472491690dea4b4c520535d9e6246aa9acd1ab26ab1e949aa5159a3561e4c39a93591c7235048ac935b8eba3d729acd1ab0f264d5639a8d410caa3d726a6cd4d14fd13de9aa84f6a6af17dc50153559a364d3c1cf5353a6a617dc2f789fea6a729dc2f889f0a6a31bf47904cd18dfa33429a7c3c10b954cc633485ef26614d361e485ca9fd72a5454c89f50be23faa969ca8525a629fa7f4c6ff098e3fa29a5ce010432272a9a4c2951ba5469e2e591a70c654d1e5418a7f14ae2a3c50789d5053a3a7c6ed8c2ea68b1bc452053438de6477299ece4904794c8e601930e9b9f1ed42638dcea61f08649874e01841e084c4e844cd899a3804991842b1a6a146438f85c708954c8e70084cd267a18349a191598e6a1e4c6a08e39250e33dc3af864f15ee4c8c5e4811322b14d0e7988e00a6831a644e3533d899a380439a933d0f4e144c6188d410ebe193c57b84f38226046468184f307ce16f299ece010e6a1334308933d0dfa10b4983871f1e62300299ec7351702183430885eb233e4cf4542933f8dea285a99ed1d90cd248c452189ed147e291c51e8347080e077499dd00f11fa1b02918cde31c7a48c499cca110dea29fa918cc75068e1514695829d14b938f653586f5141903de61885130e6a38f45b68b1b078e48c407b532f9bb63a7a996c4c91b712dee3d48b7aa3df490c560518da31a47ba8d7c517089545b648086c09c0313348d58e0120571cec37c83669fd74a8c5888fea9ee7084411489cc917722ec7fd4ed3959e077455b89e51a1a3dcc4604e01899a18442e3932f0bd63b4c21691ab266612a4867932d06761cfc2278e01235e497c8f492649da7133430885c7265e46ac215933322da3b4c815523da47a0daa655c297195547068e08a50a66f2b3c3348ad6a41b01349065335a3d2198456553338856143c25c844a85db0bb42e84cc7998e175a998cc57081a29fa8e3c6f90f3e4a1c8e38786a65f1834266532d8dfa12a4983532b898e36e218ec7b10c26008411d8175098e036c2df901502920c72983c42d260e11ca988c15f018147f68fe8a40a60f11bc77784f6a5ff39ec51052fd950e19c454752eb94a229ec5018a6725fa28e2969ca5714d628a497e89f2a38f1a6c34c92fea0d310ac28c8c009a83196c28e875e999f084450e44f789da41a427b4aef84de30f46a08748899b4c448d8931114022bbc9758533238e29942668a4f158e2b3439d85eb00922afc51b92d316222b82577d31108564a92266c5c72622293c9758acd157e14cc39d8aef0c9e471c6b88a65143a09a430a8a01117e34ec3198a370d360e643828ccf07aa0d8416c878b0dd21e5c21592e1099a457e04e820a95df2bbc215915e95df14cc39d932b15de13c42768399260e1a6c90283d4a657145c8af50d381e2434a98bcb3710e54c4698b9310a6470fcc1cf5311a30214cc9889322a6532af4993ca63146a33e44ff5325957629845198cf913f94c8e39d8ba5238e4c8408985c50ec94c8657b828d0ec94c7e54b8b0b13bd4c76558815f13bd4bd628c92f4a6372a543308a98a32701348c953198462272a98bc42b23954c5673f8ba52627044c01b53119e624602987c29716154c368068a28a6170e6431650bb809a012c35250018f46400228acf650c56145485d4d718e761a646b850bb81e213ba266c4cd21754c265878c62a60f171469d53058e061ba28a8cbf122a22ea286ec70521ba1e42981c7050f160724889530185924bfe16583d4a5a74b4c55f52fd868e4bee67c8b1120454bae29991810caa4baa97cc13f05b54bde94f81f7145132e62788cb909ed3d6e3418f5aa5eb2ea48b78f88a5a733e451b50db93624b4c4ce447785a21c1423b4b158e0a436a347cb150e0a0134027868f05b61e32979c2d70f114bc63489112a5df05cc2de52ed85a62bd2621c70518854bae7988c208adf1cec2b78c769b030bcc6c052e9a4063e2243ec87d12c14b9e578851f0e6a4b965838762a5c7128424d8a82a5c30eec21183ed0c594b7e50a84a113954b761528d9a91f710ac47d52db80fa156a96cc3fb0d81487e10a81f899fb2b3c533921f14a103de07b84f284931cd428c8249206a1d7c0158cfd022644b47c452d78856112a96aca091d7a282a969c05b00aa26941a3836aa59f42a496752d18d0a1a1a86ac73f21a91a1e34383d4a10f19ec1a785d0857b))))) (q (q (q (ReplayFast.packedGroup 6 0x2d946b892af14424b0441c8a150a8a418c5068943131a315c4f48e4d139601149304e4d98ae11f441c854508ae0d341a78e4d011615644db85d2a6f329f40228a3aa6df0d342e852c18be227a25c1c347170543ae87580be96cb10149578a1b26aa2d92957c6f5080946763068ea69ae31c34998801a91970b543c544058e1a006c5428a0f255e4b0443b890112621014334919d151d101652b8a83255e27cc2f881dd187a1b049508405008a28a44658a8f0a8a4162465d3751ae110165418a5713e607743608405187a283c2689221266209dc13c827b11962a3a960c70d00362a1495792c10cd22a3c998d37523554b0654292af26de4b0296ec2a725b94b06386801b150a4abc9bc8a8f266229ac541854518ae20e442a8a57141e26844a689f3203601144ea913d0ba617442ac845b02fe4b0280dc9f3044628a494f8b02919726844a687e9005e23d446586450a1a185c80d5379a33a283a9bbc6bb186a0bf29b7c5f113e546769ba936e9ae32a3431b8639150e46746b8917d26ce0f529bac79326e738e49b8cd41214d45060af9140a55f283c9578a88a6df1bcc546536d82b616629b5c1570b393c46151820f1e214da60ea86baa4a31d0c928536781ea3fe2908c20f24214d963b7876b052a197c57a53618e8603d42788d7704c54cd626390148ac34b5c2b08a08a60f085c581523189861fba2b0ca0b09e61584510829d142e14e48d587350a261e9c7ff92e10ebe30c49188a1b143218dc57b8775022624c44978c5711da47446c184c30c220e2439386e509e948c651092ff206a394200dd307143a4b5c00d498f89921cba00dd307142e4c1c5049307266a263c279801b26b214e450d8a21142a282c4f4829d25aa48c449b80450fae39a44e5535f926220e4726498fa60e4cd49ac801b131d4d764f78ae11449263e5108e51205e286a00dd35909e62d9450885390ae615d43c9801b1286263450a8a0b1436263c23e8b2118fa28647fa932d13d2272c2f881dd19920d3c1a68e3904ce230443b883918ae116c57e808f2697022c4db401b9422285423e898d12ce282c50d898f140e06c400d89e89a7b3104629930e96cb1bc450f401b8be2077467c821710ae216442a8bc5161e207443b8b6500362f0c69e53478df20b5c9625335941e4c1e73e9158a5c31cfc28987a70c9e1d7a8bcc4c30c22165a8bbc64f1595458e5ae91a69cfb458c8bb91791cfa158429c91ab17024d5437a92e08b2f165c39352f18e4e4bb639786ff04794b8652b8a8f15120a74334877525b724dc3eb8ebf13e53d5e2618f568b2f165c397495f8f62184c20e895e9a13314c35146df8dbe342436c4e7da2c64b5c73e4bf785922fda96bcb8123553e3e11d84c91f1d4b163cd86910f1139f673e9176a423215441c8fa303ee07e490884569cfb45e496286f50a72295c5448e7d151e0a7492289370fae374c4f94e7d8de62a3439a8a7f14ae14e437c879325ae39249508a6b068e17bc4f981dd2676197c3308e7d150d4b5e3c98a5704d22a0c89e89d502be27cc91085f110f221ec65f8ca90b3213e43af86370c9e30f4969c661150d4b1637a92af8de64d545465291878e108a92ec735114946e614d9196a2f313cc8acc6f5151535ae3318d6aa27f1da48bc47838e0e1e0a392c72523714476327913e86f31e9c1bc47df8a321f7a003c057000d436616b911c84c309846be50458c1e4112570c5f115c1427634f8dea98871ab48ac4c2980624362590c739188515e63818c288adf1a4c2b787391f9e262c38187870af20f5431a917507824272452c7af114a2c845b64f1183f2025c04a8f108037418c00d52538ed24a4245dc20f1175212e242884aa3f71d0413151b9846e494a89fc7412371449639b913e86f312e41bc4c618922318241dc34f10750c7618e8dce8da7088c36947dfa3f6412a003c0070fbd447634f911c825717e409550e58e0e449208fc11f21c93abe76a8eaea0ef1c0c83b500d846e403228ac5630a2911de39e8476a1971d049574449889249723aec75d219535d63828d7481c31cfc0704caf89f632ba5c8c7b71721264e3808992a4b312ec96d51a788fe2ed28cec69b25d940062b69000a2b3173499a50358e6640d2899c74322653a662148e98a2171c0c8855083879a420a847c485211d30a639c8c289fdb1c047f64b9d8dfa2e72671c41d19c53d7e39b8f5e9b0f09146c3514b85ce4d2a825c51925ad350639a8d409fff1cd49624b818e6a2e027fcc74104c93cde3868f36924f1c047ff446b88d6249a5bdc1830ba51a3e2a28d448d0b1e54382868f189e4bc47db44f78c921a12279c4cd23564d642798b7b19a613da600ca7114aa283474f89d296f72dec39a87a70a2630c43af8c011a4a2bc4372811302321c9c27785bd09860e6c21044f7a35613cc39a84cd09ee1c6632791a689ef4d748ac91ab09e62dec9ac84cd0c9e13dc8cf8d3b0cbe011481744f78e6a193c2e5833325c22dec90a84f7268e1bd472844f78c9e1cd42e583331eba2dec27b86ff0dd23fe48688723070a42841fb836089ef4d1c69c8931267220e437a92d289e746ac39a84cd26be13cc37e842d096a11cc237930706aa13da279d35922b213cc8d587a90f4e4d7c05693610472133437f872d08f6132438c91692096292492c8abca0974d7c9b082392356) (q (ReplayFast.packedGroup 6 0xb5c3c853a584462722953c42b254d4e8e30882e8a70f2af49c58cf113f54dc646f9398a6cf05e408b811b08994cc625e82e8991f4c8c64752cf993a1672959c347080e4cea944c7270e52130411e51af8b8e46ba93dc8df1f5540a63068cf496b718445ad4c95992a10325c1c4890be22e0a7c3c347030208740488f8720453fb63d3872681ef1e9c07b4f8194a23bb63798a089da728fc52685fd13d9340e34b863499cb1d0c1028ce505aa3e02672c01b0c060814672857300361bec1ea869f0bc1339610287430036340c3018ce49a070b4c7f64ce580361bec9cd83d499c3299c5018ed314f532e65eb917c98631ecc59f4bc790aa4e025cdd3310e512c665cd83d495e7299c1518a388a2b0fd41fc85de840b1454102874300364e8c21684e925661bec1ea82651fa2072430590288b53071c2f045a58b4a16a43934515840a006c37d927a840b006c301801b259e0812271c35b1a29007e209801e857f2f1c53f4205840a1d0c00d86fb057e181c3d884e317360f5407a8cb9085a1452271c7b10c0e1bec70f8af3085a138a15fc20500364e8c21682bf0f6a180c37d85158bca138e6728726857f006c30182bf0e86006c37d84e30bc21396798825c89c74e8c00d86fb085a0afc2f2835d040a130c61893970b960a4c1b78511023216e215fc01b0c06006c10282bf1dda006c37d93671fa204fc2168ce10a2a130c80885cb09c616e41b785e4857f2bcc102c01b1632181c37d939b09ca2c64944801b0df6181c7e882bf01ea08143a182631aee340c9b0c0350525081658c801b0c0e1bec102533d94ba28bc7fd8a14a59f1bec9cd48cd8476233258cc01b0df64e9458c52b187e60fbc77d4b198036180c2728b1900361bec7e882bf26c2006c37d8fd1057e441c3dc801b085a1bec394933d19c13f462f28b290bc12c6600d860309ca006c58c8eed1e63072435346d18c421b443b64b198e862c64798876504c603cc57844e589ca006c30386fb2736006c30387430df62e6c95844e580364e9c272401f86ae007a272d387003613949ba87431fa20f3430185cb07924dc27e8c01b09ca3f4432892cea75329b45388a7720d629d29d3c6fb274b180c9cd538789ca4e848d55367a6ce4e1a9d1c743165a006a9d0c7a905e54e7e0ee88ba9fa34d9c7e883d4a70f2bd473ec69707a9392e7258ab892770a8c60a44e58e86006c37d893b0036180c37d939b0036180c37d84e50f721ca49c38e49047a180c73e8deb00964d9c35344e58036180c37d939b09c94e761f983ef0bbd4e6e2f083f70bc9428e12e90a30b95139600d8603270e13943018f310e864d3c0798af70b964e6c3b244e58e864b9c327939d0eb61394319539d8c9e39fc2e5939b8666429a9c3c01b0c061bec670534f89de340c1de934e89e70fa42df401b803615842ae938709e54e662f88c3ca6132b0c5688a6914762884502827b03ba060445d405395822b5c5678a3900a6280c99b88570be24c229cbcfa905254e560c0866918294dc6854825ca4333f2c1324e7d8dfe1d0c37480a72431158600d870d26e239f42b05335847605d499a53718036144400d937123554e4e37991d0a6e31d0c3d393710ec54e362e583c1006d2bce2888af2a5af47a43b652738bde46d2928ca9d158229ec4f28a0303fa28e2668c74304c930c63a187a70a2630c492882f30512429c1e38b1b0b7a16dc93984c702ed006e00d8cd125ae32624dacac1140628e40c0916692af255c4bd89b516010f361e6865ca6eb1ea49ba5389830227ba9acca4714ba28bc67c89f899334d6464c40539582287c5338a0300a628e29a8c3c5267f1b8436b81c703c94a263d29251200e147c0154cd399a649dc3b7520fa41e29ac24a89d2a41f124424f89d499a735149444c99a3b2334c9c484f30a72483c4988855193140be1c283830786108a64cd19f19324cfc334902ea6534ca45264c99950a47f464c523983f2373491c520fa41e34dc9038772a63b4c745304007800e1672669c01b0dfa334c3dc935126c712c45fd5351a71213cc29c801b271a12d49b1935100354e36010938909e614e400d86fd085a4e345b39362a7230a9c6cd5363a7164d8c5618a8f14d22ae45688a0513ce29f45108c43002e057c24a80791f562424409822301814d8e9b19391255f4abc5415363a6c6295a9c8d19f27222a1454389d5254229ac0af849f26fd4e468f4938b250624cc49b8cbf0fae4e3c60086f51f5627a29c7ca3f1f5627b29c6c0a104722122669ccd300354e2e9a98abd13f617f4539538980364e1e37e874312754c76558931d1bde16728dad1b5181d4e16107821713d14e0e3b283cf214d4e0610781f8a6ff167440a8d44a6fb237c57052e7a5ce494260acc150ed94dee160879f26eb09841795339a53e3fc2998c23b0995006e96b801aa07740ec6a252c184763b528d9c6ff1dd30aec77446578cae34fa7d4c0350cb9141e2838ca2931f18444c7401b80364ce25b2c5ef1f512ce66f180452279101632791b28037101400d933e8b2313e417a82fb04ce164459c876480371c3400d8b652356197c3a1935526ea4b045688b0523d14b069ba865f0e8619843348c4322ee18ba5b2c40516ca4abe37a8a1496cb1c3400d933116ca24c49578c09144135c62038d709c9b28e40228a7a9ae331fc3604b65880a) (ReplayFast.packedGroup 6 0x1d8a64dca3b19362b0a9eac895106e423a9e9c4b91fd94f463718dc8a79f19545d953cd866a12f4229936d80d607aa9adc341068a2ba260ec7b318394d3e280936ca60742bc22552a58dc61d92281c50315562adc27d8a8ca4bb483c538849913b5456639b9158a2bb1cdc3d391599e561d7a715cc3d192e34e2223c37106720d742238f049b03052c2be4d6d85963f4269fc03715ee34fa2bec57d0492160a5edcacd157e2bf45634533849214ca58fc6050b9522263af83c70b81221e1f683f90b7d107e30884bd20f5071e41885cb009e071c20f86d69063172c6b686e1083f0ddc20f482b842e060458f8c628a871bec5ed43498b8e1cb20c3c187105620c43e180430a860d2422b48258df6180c9cd90b28fbf0924522477f8de6284a387c6f3140d18963bf8781029d144e2a7853f148612945234215a04a306c0e7c11d15ed058612485330b8e402400d4135a2b204d451b8161254906ce9e58a7882c3092456a8acd0a722b1c61c893110722b4c92e8ab505ce10c421585190a2611ec10a870f0bd611ec1248ad5159a14e45638c39126a32a44998cbf125e23b455a8ad30e6a198c4de895b09a229e42f78407157e16542ce8107110e1afc444857f099e4a5c0568d810fbe05840e781b3104a2bfc1d486249b0304942c183f50bc5222638384650bc91f7e53c897f0a72092454d84cf015a209c1e883430b061fe41c48e8a842b11ec218824915aa30e449a8ca9126632fc49888390cc626f44ad84d1042a101c53c870f894e12fc6c08a9a8a27146439a824920963b5c3ef912d224a044457b4215842a165209ad0d322b204d4289925d22b9144e2899180826b472c8c0842b0a7238ac3778a19140e04d461c85f90e1e2b8c4988a0d1072447c25384bf142231044e54135940e10c429c84d1026a47a49418931126624d45f58cbf19524c0c50687e708f612fc4448710a6073c2450c89432606285209ac42b086214e412484d11432250c4c68a07142a393c61c8931126624d45f58cbf19524c0c09a8a0d0e2211ec88f5303893a101c64082158d7216740838886826b08541108135139612fc88f527fa23e2832715c249249133563838cd4910f18ec31e8e2a875b0eb44434d819882278a289c7af0a2636028acd18122b2472c95251598e6a09242158d350a321eec2d3911124fe1f7a674c70119d1434e3778a1a82c7049c08081629c731c14168878a9a8335840e48c76974b013c9818ba4900f1a448df45738df21a4c6224249849215cc8d5473b84de417440387488ae70924869801b0ae61cec3c98cf7250e2f5c3499159028a180c71c8d4126b64d3a8acc24921a6006c2b9873b0f262f5c8ac53cb8bfa28029e4c85f232d49ee93d8c62a78f23b431253c594be29cc7d589fa886f0ca421b52e3a5c6275424989daa6b34d6455753bb9506295c5078e9d13a94ece0c08198a74f1c145eb91130f154e3634487011ccd44563829115151134667bf8d18a623076c31e86baa60b03cc57b4e8584d20a640cf8e851ba54bd66cd86c09b7b199c6de52f38026003c22e8972a5cf18f40ec86baa4d749ac50352178bf217ec4f84f83955e17b455945478a8e3e0a904cb1115c115d62018d708ae715cc2ba9159a2b20f52902c6030bc92f561438bd4a3af17ac2f251bf8e0a4bca8acd0d30492006c34f86f918894376203834317fa4f142ce50d3a1a6437450e51518be2280286ec24922b1434e12491caa0e34a845444f6f94fe2a245358f6f15093f8e0a2820a979f20f45d942db8e0a41c2124c249066a0b6a56eca47139e2f3c51e477ba40a4a5216dc51704921cec16d8fe287672b6456e8a1c85b70b6c1d9873b0a324ec43bd88cf2642047473f477b8ef64b9a209c41307de16e4066837e8767092419a83b304921cec28b8fe2a0d342ec0a287909fc710ac8a843b38a2e1cec2158249066a3e245f884bf1d0213d42b982491fc60e7a1d6c3b3075a1652815c70119093f8e01a83310856112c7f18f889e2b28bc4e6931114492e9638293a6849341a4815824923012c9621584f11d023e22124cb25049210ac39d8519174a13b48698f14a0d32c9486a82489e2b10ac28c92f5066e4c52467c7991b551e3e76b8e7f0efb047401b477b8ef6233a224c4bb1e290b6e8159180849340ac592824927764602124c5172056092439d842b260a2c9481582db278e460216dc78f0e7610ac59284ed205611243de877d20d2482490b91bf21ba0b6a834d3b3164a1df4266902b0e764e323bec78f0e7610ac59284ed09e203cc07a91d6889340ac215873b164a13c427693b30efa13349c684491dae1ba426783bd0e0a193401b810f01a91df659290690f1e10ac39d84f109da03d49e4877d19094f2612e90a7072a0f529e3c79920d11e3e3c7902b049309248c0478fa0564604027873b08562c942768d1b09e24ecc81593b102222bdc3c753c582ae31fa9c6c42b1f12112c90184cf00fa4e329e1c07d264149fe19b927f22592c96815918108561cec5928d34a7833d7c3b153bf956e29445338e9d143d4ef65678a03187a299a9ddc79720d109263ca8248a77330d47b853b794aa289c7b889f0a76b285450d8bfd1419001e003836aa7671c0446753b18856146422853af82ba0bda991c297264639a29d6c6f90f3636ea9d5c689164d0b5e16b90b0a74f))) (q (ReplayFast.packedGroup 6 0xafc18ccc5327b1079e18c831f038a079a431c863294a0486399864f03761d7c0908036a94b1e4c3d28a8f15125294a57865f0cd23b0454254af8c9e1e9454487a90f262a3c43194af25b62902a57d4bd0e663394a57839ca97f081452052db941e295c96d8c9ea97b1ccc31954a58e325292a5dcfab192e327a38cc7330c061c62a5cc7330e3152963c98a8f00362a145408cc113e5218ea5291ab10c6006c5408a8513e652dc3c98cc1151d52de3998b1b18d9330653585f70f4a1ea43d39489151241c452b81dd0cd23302a52d1ab006a5292a5ac81d211e2a0a62cc40d18b23f92a59c295041a2c5a431d1ab006a1ccc3018d3f0e31207e12984df103e218a615c35d21c630aa8bbc4b90f62165a3c7c61722ee172c19b86f315ae1ccca5885190f1d52c62e586331fc252be1f9862ea2ef1bcc8bb8ad6a95b172ca4e8fe1202152ae396872b0c261ee2a54c6d7082a3f8431840e181c23a2aa53c7a7265552963088d3e9737180c5cd8b689bd734bc6f583f70d4d528e37d87a917021ba45ad8b3b085d52863d3875ea93f04fc09e820a85c701341714dbb8df636eaa4ec6e7293718bc1f98632a93318bc31a83c1073922a63c38789115205341ea54978e820b34132549580fa048422654938dfa0d6c28a90cea1cf113403e90e6a9230cdc01b548f84762e3aa46cfab14d1495692a948b877a00da6f2cde5211d52263d38793150614fc5475475a8ea2a0aa43d13d139628545098a0b02be166446988d110ca0bc443454858cd23f92a41c42f165952064c5917d2163262c94390b1137d51fe4818594a8fb286c4e58a15141651e4506547b957229a45689479880e50daa3bca0d234e2842a36c50f17513c662418f1908b531266248ac0a5df2a3c5418a8120e206828f3c7b725dd43be69d87f30c611a5e17f90ee83970f5434b81caa26b44d4a0a91e69e6f3cdc54d89e3091a29e2971cc2321cd4a362b48d47248f04f42dc51f593ce198c4ef51a9a5c647d28cdc3c10fe651b224bc9030d7d12462488a8b251a46a49238a7e8923124494691a9092e491c536449194f211fc248919b153551d68388594a8e72b5454d8ddf155151c62f0939b0d4d51be3318acc9a972b544f18aa9146e293c54d854f1a962e62a36c62b0bbd51ae22984510852133aa34c60d1c0d519e2a78aaaa8cb1e7c59f5463943651863798ace98d71b8c3738c6aa8bf12dc5f8545d90da1b8c373941708e5516e37385eb05d151663778a0aa8af1b8c0145411a82216daa2acfb916ba3efa031cdf11622018aa29ca690492296a974c51725d15146007801103f625a297cc5230ec5400637c90010f3a2fdc5fcc3d50ad62fe2949c54f252535068ac8731219a159c6a088a523264be483c51598e6e456457b852905121d8a8a3c54f228d513e3da872ea89b1da43ce8596a897193c399875f0b9651261e48f5ca88f1ce43c45445895a3fb2969d2d31511510e8c9878907f21e2aa20d29d15a150fe1e5844a85c7013c171543d8912328aa1dc9dd157a2abc6168a72a87312a41ac860b15d63674817543782be127c2cf4063843e0604031530b8cc24e62329c7330ca64c2aa1acaf10ec950ce0c08c14a7931ce43c3413981ce054c14d8551011e4f2409c4cfb99f6175a6efcfbf0a9e377aa18c54f18e950be29f8b53034150b637d86071c3d50ae25e8c1c9eb3130c7ac50358a4640d29cfc2a304f64e7aa14c41f102d3d663098f58921f105c48754278a461132981c47b09164c0a5b0c4b716c15096416868e99b7336c8d64cad956e140c6564cdb99b6506c3039424a8371ee45b44cdb956e506c25486fd047a336c0295425956e506ca11c6fd284312a4a0fc23d0e5950762f2833b1b31506e2c3889191222a726a4c5211a9150660f286dea82f027c58c54158e0e11b42f2431783ce0c5a389ce05070d0c7637e86ff1b9e05d418e9335009a1c4a662ccc5009a3674a09c5b70b7e504608d8176a81f42bc2264673871a19cc310540d935209244e2540b8a8a14ec51d824914593a4e2e885d3068a0d044db8ae701d23a4c57f4de99bd224d2a04ca31147619a481f5407a7aa2e0a2e7c1dd0bde101c00b815f0b3e235446b87c9113232fc626836b0b9e2d92a02c669280717bc80e540187962db29ffc5c726654ff60a580daa7f71834827501da03a10329fcc4b90ab54fde39c862ca7eb067c12853f395ae14fc555539d8fe618b2448c9e514ce224451c4ceba73a33aa6c9cd9315ad4fbe9f788ae91232b5c8a993ef11213c6e4f28a03156e299c51c8aab14f62a740af93d9002e024478d53f1902602fa9f7c93110aa26ea903c93110aa3732656c9e514ce28e45468ad71556057c24a853f195a40da345c35d21c6013c3454e479c8e361c903491192222a429f6ca2d0546296a345c68b21e5481637d9204a7d709bc3a453e98f6212b439353e79e760d7c02680a498932b5c99b876a87c3220c44587ed005e0f840d5425f9892097a9e0c7370a464f025e3c89105462f1c4984ba98e862ea291cca2f0a7e28b265dc87305e221dc42a8cbb1c1a48e29f2c737214e097a9f1cd39240e1db29f0ca1514ba28bc1519380a7bf171c8254f3b895210a437e8f3aa7bb01340a593db86be433a227c429089d3cee79d8c1ea7b302442448fb49edb130406e80d908a6046c7b653d79e56) (q (ReplayFast.packedGroup 6 0x2a2409783851506021c04d80e5151e09cc25884c9063e1844a3242738f3e2fea072c38515062a144f98065151217c400d8a8110c62a1c29f8ff1253e08dc6338863150a01949698a8713e62a241c28a830be2006c540853f187224cc65f92e71fe24a7c53f80e50f5246aa072c863150e14fc61c893118ae4dbc49788ed200a24d4654894d134225c46df932d08f627546ef934f01162bea04dc9f30be21be437e86ff151e367c99c4087951604bc1c28a83150a27cc0328a890be2006c5408863150e29ac04d80870df21bf45478a7f205a3dba04dca89150a2a1c3d4879f151a2a3c68f853f11fa0bc4941408795162a1400d8a8100ca2a2443192d3025e0e1454192a1165229ac4f985f1150e25344d089710e5611ec04d8c8315fa44c47b7834506824a7c70c89d5141e005c11480871106039449c8155845202fc05e8155257d0396405880f11da25048028d5e810f1fb43df8155010e01b407280bf0fd6202204dca8b00ca2a1400d8a811512218c969812f070a2a0c9508b290e5611ec53589f30be22a1c4a689a112e2238447388e918ae217c476881116a2207405c885b120240148478d1f14fe38644ea80171c5a0bb48328d5f0642220c445887f10021bdc1148b391982026c05e80bf00da05544db8196813707b44a689a1010a026c3e28a4104a609cc138802e99833b6473281d0967327cc54289a112e228a48b98b09011a3b643f64b2994d627cc2f88863150e083411d823713aa28a494f801706ea2b821c2ca8513e6019454485f110c6006c5408a870f6a0afc54791ab22b23c2c4528a6b0dc60e143958f17041a28a48fe8ae116224bda1c2ca8508f6330425688e714fe207481842bfa35609fe39888a4825f2a2c0328a8913e62a144318a8714ae04bc514929f15c2085c4748c5710b6240413f81f719f22a3c14a8a41057e1e748ac91aa857f1be45448a5703ba2a142f892d3150e48cc546879316522e92097d1ab1516019452b82bf070a2a0c37f8a8513e62a242f8801b1502218c54387930e6204bc6da89d51c0a2ca448089071212315c65487d719064884734833b04ce0a543b19085250e13e48ed8577096218448174b29951207742f892d30d824d8c838412f8e621e4c1c286ff00ca218c5948a41174a0a5400d8a81150629fc29d8a8513e6019454485f110c64b4c543894d1342283c59c82691d0a374c664887710ea20e442f845b04a604bc033871a974b1cc43c9880390064a1a594c2d11c72200e3c490bb0d4b0fe42be46978e621e7437f8d61095a159c16c872b1efa07fc5948470870b1e7437f8a8513e6019454485f110c62a1c1c2930b1202242462b87d719821c9c8d58a0f0c221cc48ac8f6f14824d246b043858f3a4cac4ea8769150a27cc0328a890be2218c9698a870c6e18e4546873122b21d845208a0f22f229ac1c285390ace402c53f43858e621e7437f8a85151217c45438f7d0f162e9485d86a5052a1a5c4438dd3262e330215fc9f300ca2a2452b81dd150a17c443192d300362a045438a8f057e2404498930b246630e464f8637151a14fc1c242bf80ca2a2452b8a8f13e6077454285f110c64b4c00d8a81150e25344b887c918ae44c415f880308f63304541853f1872353c4998935126e18f465f8ca90fae37c47d589d5265a29aa6f8c53f02be4dfc9a793911cd1330626184ad1edd200e0328a8914ae1bfc4f981dd150a17c43938db90c22275402f8a6a870b2a0c8ae8a40857f27cc0328a8914ae07745478a850be2218c5438c572356320c19d82bf00ca1bfc54289f3151217c443192d300362a045438cc129121fbc3088c3921a224cc1c28cbf25b10afe54289f300ca2a242f88863150e315c898883914ae2a3c0ee92d300362a044a6897108f652bc54187b90a7e330461c8d4f099212c449989350c7a275453f8cbf19524d3c2ac92f480cb01943d291aa84ff27cc514929f260d01968d580651e6637c4542929f145209fc53f89f300362a044318a0f0c1a1954108859719ea413c6be82bf23fa200a6f8ca5704fe29fc032801b15022a144318a29141e18342cb8cf520360a8c401cc5b151e4bf42b6c54f0ee909fe03286fd04fd019600d8a81150a15b42568a832356200c547853f00ca2c3c499911480cb15b42568a8300362a046f891ab10062a3c29f89f3298a29ac25a89d5002e2a142fb847b10c62a1c4a689a1181e2fd41a28341222a24c449a8937101a32a43eb8e6314ae08b40af80bf0182166403284f9136e401c5078e31148144564318a8f1a8a2a1a6f8c56d13e62a14a628a6b0bee218c5438a29222a37c45478803235544564f9856d096a2754514821d150a4a7ca628a6b002e17dc1bac37511d115b6a628a6b13e6006c5408a8514fe0d1c2b68a291f0e408c4ea88e7098e52d22b6c863150e006c540847b14fe27cc54294c514d617dc1a39147151e1be48d5856d099618346d4456d8d5a1cc47ba880707aa15b488a54c588f6006c5408a8510c62a1c26184c90962184c5418a7f0a760c7c59f91ab298a2a3c3989044a98b2a0c4ea8a5702be46ac32a937f07f64cfa18fc9d5063e27caa61d47902be134c2ce54c1992e30e2a57c47b09861e742568a6b151e50c453f486390c646aaa52c6f90f3a1c9a5e9c5fd045a0774137829d17a61f3218fd29f1452087451489d514fe) (ReplayFast.packedGroup 6 0x116c503808528ca282c734829511022e92057c3c90dea03dc50a832d14fe28644318e0513d228444e584832356093c510906b127224c449a8937116220e465487d708ae0cec57e8a1309f632bc707859907f638f4057843707012bf651082051702282450581dd053a3b9a196ca111b4615141248a2081ef0f2437a89e91422218c4e58483128626348d5824f0d5a1e9c09080f704921be43988a13114a282c1168afd0a7215442a68cf70f162ca42f586030c22285c8e88e3d068e239c474801706592ca60e483c90dea27a44e58a0b045a1be48d587a71422120c4a1898d049e1ab43948727047a130c73a82d91c7a1a745ab8017142e47441a388e711d20cb65a8881d01720da422e8c4d065a4d2a57ec3c90dea46ac07b86f90f4e048450888631396120c12786ad14fe1c9c2618ff5150f372450b4a7f87921bd450888631396120c12786ad150d03de8d587a7024245641e486f51422288407b83c90dea284443189cb090627a48d587a722b22824510894d140e093c3568a7f150f180c308929a94ff1bfc1e486f5144246ac3d391591412093c3568b3f0e4e282c261829d1b92477a4a6c091043a31046298dcc81ef14e42a780f7142524e69af906a90c70f2437a89e907921bd450891ab049e218c50386ff294e011450a8de31c7a24e4510854518ea29fa49cc3c90dea218c50380452356529c6f18a15049e1ab412487931b4636a43018a171fea0486a5b812090c70f2437a8a112356093c4318e3d0bfa24e451086f9129a29fe43f8a16929b1bd41248a130f261cc437c8a11068e408c473881d28ee423c29c8a1519ee1e2c599865f296524e612783c90dea28444318e3d0bfa1ab449c8a17003639449498a1292730f2437a8a1110c6233637d887f8c063722431d1ab07921bd430884c910d6288443186fb119a3fb45058a1508fa22bc2a2883e90c7093c1e486f5142e17c4431486b8df21e4c724486387921bd400d8a13142e07b412786ad1ca2153c661926087c30cec1f047eb8a76318237bc7c910a115b62fe94ba8a874d6458891a28a63174c9e243e18cbe370a1bbc14d0af9093e1e486f51436093c8d542d790962a72127c3c90dda1bd432a8a1d0f4a183412783e10dc61c9c39484c71062071c11d81e4849f19541e486ed0dea28743d289cb049e0b5c689860d1c0a14c41bb85ca8a6318343d28f0b083a130c6624377849e0ccc1e486f50dda28743d28d131422120c9aa8655142a368c26a86e306ed13563af85310ec10dde30686550f4a1c9c1bb8729041a27a416b8a171a262844822933f0e621cdc59f8a211412281c1568c4118a62c2216bc60d0df62c7c0f983710bc9093e1e486f50dda28749aa8a130c1a195471e83e1049e172c5c383e105ae1e9430686550b961cdc3b38d2506710b5e3d2860d0dc61ca439386550b960b5c418830b170e1d9a1f0c60d0f4a19543af876107c24d345b643e18caa1e943b0875f0c1a0f849a890a687c319543d28d0f0ebd093e37a8a170dda28743d2860d28961b8c398873725fe2884504824f13d21bb437a8a1d0c1a1e9439386550bee4a4c508944501c9093e394820d167e281c4f482ad03022c242fb8b110ba501de116801700ee44c41f089b71d2603a4135819d049d0f860a980e7018210cc26e43c9a39601921c2c63d033a188a141c7c10fd20ac43f6886b033e0a0c128436f9e56306a18fc1dd10550afe29f8c38810f0dbc89c4065a3562a2c03280871512181c37d87a51f5e150c15f86550b960b5c418830b0ece17941e4837106710afe5458065010e2a2415f82d78c0e1e947e986fb27d2372215fc065010e2a245458faf0f4a181c32a80e59062071c0f2409b8ad642b2043c09b151e0924540808714ae2a2c03286fb01ca46ac50787930e62165c23d82bf288a3904a4090b1096a2a0c53592a114820a544ea93bb02be21d443d885f1952465c2ce84d528f10afe043809b151e2a2c8d5879301ca1cc403286fb057e0b5c9d3851522350afe54580650df61ca411e81df9c6e3722072c0650c062a2a04dc0651516180c54591ab00ca1bec07294451506026c4998cbf010e295c4318a870cc627cc59d8a6b034b17f47d540e580ca46ac0438a8b10c62a1c33186fb25b62904672842f218d026e0438a571516218c543866300ca327c61c8a4119ca2a042a7853f14fe2a0c8d586fb0c065112043ca8b00ca218c5438087151e198c04d8a7f0c0603948358a830f6a2cfc8d58b8122b22a048fe856c81cb2a2c0328603013629fc3568087151e0b9c37d8863150e24d465481a5119a08ec6e78de31f662a0c546854525de0394a5f41a5926220e454580650c06026c53f8087151e46ac3d48b8116d22cfc540847b145235347df412fa0d6325c704409b813646aa072d2a114d618e454186630d5a25344d08c39125e24cc49a88ed197e32a43118e090d7e51d46fc819f034a077a04dc087151e2a2c03286030f962a0c4318a870cc61bec4a689a112e21ea45c08fb31676386459f8a81041a27cc53592a113aa483c514853f0bfa30e4498892f126624d442a889911da32fc1b28ca91f1638b48028dbd269e0f84190800a810f2a2c03286fb0f3e180c8d58731010e35b4858408780ca2a2c043879f0df60afc5cd4087951601948d58731294501965458863150e006c5428a8100ca)))) (q (q (ReplayFast.packedGroup 6 0x17e0ee81a512021f2402f4d6d8dfa1114399864f1a9a180c6b6801b02421e4c3d4871f0f4e368c5918e13293a18bc1ce86a9006a0efc02581c901f23fe49904da38e663bbc6364b2388de11d40a58b230b020fc43164d6d8dfa35026a6c6fd29723506214889a9a63452c7008a0a9a2714fc6a24d078e6e429266ac4a900e124963808924998b0e3484f4379888a12e41bc872a9987272c50892ff201533064e7849f148d328e1a38f61176931864fb854f1409313e7c38a10988f27a45088a07141225344e54bfb855a2c2a5cdc04d00961aaa594cf751652201c8894b5794b60a745224b3993fa27c48ab89f49667284450a8da3141634f44e54b299f9a026c7db4afd89b2465a53fc789029a313a49cc2ad23211e9654a854f1545111632a860d0f4a172c41886e3088a1c9a418d4490ebd111649c88310c1a19542e587a50dc61ca4072830b0ece111403849399062183432a85cb0f4a12e4795875f0ece1b8c394830b22764cfa418c6550c1a1e9437085cb173e3d743718727106212e489d48df8a9e34f2458c4b10c160d6489a486383ba1ab450685fd27691f5683c8035023637fa32bc60f0cad1c6619b83ce8d2f1e64382873116e60d4c35287888aa71bbc4f4450582ea13142e044958a464ad221bc299053609ac876424783ba057c330930b26ee23fc48488ed0fae188c1238e6887931ccca1a407187921bd43768071143910d63988f7a8867198c6984283853a309c6ed8ee684e71f54a3c424f8a76328a102cf79120606920adc61917f903de3d7876681db094c40c80ec815f37a475e40778af22c8468383d480e3093c35683c90dea46ac057807104921cc43c98a1300ee272c07b8261142a08149bd89e90242282414182731c7a056c5038c7b1b7e0bce11b82c708d20802139c3c90dea093c35691ab015e01c41308a15040a1bf42588272850742c44c58e5e82b7005c12785fd080e08741e486f51432250c4c689670d5a285c63e8ae105da238447388e9068a23b44088b5110b640141c28e2d161210d415480c102b62bfa130c7930dfa511425686970c223502102c3c90dea01dc03891ab0f261cc405786fd040a180c858898b0e5239d411e420587921bd4505824f00e2092450984fb00ee272c07b91ab0f2602bc50b89e9045a173c71e861109624bc203bd1ab00e21e4c057824f0d5a0f2437a84b5237621ac6da8d4116d2282c71e89e90242285450b8c7d2716069446f926080e302bc8d583c90dea01dc42d8071139612d44f491bb1416081450a87a722b2529c5b48a09140e33e450b4205849e0f2437a8a2104c224cc65f8205015e1bf403b8071139627a442d81a51c7a011476a8a07041a0a8c5848b3b142d098610280af07921bd403b8071139612d45108283142a09843b69051047624141518a0a850708141e486f500ee01c44e58a21015e46ac3d391591c3247c2102c0af07921bd451091ab049e1ab432f8e4f0506394203bc3c90dea288405791ab049e1ab449b8077142a0984102865f1c9e0a0e5ca8718840b0f2437a8a2100ee285449b91ab0ed614fc5098205170247c2130c24f0d5a0f2437a801b1ca240fc5094077926e23a405786fd2356093c35683c90dea1e9c8ac9445095a28242f586030e56285c7289261193e08dc505407181ee0f2437a8a21015e46ac03b8071142a14fc5098cd5003501c629c80af0dfa0f2437a8943131a259c8d5824f0d5a1e9c8ac9445095a2da450485eb0c22133450b8e511c7a27a40908a13143215542a98071193e2bb45058dbf140d01c612783c9126224bc62b88ed190644c41c2900506760d045738471010a01c207bc0af0dfa46ac1e486f5092a126450a8e3d0c22511203bc7d707921bd405786fd2356093c03b8a130036180ca228a1515fa27a203bc81307921bd451080af0dfa250c4c689672356093c3568077086613ec2828a150f4e4564a2284ad141217ac30186110e56285c7288e3d13d20484106876b002e2864498892f018202f47f88c5710ca23b4094817f070a3a4a03bc82110b602b41e486f5144202bc8d5824f0d5a01dc17387a913d238140908a191c9e30e4497893510ca23b465484db09ba0e3406f80f714120bcc8ac826110e2285414a8a070b2a383c10e8b0907f638f46348a1681ef093c80283c90dea250c4c689670de20e1407380e3050501de410881307921bd451080af0dfa250c4c689672356093c3568a0b01ee1e9c8ac944514124b542f586030c220a74498892f142e394471e89e9024234ac62b88650ba60d141a08077143103de1e486f51416288412786ad142a057c2cc88d105e21dac96a93651c9d02be8d5824f07921bd450888631396120c4f480f7142a0cb4057873302421ea43c98a0b144207740af84370fae2bf473488c114260a7413384fb290e282221bc8dd126e166496a84fb19ca284a057c3c90dea03dc50a832d1422218c4e58483235629fc05782490df21e4c509872909f610dc46e88bd27b240346238a0a886f1f5c42d80af0df20f2437a80f7142a0cb453f91ab0f261ca41068249142613ec50c8a1110c6272c2418943131a259c21b88b51072219446a84db09ba16641c7838d02be282c9bd900d14122c2c15480e90f8510de1e486f501ee2854057824914260cb453f86f9235627a450888631396120c12786ad27b2) (q (ReplayFast.packedGroup 6 0x24cc65f86f324164064506462b88561dac57685391d5233bc2b840e18a221cfc07044e7a2660206040873f1eca194435080f127f2006c37d86030dd213ac9cd88248103144404086e50856006c27384ef0c563112273c73f0ac6157c27388259a060f52040c5110e7e3d9427a84f10c5614e42ae8cef104a006c92c93f91eca045c288922b08ce0924328864f0c92020475684b927fe10841ae85c11b861ed43c78e4723be48d472389310de621548f1478f8f1e2882233cf6501e644cc672846724b24fe479e91faa1033fe487c8d7e88cf42047b280f30e7e119a899c64f2301119e21585171ed209941319133191a05345e584670af942067b280f30e7e4a54038503f897e41ea5eac2bb17a93fee22a85870a76461c8a74f998a5a2bda7a0c65b066e14ac1e7498f871231b241fc54f22c63ee21a4c071143651842608349154e10ac28d8f990b062bc492a434994360d2451a8ffb14c6083c41f84c1131e49bc8408ab3289a2b447a08a990a9e40fa840d26f14360d2451a8ffb14c6083c260898f14ee20fc55e9173211e2a6470389ff210251828b9c839126240dc8b98ad08ad716ec2e0856b084140fe93c89fe9e831da450d86fd08523cec042903f0de614e429f8acf08de2acc1af83e90f4e3d027fdcffb28c5146e03e851b089949be2e38f98863b1bf411d831c9ff74134568823b0982263c53b883f157a2e3c3d491bb1b561b8c69a872f15322b1455385eb068e451c24288a515653e66260898f14ee20fc55e9353236e2b3c8258aa71f3208ec8268b8f0f5246ec6d58ad10dca2a64562844b068e451c291848515653e6626091b7159e412c5538a1b069228d44ff8211131e008441f8ffb1f3201f4840872b0dc62bdc80390fd0ec142063d3879315662b4429f92789ff746dc56789ff14360d2451a84c1131e29dc41f8abd1ff6215c58790230676450c54c86fd0852423406384749ff7298c51a89ff157a06049948ffb201a42028ffc26707910c760ba933527fa0c727ccd08d1f31461e1248aa68693286c260898f107e0d2454c84291c863ce4572434989821bfc11c8349171e51821a4d187131e20fc1a484c10dfe08e439685eb1b6e47fca539460a3ff298c5688abd08aa29dc55987b9229e12148258aa7211e212c8a48839053a24c49b28a4ca30f36dc3c994608693130437f82390691452e0508f3a9d431d04677498f9d4208ec4c78ea1230e286a750d1b714362b3c8a584c923fe1e4c568926f149a467c21c86111d4149be56791ff0f4e2acc3c98ad1107e49bc553853f13fe298c111804524f32b4455e8a3524f24adc949cc5b161149be2648ed78036412c76b8331214d47fe8a58a990dfa39228a5cacf143601c422a914aa3fb1cdc7148b07235f2efc3af4e298ec614b4714514b94c6132441f8abd083e1844022886b1fda27fc51a927915a2453c0c0926f0edd20fe8a58a99235e20fc23d91b7159e1e9c559848508fa29dc54491f199660cd43ab8dc115ed476e11d91da907f20fc50d51db8982414241fd1af107e461e3d49460907f01c43018a630982414411c8a35235e461c568914b15321beca3187a71566453c41f88ae9daf13042c185191dae01f41e451cb87e235fa8c3d187235f452c0efc6fb0c06077a8d5c4c10e55265e37d8996a323130403851878f26518a8a5c6031b7a22c48a58769096a286c8b9d4630f26165a8a5c4b52296457611d9050a29712d48288d231b7a12d45b48a1b0e42452c55386f3159e455e6a68582a297298c56884d114361bec8cf94930de62b3c3d38d4d156614fc81f808508e616040259470a27705347e85139885222c288dc60b1c45445600d842b235e1cb2880c4bd295543b60ae859ca15b351460785390676433a852d0f50bc534c669889cd140e0894512509f94160a8c5104571945e502c515409f885a12d404f8570a07f2b4451a8bc714353d9e2398f6701ad40be79885e8909308e425a80a100422122675ca4b148e293451e89ed147e198c7cd8c9703491c7e7cd91fe8b0701c439a8445049210c421585190b0634d43d487a7205e412c80493b108f6130438f84bd0e2a480c1c4903f0eca18dc95385390afe4a5c675909f15962b4455c8b7714fa0174561509fa3d24a0c497893511da32a4310931ca07f40bc2c193b11a6a1ea487e502f8b0634d43d485190e6a44b48178113051940be28c87350b921d927a5c7150dd1160e39a901b0f4e14642158249207e12a4260902f27622c947408f690b063d2c838cf3d04b540be39a8519205d40fe39a8519207d411629c8bc6a07f10ac225902fa25a03cc19b8af7205b429c3b2501b9a6a339265cccb9250d32762ce8c9d188140363c99007977e341a7a6c2d10f1242ec7a68265051203e2802ce4913b13f363d391589f6f060449dc66912753ebe2e68a0b13d228847288fab854650ca6eacff91baa3472130c44504c13dee3018ac29eeb0bc43b54f6f8ec642d43af4f33809a05b42b490789e170e243194ee782ee221c1f694109db305dc749c13f20f1399637989ca8fab1f544e893a513951f563ea8229044a27ba3eaca0b045a27a20bbd0790faa05da72fc35f07d20134a094e419d3a374c4e44e3d8dea295a71bc6f51519380634c91869bff03bc1324df1938e0d6c77d4de995021bd45094de3a20216ea6dec42900e1) (ReplayFast.packedGroup 6 0x2aa4a3980ff011e0e143118d010c414ca69858a00a62f18e4331853f261353045ff530788420fa42b28ca4a5fb129ca2d52f7949e4bd639b9180a5df4f2c56652e9a2a22afa721c4af1c853e163c987311f094b8655b8407159d37b63018ded155d2bee9668afa9987330c50b4cbb83da32ea78dcd311e3518ae3158ad69e9b09247a652db8ed24ada07ec51b01f932762448c9c974b11145d24c958bde325296cc42b25d141a60a3906880c717d403152bf893a064228dc42b0a35085629182149933092464c52b58d264fda950d2e10b051f3656787cd1405173e11685cea53f2b3c5018a670f9b1f3453d529b9eca527294bd133293949864f089d11392374c4e751cb8a7231da6f1cc9717fd14962928f05022e378a899c0a92265471e03e8525229f0cd4229510f95562adc29d8a9c98934fcc62450f9954e2ab45518a6f280a2a4267ec4ff28f10df65678ad715822aac53d89e5153a0b2e246943081533d948e3807106fa149405482cb0852517a054c37d229e192432786511eca02a48e3807124aa119c31b938b21f2443c560933719fa325c9de510f8c9219447b284670152471c038837d21f2453c92a91cb252e443a8e5d0bd2396153c3bf510f8972149437f84291e0a498469190cf221e045c1f48722a52f471c32486511eca119c054807106fa43e4292914f24aa14e48e585c92011472e9c590bd234a24c462b86f3142e39442068a0ca34b1dac92291a4a1f312e4292874119de10a493c90f90b7210841f383ed1afd43e63a09297022603bc12e858521f2472a94bcff921020fc488352798232043c8fd437da29e19243278f650152471c37f807108ce1ee45ad837ca29f19243278f650152471c37f807124aa119c31b82371e6a05249c59261229e2b04555933714f649be62c8a9ca29f4e2c8a75261885212a447c85c30e59453e3798a1b142639445068a150a7e2ffc64b876a86fb36dc8a7837ca4bb0d244f052558c9e02a493151c7a3ba471c0a48070a44f27dc9ca8aa2a38f489c054864f0c92495456b8a1f158228e45019337238d495605486492716489c3798a21142e394447192608293184420f84bd066a4cc496084290291489e054864f0c92489c93192670e1e0ab477652278ca2477414a90a91a39483e0b98f0ea3bb193c054864921d343a457986f3213d43a6029930921d238fc52f8a0b13de28948e3c211286543a638793850de63ebc50b4af395e62b5a84fd09f140d02a605480709edb483c92e8a8299f72a542f889f497ef1be402888cb91960f524dfc7390df21e7c5fb87710af226fa3b8c739238d1d2655b8a6702be2792054c73918f202a43b884670c9e1924165874909820df23a4c6490ee2193c05482cb0df2119c3a485c30e5a08e41be4749815224a416580210ee23d943a4807d04723db23a4c0a905961d22494c79f1b7d218e5ff8c3d14a91d26324877108ce193c1bed0c306fa482c3798a1b1426285c4f489cb280e28321becacf15822aac5018ab714f6501c4f242cb808a07f6308817b897a0cd40a4ce05113902a63b887390df2119c7b286510c920b2c3cf80a90c2250a425e8335266208f4214807d08a600c408a91fb21d20df43f9836107ee18d2054c73918f2193c86186490c9e3d94233877105961e7c054807d004218dc0bd9259010a19340a4828f03fa048c49491dd09f247048e287488293193405581491ff107f641c885525324d642428fb513ee2a8c5228a2d19f2296a0bdc6490c9e3d94165879f0232043c8fd91dd0de64702054c6372186486c05481fd02f60464087813f04b64d0a0fed21b10c607f49138a5483fb15c490d8cfb03fa14ec55789f91f0e276a0fec9f7154607f44ec521ba4a2299a431cf91004233ec92a921b117232fc431922794be27444f78f871449218e379886313d133ee5388a6f13a6289c52a86a589fe093e244824e85971dc439c86f91eca193c324863716b6453c010938b05964a1c3c485390cbe1a643528d810282489c92c8f91217a008467d907f8de6283267dd25524860d1c8078cfb11fa2ffc83f525980fa130406b525588f6121424689db00fa035a913cac11472280c55b8a9d14f60d1c0c0848519f50b2e37c873924aa2fdc16583d50d321e1c1f88634a437489c90d845b176a02444e952558df22d6c92a8f65229e1dc4233864f0c921f547ca847b1e364d0c39c86f922fa1a648e58786a4ab1be426085c50e4d1dc639c86f91eca1944324879d2002461c5fc80710ee2149425c8b5b047a05c42b54bf98e722c8416c8bf89ea728ac54e8a95148627d47a98a58a3c71ce437c879d230e0b541698bf8a30f1e7439c86f9250e1e2434d809aa1d3108c1f5919321d145ce2a7916394560a8c52c47238b721c8c2de514f895210a470385c311f140664fc853f13ed3ad63348c6288cf193c8c084671d6a01c247dc73f1d11119e327846709cf1c348c044678c9e1924a3184e71eca119c03882490856145c03e851b11f613042558a7915aa2afc55a94051535119e2338070998347cc8f14825998228fa315c6690c562ada233c51708560924327864909ce4604756882508ce3b2656b8ab715824cdc315ca9d280629ea233d2430e7e10ac23385171d5a092427386371a0618ac92f4d0394a628fc5239405148520962158ec88c5719a42158ead0c56))) (q (q (ReplayFast.packedGroup 6 0x14fc27c8da7149627b43568947132a28fc7698825080e005c1598e2d06d60ca41909009148604bc835863d126a32a41d642b38cc6291429f8f75112907661eb8a3d148e4d24520814909fe291421582b323b60762159d3491dd629020ecc9cf2692290452384ff148a10ac4f683d7147a1ab40a486fb128e26544b58a3f1da620942a48a2303b2290c1ff8b671495076610e8017080e13e4685900900d60ca47168895113e250417888130172235c06080bd0b120acc3b5876f0cda07d475d81d90331152651f93491482052411b8ec72692290452384ff148a10ac0a48a430d9a0ffe31c812e87af1da43568a47269229040a486fb05ce152451f860b097a1c9c3dc83d713da291c4e7815f0d5a052437d860b128e25ac0ee8e052872290c244854514120ffc5b783fb0b3a317446a865f1072354422b4b6f829212f43058b6e87ff07740af8907121232a43eb859d118239a413b92dc87af05249a48a4111b608341738769047227b45048a231c8e077475483d707fe19b45f78933197e317635f863719650f5e9a489ed03ba1d1c4a3899512d60f5c17d82f50b1209dc57f8ae702fa31721ebc87710e621541788b03206e05f41eb4ea982922f0c43b88551f462cec5214549948e15240a483630d5a3b4c9c78e5d8cbe414a2a5c0b910a115269a48a410a92291c20386ad09f2251c4ca896b11fa241c48482f119521f5c72e854b18fe3e944e7815f0b3a14e429f8545148a3aa45214fa586c64d2452081490982405c9a48a4113da13041738769148e13e45118e47042e40dc5048ceb05ea29147d282670a360f245284e5d86c60b9c5238769104a163c2428a4313da348c0ee8a231c8e4e1417d454986c61ab452381490a9219b4769938f11fa241c1788ca920b2288c72e847b104a405e11c90509cbb19b42a482f120b2288c80b8e5d1486057c69189ce8a97152c9b54fab885a22c25efcbc510a11fae37d8dc88d9b23ec52545578aae2f7a0a4c14900e1098627d87ea829329244f681490dfe1b3479a82371cc6291ca148a4d242a28fc4e78825080e09842548929171e294c528866926be50bc522426184c228fa776c611176d1b363668eed1e071e9c7c04eed82921b346db8eed14a64e547c04bf98dfe2fe48c34eed8d9a052437f84b90e4e4ffc5228b5b147e36dc4e78a491cb229341658a431a07171c22746cd82924eec68184290d9a3bb4528873119dd2b760a88c888d9b28f44f693bb149a0774504822314921b3451f85f7148e0524529866922f24e3c52887b9121247146db87d715b9340e52686cd147e291c0a489ed1492290c6818485068e092452294071f8a273c41c8db711aa1e4c7bc84ff14a11b360a48045097a2d6c19a86111c0a0e1c1c183e90fbe1b345db47dfa5222eda130ca4326aa501c3ef4149949227b49dd8a4d144628241308a53117628f40a48fab148e29244f68a2327762934504826114a622ec51e8f03139e08442f88181147e4d5441284070952113c1948f3b24ab38b4042928111293eae52489ed14464eec5268a0904c2294c45d8a3d1e06273c25c87b516b628fc7c38a431e673ccc0528f3a9e07130411d92152852291c010831d1e3922ee3348faa84c328241308793274d098637c89ed144628241088a49277629342f8818116b628fc9de904d04c2290c1a388bb1496198458b8f81052a14a45d248bb949a28f40ee8b5b147e092452286f914121ce46ec8a51238a22ec14a91870f12291c32f84ff040909869de84c1209a2d6c51f87692776288c21482610e7249542bc835f12563c0c0284261947a29244f68a4d0be2292c330927b1f02098452353bd96b628fc37c89ed1446282410893bb149a29240c089cf1f0e290c2548f951e7626fc0428a4b241207ea9ddca09276b11149d3c6f314a12d6e20f8b5a9a8712a46a153a589fe32829cac79d0df21cc41bc5391810a3cea650c53b1942423a9bfc329089d4dde25c8f8f1b62008418e53638f4e148c25c86e50dc6112c3b194010ebd4d16264948ea42b4854222860d14a2413c2609344a42b4854526823b14924134a14935523763e029afc6fd22294d562c38d02a6a7130439651798dfe0b9c9a99179148e1e9c291932b09721cac3938b5b06f21b9c22594270b860cdc392c767023a1c9491fc421009a0fac91f5179948a292452689ed0be2077433482e722f224cc65f86c1271e0fec3088045097a0cd438953538dfe4d462c1842b11353eae1118faaa2f314fc8d245298a52293c7aec6ef141114a63cb87310ed2111450491790a52306c3b18af70cb604642b584b9242914a63cb87310a52149c57b8f5ca6731c1499c534d8c9e0dba76dc51908564ec4825911109763b6a9a5c51922b61eec3af43d78fda232428641b9880e2ffc36183d703721fb29a4c43100e12ca63988705165134ce1538d328cdf19bc152876ca6731e5c5fc8b2101361e2a99ac42918e51e8e03e8af72922172a282c7a30a091f0e0b685bc855300143e187f105524fd20d9c1b31a032b5439891b0836701c45668d0103654bf6a1392e980fa4b8a680cd01158e17ac56692e9176e18a43718ef09a031da42f586e725fa2a6c6809237096e0ba2998c4a705d1340656686630ed217ac3738c39125e0ba45db847b097e278c31b88ed08aa4bdc4ad897f159a26f48d8873515ee) (ReplayFast.packedGroup 6 0x31143748511251a3f440e587450a5e16ac23680d70106354c08e825a8a5f12b437e847301921c8a288c6e90a5e2e1c2398c6b0b963dd40e583cc85d712b437e855d05d60324288872289e71bf4256872d041a51143e5817709e50bb637e84ad004236f417687a70f6a1c843ce80a10c0605dc8744b9d9416285c50393851f5d2e2e5058a1713d2281c3ecd3851f6d1e763ec847285db180c37e84ad1b7a2e2c37e84ad0e5636f406482ed0a7241e42df83e91a290bb637e84ad0e5608349958e190c0605dc17681771c320d2437e84ad0c064cac042872b0f3a3f341068b6f1eaa4adc498885503f607e4151938924ed2dbe3798a388f3b05dc37e84ad0e5608340a48e4709e6048494e91e90eea24c449b88550fae373493544f380a61bcc176ca171f5e281a0bbc6f90f3a36ec72c94a50e5618440bb82ed1b7a2e7406484f285db1e740bb932b1b761be472c83490e5608eca52861116d20bb45b78baf1f4a3ef450b86f315823b9c0384fbd8bd601c477392eb0de628347a489e89f4b2ebc176879d02ee4cac6dd86f90e5608eca5286111c22282c03886f325d63b9e85c875d20492ebe3ce81770df236ec395823b1f9a2ebc76cca671d271bcc5054baf8f3a3f346dd8b6923de3f345b782ed1b761be472c81770692529430885eb175e28344f48f49143d2ebe7e68baf0de6280a5d7cdbb0df239643ce8c070cbe3f340bb932b069252942f581dd0de620ac51c4b6f85da1e740bb932b1b762da45b786f90e5608eca52861113fa2aec50c8baf1f9a3ef25d7ca3314ea0d1c53092fb02910bb65b782ed152d2dbe3ce817726561be46dd872b047652943088b691cb2478c8c387390152510c8ba8e9285db1e740bb932b14561be45088dbb13ea2da454a872b047639641a4820d0de62b8454e88e91f9a216c90e41778f3a36ec37c8e59294a184417686e7175e13cc0bb892904fe2da45b74d61952e4c6c7f544f38ace24ac279907896df2dbc53d8a9d14062b0451c8bf99f0e27925d7cdbb02ee05cc17686e725c601c2176c177175e0bb2182c07f08a50bb6176879d0df236ec3958b691cb21e1c9438bc9060a221a5d7cdbb02ee24a437c82ed04fe1e74a52861116d2396429c8567203e2dbe92187cd8de63c0a176c739200105de6dd94a50c221e745b486f91cb205dc8f1918717f21ce4054919322ea026c76c41779b765294308879d16d21be472c82ed0ace1f340bb8d6121763b9a0bbc5671b765294308879d0df239646de89c31a2a05dc1f494128f9b36ec3ce8baf20ed0bb6176879d1b762da450b86f30dea2b049ca8a8485db36eca5286110bd61e745b486f91cb21f345318a5514b2466453089d113de19841a388e7002e1234664881d05da14e469683fb144a504c02590bb05b22dba3e6c7cd13d21bcc7d28a028f9b1f3485e8fa515391f366dd94a50c221f3483f8fa514f51f367e08dbb0df23964a5285eb0c2240d4860898711d202e403893950f9a2792860cdbb0df239647d28acea06b1bcc50d8f499e92261a7e0ca191f4a3ef63798ac89f4b4e540384f81806e308c2db83c308953a4e04d83d5009a3a4a13ac26704ea09740a44f7583924782781ca07189f28344e58c4f13d135863c691931db1301e39e8c070f0e0b4c04d4baf8f3a1cf4168905f1ac208e45d74eeb819e2222769cb9f08413aee31c930a9d53488c54c4baf8e7a48645d74e999ee6272c10e8a069b7712e40384dad987a369e64b8fe49acf08dc37f90c08aa31544047845a9abb0a9c6ae4d518aca3a624e1c70b0ad2270a675c4a90472113a224cc23089107ce26081f2996f08f46dd48a98f361bec39e8cb907d622a25b3c70716cd041e08380c099171b8c7e046d98f6e43d47de90f507aa078c36c4c5d86b61c1c0518b1897df0d6c3839416971b1ecc6dd4b6f81361e323d0c7a10d120b046b34b67894a0d6c23743b58b2a16641d883b494971eac81a4a458e66210233dcb8d040512be2578ae4808319ec02045558aaa0a9c3b74a3f8f4e3f4a51ec60b0df6322c6d649ed846e513a4e7c3f106ed25ae2638fec87af1a24622414980e228249da814883b312e47d6414982921bec30181d9148e4f4c7c041d9949a0f5c70289ed029225ac51e89cf03b2161c3668a3f148351e45ef88d694471e9c1bc496b82923e043d483210df6251e3018588904b350c6e446cd8c0612f419a8383070e0d5c3ef435189720d42336c6030df61ecca1585899c0e37221ebc1490982405c50493a702920f5c2a4c321098247c21ebc1490982457450493a7029213041eb8cb714a50f5e22283d7147a288c2608149054633ac39986030c9e52c431985cb0a36522a1ebc1490982282437983d714a1142625c83d78f4e2da20ecc1d91e0605249a48a4103b212e45b441d983b24eec52642b3a1ea17820ecd3491482052437d8a470566294c2a481d90a12294427e83d68a934d2452081490df6142c2808a5107af29142158cd68567291c9a48a4109f205241248a4509fe294439887930ebe1d8c31b8c29148614ec1908a3f056613044e783d7216a28f21ebc485080e057c2ce88d7197e27b41d6c5fd19e10ace0a48a470492291427f8cb714a107669a48a4102920f5c51e81d914a21ea41598321897a36b2159c3d7147a4d2452081490df6076452887a91b62273c5238b81148a)) (q (ReplayFast.packedGroup 6 0x246429c8859103a418c3088a749bdb49745538ab31ef62a6260bc6031dce394c32f8d7b1f0a33dc3c987310bd607c4028814905923edc3088dbb1bda3ebc1a4925d13fe28d4698801719f2060460b4faf8cc23ebc1348a189bdb180c3088dbb1ca635ec32f8f8519ee01441648fb70f261cc40f881491dce0a540bb8abd157637b451889fb18fa07741348dd3118a21e430d8cbf07593ede5318a610cc2297a7d7c66124ad3e969698a849f0750ec330931c9b7736ec53b4f7da4ba2a9c5598a9914363dee51a8d099a124f62773c65f1af6394c3c987311f0a33dc8df82c700a23b9c99683491b6e180c790ce530cbe33dc29c81770b0636ec48c840704c22aec5518a5f152a2a1465784fb11a6235c4328cbf09b618649c342618cc24b4c5528261152d3b9e729865f1f0a0b440a48cf70f261cc48df8051058e0a5429c81770b0618443018c7d1dce497453b8abd154e2acc5318a991d3b423c45e87d71d393b9e6dd89191da619844fe8aa5152e501c4ef4ed3880e297c54a89dd1c82057c242910310f5394e3018e529d671bcc50c4e6d893e173a621cc431585394e6cc8e0b8de631f26ddca730cc229d26cccac1159e19845644d7b95a2310c7bd4d5389724ffc3964d15a66e2b0266cc42b1d412ee651a8a33190628c25d7ca2f1572392c5764b95a8f629f25a7cb4b1c060fd41628e2096671234818425f9d02097a588c4a9089d262e29d854528a5232e3a18eb319c91c8e3b48fb90a9e391c9b292528b570d1c2468d988a5f172c3628c4489431c042f4820b0d3a444a24dc5eb169e3e0a247c9eb144e069451242d38e7a31ca150c581028201c44cf81f5a4b200da0f8c70318ee1e241698050825b07c40968a1f13d207d450e8109142e17d45058a0700e20a84510848f18c623a4587885b123633e450490070f2e4b7c8aa448f943e1cc44f48a1d142e17d44e58a0b0cbe123c63e87950caa308480390b909f2282450a92df134e472c599448f8e6244cc31742a180e207c4509812d143e04240fa8a1d1396281c505938513d214bc2508e511cf6292c50a41f1825a287c08481f5143a281c505938513d20924510852f1ca239ec32f864b1a7504b60fa9184821307d48c081f1021207d450e89cb1416281c1508a11091e02449878a09025a288484f9454825b1cdc380812d142a1e5c603869d0d3e026c465412d942202442478a0b13d20cb47da943d103a13e448e909b02590a863a3810903ea28744e58a07141627a44c6894312ce16ac50d81dd0bf6126c3918a1525be057c608915505420a7c14b891b123a247c65f8ca90fae23044c58b11172a4d3c29c8aeb23912e561408d9b208233c2588c5fb035a30f432f8b949317272c5058a1b0a962832391c7310e0e1e5c866856713163df47ba8bb900e1126e50581f5143a16ac50d89e91396281c9c28a210a5e197c727873309361c8c48d8bc5172a2144506449b943a126c99a8a0e8b5707d450e8a0714164e144f485ab144214bc3838e8c8e4732c439144a1941627a425086ed206e283c4988beb080245522d5c707224107c650389cb03ea287408481f11422216c48f8a0b270a27a43768a0f230210a42009155122e11ec93f44018bf6394c73641f190b6247c42c881d13d2123c6bd86eb0a72153c50f8a21199604b650d85fb22a904260fa8a1d1396281c505938513d2284c1248a210212123c9f78a15025a216c48f86ed1962283c7528a0c825b281c4e58249144226ec505410994221c1c0fa8a1d13d2281c505938514260924510852f213e272c2d58f2108f6284432f8a1d1426092451085cd140e4e144f4898d1286259c50c86790cee2e5450680170bfe245c48d8913123a247c5e2894105e220443eb876f21ee04b47c681d103e2224c0af8e0b01820bdc20081088b57284c50881f5143a27a45038a0b270a0924510852f0cbe427c4e585ab0e472e5450645ab9416284c508842d0e0e0924510898d12ce005c2ff89170946244c48e82f1102216ac50c86790cee1dbc29c812d08e645040f845ab8e0e3c820fac23d140e282c9c289e9162216ac50881f50e4628825c3cce5029107d64e58a0b175e283400b824902ee4eb45098a151436057c24f85fd20a212a450784fb28fa235446e880d0f921f5c05f8c4d03ea39a22d5ca071416272c5d78a0d170e283c2d5824902ee4eb45098a15143614ec0af8407193916ae4e58a07141628849f785ab14292e1e5038a0b175e283424680910df610c45c38a21213e51545098ce502922fa442c8855103a24c422e876d067633625c3c24902ee2e1c5094baf8df6182c46d872d0e52283c23d84b10986284450a93ef065a28842838793143d2c465888070970f282c50a853b09f650f2588c9e9140e08f45059385142e06044e59429141a17dc00b8f871422350c79d860d010a286c3cecc4d250220ca391c23d00e21c8c50b82ed285218346a18f028e4701c411e89cb140e282c3918a1527de3b1c508472380e216ae25c90508a5f272c3b4909f1416281ca198a170eda24c442a8beb0dda283c83e8b0b010a28445b89117141914465ef893289e72c4458442ed8ed22e72175c083095a1bf48048f051f76170489793068107020c61184ad1b7a4ba4685408385da1bf4256872d1fd213cc6de913506b63b4c1758727288a1f2c010817703d2) (ReplayFast.packedGroup 6 0x20345f388d50322111456b859909f2342c0358bd91441064655c819115a1364e2548c5d9b7e1ea493148fb9bc2281453e89e7002e2ddc55c849f0dfa0cec588832911f62b0c79d85f7010a0da444f8813172a29a411b85c717792e560af822d017d23ee6f08b1106520cec21484a9140a279c5bb86fd11f6181c62e84732276082a47dca7d002e2ae424f8ad103ea17f447d8e8906d21ccc4a08d9311ae2e5411b90509bc337846ced3e71b3937862548da70f1e07d26d3d05119be08f26cec42909521bf423a90cf19c7052c052495f8836257a5bbcb3d15a24764510860d22ed1e3e301878e8bbf1d047508613293a177a59ec6ad03ea498c598c7a70241257e2908f4e910f1bcc93346138c5e18cc1f9839c8bbf4d840b545bf8cbe37849ce85de8a6f369c36043cb9a6a006a1b0cb5b00e105ae883825c81a7184c3d8841d1662034c1e5933e81a72cf426186130f621cbc20e83611eae16dc069816b02e236741ea883d12bd0d861b084c30c261ec459e841d088a05dc7d69075003614dc0b8933f0b7e19241fb90f3110e1aaa598cce30f62107426186130e5e2cf459880d30b7e3eb483a8d8886c31ec47eb86e50c26381c0ec8b3d09861cbc20e83611eb2034487043f7809e012c2c2436186c2013c1fb90f2967b1ec430984c325e113963b481ed142e2844509909f13d24a4c7dc401fa69207d41a482c9008a13243088b3d16ee373c7bd8a6715e62a3419a876d143e24dc50180530fae32cc88f8ec1003e3afc2724f7b8c222cf45bb8dcf03ea0d241648045099201c419a86f3140e282c84f82ed13d21db4659911f1d82007c49b93970dce3cc43eb825d20ba0522272c149272e1b9c2724b7786f22a0a59ec587155b0de403848459c92289a2cbccfb25450de620f8b5b1a124b043dc41f5a6922a3c0fa92630f4e2d6c29184b91442165c42286ff294e46f41bc86e7284e112c2e183370ece047491f8f4e908b4d2454781f50972498c3d38a051f9a2da45618b5b14fa2b2c5688a3b28824d8c78e89e71f0e2dda415c8e910b6211479d41f5a692498c54781f5155a2814561858315722b4416485f1167a2a7c6cf882b14fa0d1c790c485199120ae164882b0f522d6a415c36315a217c453481dd10564de259ecad123762cf464dceb90c220cd46a180d121192cf65348ac30be22ae453e927b229628ea556cacb03ea2b0c55c8a8f15a20b244f38a05155a2a7c2148c9b14fa2ddc59e4c9b9a122a3a556cad10b06279c7028a05155a2ae4a038eb914f92dde4f38a2104521ea45618a8f153e2ddc8de8a3b15c223a442d8c9b16b64e420faca8f0c0607d274ec08f01162ba20fac58305923a7437d8a0503ea305c4f38e051e421b346e44b3d967a29a2790ca6915722b44214943914fa2cf62fe948d1163310c48341f58df64a2479084290df62ef4254823d1162008459e949303ea031c5df844c83eb0cdc60f8581028207d2790c6fb1b92236c2a4823c9d3b1bec3d4858986421622411c0851045382e1948df49b771bf4a224d99858a080a684ce051d7133fe23d8cff13b230b452d4c43845a005c2fe815f093e101c4088b5119520304716947917c301ac5f04c1784724d4a48cc23b26a50c665308a75156251e44ef42c98cbe07c437d8c170bc109863c9872683e33a746f0865f1886382c6cc87310f2633dc7c2831904c207c40288149059246fc7d78fb684c33a7418c8661152e3a746f08c431c16366437c8c170f261c9c13084bd1f4a1bd463e42619d3a37846218177063219841308249154a277c48c8dbb280e27f2130c3191bc23a746218e0b0df2305c6cc87930e4e05dc48c8249096a130426482611b750c666f08e9d1886382c6cc86f9182e1e4c393919113ba378474e8c4304922a8c32f8e0b1b323e1414a87930e6205dc48c86f918fa0c647a681f11462342454a431998fa378474e8c4302ee197c60b89191c16366437c87930e520c647db872708f63e1414a8cf70a72458437a887b150a32a425e8f82863327741248aa3041a3e1414a8cf70df22d641648a3100a227ec54a83191fdd3a7660b8de115a2197ca3186f90f261c9c7c2829519ee1cc453f817715660924553925d14363c8454c857d1bda0fd416382d114c605242f18abd233e12f474e8a769e431e4c703919e9dd7381c5de8ee78f5208f272ed32f184d394e3a183668ab334cc5ae85589bc339748f44d7b89721e9c39585230e6e4f0497c837908a63bac8534c179362180c8f449b19dce394c32f8d7b1f0a05dc37c87930e6229fc67b8c170afa26c48c990070c063dec6bd8c1713622af43088f209363180c60b8f7b152a394c7738a311af605dc557865f0df21e4c3988a7f19ee15f41e88f85052a14e463e89b1117a216c3518fbd13b926c62c18aa3157a2aec3338979136225549ec89dd268a36c46dd8de11f6a151c771809515d13dee60b86031dce394c32f8d7b1f0a0a5467b85390df205dc2c18f7b1f6e31f46f68fc11232198442c8a97146620742c18aa520c64f6453a934513bd3f066bd8e530c063dec7db8ee70cc228cc60b8a970cbe1be43c98f85052a1a8c4ef8fbd9b6201c27bdcd7b02ee197c7298c170c063b9c7c282950b0631f46f686611466083c7bd8b0913f93dee3018e530cbe35ec7c28ee702ee33dc60b8c7d0b060a546f68661152e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2db424a403b81e62ea201cc5211e51009e25d92fc804b1b9425d92e921c1008e4c68fb700e200e401d8025007a008c013821f135640044e08445137217c402a89ad02ee12e44e2866900b23c5c4c8898d03021f3c13a4059a002270402a89ad0f4e087c25c83cb135200e401d8025007a008c01389ab088a26e40bb89c50cd2148c1eb85f100b2016c29b89a50dfa020c1758f9501463cea02ac3d7133a40044e08445137200e401d8025007a008c013821f135601544d4940d1702160c28c8669133215b4202899480ab263402a898504520d6202ac58707ae00844ce80390076009401e8023004e087c4d59001138211144dc85f100aa12144d291bb1332015c4c888bb04ea2714419879315f2401c67c899480af10a42608e03191205049b3405587ae267401c803b004a00f40118027043e26ac80089c1088a26e42f88055134a4f5486d405589820f5c4ce80390076009401e8023004e087c4d59001138211144dc85f100aa016c37e84292376266402b8f2f06d60ca419d908d08ea2d2c06389910e5622ec3c989c480af015c02d889f128202e446b82750b3a264426ac5391c050d661eb899d007200ec012803d0046009c10f89ab2002270422289b90be2015402b8985093e501c4d284a906b23cec44f808527e10f5e80089c10a9627143c98731049250341eb89ad007200ec012803d0046009c10f89ab088a26e42f8805900ae016c3f3865f059233dc29c8957134213ec453863709aa2c6c3184957a00227042a589c50f262d6a3f3d0011382152c4e28793281a0f5c4d680390076009401e8023004e087c4d58445137217c478489071952016c5ad88fb134232bc4d2454b87ae26b401c803b004a00f40118027043e26ac80089c1088a26e42f887690cd23c2447e82f100e212f43f3854b13521b0e29f928287af40040fa89c086b33cbc9bf90da84eb00e401d8025007a008c013821f1356016402a82112765087e7de805500b6087c4ce8fd7137a1bec301827513720b242fe83591c8a083439685e508f60cec91e8f0886b3016402d87c922d909d67eb89bd131a11147e0422f8df60f5a10fc22f240a26f413a86e50e021c2438389c51322269410f8359135a449c83a435980ae016c24385450b3a23545f5905d1f5d09d65a2822f80e2387c4dc8359134a3ef402c805b196618dc841822f137a0b2419088db1d823ab410686e708561afc4d4890111fa263442682f1279a3f944e287930f0209d44e0422f996618dc70f89b906b226941ab8025007a009c01d802300723ef44ab805900b617ec83b822f0f922404361422f9c8a083410f822f132236644cc5077996618dc4dc80590dca1c0489389c5135a15146a74e1fa0ee26f422289c11c3e1b161908ec10d8a32ca83bd075279e3eba83ac6ed134141763888cb10bf601c44ce93cf137140d676086930a95407e6b48fc8a0031bcc4c64fef8c921fcc7534fbd931a3ef47e0c6f31381387e37889a08fe71a043178d3b0c621b8c1de87f31c3d3ef67e08fd31f793f5e377898c9fa71ccc37d8a0506ce01c27e0c6031f7b26347dbc6ef13793ebe37589c09c17119c7054c13982600da574c97f12b62ba22a9c22b0aa53e964e382029f073a644f5821313913dee52d8e6314593d66109920717313d5e37d8b230c061f2c6e44f5598463c127a5c24912e93a863d78daa99c718042994afba69e022c57d4b7195d6338c5b84e0b9b262eda6f0c6e30bc1368e745857d09d9364e302853299bb1d04972875e97ab4dcc5ea87ba98bb144464f4ba78e6a14643b24b87a3aa499a1cdc73f0c663bb42158cef170e0d9c37d8eef0dfa0e6428b844d07361a8494a4b8789522e1c69a84c1049222442bfc6f302590e6e39f8633073609242bf8d3b240a1aa25c3c73f08563d2a580c76b16021db25bbca8d14ce27945798a39153a1db404884831262377c42a8aab261e2e1a591c7b51fa527864f08a63146a4c3c54c4b01a2e64fb2199c41706660e1a561c9ef144a297c71f94329573429c12e4a8fa5ce09dc66e890094fb17c4498893318ae32fc89892e71601281632794b091f718445d341f58f4e0d820c8cb7703222a3c0fa80710a9718441bc864f176d0646510807103222c8c0fa4191940a23ec4f38a7d0de62b5c2228ef70c9e2b4453481910a96227a0c8c8fb13ce2ddc55c8a7d03222a7c2428a0515862b442fe84071706364c7164ac3940a29f447d89e7002e2ddc55c8191153e121462e860d233a0ca419b83690bee2b0c37d868121de387a6c9ce0b1585317619d8347285a2b0a591c4451ea923ee47d8a8f888a498a47dcb7711f628ec5108a0504222ae453e8ad103ea2c8c5478ac31b2606043a091dd140a29a40ee85fd032618bc3e4865f12025232547c1f5151e01c2591c1f500e23bdc93148fb80e21bfc60b860d16ee23ec53486ff182e17ac6db8ab914fa064454f8a0515a207d43dc840703ba1ccc5918ac322660d1c666933a964707d4547c4c10f1d23ee2608c5c832306445918a8f096a2ddc92f8ad7088a07d46a693df11f5364e534814904d249a25ecc0c71e752c8e931819116ee10c422281f5096a3534301801b11f73534301864f0e66111437e8da31b7a2c8a0c8d1d9140a29f44f3801716ee2ae424f84a90852378447d91f7219e021429c8d9314d2057c1168b951016) (q (ReplayFast.packedGroup 6 0x24121dfc50f0ac10c5e3a09011077e184a16cc20704060b64053422b8c6a0fc4a4c414d829a31aa0ccc04f23860c5a0cac5650ad20f5202cc7ad133e004e5b68011977e1d9a007c5f917fd0036202800d106e12644b9800f002600444c1824912ea1204230401188b225dc006883709321f9c4b9400d845625e40ca896f0c1612644b986fb001a003c404819912da004426183511b9e25944b389ed12e2258c7b98079090602f2008c19912da08ac4bc819512de00443cf896706422012008c967033225b4038849912e625dc4c18545045625e40ca896f0c161bec0088013064250ac25e89190f5228f44b1805912d106660ca896f093225cc11589790022003c0cc896908b225dc4b3820f03f6216442a881d1262117c23e897106422614457898288bf003c009845f1f6a15144474459845625e40ca896f0c161bec2618fed12ad06660388809045625e40ca896f0c1612644b986fb001a003c60b896512c6259c0cc897709122e520ccc19512de08ac4bc8a3f0be9065624c8973045625e437d8011001a06644bd879d090a12344bb89631e3a17644b6896503ba1164419819488b312644b9879d091a258c0cc822b12f21bec24289771e3a25b422c898300222be43e7854f12ea259c82b89690472354a3e7c83709321f3c4b9479d893225cc22c898312f60d8c007801312ca17f43ce89770a8a3b3c6d7479d92f606641158979113e258c4b285fd09821bec008800d001e3c744b6860320a23fa4106879d12d1227e22c8983033212644b9822b12f21bec006800f0026229c2a7854512ea25dc99993f9065201ac2ec8369113e204c05e820d1aa517662ec897a914f259c009849912e6003c22f88b9178a25ec0cc8011001a248c4b488a712ee3cd44b6822512ca17f462648a7802612644b9800f08be22e44a0897b06c6229a22cc97b06c612644b9800f002609240bb897512ee1204242845911722504453cdaf0bb317f44b241998bb2258c0cc896d0476229a0ccc96712fa08ac4bc85d912c6259c30186fb002206644bb817712d63fa44c1898112d24e7c4b241998932259c4b9897108fe06644b2488f9e96260a0ccc363002200340ee82230bfa06644478dae914f08ac4bc860312e21bec7d986f1130117661b18499045625e405685d9041a41444cb84cb0f6a25b411689648bb312644b9897108fe259c006800f00f202f440488371e0112664b388a7093225dc3d385f4893312642ec823712da259c11589791a46258c4b286031c4625bc006800f093e2e544078bdf12fb25f422285f4914f259c11589790c06381c402c6f512e1176624c820d045625e43018011001a229c4c084451b7625f44b289770bb22cec5b4896f08f617f46d7888f032d176611589790c06229c4c08dbb12ee17644ba8969001e1e4c3d4898312da14fc5e389668bb308ac4bc86031f56455c4ab4499845625e430186fb177a2012115c22b12e610142ec849911f625bc2fb896492ff1ce43c48c7722ea014224cd2cd12ce23a442d88e7102225fc4b8849912d251441088964893310142ec822b12e623ec4b7800d001e36d44b1896500f2126495e497f90b602e420285d9045625cc008800d1c0e2eec306820d12fa2594a288c4d046e25b2202c40512fd26262b28e428bb3259c2ec86ef12fd17664b385d9130626163c985f48bb3259c2ec85f58de626022ecc96712ca00440068013088a1ea44be896d0cd217c411185d7163a3132115c5f50bb2260c11589650be217dc4be896f219220164b886f512cd17d62fa822a8bb308ac2fa880512ea003c009854f08c222e458785d912f725ec4be46ed8f6202a4a54919c845720144ba8011001e004c115897f09023d8423044818a9e14ec0c8817712ed08ae37689711322122c4b7847b09020cd411582e8900b20144bf898512ee121c4c888050beb17d44bf4985900a25fc4c28981131226344b7848b1323004400780131ec52636402897f0dda3a944b849898bda3ffc4be4985900a1bac4bf45f58bea2592402c24913061734008800d0026006c215880509724ccc287832912f625f4334898512c626242eb88e716a22fc44b7848d06d10f2e3d383ca931317bc5f8896e930b1204008854b1b9e259c4b4896d041e24ea4bdc44512af2604453c6f312cd20162e6801b0492260c2408011002625dc2a28805117220e45878931181625ec2ec897d114e258c244895712d230c44b68ebd19b205224abc0110026248c4b348a78982152c4b4904f115e25b22ecc01100261762402c249130625dc3f3c5450f9f003c00984608a971bfc60b4481880a25fc2f5801100261834308897d090225dc2a5880511291206202897f0c2225bc306897d0bd60044007801302ee2cf433485d711ce2074240897127fe25d42a784608a9725bc2428dae8903115423f92f2880b1bbc4b3422b88aa173423d889d0b961b942e6847b00220034007801312ce2594702822b12fe1fbc0548045041a25ec4b4945110ae411c58785f118160d2467a8190845711ec008800d00261204243822b0bea25c44bb8197238e20cc41e8f65166e25f4641897a87af0cb450a41bb8e66192c3d6875f03762db41df8c6c86b32a9c2228aa884eb052402d893110aa1bcc660421fa8ce2a7202dcaed0ae21daa02cc4891245015602890e48047008c4c4403d8caa) (ReplayFast.packedGroup 6 0x272c04893d9091222d441c8ddf28aa20ec43288d50cfa0ad40e884db034222b42054591804a1be40c18a1f0df6285c50a81911436501450683792329060e0c180708907120c53641838dfe11144be86f90dfa02040128d9f03221bec96d8931107211f43d2898b12fa1e9437f84450df21bf404080251b3e064437d92db1262215423e8f7d0b22254c5578a1514ba4f8499e8fa3012a060c38d841f1a5629c22c8c97d0f4a1bfc22286f90dfa02040128d9f03221bec96d89311072164452d8a5f211e26122c8c6ff0dfa020401284451efa25f43d286f91b3e064437d92db126e1f5c49a8ca9126632fc498885508fa1b8c37289bb131a25545518a1713ba3e8c10784c11302107c53984851ef231bc6fd84f90fda11342c882f500fa47fc164498d8dfe1bf40408025088a3df437c81911b3e25f437d92db126220e43d2906308fa107c8ef88bb13e11e9622286f90dfa064437d87a508f9262e151927714ba418c4c2c41f14a9260e8318a0c930309e49d7497d8f5201c44bdcbbf0dc63dba4bcca11141a3e1c4e54977832225a69c5896892eb2e1c0a4497395f22c224b8c6690302085c6949027252641623ecc8551611009601280708f9b2b0454e8af3155629ec41f8a8c839f462422f4025804a1f340e7860d0f6212e497647cd8fb2107c0e787b1088a11f437e86ff26ee1f344b745ab93ea31844f489c913e21a8c62985aa92df259c501496d9422284c4e58b3314191f360e786ff0f624ddc3ec841f0dfa1f323ecc1cf088a1bec8f741f18dca308ca1f8036839f12e437186e503e2509c3d3852327ae073c3af47a5952a2a6452c87d913e907c637d81f10df2064437f831d85da1bcc02941f1810211f437c81910dfa1bfc37d9363063a08ec20f87a515822a5455189dd12ca29cc8ea80910cbe07c4246814928aa0a5457a47a58df61bf437c81910102107c1ba847d0f4a19a454c925d1f0e29da4b3ca9d17f229ea3d2c6fb0dfa1be40c88081083e0dd423e818127160df44b3896f21790dd64fa89f713f627fc4e482cb13e10c763d282c909721be4040847d03221bf437f86fb083e008418e896506ea27c44ff89f513ee0b2c4e4496594e62a5455189dd012212346ef437589721ed420f86ff00420c741ba47a592ca1be404087b5097211f40c886fd0dfe1bec20f8021063a0dd45398a9515461e944ee8091091a3efc4a6883902921cbe498936486eb107c39785eb010211f437c81910dfa06044b6896f153229b44eb8669043a005c1ba85d292df153c8138a6f154e27646968669198d25b620f847d0df2064437e86ff0df625a64b386691f21259e0c0876b1262315c2e949658972020423e86f903221bf437f86fb13fe27d44fb89fb18c25214498841f107200844f885ab063a2722011c02315d1258e0118afa92af008c6d2400d801a008c53e4923801a008c74e43b5801a008c1da41b9801a008c0dc42a9801a008c15448a78046003466246b1801a008c3584437801a10da0aac02302a903b600680ec913f0034011935a8cff008c006867e830f0034011818682c700340118162911f003468c48438046003486e4575801a008c2ba482780464842402c00d004635c23f8c0231e211fb6006802318fd1fa6011800d13451f9e0118caa8573008c00682b88fcb00340118db28f9f00340118f8c8503008c14040eb801a008c07547c1801a008c42147bf804600347a3471b80461c6a158c023001a0ac23cec00d104d1dee0068d9a8e3b008c0068de6800b00340024715801a1efa326c00d00462b9a2ecc00d00461fc22b0c023001a1fb20e8c00d00460742021c00d0046010a240c0230fd100be011802e8797008c3f243c180462bfa1dfc0230f810dde01189b685cb00340118bb084eb008c58940e580462c32040c6fd0df6158437180e526660efc040912d09724fe408886e525c5020607282750df61bf41df86e52456158425c933327f20f2c37c81910dfe1b8c20f8081066e00843be862f0d52432c0a492670de62e1c18e82ec84eb1bf437d85612666020419b848081cb1bf437d8561083e03920e3ca5d13162962087d2c9157617bc53a40e5821e160c37e86fb0ac21be40c886ff0dc61b9428b837704ea171c8968337006e1a8407980f1089a052438a871d09822e1c0e380e505ca35a21bbc5c9021e1bf437d85610a2e1b8c3728f890896130474084f51ed20f041cf42758dca40e42e5410f8dfa1bec2b086e508ce145c7d886e31b460e6401080370df2064437f862f06ee052413a92950ef64c54326810f225649645c342758322197c010892d0afa36040a0844524b209d47818a1686ef435407983771ff1120e52a93ef13a511f637c81910dfe3b3423e8a39088a28d433485d90292120c5c08d39126e1f5c0a48b811b0e11149368a0689071bfc37e8a2b0df20644516854f0bb23b3423e8a39088a28d437d9235126220e462b8483145e1e9c2fa8a27068e17bc8d38bb91bb228a2241c6ff145a1bf4515847d1472111437c81910a9e1bec2ec9235126220e476684830beb107c03845d98dfe11f451c8445146a1bf45158ecd0df20644038841f1f9a289c51785710933121463a4483a11e289a240c6e30dca4ab4309447d8dfe1c3a069cf8f01a511862fb840c88bf280c51c8ac114f647942fb8b1688b30834202c6f309ca))) (q (ReplayFast.packedGroup 6 0x1f44e5815f003a16721c8c90111aa17e495f82b717f90cc617386ef0eca1cdc39882efa5aa288200ece7f126221dc430853b08aa1bbc0388af70caa250c50c8a1b080e3f1c5068a2107be044403e89cb04620074503818d14120e441988437103a0bec48e82ee87bf01c419a82e70dde1c3422884530dca12fc12182d90259048e46a81a90a761bbc1c4859902be048c4e5421b866e196c1e7412391aa14ec2ca83fb1186137406f82e7126223bc37789430246099c10d863715ee193c32a87590ea60a2450c8a0925aa0b9438e8a210c460a5432f8c7d0e021e2210dc071177e0b9c49888d50436288496a8737214e0cdc9c1421b80e22efc17387311842286c62f8a0d066a12fc9c190fd08a5048e46a859902a216541fd8071177e048c57b8719006d048e03e8122831f320424e8866817f24cc65f800e803b057c10d809127b2327445e881d080e204c42d891d017e1efc0fd908b0fb6063c00e4391918621dc0af8e9505ee0bf414d87ec86631544118815f0fda0bec21b82fc85df1adc3f687110536039c1778252856f055c3f64257833e248a049c3bf0562095c0cf856101261c52110c25109ae0b920f7c3311dbd06de0af82311f42245a0d4c6ef0712139c0d4813700e210ac28c873509ea037c27685391d161d7c0db8337079e4ec4825911107d63a04255857c836f092451080710a322e9c133915b214e282c96a8a09053a38920d4c4e70dde284c1c4807108561cd428c84f515ee04442e48f88826f1bbc50940438dde1bac61c83db1f360a5409b8071008606f40e8864d11460e447e383df0822196c57b80ff09220f02021c6370dd630e41ed86630ed201c4356862311da23fc02182af036e19bc35d86bf28b217e420488ab11420e442688fc70a260f7c39b88a51b3e126c53840438cc618dc31188ed11fe23cc41086ef0dd630e41ed847b1f3604dc03884310ac2074432681ef110622ac44988a300160e447e384d907be10441978af701fe0f0402185f908121afc3f681a928b209542898737114a2852021c04310de158445587db0c4623b447f88f3104223bc5f588990e221aec35c92e7262206a4204825506d20adc110801883df11ec37780711f360a5461c81370c6e1bac2f683950cd2074432688a307223f1c26c83df0cb62bdc07f84110782124431188ef11e623b462b8beb104223fc5fa87110d764c440f781a904aa1ac2248c19d0a26429c12d8a11142a044438b441192a612944a743df953a129455b400b874e002a1cac66907be1dac498892f18ae23b42e883d91b050966287918c83cb29ec5678ac10bde2b248f291b523da47cc79a918081970b24a378ac680e719ac9b44047848a293c9b98759214e1d0c01d81e5008e0ef427585cb1d1214ca023d0a726e61d645ee8ac7008e2a6c0f2839504b203d406f824915aa28041438a65143a0a243ad874309da1b94215820b04062a2c04280a70192032c27485eb0a6618043028f4317aa2b3453c849107f6104433181dd18de0f5436081b1120223f4484883905e201cc7a28d33004513a6276842b0dca2a6c1248ad5173e34fc6e485b909222afc37c903a872b0a249b98759214e1d0c1248ad50a7213a47448abf0a6635142e58d3f12620cdc53c8839234e2a2a0f2c28726e61d643ad90a70492334488382cd072a079427783f90abe0fac8928f430db500ee527937300e200ec8538759066e1c6c67185ca807701c428c87470dfe39fc57b8655026a00ea38dc743049201c48c086ff085614649b991250512429c97183370b4e12ec95346ff80e22e9c8c046fd8c8218fc1df46f9956a2a6c91b853b04922aa2201c58716ea2aa443288ed0df2189c53c838f08051bee2ba8956820b095412b810505611be647685870e622dd456a847d157e1be431b86228cfb1f9433e46f9996601c2201caa90d5a2ad40d984070dfa2b4c37d86f9080618ec1c593c711fd1bee31e86fb03551bf631c86b90df749d447f46f992b61cdc3988a4f15aa1f9426f838d1d2a19f61588773125e217c12b447d8d5a06cc6a2893118ae320c7f8847d140235144988c570cc61ab40d98a9b26de421c5548933197e1da489892e70bea01c46a2892f10ca256c37384bf17e213e426e84db07161f9497b45f59536256c4f1890d124651ca23ec33b0ed21b8c0388335094e2d1c652814b140216040c083eb146e0dfc5a58e04883f045c03e824103cd0ad66d08a01199e28da0c1cbad03d502064f18c73153602443518859103a4f647df8ab5224e3cda012c0710306020437d8ac1004a2adc2fa86f903220ad437f8af31096107c53d4081804a482c15a8e930bea1be423e81910df622bc498883900e202043798a17211e107c506408181021dfa2fac1830dfa430a15ac6fd056a284437e82b503061bcc54e45918cd22d4c70742b583061bf423e86fb056a19f4560859123221e944b74591804a060c33e85910df2020437e847d0df61c6c2fa8a7a8f4b060c37a841f15191c6e55b8ac106c6423c41c893112de2adc9fd8c488cfb1bcc15a4591856a02040c1840b8de62aaa15ac081056a284a002c0050bb10ad637c808103061bf40128d9f08fa064437d86e3143e285450b84ff0b220ad45069063109622d441c82ad10ca24c40a484db1a26302443483891432197c1428d90856b1ab427f83631f1e) (q (ReplayFast.packedGroup 6 0x1cdc13a833100e2148c1efcb6d05160f7619b83db80fe1142198c0710dde004450a90b91a4a14ca13ac0710a9e284479e8f04820b1bbc0388011142a42e451089cb0a4606a41c488a51fbe1d7c5058a1b046217e438889151226217c1788275214e282408292d484eb01c419b83cf0b6609ce0388337006a0c120d5c6ef00e2004450a90b9144206a485385331412041626c8104825301c43778011142a148c50680bf035212ec09486e7215e229413982751fbe286c2fc81a90dde01c40088a15217228842a78a0b0a460e242998337079e34942e583fb202206ac29b81dd13d109d657b865b0caa1d640b88f0e84e701c425d85231cfe1d948128f231c9e2bdc5108ddf00fa05c4042910882531bbc0088a15004e01c2082c26716da356412940bf80221bbc0388a0d142a122c25190af004e272a008c6ef0022121c24e8a0d003b01c4857847b177e2fc2008c6ef00e200745088011177e3b82008c0110dde00741c481a91422250c0388a0d04e602fc1ed84d30a7e150451084e70f2a282c50d85f9080e041450c838b22aa247413a8ca90c32167c0ae812884eb101c48d891d197e32a49618574820b1cc431940bf8dde0e245068273017e52f450c40bf8dde06a400e8a0d04e60044508894300e242bc2c3870d0c2e0e341c5827514420cc43d68a1b017e30e431e861d125e24d442f8ca919024afc27c84d7224a041450443318dde288450682270662285c38389e91962244c17890c725a90cc62f992411a8909d637781a9141a09cc00884e70f2a282c50d82270bf20e2c1c68711031e2fac28083de84e70044377801d035228444a1870d00e218dc57b864f0caa03fc50c8a1b071a0e2c2fc8129017e1e64505839117d61c4410682310766272c5a58e211cea0fd470141298bf2250c386853909a614fc2a08a210f32282c3f682730256272c70183b280231bbc00e81a9142201c46ec8a19071a0e2c008863715ee19542968a1b1a0e28247708a0d025214e426c853f14421cc43818c770f161d8c32f829504ce003c1298b8511f904a63778a1b0bf201c429680ff1422250c05f87310ec60474145940f141612ac1c889cb17d641ca05fca1b1432288472780bf187100460388129002106ae5108e4f0c0239ea094c6ef003a06a45088071215e04a419b8b6d0abe1d7c3988a210a7e14ca094c07101662db48538bbf00e2048e87e8450816701c401a852b20cd00761c48071035214ec00e883908ae0c941ec845b17d6315c3778943024613a4510833114360f74173855f04ea32cc2898a0d075214042fc87110166197c45b8e4e8167101c2fc876b126624d465f8ca903564afc09480b312ad09d63778943010a01c450b8ae31ca21c442e9820d04ea281c1038201254a0c044bd455f977e01c2289c53b00e232cc5068f7911a20bc461c876b1432197c45b43318dde06a429d801d1072048c1c480710abe144c5b683308a271bbc0d4853b003a20e45f5812309d2288403884570676144c5df86ef00e239fc9528a191766283485f9105142d157e03883370a56157a289c6ef035214ec1c480710a2614cc19b855f879e267c20c8983142d14ce13386ef141628844a181a909a2429c50482ef053a24bc42f886504a6094426b82e514321ccc309451384ce282c510894300e213e4295875b214e376450482ef14320a7449784eb90be2194172825089d31bbc03884e707ba286c5df8c2089cf1cc4038879916fa1d8421ac52b16d90f76377807107ba32cc8aa84118bf228321eec6ef0d5a1042091c1a90a76007441c84570676116c042832507b22fac42a86ef15ee196c327865501fe10d41338b6d0512282c50484e707ba048a273c6ef1412282c50d8a19128606a45108e4f05de0a74497885f10ca23b424d8250886b1bbc32a8a1b0c9e28640388af70a5a03fc32d8637128606a429d801d1072115c19d832507b2116c5f585870e1a10d45108e4f1f8e24bc499885f10ca23b465f8623001e283419a849b14121cdc683825d0f76098c15d86a1140e114c04884bf1395126e1c5838505ca124626b8092886b1bbc038852d0e621d8c3cc83dd08232b8c8aa43dd8e02475c8aa41239286285c57187e90e22281c10687c6803b06a429d86ef00e224c400e945902462bdc32786550a5a0a2c50c8a1b187241245104123871206a429d893100e20074a2c88d510c21bbc0918267050e2db450483370a560f3c5be83fb14423f643b584d70cbe095430f86311431048e0d4893100e20074a2c88d50dde0f7450d8123141a32cc50b9485086a28821eec07106631eb400841238a761bbc50d8f7909f22df473f8a211c9e1daa00ec01d0352048c28083a909f20b9c498853b0dde0e24038833107ba30841778a210e6e429c3b5899f0cbe18b497f43dd824613e41d481a90a02007419889310dde0e240388a1b07ba28346598a17290a28843988c6d18fa1bbc13382e7120221dc4f4822720410f7649881a90a761bbc1c483df07ba41841c689b31442286495a8a1687bf235495f81570bf2250c48083890722201432f8619116e2862198c6ef12860b9c49881a90a76115431b8af70c9e195408e82891432286c177838d07be0e44506401d8352048c28083a909f224c446a853b08aa1bbc0388e7f066218dc57b86551286286450d838d1f8e28841c88a0d07be) (ReplayFast.packedGroup 6 0x2b52110c1c100e22efc2438011038217ac27585cb10621cc456a8737149e1b9c0388337176e29e46ec8ac71a6a2aa43b382670efa2db42268a6508f6088414e8ab50e2e2a6c2a793d1157e19c45af8bb489d701c40e08bbf038217ac03884eb0e6e1d943a7d0a7066e172a275c1c1071252f403881c10022121c563874f0eca099c5278a1d12b617ac5db85cb14f20cdc01b8b6d0efa044c532912d15521efc55a90b90e2e1eac56a8a9b159a032c14e854f1f8e386c49784d709d51efe008848714ca07041108ad50f2a4bba110c011090e293c4ad829d184e14fc110474f8022121c5278a1d12b6070403887350e621d3c0d98aa915aa1eb424a8a65156a2dd414e8269184e0886497885f10ca08848d047b1804a4d4403847a593b62a4c517809127c11e3e012857d07aa4734943454b9436484c6f64497892e1672243c071038217ac0128445090e1ea45ad8e070f1d121e03881c10bd600949e984450a96381475c938b0a66187c24388248eb7052414e8e9f24c1121e2228fd3059201c401293d31c0a3ae43ea823d0e36121c038802504c21c9c0c88e89218e1d340a4844d00d6327c13481828c3f187c4f7454b80e207042f5802527a611149a9854b08aa1d6c3c7cdc927151d6e03884c1088a0cd475c80d10ab32efc229454b8382152c03885eb004a4f4c222875b0f1e15642f68c9b15251e3e1a48a5913de326c2fe8a548a9717ac0128071098209840c884450692152c299854917151d6e1a485eb0a9627ac51585fd1936289a2acc071038217ac01293d3098209840c88445069215641b185fd271627d47e99157292640645e3808528e22f9460f455980e207042f5802527a611143ad8c9b0ab227c23adc445069233ec2a48a6c8ab30704222834903ba17ac0128071098209840c882a326a608349e98c9b1a9a455c4a582c914ea29bc3b68c15126e05f43eb898117860bd413b88a6864b004454d89e30122299410c8ab50df224340af93d9193a22f41e9881310b61efc87540ed8022278c532829d1536256c55a86f9121a057c6178559126224bc49a883910be32a422b82530b320c9426b810301d9100655a85390a7e2dd461b8aa88383070420091848e371c2438cc4291b911c560fb81f902fa1afe04a809700451ade01284b91cb1047e08f807e8d6329b42fe8a988d4b00946188f03150d1a064ee8aa30d4a28c2200c401038201c437984bd095227a401285eb141a17dc54345558aaa29c2337ca6d0bee2a5230fca550bfa298a200c02503821bcc2f580710e5a10040bb83511cb2064430f83351d4a27a450d8a0b142617c40ee8a171966068c76086371422197c0d48fe508a624cc65f86bf07f60e1c335c0d11c09187e20080251cb20704272c6f30a6510060e086f309ca100429945ed94e227e42fe8ab28803070427286f3080115562fb8aae880317ac012855513d228342fb8a170b6610022ead03718b62c0a2d9c02500e20cdc22185e121ea372401b8b2d05be01f46458da68aab17ac01287270a6627a450682310bee285a299c9e9141a17f450d44e58bd6009439686f300e20cd42728a170d8a145e3668e050352034422944e58de617ac4f48071066a0094396820d0b9a17c450d8c1d19ea288428985170852227427290d1140d144e2998070838317ac03881c11582144c50185f70be229ec567852f0a6710ac174452f80e229ec19a8ea7159200445698025183a299c39387b1156e432456b8a1f15822574555838f071a344c49888550a2e10a444e8a9d1c0a1fc4726451785d201c2274c0250e4e1ec4274451380222b4c0e08ac100e212f49ab8a7a838300440e08ad289d333d466d41c1804a17ac03881c1097a121e2548dc8838300942f581c108b709d4200c5e100e21b144cf8cf5004a43d43408dc900e210a468582df00e22cb401b8bcb0a2e045412d874484eb01c45b482310d8a267c66f802520a2110c2f090f51b920b7c5968037191601f411e4231804a14ba0e0d051140617ac0388acf0bfa29ec19a8bb70352114c0d58ce71f520f1c03f80d1070d06ae88f842b15563b0432f86e722722a745db8acf143e00947b286930f1e40d408e81111fca0d44131893714ce47b49268a5083532edc6119035210500463868011230104a60e08b7a820b0f641e9836a817f29ec4ae91e51d1e225459b88370baa11742a8808b06ed010e39c8632802306a4377838900e200440218335142a148c5b084b70dce42bc22993cf114a27a463682151436393c505840103ba28847f285371b5a24bc1fd863710be086c0d58764808702fc00886ef00e2283450a85230252272c0828e7f204a288402187650ece125439b87af1436393c5048a0b0bf2327c1189240808706a437780710022285429181051cfe28641c5838d071e40945108129139628344a180bf0c6e2bdc32d865501fe286c72785f904ea516445287af241e1cdc252804314122844497854f1bbe0cc642f886511da126c3114275835208c4388891b122632fc17893110cde155445341058dde04a44e58011142a28344a180bf035201c413381050c6e2bdc32786550eb21d4c07f828b023a286450d8a0b0e2e0e341c585f904622844388891b1226247c65f8b0f05e220dc3eb91d11f8e154451087ed0e0230ea082c0710dde004450a8523035242e451081050dce)))) (q (q (ReplayFast.packedGroup 6 0x11c57b8ba6807700441c4807100761efc8c091850c02056c554842b0a3213b46368e890269056e44980110f7e21bc563838d071e00ec3008acd1402181453c80ed02b63a2451b85c5156a101c38a8a9b15be0a7c0d7869715a906be00887bf1d1228dc82d81af149d0a7e38a815b1d120a7a0d7c7bf230206bc85a84e68e2b056c63945c58f7e46040ad8e89114a31cc14f415b8f7e004403884291536224c4378ac7071a0e3c01d8601159a28043028a79230203b40ad88a5156a2b7c20385c5146e1a5c56a86bf89ce1e6485b4697959a032c29b8ddf03a61afa2e2c0110f7e00ec3008acd0c0a29e48c0815b114a2ad4203807108522b7c54d86e509a221bc563838d071e2804076846b15aa032c29b8ddf03a602145a685f488d71e641638c7b0d2e11ac440415b80761efc8c0801100e210a454d886f158e18045668a010c0a29e40768a65053e1c542e28ab515be1be40ad890110723ed422b80850676128616d84a08e2b00443df803b0c022b345008a6503ba224c4378ac707160e3c50e918101da0e240388ad505b2032c29b8a4f1b5a0fec31b821b2059171603885c521710a7e00887bf14ca2a6c4378ac7071a0e3c01d8601159a28043028a79143a46040768071146e228c5279007053e2404498872302b62b543cb8ab482b707740ad81a4853f28dc77a8a651536215441c8fa30e2a0a7c94780230f2e025455a8adf1f69228e77a8a6504d20a5c7b88c030e29224e3df81c090df1efc434c98f2301219e5b690a714ca293c3e3c29d2496374a3dfc603007510d665f81a4844330d40d240fd80e21d8421a875e8077088407e803b01da01c43e3886106a21efc43386f3153a299c3f88dc900e212e47d6946302ee06447768ea51d8218dc41d865f1b59219e11080fd00e21f1c43084b91f5a518c0bb803b06a21efc0c880ed1422282c4338eed1d4a3b0431b883b0cbe36b43f8486780761efc6e44861a4162ada41dc77f1555145e28b80708c6b1a5431a48258d8a37223f8ca030fd31bcc4f447c7807603f42c380710f8e1efc28bcdc9066a12f428b94288f8f01c43628bf31b911a8629f86a08f7f4cd403846a18ed60642275c757245e2bc2243cffb15310cc6203947f17fd08fe4eb8a59185a29b2110c03b00e2088419a823e844303f4038803b177e40241108dc928521524a51823c844301c49e98445182e3a24684871a81fb088474482210022460419885cb0caa2b343278ac700e22efc32d8af701fa299450e803b085610a438d8aa915363bc4500865f1dea121c22984bf048619ea110c01123020cc42e58655159a193c5638071177e196c57b863701fa299450e803b01da28dc56c8221085610a45548a9b140217846e4865f090e114c25f84b713c62ad49ec8c3d197e22e2243c0ff00e200444ad80ed00d61a843be807d04c6278c52781391d0a2a3c45344338e363a22198c071066a00ec11fc719044300ec37441c180e22efc8c040fd80e24cd407e41af802201c44208acd01da39fc3b28763158e18dc3cc843315a903f60089181007603f40e081af1d1107060e08011007603f48c088a500e221042e593b115ee193c5df8aa905162b1c2288453071e0e343b1871b0f3212fc7788deb0cbe06c42fa41c1802200ec07e9181114a1be454d807110822b344ad83890382172c31b8af70cb6193c5df86a101fe01f41458ac7257224343b18a4f25b21e645548ad5071e0e340658fc728e60cc449741c188863a2207eca1d230201c451b81c101fa0cd46e440fd914a1be403888410b962bdc5df807d051603f43b141c1946e460445286f900e2210450e86e9035e172c57b8bbf0516114c6e48763097e03f63cc80fc835f2a6c4528ab500e221045668335066e10fc53c8b6d1cfe1d945008763158e18dc097879915a905be19b8b6c81fb2ad45668a9b15aa278c486809118823d6441c8a4f126244948358e96807703f4008802514021c2451b870715361c0456a86e5071201c40b7863715ee193c32a852d158e2b3406581af13c6024401d833520f6114423d811109ea51ca01dc011153628dc4f18091159a2b540768a791e6e04bc55a88a514ca38ac01d9472835f0094372903f004e29e40978ab482df0e2407e802500221c1c54d870115aa1c2437280711966172c0108337177e00dc3b290a716da0474089811917964a3c11f84f508f62aa46a588d928a903f6012918081db08842e48011090e07041108655159a2bdc038852d22a22afc076874b0eb217ac07e90a304c6044407784510dca3f4207ec011038208843278655090e2bdc038852d035e2b540658acd140217f453c8ee1153603b43a58759158e03fc31b8a1d12b60e2452792d915520e3c1c6838b1fca0b6449787af11da188c1c2819f0bea229c0b784bf024a03f20d7c011090e28040e082210caa2b3457b9151157e03b43a587590c9e2b1c07f8637143a256c2f582490f321c045548a650bc217940ee865f0f022cbc12e8125149e09a474288a7070a067459581ae81db08842e480ec85b329945668ac712b62b540658c9f1c3624bc3f288ed070903b60088487038201c41108af70a5a1954076811d03661d8a076c22103822bdc038852d0022121c69a8d07149e1954566865b08a6114437286e708521d8c1338b6d140217f453c84b7097e03b4459824305b2) (q (ReplayFast.packedGroup 6 0x28744ad807100e629e4847840717fe06d410d8a9b0c6e187426b84d308521d942ce826708f609542258a4f066e429a0eac799081d01ce0089181038200ec55f803f1a222b340348c57120201cc31b932880e7161c00880712302070477086f915360cd403488e910b6239c65488e110be00fc50e815b15520e243b2826703aa135c28080731f46055c51b8271149e0a6c8d042718e0a01c42c3938305a20fec2ce847b024e2432039c1c123021d94133801100762afc01f8d11159a1984076806918ae2404988815b15520e2c1c688e110be256c1c488a70fda01cc360861d07f609549c18a4e83ab01c40e091810eca099c008803b157e00fc6888acd0cc203b40348c5712024c442c38ee10df20cd44738ca911c221940ad8aa912b60e2426e8271149e4e0c1fd86c10b3607540ae8157114d09c607380e304e21c7210dc011211e2a6c682821a84e30a64453421b80e210a41c6838f002229944ad80ed0cc2101ca3c8b6513c6075425581b50b3614e426c85411c0611cc4538a3715b2021413c810d03f601bc07241b582ba055c2ba4069a30201c45df80110436293c0ad8aa900d203a407384d709b200fc3b48a1d230200ec55f895b01da21a4563838f071a0dec0ce82711a222b345ed86610c7a0e1407287c111e623f441093110d7609440da82b8843700fc008918102b62aa401d8abf01da01c480387970f321e545668869158e2f6c0e08c791536261c53c821b0dca1c145f88a37097e0604192421b802201c44348ac700762afc01f9181200e1e5456680ed18f22a6c4c38a79066a070433087991402318c51b905f05a2090c25f8127a2e2114a034c03f002228748c0815b155200ec55f8389149e049c3cb87990f2a2994566821b09f21d5c0348043158d01a60088ab501da01c40348c8309ba0cec29c86f9075210a43818a79094e11ba10dc011007e46040938795159a1e645328797156a293c50e815b155200ec55f80ed00e2086c4348ac700d2320c26e833b0df20ea47708a78875300444ad80ed00e20e341c580690cc2261c26e8a9b1a0a14e42a0842908de11e423d84ab010a278ca3c88d511ae203465f8bd11009086e0088a1d149e00fc8c081270f3229941348795159a1e5c55a815b155200ec55f895b01da140410d87651cfe18dc57b8ac70cc2157c0088a65143a03b4038852d00fa278c3ea82471401086e008815b155200fc8c08797156a1e545668799149e287401d8abf0eb23c2c563828d023a14040088a6512b603b4038838d0cc2320c10d8a79066a3b8429684531536280431e84bf2262278c09c88a68437047428083a912b60d1c54d8429179611ec25589e30d2e089446b88dd197e1f5c7188804824f0044527803f143a46040ad8aa900762afc4ad80ed00e23764563840f14ca09a403484e7024e137427c875f0c6e2bdc32a80ff02320474566866104362ad4296855f94f22ffc08088fe8a5b004453280ed00e20cd42298a01097e3bd412389e28437004410d4127a302004401f840f09ce34940388dd9158e00ec55f8539024e148c85c8215006e19547828119159a2a6c2dd8987096e29e2093c539002228745279181007e103c532826902b62aa401d8abf01da01c455a86f9210a10a463b82950cbe46842e8885f067621d44958d79024d139e03887611f321d8a207c07109ce2bdc2968b7e80d3231c41088c3071a0e3c008895b04d2465c12a829505360a5c14c819d146e229c011870500de3954034437b87160e3c3f2421b940200440388f05153629941338dd9158e19844ad80ed03ba040447088ff08c21af453c83fb10350406330838b071e217c47683850c461f940cf82530536229a01fc01115aa28748c0815b155200ec55f80ed071201c4500803f14f20dec3918c59153610a4080821b161e24cc3b584010a463f7c2528acd08960cdc433421b80e210a40088a0100762afc0768c6304350406038801100762afc01f8a7915aa03b40ad8aa9071228041bd872318b22a6c2148a1d23021d843b284f90a462ad4080884114ca3bd414f821a86f7004450e918102b62aa401d8abf01da01c431b864f0caa2b1c56691e90e2a316455a8a9b114a10a453286d3043731c451b403f8022280456a918102b62aa401d8abf12b603b41c48071066a31b4563838f071a0e2c338821b0abe1d94770863715ee195454d80ff159a52142e2800d14ca00fc45285f5097e370210dd18100e24f3c00880ed0076056c5549181143a2b543ce8abf071201c46368ac70ce2280456688670a56086c770875f081e105c37c87bb0fbe3fc41bd818117e228dc3728d268f3b256c31b8af70c9e195407f828905162b1c8f48acd149e29941c6838b1c36039c3f684d91a9d1c8e32f86710c5a2b1a093c4ab13c50406076801115aa2ad429f8b41159a1eec33484070b220b9c3b58751126224bc4998c5710ca32fc2e984dd16ca049c08081b50f391c566f18d128dff09b40718e8705ed1a5e20394c28b8b19a46d6429f83021752094c4291db9023600b8181043a03b48238197011a02244198b3715f2408c094889e82b7056c8c041af88ce18ca0adc38900e210ac28c84ed0a7213d4008824915aa00ec0768d3502b6113422885a7066a0cdc55a8a79035e18dc32786552506032c6f18acc835f4c4c37f415b8856146427a92030222) (ReplayFast.packedGroup 6 0x74c2b088ab077e0f4c1d2818101da318c474885b043a07ec04880110412021405c88e7195201c40468197016e02c42048587088610fc29c8c1f14d9110e2858598880b01cc01d91ee8157010c7028073007e00ec07680ab080a0b242218ac115762af44ee8639187a23f448382f1195211642c9819088b32af41248177154610fc5578cfd14e5110e07680730156101401f82c9063e518a21fceb900e1101601d803f00e6010c0f682e707d90fae3cd8b2728320fac87943ed804a01c411e812d0c1a205c5de86f3243502ae01f806980760e24184404380e600fc012803b00d208e411d80ab00861ba218eca17143231f49be923282f30d24164927a815701c40bb86b701b1010e0388429007e01a411c8073098203b401d87f1015a2184021830502f21bcc50b8905141a284419680aa82f301c4214842b14f6443c5608a9d147202ae24281811945010e0388429085600fc034823b041a00ec03984c1015a010c1b18b5b0c223bb405483cd0f3614bc2028190808701c4039803f01da00ec430842900d208ec11c820d098200943f8838901561c9c306834901b21da402189b108de036c14a845f0de63e4a06dc0251005036618e8190815701c4215843f085208ec11c80ad0e42172c05483cd0f3606446cf8459136901a6038803f0982009440b872b004202ac034829b08823abc06c811b027a16c40bc4069815600ec01f807300e200949a9860d00d205dc0c880db19de0c7206dc03b007e0e24184807300e200fc076803b004a4d4c03493ff107605dc0c888170c1a020c05583490fe20b2406d863702d21bcc53d81e5a4de2b020b4ca0b1b5a284206dc03f01da00ec0398071004a4d4c30682c902d2110c03493ff107605dc0c888170106130403e80ab06921cac01087f107120a4c01b83cf07f616d406d8fc904c605240f284390de614dc0ee8a0a80d301c4076803b007e01cc260816900fa02ac01293530c1a0d24395881700421fc41c488610f72092441d829b0852110c149803700860b242378637079e10946c683ed009a1e440bc80f9052a40540c68149064a287c53d8a6715922b0454e826900d1010e054804288df0b24431890118ae4e4c8e7416982d200fa192c6f309fe3e4c5778a0a815700fc0558169007600fc039807109820e24055904d004a1cac3da93530c1a205c03e8037066e40248a68309815218ca0b4c071098200949a985c708a502ae03884c1004a1cac40b8021053610a42208eaf01b205a4184820301550b860128a2285974834170423f890223d432241c189e62b82039c03f088a00ec076838900e21ec40e08191064a0ea46cf807309ce1ea463682c9047e4a0c498893318ae32fc16586370eae0c141ec80fd081f2ffc43189f0860b0cd4a148611113a19ac22942cb80e601c45df87648083101c62f8751152a2a5c4a78041036903f692e8a77093e4522039c32503820e2401f87b100e20ea4222807301fa31b411fc071007e12f4260847b1b3e064401d80ed00220b248a49283126224cc49a883918ae32fc654919907b233fca1d823f263a0e3c1c58fbf20624c44104896313a503f63d490b501f901ce1c48c6d007e0b2c19281c10f6201c41d48d9f007603b45df84450c2201c41d491690592103c1338191127a1d7c3909283126224cc49b8c57197e1f5c8cc83d9060a0d249e285d31672060411181dd00e60bd414a8eaa860b1114038875b214e0a2419b8304859700fc2078267064a07041c487b100e20ea46cf8191088a009401d80ed0e4e1ea431982c9176e4a0c8b482cb126224dc60b8c570fae46641ec874f0eb50f669148a92859700fc01287270f5207040c88445064a1ec403883a91b3e00ec96d8933197e24c462b88550e5a0834076846f0f4a00ec49888391d52315c01f82c923320b2c4b28a3085970f645158a27145a0b2c4e643d981da24c462b85d107b224cc65f885500220a8c83e931f090621f410481b488df009439387a900e20ea42228349140a0b248d192a3091e4f14206924e881f0094038875d0eb21c9a1d4c0250a4612e43d393d327ae1d74a504325807e01c415cc4290537009437442998b024f6a138c44503ea3ae464d8e04848f040403841c1807e1ec4222803b01da01c40bb879303aa2d6c8038dd9038228545508a71048e04042a14247807e05dc01d8aaf14ba111416481490f2600940768071174a086c5498295288610346db88e113b6217c57e900a838300fc3c984e704ce11140388dd90592401c0a48b5b03aa05dc3d880250076070431b8c29174a0a5410d94431b6e1f541388487048e2a8c29d8a9484e31f5401f82c9007603b4138824724ba2a648058a76848f03b414c8a5514ea27c412389d28533101c14c8c95152d0a66076806914b2275c12389f484e329cc50b8ed31579086e0128177174a1e4c222878f179229fa0e0c03f0f2646bc038415b9c62229a080c42919dd01ce2478a3480d31154076840d068e12144708cc910be121c12884070c3a325201fc0110712460401f8c6d158d00fe0089181007e075453281c11a222b3403488e102b62aa401d8abf12b601c40398ab5204a1e5c85c8267200e18dc57b8a4f01fe0402039c01100762afc8c0803f03823444566866101da01a462b890103aa2994988815b15520e34474885b11ce32a440e88e110be))) (q (q (ReplayFast.packedGroup 6 0x3e2c716836b020a0c8c1d3800b110622344508561065e44c41c940b18162180c02f93d1007502c60f4876900be00ec3718071016e1adc306886101b224649a987f1041a02c43798af305ae2b02058c769213e02c450540d980be01a43f840b78ed2017c01d86e301da01c43f880d900d23c748a68741054101a605b86f312ce2b0202fc07100be01a40e6836d03d2367402187f10506005c74c946300e212a401d86e701da180c7638b69047a44d43e5879f067621840c8849f080e0dac44a82f115f20b2c0a487430e8220ec16486a086db073402f807100761b8c775860300e2017c0e68d9c86130ab40e042eb997e2c3c29842cb973238346e641cd80e2017c0348349010600ec07681cd2376413411d81e910c2064476382a10e861d0441d81970a7e4c5c4da42a18fe205244438a071ca2285c63182ad11c50736038805f00d20d2404184a90076073439987370e620b240a48e4703221db4498892f1266215462b885f197e09d45b486030e9a1e8c68542759c8e03b45ce8543264a4a645ff93c50c3a2e5c9ae41cd8076073406c81c90e7a1bcc64941cd80e212a401d86e316d21ee43bb8c448393287c029873d238101a602f8071095200ec37180ed088a01a401087f10d6e183481488611d8a24640c8820d039228e45338a1f039a2b0414f86d310761cfc56441cd80e21b8c30689190d6e12a4373945d04ea505468580d702363d9a0e4c069088a01c402f860d1d8a083425490290322381c01d86e312321adc43087f100421b9c3798a071416427c058823128ba21b42d994150542146c7b340b1942e060414f8c1510761cfc97f406980be111405880710952369c1f6405f80e200ec371802100d20724165805f1cc618345de87f10faa21840f48283002e127c175832906123cec04281cd172a3b620e6c01700e212a481481910c1a00ec37180ed101e20245e2894105e23a3c1b6833b07f6329429c876b0cbe073405491890de639ea0e6c1cd0db50c2603886e30c1a0acc16f8c8a85d733ac03842cb80e2015c70c82391d85017e03884a900761b8c02f82371a062ef202fc1c900d22184034946300d2017c27c87f103d20a0c5208ed8850739944f241e9a0fe29ea02fc06903922184a3187f1007603b40f482490e721cf441d82c902920c9476c8a7b00be27920f4c069039201c480487b903af171c70341c980d201c4254803b0dc61b9c1c481770d6e020c78b89c30322075c68590091f760cdc98385b90a7215942ae83d504da05243a281e903923114054863083d3518c3f880ed03d2072c8d289310f920a0c3798e6514162f4c5064283a53e2792136c3d5059a3a0483841d7984601c20cbceb3159101a603884a900761b9c22291bd00d2148c3d389c305d501a601d873103221cdc0a484450e660b2403884a9237a1cd43a3802100ae01cc09989c913e201a44fc413381da01c421881331292274452a8a6114b6297400b849f0a7e0e2c2038c39126224bc44c886511da357c74a8385005e222a099c0ed002201c42188c9f03ba24cc49b8cbf0fae30f43608ebf0ffa1fec0998def156104ce1d58c9f125e23b442f829d03ba0e1430e825104da00bc7fe895305062542039c44500761cc40c8873702921cd43998747002201c4218895924ba0d644ff8a63158a2acc141838b02be08b414e8e5d03ae1bfc01787fc80d340644fe89f713de127c61c88150d2d00ee03480730076010e3878a38807f240447e8c5705e242b201dc03f00760e241848042811f4d04165404380e200fc01286e9085210ac099804300e600ec0768197011e074e16486f300e21fc45068a11142e518c1a383a51e6a4992047c03f00e21adc01286e9085204cc0218073007603b40e9803f0c1a01c435b8e6301da00ec039804302660094374842b0852065c37990290f36201c23d808f07d620ec4308a0d1422285c4e5808b0cbe14ec7f9419793ca2b0453d8ac9153a4794555848d228e06440bb83690cbe0b24731860d0f36065a1d2c6f3141a28645088a171e92282a1b4c9e5158229ec54e910f2015074e430819106d21bcc4f28ac114f62a748c491532015023e039803f00e212e4430847b0fe204cc021803b01da092404786f3141a284450b89cb065a402c7fa865f032f201c1f5408f80e620ec01f80710972218423d8133008600ec076895d13ca2b045648a9d032e074c1c6838f011e0dda1b4ca0d065a330a0e9cac114f62a748878ca2832f04cc0218073007603b44ae89e5158229ec54e91e5143e005c22e8f63117222f44a0881306d2266c1918154826701a40218073007e00ec03884bd026628e47028611020202ea099c03f00d201cc01d86f300e212f40128b5b0fde0cd43088a0721a20e1c05d8429201223e42d683c50a2614d205dc335113902ae9ee8f3a811b342c03580bb1e7501a603480730fe101a60218073007e00ec0558069011a1bcc505802500e250ac05880b792f2285a058c7b328d201c2046c02500e227945338ac128561ecc53d8f8728d22a72034c03f00d201cca3180ed007e0b242028c6311d2216c0c080431c0a01cc01d8071011a279410e81fb010a024454e8c1f0a72459c0bb843f1e75023601f84050086381437989cb0de63e4c07682c918c623a442d821d161206040fd81330022082462b89010c861ae435d83a507a6) (ReplayFast.packedGroup 6 0x2dd423e4013817e00440028acd00be29943d680b100e219540598012818745ec49c40b380761b9c0388337016502fe0029180816300148c08011000a017c53280b114f22a6c566803b01da01c439a873106b22b5402c8abf017a11ec79b8adf02ea00f42918f2880b3195402c40bd868e451a058c011000a2b3403893cf2301017e008800500be293c00292f50075017e00880050076017c14e8d0080bf0044002803b00be3402034c7312301017e002803b1c76017c3b4824505ce00440028acd0c2e00ec0388aa90e8a1eac03480b110be24bc75e85230a72153c54d84a50e2e351c2dd80c3027a3eea058c011000a256c129825101c6039c04ac19f033a229a034c005002209a450e405f800a00ec008805f1c762aa202fc00500222ad44ad838d071e0e2c29f8c27125e217c4328e9500be01a40ce826b04a101a61df85610f9e067c33e405f800a004407391971439001601d8071000a002e25e86e72745001601d80ed00e2017c0028191049205dc3988739107621840f4800b209a0a0c24f80690de613fc196808928c60b247c98330811318343524069807600140c887310fe201c4005904d00be1b8c0448e630c1a010c6e48068811300ec00281910e6201c4005904d00be05dc12487390dc603b4164836900e7180c28b400b807600140c887310fe21ce40cb81e902ee2184124883b0e7a052402f80ed0016518c164832512ba2a7450f8a6704463a140d2820511fe242428088ed0fae0e140ad400b807600140c8873103d205dc43082491076017c03890290c1a11ec260828328ae002c37984ff1422282c0398a16801700ec00281910e6218340389029098205dca2b824900be03b41b4803b000a06443988a1f00e240a426082830e7a0524124883b00be2a7453381390c1a11ec3f88739032e0e3c1c680ed0862197c6f08ac1017e19d400588850c9901ce0af8ca0808314e42778d9e800b001401d8089012a010403984450dc61b9c03884b91e2e1e9c29194270e56112c13985c30e4901ce0398095088a00ec39987370e6a0224002876900be03b46cf9169016208dc01d86e31fed02c60a482c9248a24c449b8c570fae0f643ad9198808301cc01d80950e6e0524222873305921cd404480050ed2017c37180ed00e24f4c5ac8d9f22d249144988933126a24dc62b8cbf19521f5c1ec9199180203f40208e9f1c36135c4ec407380761b8c00280950e6a1cdc0588149011201cc4e489e913f227dc3018e5d16b227ba039c03b0dc6001404a87330e6a1cdc0588149088a0b243a380890c062d64099807281631424038409580be00ec371887f012a07a404482830ed2017c076838900e202c454e8ac103ca402c41d853922a64fe42878e8109dd02c604a81e901120a0c02f803b01da0e2403886f31422285c80e8c592016218441d853909721adc3a1850f04e6096204ac3890162197c3b48d15012a4622058c65f0ed21bcc72892ff012b19243184089800a1da402f803b0dc603b40388c17011207a43068603012a1cfc41d80b11ca21bcc68a40b183ca1bcc85e8c59142d0256038800500761b8c60b80890c06183426081e90472017c07682c9222a074c0f2883a811301c40028db709821da402f803b01da111439987350e6e46f43d383490592367c0a4876b126224cc49b8c57197e1f5c058916507b246649e28ebf1671001602f803b0dc601c40028095088a1ccc39a82c9016e2c044998cbf125e217c4988c5710aa02542228769011201c401d86e3000a02dc39b81490e660b241a480b104e902de3d48db0816301c426086e716d2180c3a687a308990226002803b011202560588042811301c426086e30dce111429187a7284e112c8d580cf225e3c3a002c05f0076001451580bd00e202dc02f8005152612e451589d7007603b45488095088a1ccc3d380890592215c5878b692545025602f8005016228aa044c0710972253c01d86e30e661cdc3d38a9702921cac1c6838f055a08340fb81f91f16022407290c4800b02dc02f803b0dc601c406c809502fa073422287330e6e0014164814914e229bc15684b90f4e153c3958775041a0b5e498885517f5073605880d882fb036401d80bd8e6a02c204ac0d9016e017c4e980b1000b00ec3718071088a1ccc39a87370592052415680bd127e276c4ef89d909721e9c1c6838f0a9e1cac3ba820d126221546e681f7012e02544e4817d000902f601d873702920ab4222873305921cd437186e700e2073425c942700d602f43d38f94817b12340488769171e08345fd88591022207405e8c41002e31820e6c769142a367c8c741059376316c64f40d9816e00ec37180ed00e227345138a2f00861114399873527a60b24516854f20163b2a05bc0b701b227345138489008625142a2803b088a1ccc39a8737146a28cc1648a2d029231bc1c5838f20d6377c497893510be21944768ca91d2a0e142488c5e81b302dc2a2858700be00ec06c89d30912310441c89310162111439993a881b302dc02f80b1090a151401d80ed088a1ccc39a8737059205241568775126224bc4998935107223b465f8ca918823e7c2a39225127e49744ec838b080e0e1474d86fb0b3902de2c3876900be00ec4eb8a2b14da127c05884450e661cd454c8a971b3e101c61c893113ea005c10e80ed00e210c442a889918ae)) (q (ReplayFast.packedGroup 6 0x1ce407b8aa30152001c03b89f71522023c07d865f0d062a9c2f881dd29624acc3088a6e811f1ce471c87d1011d001e07b80a9154602d452d812115561ce40128a2d000e25fc2bc869b0d062fdc0858aa681ef1ce4012860301ee33a2003c177016a296c0908aab0e72009455180070fa21e1c9438aa70d321e3c16a810b829209bc45f89f6800f02a45518a9102ee2a8405a8a5b02422aac012853901f6197c3418aa7020e29bc24285ef068e101c959900f03ba076c46888951bf2001a083ca91154202d452d802516b6392454089d9227a141a07dc7390f12273c31640f7a2763f3a05ac83b0166284c07b802501f62a9c3068729047627641738f7b016a2a8c4fb8a6f00e23e1c7038a9081f700940388db1020e284c012836100e236c405a819113ee042c5168211026603ec0a44133942600944fb89d9045202d4551810b145a060453780711f0e2a446de8f3b010a32340fd92091549042e79a8070820f1ab405a8aa1020e28b46df8b3f19aa184487c41078d5a2a8450989f713b208a405a8aa30be2060407b90f914de01c45888f3b080e127c1949254816b1c343018b3f14263d5c550883b28960d8405a40fb855a489a07bcb5b01db1bd454040e18e6205dc22282c716e636fc17980da816b27dc5168211155202d40c89089124e00943018dc90bca01445c440b59552161c05a8149145a1114164802515da24c442a80711b9a180c05b8e07122102d6554835915424dec6be8a13032218dc9ba8295057628b40908aa51f3624c44998855197e02d45378e0913ed02d6554802506b24d144ec82130d462a4459d9226811f2c840128787011e4a1a049d2cf20c5013e027804b0af900ee2ec81650309004e0098eff0075004e0498dd900761ea400980b50e12349c5df8e7e80272b5455a8aa90a7e004a049c64f196614643fb803b00b2456c2128337259500ee01d80ed0c063f4a01dc64f196603842f585231cfe292c39983a91bb2193c2e38edb0c5e00ec32f80f70dde2aa4566809315a903de50e8a21141a284c50893031fca20b48aa40e18c9e1ccc502842b1a761fdc0708e7c81db46046ec80110f7502d6377870d2302193c6598a0d140e016477f8a1b142a17e424e80b512622fac89140e596da39fa05ac6ef0e1a460477f8a210c9e02d450480bf977e449205aceff142a0ab45768ba30cbe284c28c865322b502ce39881d481631bbc7278a2114321bac3868335196602c48418a130e6a04d459240b1800a32cc31b8b710c42284447889331fc9024e73f826700e23bfc01d8a9b0a9e004c55f9485126221340408a79066a12dc2298a0100d6287477a81ea810319a42f78c58807701c42148f05094a0474971401389a2001403880930076004c52791810c9e3a2451b8b99126224bc426886509b613e473f82670c5e18cc1f98fe108a2287403582b503d5004e01d801313c646043b48071177e01c473f8081051212ec971403b8026278c04984d10ed201c401d9181143a193c5df86131cfe02049b2833704ce0a1c25d893114023bd4229884d26d900ee8c08a0500e22efc73f8a1d0c9e32cc3b48dd9149e10a43008acd14023be453288a505162db418a830106262b7c2bd80fb18da0e5c85081cb0cbe053c0429472802713443b48071015a4614569864f1bb232cc00986e508522efc79b8e7f0076352c7fb8d27048500ee0388bbf1cfe193c6598a79295a4d9414386011262299450086f71599004e3b48093015a46145698a1d00e23a24009803b177e02063278071224a39fc4cf90a6807728dc3b48eff251e0202009c093230a2b4c32780ad1d1228dc50e80711966293c0098f591732248405a89371dfe1f5c3f08a6480271da42688093015a31cc6a540118c023fba002c011007600140098ac701271ccc8c04013816201c4009800500761b9c0139180802700140088a01000a004401d80bf00e202c4373801316c229e2034c6e700e2017e01a83dc8027004400289e3143a08a400b8013007602fc3988ad50cc6017c54d87351552153c1c5838f071a1cdc527806912b63f1c6ef8931125e203442f886511da0e141bd84dd0126042c0834069800a004401d92f7002200140598abf08f602c402f8a9b002600ec373807100d202fc3988523284e2b54225807d066a0cdc57b8a7901b20d1c532829d1a5501a600880050162017c01d8f3701da2aa403480e481db3a9403840e5800a017c79b82450162185c01d86e700e213445b0874481670044002803b017e1cd4554838b071e11ec37380710162148c2258737149e509c398805f00261ab430b9127066e3cdc03e8a1d15ee036416c40b1800a460400980050076004455a805f0df22a6c4ad80ed0e6a1cdc3988aa9149e2b541c6838f0716198c7e3892f1266217c43288ed080632fc74a83850c3a0b94158849b0d721634a2a405f8026001401d80ed0022017c53c80b3156a02fc39a873116ea039456a8c390c3202c2059c005230201c42528011000a00ec37387350a4602cc55440e58e622b543318ab516ea4c22059c44b066e02cc97140d996da03da059c071094a0044002803b0e6e293c398838b071e017c00986ad0c2e149450e87af05b102c6497861d0805017e009800500761b9c0088071094e02c488f8d93157e4604373873116c2017c56a40b180761b9c998807080bf) (ReplayFast.packedGroup 6 0x2adc53d82d9153a1214124910f0006013c56092010bee22e4587830124364d1c1f5865f08190c06001879b004a4644393404f82ee1a249d5804f07d50bce00b8b9485cb183400142d9800646b4046c4a92051000e046800285a71a7c70380510bb6433a046c08d14ce4134038408d80e229ec567808d158217bc0bb8ab704920b4c16482d9221e2a748f28f2085b3023456082d3059229ec56785ef05ce05dc55b80ed140649ec51c42d3820e1ce453d8acf011a2b040bb8ab70492001c54e908f117232fc8998a03199a0692046c2d300e1000e5678a0314f605dc55b824913ca000c5338749011a0b4c2818a40811b08b40bb8ab714f6127c56785fd25c209240038ac10b9e501c27c8503153a0234804880f065248ea001ca1f0f3e05dc55b8a7b13ca127c5018acf0bfa4b84124800705b22b04a038a9d137e2b240388bbb162208dc1948a391c5a000c57042d99c6e0b4e30180251b92287c3018177004a381c25484290f3e44d4533833b05a6052413482d900aa1a7c62242d9940629ec56785fd156e279424f8ce085af00947248b3b04920094778842f0eee1ba216ac02519660cd440b8eb9097a381406883cd08a50b1e37989e9064a2852158c02520650abe2438ab284eb0cd425e813484e71cf471c426b8de60f5a12ccaaf03f22a52122c9f903f227d2110c29d0433001436842138e7233a2102c467073507e62a2853b0322092400341f7804a1d0c1b38ce483e341bc9f5415b804a056a0f2c639155e2acc4fc93712345077e87893ab0c0e179c5a48b8d060630aa05fcef7119e291475080be83b73bdc52281da82df12ac5df816e83b718540ea416f9b5610a427587330eca05bc22541d5919e3a8477b87330c9e172c19b934b0c25074e3a987590a46047401b8889078e07c403f85b70282047401b8505019a0a344878c07165e36220e6cefd108107162408846830b1c34377890a82fb009411b87c50576407c87f4179804a197ca2382c882cb10a4254900911f214d20adc65f27920b220a7ce77192e0aba09ec42900ef00946464007800e01dc52d87a9107501de03b8a12826b172c1c38135173e197209ac5cb070e0e0c3288eb68217009464694ad0152466c31a86932931041e39c82b881db01140108057109101de003807703221e4c20540b580e2184425e833501760e1c2d6900880231834362871b19de009400887451b92524c15991071915023e05485de80ef20ec00387a715421c341ac8025142601dc4fb808f016a29bc6de81a512121f5c75f90c7029102d61388070811f11143868359059219a43998aa30c06281203bc445004a01dc5518603011e197c1648d650c9e1ccc2df408f80ee2a8c3b480070f4e367c55084450e1a0d644fb876b126632fc0d28a6f00e23ae42a48e0480ef001c3d38a9114262a84222870d06b219a44fb81dd117617c49598a2d14de01c40228d08800f02d40038191011e01dc0768aa280ef01dc4ec808f000e064405a8a5b16d2041c54893ef154212e4540810b0de22aaa085c08f00ee276405a8a5b000e06440838a9127de2a84301821905461c341ac944b1f9a2a940a482d71f35041e301807713b202d452d80070322023c151870d11f629bc41d83591fa627dc5528bdf12663e6a03bc10700ee2a8a083c0b5000e064404780ed9076173452d89f703da1c341ac844511760bb2047c00703221c34516877f15560d641b08a6f01da2a440478107294e077c6cf8c751545041e0768361004a041c43f8aa2820f001c0c880ed152227dc386877f15560d641b08a6f0bfa02d452d83470cd2041c0a48b570ada46d45508b31154903b6509810b1546180c70380ec82171dfc5558445145a001c1b08db51ada0b240c880b514b61c341ac89f7020e1f1c0a4410793b21dfc555836114de1c341ac89f7016a296c7e690071a0e2a847b684f90b9d023e23d848d1b722762003c08f000d01de09a8b68800f041c00382c9154e01dc0bb8aa1016a296c9438295021604f44ec814f11f629bc4fb82211cd1053e548810b154604f44ec8077250e0a545538177154202d452d89f71c0a39a443b8899170610fc537413d800e2a9455182c9154e05dc55080b514b6009472489f7271629bc0d28179120228b462b8db5130e2a42085cb69021604d625a81de821701dc9438bd7138e28b465c814916d205dc5508aa713b2042c54884a91bd1042e05a8a5b264627da03bc135021628b403b8b6902ee2a843b480b514b61cc468b87851556370c2328a9103be323c4ec4135821601dc4cb80250c0644ec05a90b103be08f2085c077004a180c28a913b02ee284c08590b102673604440410b8e62102a03bc077020f1cc441d4077954614e40bb802500ee042c306810711f601442bb8691258a071436f410782ee1114555860d19ea28b40838a6f13ee2a4423d81810bee328a085ca2d000e2a8c0bb8aa1016a296c0128aa70592042c06d829513ee085c2f8897324f621cc5378e692009042e00382c9154e05dc55080b514b623ec53785ef24f627da03bc53900ed03de1688477029633b203bc077011f111441d407793ee001c0bb8aa1016a296c55382c900ee23ec6da8a6f13b2101c0d2815f093e355a03bc9f7016a296c55381dd154617c40bb8aa1000e0b2454892b314de2d6c6f4400782ee2a8405a8a5b004a))))) (q (q (q (ReplayFast.packedGroup 6 0x28e45338011153a2b5c4b88a028393007c0088ac123ca05ec014800315ae29ec0e491ed04021adc6958ace8403000c56b8029039247b400f801115822a7453d8a8d003620fc00341cf803e00448f28a7b00062b5c9398ace83932b040bd802900222a7400f800315ae00940e78007039211ec72c8acf290a023c93841c98022000c0e78ad7043e07220e7c0251ca6006a0e4c01f00222b048f2817b00062b5c54e8a7b004a07244988d451592323422b88b9161e073c7f485eb0c1a345420641cf9582000c56b8d45159205ec008801f039e006c3b5837d0cbe183437641cf82f6004400f80030d6e10ac1be41c99582004454e801f14f606ae41c8bb482f7004454e801f14f6000c56b8025156e46b40bd842b03922b040d58c8d159246243478931140617dc78641ab8022000c01481ab13ca454c5338ad7029247b475e89370fae4efa0bdc003000e2b5c0088a9d0052299c55b81ab13ca287c72e8a511122007c53d848502f6280c3f58ac1011e17dc05e8ac8835705ec01281ab1472305c03841ab940605ec008801f004a06ac6e48ac0835700a4533821700062b5c15181ed156e004400f85cd053e117c0e78aab0cbe44cc69d40298022007c001802503be2b04014817b0356398c3d98a3914061ca411d89668053077c560800315ae0044014821f003e009450182cb0c1a08045468f351e3a25dc51c420183be000c165860d1a2a007c53d8ac1140617dc3da801123ca00a456b821f153a469c45c8839161e24c43ba85d7052a060451c8237265608044f28a1f002e01e411480851e310b2e50187b503be2b04008801f1b9e2cfc4b38a3885732354468883905e2356c1f08fe483bf007c00888cc839305ec008801f0fd500a60e48ac100520094029817b0022007c6e441c980520094029817b1232004400f80030356398c18041ab8c562b3a0bdc011003e000c30686031d922b3a029c02527fe0d42014c011003e009443f801a802300a4029801119be12a48d640118052014c0bd8dbd143e009430680111c6e12a42748fc30565004650f8e370052014c0bd860d000612a400884e882f700a402980250c1a12d422d409f8c1a21b4012809f1631014e5018025005218349f48ab7003e29ec0018ad7158217dc02984b51d8a413c50f820d0472299c51c86d3053e2b24555864909ee027c34340538052183402987b31c0e46b2029c9e51582280c01280290c1a4fa40018ad714ce1d24029822d02f632640808a1f0e7e1d0c564814923da09a443e417b804a00a430693e9156e007c53d849f14062b042fb800315ae001c8d684291e76287c0428e5d05e629444078809191a2c3c17890ad1591014e01293e9000613a4254801b195900a6038801f004a12a4014805306a23cd404187b50c063cca029cacf003e29ec2548029140617f40108ab70572014c0bd81ab1a06000c56b8e1904763b0c93341ab800600943a0874327e63ba44da417b80a6007c0128029177a246411b8d9c80a7007c53d92e100062adc56784a9004a00a450185fd08522b5c3018ec716d244d448c8237061e0c1c19d89e500a6347424f88cb05924fcc069c3652551014e55b89e5093e28e40128bbd041a000c5678a030bfa10a42548ad7029225d489a833b1a1a013e44a82f115f20b2a014c42909522b3c00f8a7b00062b5c0128a6700522adc3dc872716d217ac5608d15140615b40d28a51007e323456440298052007c04185c7162100a600f808314ce10a42548acf00062b5c70380291386280c50f804f0a7216842b28d0b04da3be40a4404f804a2ef42548083219e013c675835f066e0fa461180371e0e3d52027c42916ce047c7aa4029803e020ca11401f803e184416b401f80e2013c0148611000612f436288db066a03041bc8a03184608f422981ab003d013e01486110006013c8688a0300e212f4362833506f20ccc6118ce70356114a027c02911b646b2014c0250052013c11b881700e1013e0148611004a013c91884c321a202d4393404f809e000c0148611004a52ac8688a1f017638da014cac100062b5c0128a39005213249608ed51406014c533820d0302034c55b85d51556326428d8bce8053000c014804f018318440608025183a2ab2060c0250f6a3f52014ca39153a2794048800315ae009453388910986396468a8b771d4a287c10f8bc68007000c0ef82d902f600a4060879b0f3e287c0e491c100e2042e12482e50216420c5db42e5897a0c1216cc02900060b5e258807108520ba216ac23d18c905ee014800302ee0b540bd8c6521a2287c75c8e3682f7000c02281df005205ec8d642d5800643248d641df80060b64014802505aa077c16b42d58d2617820efc00303be1e6c0bb82d485b305dc0ef879b000634248d641df80060c848d640c18052000c0128727009f12f48d640298c22000e001860d1406013c3738177156e29ec16c8a9d090a0924003910f00061e6c01287270e5208340148da928ca27942658749002e077c560920123ca17dc45a88b9117a21944a08813000a3a3c0608be109b5077ea32879b0d16179a014c0030f360094393919105b22a74001802502ee2adc53d848504923c6c0148312809f0b9416c80030f36013c18981df124a4eb498083031add0c4e16c80030f3600945608729186208ec180c96f1471013e50182e502ee) (q (ReplayFast.packedGroup 6 0x18145db80cd01a2193c25f80b181621bbc059812c820b2a6c37c89e308ae024445e885b16160a548518a4f17d202cc53240d1897a4602067c605019e2eda066c605176e0334067c6550d8a4602066c359018e1b943028b9308521b9c5db80cd1c0a033c25e84b704860b1410580a700964604327846b1bd5033e19a86050ab2114c6118134819b031c37283350c0a305c25f85592301031e37286051de22e4c5db843d019a031c067807d22e23d944e38f30819f18145db86e5066a3bc421e80cd018e0d642208b93085210ac3738e0500fe0e1c08e83fb0fbe033c1708f770485033e32f86371f521a4c8c089ed0322000c00391b70de61fa45088a0b1fca07747688932819b0cd441e86c700fa1c4a063c43d0dca0cd43028ef10cbe10a43738bb7018e073432d83211c0a3a047b5813f04ca229410a81090dde28dc56a8a9b13c6293c0828a64818f10f430283350dca031c09a8e0501a23b548c040c7887a18145db918102ee0304a1480cd047a034406780c724b23d92066c43d0dca0cd43028ef1172610a42158bb70d4e3ea467383f700fe0ccc0668d48827f10f422083350c0a3bc45c986e7176e44ec7e8813f070e38140e69180827f04fc0a28f75173e1b1c211877d0b76098c31282dd1eee46021b0c65523010d6630283318e1219ea192c035094a149216ac14b248d09d62f9840c843f199c3264079a886086a021c0790085073e432812f800a136a03cc07100f228c40978e0513d627343a38445003e28d4517821f144e073c1248a2d280e3674515421f8e8e007c2228eb8839f1d1c00f8a2f025e2734513849f088a28d451d807100f228c46ce8a2b0ae231d203cc60305aa28d44f5812f139a09d45138017039e34c4512821f004a281c11e8bbd0e5a28a423d84ad00f23c545ef880e85ab073c10f812f004a11143038a390de250845144275839e087c097860b05a9073e0e787a90085073e10f81cf088a181c51c8e070649073e10f81cf0096013401286031c0e414c5148dbd0de228e444d89930d4d087e13a8f57043d09d619886ad025e0d8451c930d04ea0d64190c8db1dce0c821b0c3310d5a1bc4514812f1a122332198c025146a11143038a390de2209451441cf940e073c37a8a28839f0cc40e7812f1c0a0d845918eb886c30cc43878359804a28e43d4894686630cc410fc603025e007c3788a290972087a198c1cf00e209d6301827514723f4c1648a35025e38143668a25025e2734517815f13d6289c247849f080e2f7c48388d718861674214857084eb28bc0978a25146a38144f589cd004a1d1c3788a290c0609d45138a410bc213fc32f8007091e10ac45841cfa1ea073a192c6f1145104be0128071140e0cc45128325025e1c842608b8f16dd0cc61738325025e1c8403884c1004a205c3069051146a28c41848a2f16de1e4c51d8669091e23f4178940927be001a097c07109820094097872c864b00944228325145e01c40128db109821c9c3878a391a6a28b43018445146a0d8c5188dd90592123c48088fd10720bc4847940914561cc45df90090b861d7a192c309140d04be09780428647020c6e4412f804a25ac1ac80250982098451d8323146a28bc4f583250c6e193c57b9083039a28cc03e83351a16289c0978a2a864b00942608261147648e419283611b7a37241984361804a13041308a3b24720c8c51a8727047628bc38690e70e9a2814065848f11fa0bc45968cd286b310ac0128cd6866328ac5188445146a1d1c00f8a2f004a1c9c13087a91476289450389eb0cd23be40ee85f12566052451383311dae001a198ca2b146228d44f585f103ba28ec33492b3144e36b431b8325976e01c2191c44500850c565df8d1086272efc84d430f8d1218046fb419b8bf6066a184c6f3003d09660388a5f157a05dc557830913ba47bc3c98dd916b60b24539825928f2235c65f81a513f509660bb8aaf0f262d6c539849f080e1cc48038a491bb2057c1248aa312aa13e427e85010ebe1d8c31b8c2904b22a5410d8a17092e04e41e887ec861347bc4fd8a1714be2af40bb8aaf10d61e4c8038dd9271636dc52482c9146209a49dc93c4860f001431041cd95ee01f42ac41758c1e0cd425b841d0e2500e60ba8523097600e486b81cc860b129c89b429b88560a6a05ac025102e2d6c86880b486072d746ad430182a60a9c43e42d98aca138a16bc4c717d90b2e30187cb1199087e012941e8403436402841f58d3a44344e3888083cb011452a40f78f3603dc13941df8ede1dac14a865f15ea39ea0e7c0251ccd05ee5578ab313f217c455882c903c9020601287b31c6500a6001873702921cc40c8801f088a2acc72e925c803f000c0148071003e0ea429184b9010205ea0bec73720360a1c0be41c994222a5c54c8a2b13ea2a547c1830882f71e9c9eb86e7004a4f4c29184b90ece170c22540818dce3cfa00fc7a7004a131c395823b041a529c0bb844501060d240c8915925422da459881491c8e358400382ed003e153c77c89f1010227ea014c1f50005007e5308a63144a297c0e089ee80230094a1c8aeb18d2182c2d2400383be05ec0148a670006004400f80251582072457982011592073c72c84c724a10806001802903922b5c008801f0402006c3e64201804a33cc00f8a7b158205ec35b8acf0bde00a400181c915e6) (ReplayFast.packedGroup 6 0x49640cb413f80e204f630180410fd504ee3368070826b07cc65b40c78f42031a099c03f00e2076401284b90082180c1659051064608f208ac53f011e372a07bcab1156629744fc85ed0c720a8c6b98c3c818f181c344879b250a22a487940a98f6a009416b40778f260482018c03119ca1d0401286e91b7a10ba018c03f0152031c32f813d00ee10ac0038d1d1ff2044c06f803101ee3bdc09a8af1032231448088b0107123a4449740f7806202a403b8ff90856347408980df027e001c09e80c7000637543b88f6520220644135865f0712137c4328dca806302a403b8ff90856347408980f9027600c409f8025097235ec2dd87b51ba9031e57a80a98e82009406386e9085642ac01a861301ee0af408a8695015104563a080250dd210a407b82c10856064406390ab057a045493c800701be35fc115838907ce04cc6cf84df10ca24bc9b240f7818e1d0401286e9085642ac01a8613028a00fc07b949902fa0b8a063c741004a031c37491fb02ca184c808862f22ea52741de82bd22fa4d842228df50d5105ae5058a0d034a27a20b2d1fb0e8200943748165057a0a1494d4165a3f62c1c3a080250dd210a4063800702ca05ac0bec573015105ae001826b03224d94497808f10c105968fd8b07052649e49b080c700621d0401f817705c60e74a4c908101ee1924099920d00821082018c031062d052e5088de5141904d63c991fc826712e42dc40f79c023e9a063c741053500fe0fb80c7007e1cf407b82d1236605dc0388025177e04d40998d77031a41a47ed4135966a3472063c03f05a246cc0638dd5007e0b440128133041600fc063873d01ee0b448d9807120be08e412f81351a16029a09ad0bb02962c52099c03f0e7a0b444408b2d212604d2063c2d102ee01c43c98f8504e60c84169869d026500fe01f800302fa1cdc222801f00e200945df86e918a210a40b582e502ca4a5c06390a082cb000c222801f059245a42228191250624c462b9199126e1f5c4998cbf004a4e2c0cc83d902ca4f140ef8b390472069411181dd02fe080c53a894b0d820a54973888e83bf4f142078b390c6e06940ee876513a6099c460419981fa2aca0b5c0410c0610ca0b4d365250505969c58531228900fe0128ee9007d044608881151a15023e43284ff025d00fe0b48747011e1d1c136819102d2001c038816506f24e2c01f816b157a2aec98b8a7282d70644003938b007e14fc27f87470f7236dc9418935195205ac18c8ac482d71d1c0c88007271600fc29f92831262315c3dc8db7004a303c19d816b085212a423a808506c905ae0c88007271600fc29f92831262315c6078933197e0dd42bd91991d76066201fcab314ba2ac455789f90c723aec2e2803f152505963a3826d02d201c40b2816b241505963068335285212f486880bb1c6a10640b2416b804a01c43068c1702d205ac79d808503be0d9649882f3901a1bcc50589e91396283416cc49f05e5077e0c880070a7e05a437981de82d705a40c880070a7e1bcc01280710c1a305c50b81df16ba25b20b4c26d000e01c401280410c061c6c64682d902d2372401280710082180c38d8e8902d6322c15941698e8e064400387b90592381c0b4946285b3009403880410c061c6c6468191046e2e343e282c91d8e4144042847b1bbe2a4c54c89f5152e29b4358931682d7181c16782cd02d60f52136c36500e20094020860304da37220b4c4e502d1065e149825a82d31fa43a381690c72065a0b4c6f302d109b603884b90c06010438d8025182e270c16c826d1ea90d960388f3509721d1c0c88007004a1bcc72c80b52716282c50b8e51143627a404781dd1f26286435d803f02d1031e06386a886c30c2450743598de6000a139c79304e5031e16680c686070c0c7dc4357a23a172a190c79319ba0c820bec7a902f90cce24285ef1bad002600481ea86431cdc22280250f263d320ccc33b2286433c54c40478b0e341c0cc82e10a7e001c023802519ca160c628889a808f1cdc29c86f9008e10b43b2930509e106660cc879314c90ba60a48a4e85c3064456a42dd8cce4da2131c70921f508563bd89570b3906a65df81998e621afa0b5c35b214904fe68e8d951ff104de32f8b04826b425c0b54105800a23b43134007800e04dc55440ef8f6e358c06c40d1883a183c36b40cf81de096a066c7b7019a2db4293841b0cb216f418886dc819b1edc06680cf00561b3c3f140cf88361edc5c880d90daa16ba066c7b71e561d9c8f3802a818f525c12e90950415026e39b87970e0a4ce46038f4d0f161a7c04d40b180e2010630280c705d212f45db83610c0a031c17484bf097a0cd45db80cd0cb6193c57b8bbf08a21df408b902b00821c241ac86e91bd6090c3a585a905860c6a020c605018e4cc417484bd176e033457b8335177e1144327865b097e11ec89380410f76341c69a80b11a95010612081170efa3a045df841f0e96098c0cc9119073e368c0208c470dde352a066c605018e0ba425f8e05066a2edc06690831f520f6a066c605018e0ba425e9127066a2edc70580cd0bc2178c37183572931033631486950dd24a442ee8380818f0cd430280c7019e03342ac845303524602066c0cd0dca0cd43028ef10cbe179419d842908561b9c23d84bd096e12fc15a80d1026a28dc54d89e3020a0244a394135819e))) (q (ReplayFast.packedGroup 6 0x2ac22a80a50062010c03c80b50492001c50d86f30052040205ac071016a1e4c0018249000e01e49c581070016052404182c9058d02d60418f3b00160524124800700f24e2c5dd810103fe1ce43988179058e000a055ca0b0de6000c39881011c79029603c8021157a02940558a17010627ec5578a5f0016052413482231be62f8c56e89dc8157020c03c8abd155e4e2c43c8cbf278a0b2450b86f31ada000a052c0790e1a029412c82e0814b27ec52f8043042e002c0a48079157a020c557808d1d7e285a046c00b10e632ec178801b206e001a03cc4450006490c2228083011a01e4430408d888a3a4c0014079888a000c03884a9205206443068d43041a002c0a48083004a0a740468c17008601e437987f125fe50ca046c44500061fa4222800300e23cec04284a920520644141800b029239cc17988768107007c37883610d6e12e400f874702ee06440058149004a023405280830de6518c3f485331ad6286467981dd02ee064422a800b0292007c137829d000e3ee449b87d705ea083482891de8107007c3a394630fd2002c0a4801f014a05dc0c8808d0de62834508808317a6272a052ce93003d023600f81770322010437980b505d901e60128079041a18345de4079888a000c0c886f313d2282c50a8649053e02ac9688006806300c403c810713e901e601880a513e201e40d487f080f307b403c879317762efc2548429089a2f646ce4079811a05dc124800713de27e400184ff00060b24005814913fa4e2c4ff840700f1029601889f480f318e40f8403f80160094398879300f100c60bb81ed004a00c429c80a5007e1e7c82680db04d6275c001821d088a2e9414a8d6081b7060401284a9183e433c703884f010a0cec2f581fb2052215c1648e78807f02940188539030205dc0f6800b0292036c254803f219e000c19d902905924e2c2eb88e918ae216c480932726b24a6468f932481b707b4005814914b209ac14b8217000611146b040a5806214e40bb800b02921ce43b887d1020e0abc52c826b117e036c001403183da002c0a480310e720294063810714b22a6445f8f5301b7099c3c98e28818f1ce47ad40a580623bdc4df808fa17a000a018c17703da002c01280310006111439882c9007e2e9410d829523263fac8268e98807f111416484450f260094254884f2716060441585d2806305dc90590bd006212a401f8249000e40a492e808f11c223fc5708d8f209a298201fc00b029209bc45f902924b900c605681ed1b39002e005810b0005002e01f80dd001600c4222858327424dec9ba82c9000e13e40c88d9f052a1dd40e7892e807f037401f804301b6029400580c70062009452c8a6114be1bcc52e89ef000608442228a6326ba0704587829512662e94835819082171bcc06d40dd8612036e0528a0b01b6007c37881770322002c0638031007e010c01280a91422286450b8a0f09720d442f589e903023fc429c854f000e156c740946c81b7036c22280030de2031c01f800b0086009406e87b3142e283c4f4942b1b6225e206dc0a5141600c4164800b018e00fc021802501b606440858583000e284450a91691fca4d1449889cb10724f62085c0db0215043e25e80708217000c378800b018e00c4507837922d1036e00580c700621cf43cf82c101b5037650580a585ce002c063803f0e1a0374170824902ee01c40528a95155e0964814844509821a0400140a582160b9c38680dd05c201c481484c10f36009430680a50e51042e038870d01ba0b840bb8249000e002c0638031007e0b24806800304d6042c5498a99011e23842cb410b8e1a03741708249000e05dc038900d0006002c13580c7006200fc021817b09fe093c92e8de5021e042a05dc4bd0c2202ea087c1dd0be200fc021870d01ba0b84038900d0006031c01886f30639042e39e800b018e27c4308810a81bb01c400580c70062037400f803f00860a8c0018445227e24c462b85831efa0b242cb803f00860b9c06e8003003e0454107800b018e00c41518445227e24cc65f892f10ca160c7be87691b3e001c09784f9021e00c4164800b018e2abc172938b2789043e01f8043006203740018583000e031c005801f0546111489f892f10ca1da46cf8f7d025e13e44998cbf0592044410c82e5021d045622280c7007e0bb2088c44505ce031c01f82ed0c6e00c42c180070016031c01f80430546111489f89370fae24bc432893118ae21547be87691b3e0b2439b870d270204bc10484f9104e1d9413382f505ee1acc2c782e507b1037601f804305460b9c06e893110aa1bcc01f80430546031c50b89e9270a2c2206ec6f10ed2031c01f800b00624b5c8e98cd30d6e09aa052c03f0479002e038800b004a10a43748743000e431c00180c705620644254803125c61bcc08a400b804a10a43748743018e00fc158800b022212a479d80ab014a525403e8021089a3d5408d829901ba08ec171825a822b4bfc08a8a148223044421480250dd21d0c7e480f9028e307a07bc02505be3f42063c071004a180c01f8043006204ec39e819102661cdc00188cb018e0b240208007022a03dc48c8dc928e24e6c0258581014a307a09dc60300e2010401287191659031e063844500e201040108603026600fc012813b027e10a42548c732926369c89a8bef28ba44ec2c08141028e) (q (ReplayFast.packedGroup 6 0x16a40e58f92804301c40088079010600943088bbd193608f2008d349008a00340058149004200a40088a0f14ae2a141348d232236275491089f314d61bdc43b4011808a00940088093040207d48678c1f1be21e341ad80a31aea3e94390909c8127004401080da802300a401080450106004407680790106381475c80a48023020c02284a900f2506c02280791a4638140088429095207b4006802500ae02ac164860320a2179419d80d30126282a069c00d0322001c29f80790202274452a861f1b8e127c0694101832201e4006800b02921d6c05acddb175502ae214810080af01e404182050b0500a6010804500f2003400581490692298c55e925d14362a242548e05002200a40c894631cba001c9ef91568053011403c8025040207d467b91b70005008602280ab06c636f42e68079001a020c005814927160084014819100e212a402b844f06523cec04280b50cd2101c0908a0b13a21bcc4f7849f1c5a000c1238d6d112a1cd453082f11a26001a090c29d0126327c6ed8e40816b01e4006800b0292298c92e8a1b13fe3a7c7cb82d8805302ac1b185cd008a01e405a8029151102ae03880ab00f2011404180ed1c0a3ae40f440ab8b9a011403c800b029209c40148a0d14aa29dc4f8811103210116022807080ef0a746ee404580f204f403b8db701560924003879304b2003400184ff010609ac03c83490de601140a540ab827a01dc6db80ab00f20d240068083001605240c8829d227e24dc3eb804523be374c4fd89f113ea091424c41158fca137a055c079069200340418a5f141629640e386f300061e4c0c886690666079203bc13d1c0a045403b8121017602aa090c07914c6297c00681f91c0a064433480bb0666295203bce05027a01e4005814900ee04840c8829d0176477a03bc00d022a07e4702813d00ee01e4006800b029206449228ddb0eb50486702813d00ed0456702813d00f2002c0a4870d152a284452c89f5153204441708077817601da085c04110fd027e242810a812727a450689cb143622c40b5407980f208bc03c8607088a000c0058149001a00940c88071000a1bcc3f8804114160a740498043021204d410b84c1046216cc08a8429013e2e84094800710ca046e27c853f09b504560208dc8812711140018083001605243798a0b0fe201c40c880790c0e00340128093182e09ac8bf82828127181c01282b301ee39c203cc60d0106024c038844500061bcc3f88a17022a09ac628933100f104565058191001a002c0a4802505de45fc49889cb10aa4d4c67c8904812701c4222800321921e6c81484a9098215fc00680ab1b6e024a087c249000d042e24489d2820f057415b40958c46025431041018e663a22006c083001a041c55989f914ba002c0a48a150202064408888611df22abc03880130b06367a080c083020202b400681071c0a042c0878eb91199043e1248a830de2000c39894828217020c52e8101020e00340568e05087e01da006c08310c2042c0068101015a08f40418107156629744fc870d0016052450a8aaf02220b8405a879311f5042e0808083142a27e452e81071566002c0a4810b03223afc43b87c90de64abc001827110a229c2085c00d020202b411e802503ea3112083c0830229003608381910106042c549800b0292297414e810113f208b44a9810f155e046c5598e17227e07742f88931126624dc62b8cbf0fae4e6436082f505f63dfc5e083b104de054c11f90870019046e041810f155e041c0c8810b152629740058149004a111430680030e5a1bc4135847b15063af48808931035629c2087c083021e2acc08ac44510c1043e82889970c06041c0c880830216002c0a48a5d053a27e408086ad0f72043c7e98a710a221c7a085c08302163b1c957410b810627e40808c6714e2041c0c88a5d001605240858ab31c2e3172085c083004a111403c84b12955041e0388107004a2ef43018c670051041e038810711b62332083c08300e204040568a5d285201da01fc793007d0406038808313b627e4080844524ba297400581490e1a28540858aaf02220b843c981071b6e11540218b5b0061044675f86692495042e00581490106297450a826913b613044fc8101088a4974012810b0086180c7e98261175e376c7b8410b8982405a083c08313b61e4c2e68083020e00fe090803e820f1e4c6db92ae8203020c06ec359142901de0058149010600940498a93155e27e45388a1513b615540808ab300ee14e413580030e621e4c3c5815b052a0f6492688e880ef26bc55886f300ee000a049c09301b7285c06d81011579036e35682588127002c0a4809313ea284453689d70cde09a40808a99218607747368df30e621e4c27c88790fa61d7a049c09301b6037492e89cb020311141ac40dd8492001c84788b9161e057c06e8003088a1e4c9c581210592103206ec4852749036e53b844503d1024e12480070a76024c00184ff1bca07a2049c6ad27160924003800b02921cc43c9809313e2252c4e98121059229d4506815f091214ec1348df310ee21e443d883918ae32fc654936f26223ed41d7896281271ab429d8485211e101c6f288b9012613e465f815f0ebe18dc6c540ab8492001c0418a5d13de297c52a8a0b14b21bcc8478003117211143c9894114c636dc5c189d08053115405280310086) (ReplayFast.packedGroup 6 0xc49040a58006243204fc00316e9024e0018242811f000c500408d80062ad2044c00312b5020e0018a648103000c3dd407980062b1a039c003048101a60018a3680cf000c566405780062b4a02ac0030f79014e0018a78809f000c267404580062a6a021c003143900fe00189e28063000c30a402980062afa012ca1f09fe2852010c70306aa271c105401f92fe03ea00dc09d21bd0046168870504160b4439e824921310036001895b149e0dec563400b8006516453240098dde4c64505400380e2004400683630012002c0a480250c060b2c48c801b0f521ecc3cf80030322007c76384a90852083411b9463226a010c19d86f310c239944f48533080e127c00b804f06d5007e004801b0f520044006836305962184004801b0f52000c85e80110012180c00683630596009448c801b0f52000c3cf8191003e010c11b905108f61ecc3f486f328c60ffc2038a191e3e001c15c81a0803f09ac008800d001605240128b99126220e43798a11142a272c242941c8037009400886030b1100460068363001200940088b810036000c00f87b31b62008437980888043006c01280090f6636c40eb8b10803f004400580210e7e00c4014801f099a06bc2708160806300c40084029802209240c8800d005200fc5088a17280a286a01fc00917020d62014c0290021008600880210063006c029800880430044010802980122e0406e4021801200445c08003049200341b1858722d6004400d8009004a12a400f91150b8e08ec227401f802209240c880091702006c005802512322ef411b8974802301c4004870d003e0b840d4800324860084386801f05c2002482680030022010c00683630de6313a00fc021003e003400581490052010c156803100061bcc508884b142d00c600581490052010c1568021000e007c29f8769001a0d8c0048025088a3bdc05b82c912ca25a42d54029801200c477b84450042001c00f853f250624cc65f892f10ca00945ac85eb05921ea401484c10ed200341b1800501fa136c5ff84f90c6e1d9c3af806916d900c600482370042000c040801f001a490c8db9405217900a6003801f0a7e00840068009237a462c00184ff2486023c6f291b6804300242548029237a000c9218007003e00242548029237a000c27f918b0042064429f800d00620a0c2c89462806300341b1914a805300840c880090016009401480b7123236c42f587b305410086254800d06c6002482689291b39007e9a48021003e2a0c2548009006200a48de88608063002401280b710c100a600683631b39007e038801f0e8e05dc0c880090f6a002c0a480251b62381c79a860d170d00869a48007001a00240128021005205dc0c883091422283c054854f06a217ac6614029800e00a40109349001a0024012870d15062abc5498ab11b620d1c4ed848d0062451c17081a910c100c600683630aaa27e2014c0090f521ed406e4021a692001c00683630012002c0a4802102ee06441848a11141e285c054854f1e6a272c021848d055a25342d54021a69200245418a151dee0d62006c00d00e100466b38008801b003400880210052002425e8271018100a60208021032212f40128009285600a406080088053002c0048149004a3bdc05b91bd03910086004879f16b500460048011035207a2008c191141a002400887a906b100460058149141a003453684a9001236fc7038bbb0086083415689f10de6000c2228dc514ee07046e8400d801a0044538907f003d004602084bd00121154008823b03f9004601287ee801b0024012800d046e205c004800d046e07e42c3845500160524012894b002211145c08ef70f5202dc6e28b590592001c04f89d30bd6008453980e1199206441a7834d2752377c49782570209008600487a9132d00360048025001a02dc00186f3141a002401292c0801b00347028455008202ea006c043001605240fc870d13e2027c4e9894d05c20034008d07f000500360d48009801600840c880110012391c041804300f200940068a0b13de08440398ac2801b00840c880710012004403c8025001a042c176400d80e2002400880790106002c0a486f30006015c003854b00160524134801100864e14010800503220024723800d0e1a14fc61385d5178e3be440f8931125e24dc104806713ea039c41c88650fae136c3f081bf0b1e209c0c3402180e20024012810b01b601e400580110b9a00849a18002804317340048011007d0026038800914160d64014800900422dac52f40298022010c0048a0b13de08440108a5f001610a4254800d004a064472386f31742000c0028e1110ca2da40228eeb21ce046c00340218042002452a807914c611540088043001a002c0a485cd0bde00c40c88e3f1c2a24cc4f7818105d5002600581490022010c014802108aa17340188191052e10a42548079001a00949c282ed011a2e84134875b17ce217c1a480091c2a24ec9db89311a5621541a283410fcd00a601080a5005210a42548011004a180c37980031dd6012e5df90e6808b008403c80830492455c3dc40298952008403c80831436283450b8b690c0627a402287b90052043a022c02100f2003400581491a9a1e4c164856d032100a630189e9002204242548429292603dc5b480791436020c021800d0016052401280030f7213fc02a873b0096)))) (q (q (ReplayFast.packedGroup 6 0x8464b08d45054602aa107c053008200a20f2c26704f63e7402b41cf84ee09e401741ad8082073a016c1ad208600b40f5416b83ca05aa104c0931fed0766382810f05a22efc7ce820b18320a2404e80f8839f401c39b80810c0210ca0e1c68f16ba418a0dcc1c918e506d631e863b077d00be01788f70c8d03ee23d80fb01523bcc052419b838e3a04228844d02f30cd4638804e82d7076401b41578f5a4aea09ec1c10ec21d7c0ec8b6c8257219442f82550c3a137a063c4ab1d0101560f791f9000d00967138d1b24b607a2010c4bf1819007e0e381c118e2023403c80450d1e007674480288033485c4ff85ff14ed005603c863900cd003e0078a1b271a0052007c0190c6e003c50a836f003218dc00a86ad143e41b47c94019840a282c4f481dd008617ec113800f142a0054380801906c61ab403880d3217240942918797003a2bdc32d81190e2211ec2b5401d923e1f5c48d8cbf0e621e5c9eb82671875006600a80b11419003e00a8043001e283402091c8801f08140218a0b001e18dc069865514360f8c4f4400f802a003c50d80190a72332c0694019801e286c00c810f003a073c469401d801e286c00c8043093a16541fd80d3002a003c0b58a1a8033161c08784f918420092007c01f1432010c24e8205044e282c00a85cd1286043c2fc84070dd61c4450f891b123a2fac3988cbf128232a400e8dfb02f24afc87684fb02ae057c007863d00aa0f0401786650fba222c0d280191abd003e1c88665001d0076021849d0bf21c4448e8ca91236250465f84071286150429e853b018e04ac1f181b905ba1f6c2ec8b43004251e400e801907160ee41b5832b065d008627e8020818f14f42a08043093a17e4388891f0fae2474654891b197e1bac50f8407128601542cf808b05fa13e475840558c7a18ec0ae81b50782087a00fc043003e0cb421d91c8803f08142c380c7003e01540218a0b044e286c00a87390c2e17344a1810f02f213ec507813d18f2284209ec49d0bf21c4448e8ca9257e055c0bc84f9080e43b40878dfb123e1f5c4898837123632fc3b491290686210c402867f03861aba00fc043093a08145058587044e031c50d85f90e2224746548913106e246c65f80150d261c044a1810f0ade084c50883d7003e3a6c8948dfb0c6e210a083c6930e02428444d401d893a101c00e812a80a31e54398813d100e014200ac015020e066a0bac17502b62f3a0cdc205033630946878d108337010c3758a1e820f0054069831300e100560698015142a010c1028a0b1436050450b87310f2e4f5c9a68a19020e18dc57b811d00e21c5c50880051b0623bc62b8beb23a2422c0ad89ca820f0dbc50a408b8b3e4104010c5010fd90076083859e802b005450681410086081450d8227093a1c4448d8cbf080e084200ac2050086161c1138a0b1436050400e801513d2077401081850e22246c5e2819a804300740a08043040a282c50d808b1c0a27a400a810f044e285c0108c4d106a2f143e48865123624043888211000a16342c584da8043060450380a1004211c416d8050803b0074045c141008608145058a1b0b0e089c23d8711123e1f5c48e8ca9122620dc48d8bc5142e250c08789e903ba082450883d722523ed45aa834d041e12fc4e5815f182223042a889a7269e022c2ce83af086e0ddc27f90550501083e8e48042841308145058a1b13d207740a08043044e11ec388891f0fae246c65f89430966084409689cb01263044460843720be282200ec141008608141048227041e115410b8711003a034a10bca1b0282285c48d8cbf178a2c3c10883fb06fe0cec6418a19226608145058a1b13d2077402182270e7227a40c9862f030238048858a06842327a402182051416286c0a08cf11ea218dc32f8c3f18f9083e0878141008608145058a1b041227a42c38a11030a0f5c8aa891b1226247465f8837195244a419d837f07f60eec7a8859518fa009439c8c6c8413010c19a91c8827728540218493093a04ea102c0b301a5080656d8069042e023a0ffc6e31a4106860d090b883fb17c42e2419787e2065a04dc2d1013505862b2816083f713442c241f989a21d120fbc4d10b0103e626880f883eb134421741f389a20e720f8c4d10741001e27a800683df13b400341e989e2001a0f2c51f000d03c6078800681e703cc00340f581ea001a0efc519000d076628e800683af158c00341d38aba001a0e5c399000d07262168006838f10ac00341c18e6a001a0d9c743000d06be39f8006835723fc47680051b05042639a81088343074c8124199893e1a5a0cbc4c50825064610b829e831f00d44af418d806a483a0c3d307084d05f625b8c1282f71c2415941798bf2063a000c001124505de22a830482d71e54187409b8262026a009c01300e105963728dc882c310a45b3415b897e471a09ecb730279052e29581ee82931e545944145a5be010a0a0cae3008504fe2778006827b1e543988e390d0904ee507813597662832001c0031cc104ce00183b28243000c15a411b80061be2085c003080104260018402820b000ca3540238006008a080c003036503f60018f3681f7000c8d440f78006460a076c0032231035600180d481c3000c94740dd8006468206dc0032361034e00191808183000c56f40bb8006449205bc0031de902ae0018e5a8153) (q (ReplayFast.packedGroup 6 0x14c034801f094a12ec022803f00523e1c047409f803e0cdc045c03d01a501ee23d84a50976011446f803e809301a400f84b700f218dc0208175066a00a400a806700ae19842918bcd0f5e0184041401f80f218dc00f82e100f600a4057801500ce015c33080710352020c0458053009201a4030c33500ce00a4030831f011d0126382833503521cc4024809f097e156403e81d9190a1104990409f8e0a06a4104404988520122045c0af002a015c00f82e100e206a4041873100f201ec01480670cc2043c046836301d6240447f8907121220e44768ca90fae423c02280f7013e023420383630c7618f40448637007e02a40af94370332167427c85010c4e150429e8765077e022c1338561037a0be207bc07100f600a400f82e1015e005402b807900ce03ac4808c570bde19840348c63011d03ae0d4808300f200a40338661011a069404740b18062172a057c01f05c201c418a80d2813f2d2c79c8e0280f7007c170938d003e0b8403c8637002a019c02b809f015e1cc4380810f0dd21e0c0fa87310f06046c38086370b9617ac58f808f03da173408781a9177e1d9403d81d9041101ee133808303ba010c05b84310c7618f404482e9051a43f474280ff020a0efc1e580ad10521ffc0c48193106a2f9c095807b03d502be2e3873110621e643808d2f0662178459780930f02457a04fc0b1011e01a400f82e1002a015c398806700861c0403c810f011a18dc02980710352020c04f82e9177e1d94853833701561a742f483ef07d20f3a055c42503e23d0204fc1dd052e09a46e988c510f2186c21a401f803e01c204bc08f0ed201a4070818100d2020c1008c1480b717dc047401f803e036a010cc7100d1007e00f863700420a1c04f4021803e01e4046863705d22efc010802900b2019c065863b015614fc02d80af1b9618ec31e81090c3a025a057c63700f2007c5df80210052016406580670c7a18ec057832905d202ac02d8101011e0234020805301120e3c29f84070ed6053c498892f064e219419e84df1d2a039c2b081b4815f016404680ab0a7e0ba402d81010dce019c0208053080e0b9c0448451089601ac23d808f00861dac0a78005126224bc49a884d10ca042465484df1d2a092c07381eb0452085204bc08910ca045202dc08d0a7e0164033804100a6101c21880890eca1d7c1338b6d00860cdc2e585eb011e02bc37284291a4e0114060805b00d204846ef8c6f0a6e025c0a78931055a30540e8818b1132222c6af40af88a23a24035876b0242060a055c05900ce0ba40e381c10eca099c5b68043066e11440358e8900d204840c18e1c80eb01142f580bc804301e45df82e90e8e007c04680890c6e01d4017808d038e07043b28b6d066e00840818053008a046c0e1407580f22efc1748747003e02340448637005e071c0e083df0ec900be017892f1a2500be29f80050ce22194476812f09be3a5431383b701ce067c0d3824d005e0f043bd81150eea193449a834b0ff101b62fb80171016225c470892f20ca17445fa87750682208c0aa401f80f2023404180f700ae007c01f80750052000c1088931107202ac37381c1177e01b4737805280db423c0368044815702340418211126a32a4497885f1262315c42a803f00ae1da431b80eb03da02ac05782e9200e02045d98053177e3e74853833702060114085c461011d040e2148dfc815f015c5df8083053a015c3b4808d011218dc3b2875f04ce020412982510d5a2ecc0cf81a700a602bc24280c1087231c2057c0af07620ff40178103076902be87680af076e00ba075c76901c201a40998b09011d01d600f803f01ee015c3b480790c6e01d48038081016b267c050d0a7013f2efc7ce4075977e020c02180410ed218dc03a875f0eca020469286010efa00dc0948119023610cc0348bc7010a035203ac08305d2010c134829d0082014c3b4808d0112027c0e08075014201140608fb9060624bc49a833f10be219465482511bf618740d38114814312ac5a58e0301420d6c440814d03ed01d60e0809f0dce020c174804304d20a7402081331a6e24c44978935126e20e442f8ca90fae03745e0802d00db12ac873402d80a60234044804501823b8c6fd87e4803f010c0168083011a057c07b805700f20224112806d016a0ba439b80eb2086042c6bc8295003e24dc0d6802f00ea1fd406f8264835b1cdc1d18ab8821703dc02b80b505d2020c31b8bbf03c903ae05a82e900f203dc02b802d00da020c046815f015a0224439887b05e232a400f896101d600a40e780410152410200fc769011a01e407081ad0052344c00f40eb8e6e08940af8ddd10fa011499a8028816b01e407b8057005a01b40338083044a02340af8e9f053a09a403b887510e621f4022885f05e200a42148251133e180430d886d0ee60e7c085406d81060894046815f0ed21ab4040900705d23a7c14e826910f621f4654802928f20104029402d81ee015c0418769011a18dc27c8043005a020406580bb0ebe0ba404f80b51d3d00b6041807901ee010c11283b7011a057c02b8431011218dc35681cf042600bc0d39043005a21d4439806d10ca23b417880051aba189c33c86770f9e2324286853f184e03ac3b74213810613e404680ad01fe040c28081c703821d9410983dd214d084e02182e91d3e0a7443a885f01b9) (ReplayFast.packedGroup 6 0x62c4068c5726de00040aa405796c21b9c4524039925e007e00292aa802f050450b8a191442284450a94250e210056377812f0a7e2852006c637003e003400b801500ae4d24032807900ce021c04580290a461d9413390b9114a020c17080cb011e17c40ee8c87008a00e437281c700863f9429b811112620fec1748c57214e08244c383371e8212ec0298453032e07c201cc067011e077401485f10c6e42e4170808916c2014c2068347004e23a45879273007e1f5c49982a5054e00e417e85570ac205640da408ba1722294041852305c2032c033808b08523a22045c2e1008a023c02080530eca17f40ee8e89038e1c6c021854f0a6e3be41fd82e9214e3d0c95881f0810f42e4170852300ce1b9c39b81c105d2021c022854f011e022c04790b905c2148c25d80431df2020c02f80d88117112c19b80d901063be40214087a1720b84065852300ce1294225833701b2020c02187c7011d00e61148042806724c462b810a802f007c00686370022005c019803901a601ae0a487ab0ece0b843af80030382021c038814905c2020c3d5915905d20a740148175011612940358e431cbd022e02980450a9e1dd449888392062009c07e408782920b8404187ab22b20ba414e875f038200a429c8775126220e4038817500a601ec022903108f6439c07e407b8aca01d63d587670e2e0474035817d06bd01ae38b811d095e01fa026c6e71fb900e600f80390f56036a01cc0170c6e1b9c3af80da806718dc00f800d007218040bd806b002e38bc34488e5006605d438d807a806718dc00f800d0c0205ec4728033009a1c2400b80870116527c04e835d0cae0dc403a913b0b7102762b484630b71022e00686011a5d021e31b801f001a00e4300817b00d638bc34488e5002e01ee0268d1b0e121ba404382cf00f6096a043c1f903ae04fc0788ee51fc500ce31b801f001a18040bd841b006e059c71786cb083a1c2400b88e51b9201340518569006611e422385ba80f7050c10540758e12021c19c820b06e20b52035c00d0e1243ec31b801f001a004401c801700d601341478293220e37fa035c6010e121b9c472806b10da098c0518569138611e49b0844680d72394131804d0c024f4420e86570efa00dc08c8d2f0662111c1b9809305aa035a02dc6010e1205d44cf871b0efa1ba47aa93d08073007c31b803900ca3f7c00686e700921c2430081751b91012625289c304c500e62188637003e00e420e841b0672239201cc637003e00443d58601267d00d61058203013a024a00bc0711846007a008c01f00720194611801f0c6e004401a82ff002d00d600f801102da05cc3db803900ca00d48018053001a01e431b80db02923f7c06c8767019a0b8409e86e708360c4487a8f810dc200a423d84a500e9004601a801f0f6e18dc2de8415002e00e4032801f1846010c03280110c6e007c006803500b60364024405b80b60a42008c035003e1edc85485210892004202dc2c505ce3cb47ef80ef0dc63c9a024c6f300ad00e637a8042806b14e400f87b7001a18dc0698149114a00d409e86e30092014c045804500f600e41a9806503f611fc02d806a8117229437187b7032a0b0c0f1808b01b21d9c105846904060c34794408b8b461d5418d40498cae012203dc7b7027a011401a81490a7203f402d8b9100d607ec1ae8d2f173501ae20a83f90dad016e2f586010c1e00a46eb8052802f1edc3b380da8023007c00680790c6e0aec0ab80570022190431f82e100d6016c0d9825d0366010c0ab805705760b9c854808f002e099410580a71f95005e01f82290d5a0224384870b0cae00a402280530bee005c23088e111d22f9c05c827d038a078202dc63702ae015c006801105c201ac00f807900f642a404587090e16195c014804500a603f402d80bc8117022c053d0a908360aec3db909104160c3479484690b79022e854841b00220b843db803f008a153c05381e30d1a2de401485eb0c1e022a053d0a9083600443db80af0b7a05b418680a70f8902be85482bb0f6e02bc1858202815f106c5bc86dd25161804355407b801a0aec03d825c8117402c029407b803e003415d87b700f60c6c0b9816d01f2096a03dc01f001a18dc0ab805700220b84035807b03c60aec01f808b019e0f52045c7b7082a479c29c8c33032a0fe4014804501a21b5c02985eb201501ee15d87b7006e106c12d80f9028e1f0a035c015003e1edc03c80890c6e197c00186010db21b5c092841b0f9e00dc07f86fc801b003403840499e56036201ac27f05c2197c00186011721003631b801f00d200d400680d3010642e47ef849502620b8437381c105d201ec87e9426801b18dc01a801500ae007c291807921720b8403380e11f3624c4426806901062154045809f066e24dc3eb892f10be24cc065804900a6010c099905727020034a13806b015e3e74174826903d502be7f38042801b01e431b801f21720b84291863d0b0e1b9c0e384290eca011413390a70122153c17b82f5037e037435a8163001a0d0c1f2409f88a6112c03586e70eca010c0998fe68117129425d8045007e1a8c0214035803e18dc01a801500ae148c45287af01b21d9c14586e7066e112c22884bb00fd00d600f86370f6e027c057808b006a106c29092e30b6e0f3c0e383f103e1022e045801e815f18dc04f88e50092))) (q (q (ReplayFast.packedGroup 6 0x148c39b8e89005204ac064c0fd2862041203fc09100fe1b9c0e390af0192492407f893117d6033207fc0ff0a9e042432f91a50c9e18b47898efa819304c403f90af0122148c066891305e2032492441338b860732066c019019a4552064c1c70a9e12ec37281691f723f9414a865f0bd2220410190b321c60fd406485b8826301fc06dc0910dca082203fc523025601fc06d924901fa002448982f1021203fc399813681b703f4004891305e2036c9244009801204fa06dc1c1012204c4291807f1bb23a2406d8e7f234a14e498981e88263024409780fd044e04fc48d8b0f026104be0e08e8880ff148c09580910e6e3a242918105025e193c73f90a7066e01fc228412f825e24c462b81318dde4742097c6ef013d041680387370a46053473f8765014e053a07fcfe50eda296414e8a4280ff148c3998765051201fa04fca11144228647e38a1a8123148c04f87310f2e03c4688809081e310a438184a50ace03c2048c09f0a46024425b81a1229d024604f8523183603fc034864f0106409413387970a46306c04884bb15ee196c08c856a8123043c03c8045001e014c044879701fa00fc0488d070a524c3c14b8d3d0272214c42c854d10be20741298f4501d20aa207fc09f015f1bbc007409f8a4602bc25d809f01fe1eac098841d0b8205c4015828d092903fe04f80ff010601a417080670086010401488bb011d03fe924809f00821bbc176409f813e02bc25d852301c3195402690e6813f02bc25d852301fe020c07082e1020a027c0978045025201f414683c8825f03fc0218083015e038417085230976041404f82e900ce009c0e3812d8a9e045e77c808e813f12ec291809f022e011204fc4bb0a4639fc32790e7214e071c19b8fb9175a027a082c105022f10a4873410580ce01e47cd8931126632fc62b80cb001a014c02289870052439c0b285eb187a023a07fc523015e03fc214812a81ff492429180af01fe045c7238121004e071c85781051f7104ae25d90e6824b20b409f41178c9e39fc85383370b96004c01840ff815e12ec291924921ce04840e390af01fe04164988beb027e033624586ef1419031e20e8f4f0b82045c08c8f25089902be0578523018e020c03480e105c203347708044819b00fc4dd885512623ee40e38b60818f1bbc09640af8a46031c3d58131020a03f4066808300d20b8401f8043008a04cc0489045015d04163d585230e2e12940c786550efa1d9a066c0fd0dde002c5108a071396284432a8c050a9e07043af40af838e02ba063c523018e03841708105085212942258337023e1ccc32780cc823f01e400680cb04310416021806900ce00fc041852301fa0114351809110aa515449881c11f3601e473f864f029a0ba46668c9e818f148c08f80c708521c5c252844b1cfe0cdc3be40eba93607ca063c11f018e148c73f92490c9e048407e813f12260bc43998105024203f409f891d1022395c48f87d712260bc413390a7074603ac8b1854f26c903ae0978fb9025623ac0758a58823f031c291812508521c5c252844b066e1df429180c7024a10a4252844b0e2e3a0442e811f0eca4a94085928d1f7616e429c801902a6244c17886ef05dd054e09086ef141a245c4e5411f9c8e031c09287170c6e054c08f924882a724bc4768147800a1bbc50c8e4f0c41047e25292d724a6058429c811e824b048407e813f12260bc407f80ec818f048429181c1028e03f409f891305e22be40638e7f0c9e05340928105999a4f8a063c121028e03f409f891510be244c0e0852302a6099c0a68e4702262bdc3af814f01be0414063413f8dde1c442088a1a820b391c1788af9024a04147cd813e8227071c08e8113020611420a9c1c70382148c3b18765029e3a042e48450829f071c0f48103222105360e381c10a46429c06d8b1b1ebe3a0c0034147838e0704291871703a63a040f4413f9432277c5198acb012249f490f413380d20b8401f82e911be011207bc52b0382071c01280f7089903ae17a80eb05ed04be4eb8fb913cd03ae0a980ea82572b447dc8a98824b29a44f38125147500960e3802508990496529930f153d04567f2876b0a7e2a4a081c0071c4e07a207fc10301fe296202ac0b901d900960e081c700aa0094225410b8786061a084c10914c229647e38a628213042454b8a9918aa290a084c54f1f723af48f58fc7149904164f08a4c8207153c92940ff952e28ac54c82a31f3503e62ce890319e103de0e5805481e3329c648892a81df1c2410440eb82b21fb206dc1c701b63a0400381e9077a444206dc1c7089a11442d383bd03dd035e377800c81a32efc05d40cf811a020c0338079001a00a401f80530cc22ffc47f890711da32a40cc8d82819b00dc5df844d023a1d92063c253148502e65d181c70382077c05c80cd16da1dbc617853903de07a41de81cb0896114406380ce819b1dbc5d181c1038e151406680cf18e64b5a067c2af1f362a5a066c1df1cfd02e60ef81c70ed202045b180af83821d8c0f781e916364c4a053c0f315ed02960d781cb0c65028e07982aa80df02242b0802300de0efa04ec0f323f5011e70e876b008e0ba2045c1af1cfe07bc0e58b6c810f4b8c03e8f5480031bbc020808900f200340148067007e011404782e10cc217c40698057014a023408d83950d1e3fc46a7893102fe) (ReplayFast.packedGroup 6 0xa1c0e081e9014e3e72026ca1901ae4b22025c03703be12ac012404983be001c143809d079100de0108d85006e15c491682ad017100de5d78a468043008423d802d00e100d611a81fe805b001c45286e70f5e148c02b844b031a0cdc01640339c3a281a010c071000e1ebc02b88a50dce0084252832525c50086003802700ae008475080190dde27a404f8233248100b657b80d8804f001c45286e7004d008600381c11149002e0e0800a8037286415f8a14801707246384007800e01c2004c1c10371001e0058083000e1cc418a80090036193c6ec862f0cbe1de47008781004200d403440218082018200dc0410052019c0068079011e06ac9854009800e1cc463c800b0012001c18a80670036041c014864f00a60234022811b20c622e44a08cb5065202c200dc00b00a60024003831500ce043c04680430106003403c802105d209a400d80290bde19845ff88ff10be23b402686731b06188c02d838f0716067c0ce815d0a02038c037810c8037002c021808300420ba41348007001a0024046831500ce014c203873100361e0c016806880371c0402182e904d202340298407023603048158dc90bd6023c67880f91212057c3eb803f1ba63dc414a80691102424c00d90b2805b023c9dc83ac8043001c087800b00f200340298009062a019c0468021005217bc02e80cf008a10a4255804a804300240058007062a020c0108bbf011a019c0298407001a1cc4380808f075a24243eb81dd0092043c0218f9d03ca429c17a82950dd2424c0554021800e002c0068009011a0c540338053080e020c57b905b0852011408d80c1011e17f41d680f9120205440af8839007e01f40878fb508ae021419d84a101a9001e00480070042193c6ec8bb301010086005800700820b84041800d00f2000c010822105d100860038009200e4f3c040400780120084399864f1bb2020400386330c5e526c36485cb066e07ca003c00b0106001c00480211bb20204327873305c2071c01b8029005a31c40148ccd012d00b617082e9053a014c046884b0089001e00480211bb2020400582e1011a020c0358029000e00b4214903d00d20644047402d8012002c04682e10042001c29f8dd9010201ac0148053008a423c41c872e800f071c003402180160b84041800d00f20084174829d005a000c10c402d8016008417482e1010600b4383829d00f2003408f8e8d043100b600582e101060084174829d008609a403c8009011a011408d8c2f00ee24c44978935007e20e442f8ca901ba094406f819d005a07040ef81c702064f0c228402180160b840298009200e02040358009001600a4001803308521cdc03c80430106023c2fb86d3004100ce03c808d008a00cc347400b815e002c37780750caa015400482271442285450b813b00f6282403f8c2712622fac735871080ff01ec00480750caa04ec02a81c103be071c3b2826700fe0cd4091407f838e2884504829d142e28541138a0d0be61c440db891313960bc4177853907ae07a40f784ab025245bc0a18eef08e101ee00480750caa04ec50a8055044e1cdc03d81351442285c2f9871112260bc441b9037211e281c50890af18e101ee39b800900ea195409d8055142e089c0e3800725fe04d451085f30e22246c4898b0f05e209d43b68a1118e2427a03ac055001203b40408dd9200e1bbc1138a151436050450b82ed143228244f4829d182220bc8da89cb1d46061202ac6ef00a901ae32a80b480ab010402a8655133e00241138a21141a285409d80a114120a7401b8ba312622fac65889e8806f180432a88e5133e07040ef8765006e1fcc0894055801203b404090071eba0a743778009044e283450a849d024a015202dc089001a01e43308094809b039c8dc4049841a417c090400783be1cdc8fe80810c963e7485381cb000e028c07a912a8077013c740810308950076079810308a2112c03e804e8013148c04880090e620524812809b0f2e03c46928037023a046400e84b7066a156200ecd250e0a15ac25d82088013024429180090f5600ec2148717094a270c00e80491f761954131807b0b75007638587170852148c304801d1aa201d403e802a809312942148ae5131201241af403b8012148c01d84bb01c100ee0048a4b0122148c00e8655092a01347ef805b038201ac92486ef006328645068a11142e153c85f401d8f56148c25b80c68013007421484a5010e007438b8523094a10a4225809113861c2c0f68e811f762d8419b810b0b72226c29c81950aca06c4018807f0dd20024014810101060b840338043007e0ba4006807902223fc41128269072a0c0401d4009a49246944988beb0dde002450684a3139501fe3858093040e080c236902e80630b349f2401d8122148c00e84b700621b94373833508a601fc0ad9321006e105c7a09171032e441a03fc0db00632d8400ec07f01060b840338043008a00740e3854f0062045c1744031838e0114021806700a6020c0488523019a24c449b8c570fae032425d808f016e077407780290062261c0fe80790c6e0d5a077c6e50e3604cc0f282f50b8e0a5409340c9808a014c04880ef019200a2066c54f1fca4d94065401d80fe0b840418091019a0ba4022804300ce04b4174804300ce007449b87d71d7e023a00ec1c100ce327c334801c819b011403382e100a6)) (q (ReplayFast.packedGroup 5 0x24022800b0a7e00e461c400980020b840028079001a032c0468067007241aa002c00105c2010c03380070e66193c00480450236006c00e82e900e2001400981d5005217ac33494850c5e526c498892f0d52315c43281b126de421c26f80e901ce008a00ec0010c9e001c1438f9d177e1bd4032401b802a01c200cc1c1000e1eb409e802b02d62dfa00bc4a50059002600480710e163502004c071000201a4090808f05c2023400a853f00120ba41568b99002624c43ec80288013193c0684001800e08149248071000e000400481c703be39bc00b8235169e008400a81c10dde3a248b440178012077c00a80210002005c012847b02420494025401783be071c0e080bb21ce2bdc255801c802b077c0038e7f16da072c709400980e2434c00080ad0042001c00b81ed046a002402b853f000a1bbc4a18a191c9e006c498892f10722194476801509be051c28080df036a2d3c4388801030a28445048ddf1032039c04c4009800e000400b80210e66193c0b781d5030a17ac2e386330c5e526c1dd865f058a0024498892f10722fac4328711002a154c00984f9142a28440ed80c51f8a12fc62540178042005c02d86ef140e27a4727801b0bf624c462b8beb18c6448c50b8185093a068c50640178002008400387330c9e05bc0ea81850bd6448c48982f100c100263b584d5022900068698071002e002401080070032077c0198025258e00dc8f4803b0a721dac4988beb00d60cd476f80008077077c0e381c103d23a040bc8450806f002400c81c7025d00ce0ef81c1000e066c4384019802e0084003805b258e0064020833500023b7c36184f9125e219400a4019a58e005c01080a9027e244c178805c802f001c3278017014a077c07240178e66193c317865f000e07542f592c70042016c29f876b0dde24c40a28cbc8013434c0388d970042001c0248009030a000409f882d003100060c280410002005a00cc009009200dc39b8021030a365c09f804f122620dc00c81c703be00ec2264019822a392c33191f514664f6454b40098092365c0108429001247a403781df01f605dc00c813f1236244c65f8b0f05e2013461c853900aa404c377803280df01246cb802100ba24c44978beb10ca01ac77084f9002901ae054813e801300240108d97008202a409f891305e2012402ec6ef0035012601080070e66193c0ea85eb00ba0614891891305e20124317865f125a04540e381df0115012600381d50bd600840c2912312260bc4302804f00d601240ef80f701c901ae327873300c3333408a405d8c9e1ccc003801303b63b840a58c6d01d6077a02dc02100af1bbc50a4055800e) (ReplayFast.packedGroup 4 0x34c0038003114a07043718eff04fe01c42918027001600f406c8001005a005c31b8af700f20b8423d804502e6032c2a7800900e60c1c47788f1107224cc002400b800601c40138523000e2294373805e8013001c00188a50f5e1d4c0f340058eea208c7df4003800e01c40d48071000a0234047800300d2001c17080090376193c0ea801500ce17ac29f800b05d22e6400989310052315c75a4009800a0b84038808d011e000c034800705ce003403c800900ce032c0078c39008e14fc0ef400f926224cc62b8cbf15c238241074009811e001c004801900b20ba429f8029279e030c2fb8052801702fc0034009800e1eb432a8008800b000c00380010f5a1954005800900e206a402c86ef1442286450389e91412018c50b4003800a001c00c800b001e01e40478003008a01c40d4805905c200a49e780c100a617dc05e4003800e00140078043011a023c044800b00f2004400c80510e160b8429f8071108201640148003279e014c01a803f0152007c036400f800a002c003801900361bbc0078a2100e201649e780308037001c00287ad0caa002400580190e8e014402b86ef1442250c50c8a090a7e01c402c92ff142e1dac0178038801706ec00340099aaa001a002c00701660004046806705c20014065800d00f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  intro h58 h64 h81 h82 h114
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1369 u83 83) u89 89),(R Z4045 u84 84),(R (R Z1369 u83 83) u89 89),(R (R Z1369 u83 83) u89 89)⟩,Z2022,(R u114 Z2674 114)⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z3625,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,⟨Z1506,Z4114,Z1506,Z1506⟩,Z2226,Z2833⟩,⟨⟨(R u6 Z635 6),Z3828,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1617,Z2333,(R u121 Z3036 121)⟩,⟨⟨Z907,Z3975,Z907,Z907⟩,Z1848,Z2432,Z3246⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3462,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z1385,(R Z4062 u90 90),Z1385,Z1385⟩,Z2060,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z510,Z3661,Z510,Z510⟩,⟨Z1540,Z4132,Z1540,Z1540⟩,Z2242,Z2853⟩,⟨⟨(R u70 Z679 70),Z3866,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1644 1),Z2366,Z3096⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z3993,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,(R (R Z1904 u69 69) u97 97),Z2464,Z3299⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3522,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1425 u84 84) u90 90),Z4079,(R (R Z1425 u84 84) u90 90),(R (R Z1425 u84 84) u90 90)⟩,Z2150,Z2762⟩,⟨⟨Z553,Z3735,Z553,Z553⟩,⟨Z1564,Z4156,Z1564,Z1564⟩,Z2265,(R Z2884 u64 64)⟩,⟨⟨(R u71 Z721 71),(R Z3905 u84 84),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1749,Z2386,(R u121 Z3149 121)⟩,⟨⟨(R u7 Z1129 7),Z4011,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1941 70),Z2487,Z3318⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3593,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1478 u85 85),Z4097,(R Z1478 u85 85),(R Z1478 u85 85)⟩,(R (R Z2196 u41 41) u59 59),Z2807⟩,⟨⟨Z586,Z3786,Z586,Z586⟩,Z1584,Z2304,Z2911⟩,⟨⟨Z760,Z3940,Z760,Z760⟩,(R (R Z1798 u67 67) u97 97),Z2411,(R Z3206 u122 122)⟩,⟨⟨Z1187,Z4028,Z1187,Z1187⟩,(R u7 Z1977 7),(R (R Z2642 u83 83) u113 113),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3432,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1373 u83 83),(R Z4049 u90 90),(R Z1373 u83 83),(R Z1373 u83 83)⟩,Z2033,Z2679⟩,⟨⟨Z477,Z3637,Z477,Z477⟩,⟨Z1517,Z4119,Z1517,Z1517⟩,Z2230,Z2837⟩,⟨⟨(R u6 Z650 6),Z3832,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1623,Z2343,(R u121 Z3040 121)⟩,⟨⟨(R Z924 u17 17),(R Z3981 u84 84),(R Z924 u17 17),(R Z924 u17 17)⟩,Z1852,Z2439,Z3259⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3498,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1389,Z4066,Z1389,Z1389⟩,(R u121 Z2093 121),Z2728⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3686,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,⟨Z1545,Z4137,Z1545,Z1545⟩,Z2252,Z2857⟩,⟨⟨(R u7 Z691 7),Z3876,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1693,Z2371,(R Z3100 u122 122)⟩,⟨⟨(R u6 Z1071 6),Z3997,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1914 6),Z2469,Z3303⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3563,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1431,Z4084,Z1431,Z1431⟩,Z2161,(R u114 Z2780 114)⟩,⟨⟨Z559,Z3742,Z559,Z559⟩,⟨Z1569,Z4160,Z1569,Z1569⟩,Z2269,Z2890⟩,⟨⟨(R u71 Z729 71),Z3913,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1757,Z2390,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z1156 71),(R Z4015 u84 84),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1949 70),(R u114 (R u82 Z2586 82) 114),Z3322⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3602,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1482,Z4101,Z1482,Z1482⟩,Z2203,Z2811⟩,⟨⟨Z599,Z3792,Z599,Z599⟩,Z1589,Z2315,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122)⟩,⟨⟨Z771,Z3949,Z771,Z771⟩,Z1823,Z2415,Z3211⟩,⟨⟨(R (R Z1215 u84 84) u86 86),(R (R Z4032 u84 84) u90 90),(R (R Z1215 u84 84) u86 86),(R (R Z1215 u84 84) u86 86)⟩,(R u71 Z1991 71),(R (R Z2646 u83 83) u113 113),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3437,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1377,(R Z4053 u90 90),Z1377,Z1377⟩,Z2039,(R u114 Z2687 114)⟩,⟨⟨Z484,Z3647,Z484,Z484⟩,⟨(R (R Z1532 u86 86) u90 90),Z4123,(R (R Z1532 u86 86) u90 90),(R (R Z1532 u86 86) u90 90)⟩,Z2234,Z2841⟩,⟨⟨(R u70 Z664 70),Z3854,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1627,Z2357,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R Z972 u18 18),Z3985,(R Z972 u18 18),(R Z972 u18 18)⟩,(R Z1874 u5 5),Z2450,Z3263⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3505,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1394,Z4071,Z1394,Z1394⟩,Z2117,(R (R Z2749 u85 85) u113 113)⟩,⟨⟨Z532,Z3710,Z532,Z532⟩,⟨Z1550,Z4142,Z1550,Z1550⟩,Z2257,Z2866⟩,⟨⟨(R u7 Z700 7),Z3883,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1730,Z2377,(R u121 Z3132 121)⟩,⟨⟨Z1110,Z4003,Z1110,Z1110⟩,(R u6 Z1921 6),Z2477,Z3307⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3572,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4088,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R Z2168 u122 122),(R u114 Z2785 114)⟩,⟨⟨Z567,Z3758,Z567,Z567⟩,⟨Z1573,Z4164,Z1573,Z1573⟩,Z2276,Z2902⟩,⟨⟨Z739,Z3921,Z739,Z739⟩,Z1768,Z2395,Z3192⟩,⟨⟨Z1168,Z4019,Z1168,Z1168⟩,Z1958,(R (R Z2615 u49 49) u59 59),Z3333⟩⟩,⟨⟨⟨Z428,Z3613,Z428,Z428⟩,⟨Z1486,Z4105,Z1486,Z1486⟩,Z2218,Z2817⟩,⟨⟨Z610,Z3806,Z610,Z610⟩,Z1601,Z2325,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z778,Z3957,Z778,Z778⟩,Z1827,Z2421,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z1328,(R Z4036 u84 84),Z1328,Z1328⟩,(R u71 Z1999 71),Z2654,Z3385⟩⟩⟩,⟨⟨⟨⟨Z162,Z3445,Z162,Z162⟩,⟨Z1381,(R Z4058 u90 90),Z1381,Z1381⟩,Z2049,Z2703⟩,⟨⟨Z495,Z3654,Z495,Z495⟩,⟨Z1536,Z4128,Z1536,Z1536⟩,Z2238,Z2846⟩,⟨⟨(R u70 Z673 70),Z3861,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1636,Z2361,Z3086⟩,⟨⟨Z976,Z3989,Z976,Z976⟩,Z1886,(R Z2458 u64 64),Z3294⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3512,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1411,Z4075,Z1411,Z1411⟩,Z2144,Z2755⟩,⟨⟨Z537,Z3721,Z537,Z537⟩,⟨Z1559,Z4146,Z1559,Z1559⟩,Z2261,(R Z2880 u64 64)⟩,⟨⟨Z709,Z3895,Z709,Z709⟩,(R (R Z1741 u66 66) u97 97),Z2382,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z1120 7),Z4007,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1926,Z2483,Z3314⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3578,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1457,Z4092,Z1457,Z1457⟩,(R Z2192 u41 41),Z2793⟩,⟨⟨Z577,Z3762,Z577,Z577⟩,Z1579,Z2291,Z2907⟩,⟨⟨Z751,Z3931,Z751,Z751⟩,Z1780,Z2401,Z3199⟩,⟨⟨Z1176,Z4023,Z1176,Z1176⟩,(R u7 Z1971 7),(R (R Z2620 u49 49) u59 59),Z3341⟩⟩,⟨⟨⟨Z437,Z3617,Z437,Z437⟩,⟨Z1493,Z4110,Z1493,Z1493⟩,Z2222,Z2821⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3823,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R Z1611 u64 64),Z2329,(R u121 Z3026 121)⟩,⟨⟨Z789,Z3967,Z789,Z789⟩,Z1837,Z2427,Z3242⟩,⟨⟨(R (R Z1345 u25 25) u59 59),(R Z4040 u84 84),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z2004 71),Z2664,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3424,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1370 u83 83) u89 89),(R Z4046 u84 84),(R (R Z1370 u83 83) u89 89),(R (R Z1370 u83 83) u89 89)⟩,Z2023,(R u114 Z2675 114)⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3632,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,⟨Z1507,Z4115,Z1507,Z1507⟩,Z2227,Z2834⟩,⟨⟨(R u6 Z642 6),Z3829,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1618,Z2335,(R u121 Z3037 121)⟩,⟨⟨Z916,Z3977,Z916,Z916⟩,Z1849,Z2433,Z3247⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3469,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1386,Z4063,Z1386,Z1386⟩,Z2061,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z519,Z3670,Z519,Z519⟩,⟨Z1541,Z4134,Z1541,Z1541⟩,Z2243,Z2854⟩,⟨⟨Z682,Z3868,Z682,Z682⟩,(R u1 Z1647 1),Z2367,Z3097⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z3994,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z1905,Z2465,Z3300⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3527,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1427 u84 84) u90 90),Z4080,(R (R Z1427 u84 84) u90 90),(R (R Z1427 u84 84) u90 90)⟩,Z2152,Z2768⟩,⟨⟨Z554,Z3737,Z554,Z554⟩,⟨Z1565,Z4157,Z1565,Z1565⟩,Z2266,(R Z2885 u64 64)⟩,⟨⟨(R u71 Z723 71),(R Z3907 u90 90),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1751,Z2387,(R u121 Z3150 121)⟩,⟨⟨(R u7 Z1130 7),Z4012,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1944 70),(R u114 Z2579 114),Z3319⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3595,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1479 u85 85) u89 89),Z4098,(R (R Z1479 u85 85) u89 89),(R (R Z1479 u85 85) u89 89)⟩,Z2198,Z2808⟩,⟨⟨Z590,Z3787,Z590,Z590⟩,Z1585,Z2307,(R u121 Z2935 121)⟩,⟨⟨Z761,Z3943,Z761,Z761⟩,Z1799,Z2412,(R Z3207 u122 122)⟩,⟨⟨Z1198,Z4029,Z1198,Z1198⟩,(R u7 Z1978 7),(R (R Z2643 u83 83) u113 113),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3433,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1374 u83 83) u89 89),(R Z4050 u90 90),(R (R Z1374 u83 83) u89 89),(R (R Z1374 u83 83) u89 89)⟩,Z2034,Z2681⟩,⟨⟨Z478,Z3641,Z478,Z478⟩,⟨Z1523,Z4120,Z1523,Z1523⟩,Z2231,Z2838⟩,⟨⟨(R u6 Z651 6),Z3847,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1624,Z2345,(R u121 Z3041 121)⟩,⟨⟨Z957,(R Z3982 u84 84),Z957,Z957⟩,Z1860,Z2440,Z3260⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3500,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1390,Z4067,Z1390,Z1390⟩,(R u121 Z2096 121),Z2729⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3689,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,⟨Z1546,Z4138,Z1546,Z1546⟩,Z2253,Z2858⟩,⟨⟨(R u7 Z694 7),Z3880,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1694,Z2372,(R Z3101 u122 122)⟩,⟨⟨(R u6 Z1073 6),Z3998,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1915 6),Z2471,Z3304⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3564,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1436,Z4085,Z1436,Z1436⟩,(R Z2164 u122 122),Z2781⟩,⟨⟨Z563,Z3749,Z563,Z563⟩,⟨Z1570,Z4161,Z1570,Z1570⟩,Z2271,Z2893⟩,⟨⟨(R u71 Z730 71),Z3915,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1758,Z2392,Z3186⟩,⟨⟨(R (R Z1158 u83 83) u85 85),(R Z4016 u90 90),(R (R Z1158 u83 83) u85 85),(R (R Z1158 u83 83) u85 85)⟩,(R u70 Z1950 70),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3324⟩⟩,⟨⟨⟨Z421,Z3603,Z421,Z421⟩,⟨Z1483,Z4102,Z1483,Z1483⟩,Z2209,Z2813⟩,⟨⟨(R Z601 u5 5),Z3801,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1590,Z2320,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z772,Z3951,Z772,Z772⟩,Z1824,Z2416,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z1290 u18 18) u25 25),(R Z4033 u84 84),(R (R Z1290 u18 18) u25 25),(R (R Z1290 u18 18) u25 25)⟩,(R u71 Z1993 71),Z2647,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3439,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1378,(R Z4054 u90 90),Z1378,Z1378⟩,Z2042,Z2690⟩,⟨⟨Z487,Z3651,Z487,Z487⟩,⟨(R (R Z1533 u86 86) u90 90),Z4124,(R (R Z1533 u86 86) u90 90),(R (R Z1533 u86 86) u90 90)⟩,Z2235,Z2843⟩,⟨⟨(R u70 Z667 70),Z3858,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1628,Z2358,Z3083⟩,⟨⟨(R Z973 u18 18),Z3986,(R Z973 u18 18),(R Z973 u18 18)⟩,(R Z1875 u5 5),Z2453,Z3291⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3508,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1395,Z4072,Z1395,Z1395⟩,(R u58 Z2136 58),(R (R Z2751 u85 85) u113 113)⟩,⟨⟨Z533,Z3716,Z533,Z533⟩,⟨Z1552,Z4143,Z1552,Z1552⟩,Z2258,Z2872⟩,⟨⟨(R u7 Z703 7),Z3884,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u114 Z1731 114),Z2378,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z1113 7),Z4004,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1923 6),Z2478,Z3308⟩⟩,⟨⟨⟨Z315,Z3574,Z315,Z315⟩,⟨(R (R Z1451 u25 25) u61 61),Z4089,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R Z2169 u122 122),Z2787⟩,⟨⟨Z570,Z3759,Z570,Z570⟩,⟨Z1575,Z4165,Z1575,Z1575⟩,Z2278,Z2903⟩,⟨⟨Z745,Z3923,Z745,Z745⟩,Z1772,Z2396,Z3193⟩,⟨⟨Z1170,Z4020,Z1170,Z1170⟩,(R u7 Z1962 7),(R (R Z2616 u49 49) u59 59),Z3335⟩⟩,⟨⟨⟨Z431,Z3614,Z431,Z431⟩,⟨Z1487,Z4107,Z1487,Z1487⟩,Z2219,Z2818⟩,⟨⟨Z616,Z3809,Z616,Z616⟩,Z1604,Z2326,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z781,Z3959,Z781,Z781⟩,Z1829,Z2422,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z1330,(R Z4037 u84 84),Z1330,Z1330⟩,(R u71 Z2000 71),Z2655,Z3386⟩⟩⟩,⟨⟨⟨⟨Z163,Z3446,Z163,Z163⟩,⟨Z1382,(R Z4059 u90 90),Z1382,Z1382⟩,Z2051,Z2704⟩,⟨⟨Z500,Z3656,Z500,Z500⟩,⟨Z1537,Z4129,Z1537,Z1537⟩,Z2239,Z2847⟩,⟨⟨(R u70 Z674 70),Z3862,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1637,Z2362,Z3087⟩,⟨⟨(R Z977 u18 18),Z3990,(R Z977 u18 18),(R Z977 u18 18)⟩,Z1892,(R Z2459 u64 64),Z3295⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3514,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1420,Z4076,Z1420,Z1420⟩,Z2145,Z2756⟩,⟨⟨Z550,Z3722,Z550,Z550⟩,⟨Z1561,Z4153,Z1561,Z1561⟩,Z2262,(R Z2881 u64 64)⟩,⟨⟨(R u71 Z714 71),Z3899,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1746,Z2383,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z1122 7),Z4008,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1935 70),Z2484,Z3315⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3579,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1475 u85 85) u89 89),Z4093,(R (R Z1475 u85 85) u89 89),(R (R Z1475 u85 85) u89 89)⟩,(R (R Z2193 u41 41) u59 59),(R u114 Z2796 114)⟩,⟨⟨Z578,Z3763,Z578,Z578⟩,Z1581,(R (R Z2297 u41 41) u61 61),Z2908⟩,⟨⟨Z752,Z3933,Z752,Z752⟩,Z1789,Z2404,Z3200⟩,⟨⟨Z1178,Z4024,Z1178,Z1178⟩,(R u7 Z1973 7),Z2626,Z3351⟩⟩,⟨⟨⟨Z443,Z3618,Z443,Z443⟩,⟨Z1494,Z4111,Z1494,Z1494⟩,Z2223,Z2823⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3825,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,(R Z1612 u64 64),Z2330,(R u121 Z3027 121)⟩,⟨⟨Z790,Z3969,Z790,Z790⟩,Z1842,Z2429,Z3243⟩,⟨⟨(R (R Z1346 u25 25) u59 59),(R Z4042 u84 84),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2011,Z2665,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3425,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R Z1371 u89 89),(R Z4047 u84 84),(R Z1371 u89 89),(R Z1371 u89 89)⟩,Z2025,(R u114 Z2676 114)⟩,⟨⟨Z474,Z3633,Z474,Z474⟩,⟨Z1510,Z4117,Z1510,Z1510⟩,Z2228,Z2835⟩,⟨⟨(R u6 Z647 6),Z3830,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1619,Z2336,(R u121 Z3038 121)⟩,⟨⟨(R Z919 u17 17),Z3979,(R Z919 u17 17),(R Z919 u17 17)⟩,Z1850,Z2434,Z3251⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3470,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1387,Z4064,Z1387,Z1387⟩,Z2062,(R Z2724 u61 61)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3677,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,⟨Z1543,Z4135,Z1543,Z1543⟩,Z2250,Z2855⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,(R u1 Z1653 1),Z2368,Z3098⟩,⟨⟨(R u6 Z1060 6),Z3995,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u6 Z1909 6),Z2466,Z3301⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3546,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1428,Z4081,Z1428,Z1428⟩,Z2154,(R Z2778 u50 50)⟩,⟨⟨Z555,Z3739,Z555,Z555⟩,⟨Z1566,Z4158,Z1566,Z1566⟩,Z2267,Z2887⟩,⟨⟨(R u71 Z726 71),Z3909,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1752,Z2388,Z3155⟩,⟨⟨(R u71 Z1144 71),Z4013,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1946 70),(R u114 (R u82 Z2580 82) 114),Z3320⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3596,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1480 u85 85) u89 89),Z4099,(R (R Z1480 u85 85) u89 89),(R (R Z1480 u85 85) u89 89)⟩,Z2201,Z2809⟩,⟨⟨Z593,Z3789,Z593,Z593⟩,Z1586,Z2311,(R u121 Z2937 121)⟩,⟨⟨Z763,(R Z3945 u84 84),Z763,Z763⟩,Z1820,Z2413,(R Z3209 u122 122)⟩,⟨⟨(R (R Z1210 u84 84) u86 86),Z4030,(R (R Z1210 u84 84) u86 86),(R (R Z1210 u84 84) u86 86)⟩,Z1979,(R (R Z2644 u83 83) u113 113),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3434,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1375,(R Z4051 u90 90),Z1375,Z1375⟩,Z2035,(R u114 Z2684 114)⟩,⟨⟨Z480,Z3642,Z480,Z480⟩,⟨(R (R Z1528 u86 86) u90 90),Z4121,(R (R Z1528 u86 86) u90 90),(R (R Z1528 u86 86) u90 90)⟩,Z2232,Z2839⟩,⟨⟨Z656,Z3848,Z656,Z656⟩,Z1625,Z2354,Z3052⟩,⟨⟨Z958,(R Z3983 u90 90),Z958,Z958⟩,Z1866,Z2446,Z3261⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3501,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1392,Z4068,Z1392,Z1392⟩,(R u121 Z2102 121),(R Z2747 u113 113)⟩,⟨⟨Z527,Z3696,Z527,Z527⟩,⟨Z1547,Z4139,Z1547,Z1547⟩,Z2255,Z2859⟩,⟨⟨(R u7 Z695 7),Z3881,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1695,Z2374,(R Z3102 u122 122)⟩,⟨⟨(R u6 Z1077 6),Z3999,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1918 6),Z2475,Z3305⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3566,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1442,Z4086,Z1442,Z1442⟩,(R Z2166 u122 122),Z2782⟩,⟨⟨Z564,Z3756,Z564,Z564⟩,⟨Z1571,Z4162,Z1571,Z1571⟩,Z2272,Z2899⟩,⟨⟨(R u71 Z732 71),Z3917,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1760,Z2393,Z3187⟩,⟨⟨Z1163,Z4017,Z1163,Z1163⟩,(R u70 Z1951 70),Z2594,Z3328⟩⟩,⟨⟨⟨Z424,Z3610,Z424,Z424⟩,⟨Z1484,Z4103,Z1484,Z1484⟩,Z2214,Z2814⟩,⟨⟨(R Z602 u5 5),Z3803,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1595,Z2323,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z775,Z3953,Z775,Z775⟩,Z1825,Z2418,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z1322,(R Z4034 u84 84),Z1322,Z1322⟩,(R u71 Z1994 71),Z2652,Z3382⟩⟩⟩,⟨⟨⟨⟨Z141,Z3441,Z141,Z141⟩,⟨Z1379,(R Z4055 u90 90),Z1379,Z1379⟩,Z2045,(R Z2698 u84 84)⟩,⟨⟨Z490,Z3652,Z490,Z490⟩,⟨Z1534,Z4126,Z1534,Z1534⟩,Z2236,Z2844⟩,⟨⟨(R u70 Z668 70),Z3859,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1629,Z2359,Z3084⟩,⟨⟨(R Z974 u18 18),Z3987,(R Z974 u18 18),(R Z974 u18 18)⟩,Z1880,(R Z2456 u64 64),Z3292⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3509,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1407,Z4073,Z1407,Z1407⟩,(R u58 Z2137 58),(R (R Z2752 u85 85) u113 113)⟩,⟨⟨Z534,Z3718,Z534,Z534⟩,⟨Z1553,Z4144,Z1553,Z1553⟩,Z2259,Z2875⟩,⟨⟨(R u7 Z704 7),Z3885,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u114 Z1733 114),Z2379,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z1116 7),Z4005,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1924 6),Z2481,Z3309⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3575,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4090,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2170,(R u114 Z2790 114)⟩,⟨⟨Z574,Z3760,Z574,Z574⟩,⟨Z1576,Z4166,Z1576,Z1576⟩,Z2280,Z2904⟩,⟨⟨Z746,Z3927,Z746,Z746⟩,Z1777,Z2398,Z3194⟩,⟨⟨Z1172,Z4021,Z1172,Z1172⟩,(R u7 Z1965 7),(R (R Z2618 u49 49) u59 59),Z3337⟩⟩,⟨⟨⟨Z433,Z3615,Z433,Z433⟩,⟨Z1488,Z4108,Z1488,Z1488⟩,Z2220,Z2819⟩,⟨⟨Z622,Z3816,Z622,Z622⟩,(R Z1609 u64 64),Z2327,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z784,Z3961,Z784,Z784⟩,Z1831,Z2424,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z1339,(R Z4038 u84 84),Z1339,Z1339⟩,(R u71 Z2002 71),Z2656,Z3388⟩⟩⟩,⟨⟨⟨⟨Z164,Z3452,Z164,Z164⟩,⟨Z1383,(R Z4060 u90 90),Z1383,Z1383⟩,Z2054,Z2710⟩,⟨⟨Z506,Z3658,Z506,Z506⟩,⟨Z1538,Z4130,Z1538,Z1538⟩,Z2240,Z2849⟩,⟨⟨(R u70 Z676 70),Z3863,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1638,Z2363,Z3088⟩,⟨⟨Z1013,Z3991,Z1013,Z1013⟩,(R (R Z1900 u69 69) u97 97),(R Z2460 u64 64),Z3296⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3515,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1422 u84 84) u90 90),Z4077,(R (R Z1422 u84 84) u90 90),(R (R Z1422 u84 84) u90 90)⟩,Z2147,Z2757⟩,⟨⟨Z551,Z3724,Z551,Z551⟩,⟨Z1562,Z4154,Z1562,Z1562⟩,Z2263,Z2882⟩,⟨⟨(R u71 Z717 71),Z3900,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1747,Z2384,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z1124 7),Z4009,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1938 70),Z2485,Z3316⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3589,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1476 u85 85) u89 89),Z4094,(R (R Z1476 u85 85) u89 89),(R (R Z1476 u85 85) u89 89)⟩,(R (R Z2194 u41 41) u59 59),(R Z2803 u86 86)⟩,⟨⟨Z579,Z3764,Z579,Z579⟩,Z1582,(R (R Z2299 u41 41) u61 61),Z2909⟩,⟨⟨Z755,Z3935,Z755,Z755⟩,(R (R Z1794 u67 67) u97 97),Z2409,Z3204⟩,⟨⟨Z1181,Z4026,Z1181,Z1181⟩,(R u7 Z1974 7),Z2637,Z3352⟩⟩,⟨⟨⟨Z460,Z3619,Z460,Z460⟩,⟨Z1500,Z4112,Z1500,Z1500⟩,Z2224,Z2824⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3826,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,(R Z1613 u64 64),Z2331,(R u121 Z3028 121)⟩,⟨⟨Z903,Z3971,Z903,Z903⟩,Z1846,Z2430,Z3244⟩,⟨⟨(R Z1347 u59 59),(R Z4043 u84 84),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2016,Z2666,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3427,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z1372 u83 83) u89 89),(R Z4048 u90 90),(R (R Z1372 u83 83) u89 89),(R (R Z1372 u83 83) u89 89)⟩,Z2028,Z2678⟩,⟨⟨Z475,Z3635,Z475,Z475⟩,⟨Z1511,Z4118,Z1511,Z1511⟩,Z2229,Z2836⟩,⟨⟨(R u6 Z648 6),Z3831,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1620,Z2341,(R u121 Z3039 121)⟩,⟨⟨(R Z921 u17 17),Z3980,(R Z921 u17 17),(R Z921 u17 17)⟩,Z1851,Z2435,Z3258⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3472,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1388,Z4065,Z1388,Z1388⟩,Z2063,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3684,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,⟨Z1544,Z4136,Z1544,Z1544⟩,Z2251,Z2856⟩,⟨⟨(R u7 Z688 7),Z3875,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1661 u41 41) u49 49),Z2369,(R Z3099 u122 122)⟩,⟨⟨(R u6 Z1067 6),Z3996,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1912 6),Z2467,Z3302⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3550,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1430,Z4082,Z1430,Z1430⟩,Z2158,(R Z2779 u50 50)⟩,⟨⟨Z556,Z3741,Z556,Z556⟩,⟨Z1567,Z4159,Z1567,Z1567⟩,Z2268,Z2888⟩,⟨⟨(R u71 Z727 71),Z3911,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1754,Z2389,Z3158⟩,⟨⟨(R u71 Z1146 71),Z4014,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1947 70),(R u114 (R u82 Z2583 82) 114),Z3321⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3598,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1481,Z4100,Z1481,Z1481⟩,Z2202,Z2810⟩,⟨⟨Z596,Z3791,Z596,Z596⟩,Z1587,Z2313,(R u121 Z2940 121)⟩,⟨⟨Z769,(R Z3947 u90 90),Z769,Z769⟩,Z1821,Z2414,(R Z3210 u122 122)⟩,⟨⟨(R (R Z1212 u84 84) u86 86),Z4031,(R (R Z1212 u84 84) u86 86),(R (R Z1212 u84 84) u86 86)⟩,(R u71 Z1988 71),(R Z2645 u83 83),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3436,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1376,(R Z4052 u90 90),Z1376,Z1376⟩,Z2038,(R u114 Z2685 114)⟩,⟨⟨Z481,Z3645,Z481,Z481⟩,⟨(R (R Z1529 u86 86) u90 90),Z4122,(R (R Z1529 u86 86) u90 90),(R (R Z1529 u86 86) u90 90)⟩,Z2233,Z2840⟩,⟨⟨(R u70 Z661 70),Z3849,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1626,Z2356,(R u58 Z3066 58)⟩,⟨⟨Z961,(R Z3984 u90 90),Z961,Z961⟩,Z1869,Z2448,Z3262⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3503,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1393,Z4069,Z1393,Z1393⟩,(R (R Z2112 u73 73) u97 97),(R (R Z2748 u85 85) u113 113)⟩,⟨⟨Z528,Z3708,Z528,Z528⟩,⟨Z1549,Z4141,Z1549,Z1549⟩,Z2256,Z2863⟩,⟨⟨(R u7 Z697 7),Z3882,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1718 u50 50),Z2376,(R Z3104 u122 122)⟩,⟨⟨(R Z1079 u18 18),Z4000,(R Z1079 u18 18),(R Z1079 u18 18)⟩,(R u6 Z1920 6),Z2476,Z3306⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3568,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1449 u25 25),Z4087,(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R Z2167 u122 122),(R u114 Z2784 114)⟩,⟨⟨Z565,Z3757,Z565,Z565⟩,⟨Z1572,Z4163,Z1572,Z1572⟩,Z2274,Z2901⟩,⟨⟨Z735,Z3919,Z735,Z735⟩,Z1763,Z2394,Z3188⟩,⟨⟨Z1167,Z4018,Z1167,Z1167⟩,Z1952,Z2613,Z3331⟩⟩,⟨⟨⟨Z427,Z3611,Z427,Z427⟩,⟨Z1485,Z4104,Z1485,Z1485⟩,Z2217,Z2815⟩,⟨⟨Z609,Z3805,Z609,Z609⟩,Z1598,Z2324,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z777,Z3955,Z777,Z777⟩,Z1826,Z2420,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z1327,(R Z4035 u84 84),Z1327,Z1327⟩,(R u71 Z1997 71),Z2653,Z3384⟩⟩⟩,⟨⟨⟨⟨Z161,Z3443,Z161,Z161⟩,⟨Z1380,(R Z4057 u90 90),Z1380,Z1380⟩,Z2048,Z2700⟩,⟨⟨Z493,Z3653,Z493,Z493⟩,⟨Z1535,Z4127,Z1535,Z1535⟩,Z2237,Z2845⟩,⟨⟨(R u70 Z670 70),Z3860,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1634,Z2360,Z3085⟩,⟨⟨(R Z975 u18 18),Z3988,(R Z975 u18 18),(R Z975 u18 18)⟩,Z1881,Z2457,Z3293⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z3510,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,⟨Z1408,Z4074,Z1408,Z1408⟩,(R Z2139 u41 41),Z2753⟩,⟨⟨Z536,Z3719,Z536,Z536⟩,⟨Z1555,Z4145,Z1555,Z1555⟩,Z2260,Z2878⟩,⟨⟨(R u7 Z706 7),Z3886,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u114 Z1736 114),Z2380,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z1118 7),Z4006,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1925 6),Z2482,Z3310⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3577,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4091,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R (R Z2191 u41 41) u59 59),(R u114 Z2791 114)⟩,⟨⟨Z575,Z3761,Z575,Z575⟩,⟨Z1578,Z4167,Z1578,Z1578⟩,Z2285,Z2906⟩,⟨⟨Z749,Z3929,Z749,Z749⟩,Z1778,Z2399,Z3198⟩,⟨⟨Z1174,Z4022,Z1174,Z1174⟩,(R u7 Z1967 7),(R Z2619 u59 59),Z3339⟩⟩,⟨⟨⟨Z434,Z3616,Z434,Z434⟩,⟨Z1492,Z4109,Z1492,Z1492⟩,Z2221,Z2820⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3817,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R Z1610 u64 64),Z2328,(R u58 (R Z2972 u50 50) 58)⟩,⟨⟨Z786,Z3963,Z786,Z786⟩,Z1836,Z2425,Z3239⟩,⟨⟨(R (R Z1344 u25 25) u59 59),(R Z4039 u84 84),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z2003 71),Z2657,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3458,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨Z1384,(R Z4061 u90 90),Z1384,Z1384⟩,Z2059,Z2716⟩,⟨⟨Z507,Z3660,Z507,Z507⟩,⟨Z1539,Z4131,Z1539,Z1539⟩,Z2241,Z2850⟩,⟨⟨(R u70 Z677 70),Z3864,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1639,Z2365,Z3095⟩,⟨⟨Z1019,Z3992,Z1019,Z1019⟩,(R (R Z1901 u69 69) u97 97),(R Z2461 u64 64),Z3297⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3519,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1423 u84 84) u90 90),Z4078,(R (R Z1423 u84 84) u90 90),(R (R Z1423 u84 84) u90 90)⟩,Z2148,Z2761⟩,⟨⟨Z552,Z3733,Z552,Z552⟩,⟨Z1563,Z4155,Z1563,Z1563⟩,Z2264,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z720 71),Z3903,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1748,Z2385,(R u121 Z3148 121)⟩,⟨⟨(R u7 Z1127 7),Z4010,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1940 70),Z2486,Z3317⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3591,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1477 u89 89),Z4096,(R Z1477 u89 89),(R Z1477 u89 89)⟩,(R Z2195 u59 59),Z2806⟩,⟨⟨Z580,Z3784,Z580,Z580⟩,Z1583,(R (R Z2302 u41 41) u61 61),Z2910⟩,⟨⟨Z758,Z3937,Z758,Z758⟩,(R (R Z1795 u67 67) u97 97),Z2410,(R Z3205 u122 122)⟩,⟨⟨Z1184,Z4027,Z1184,Z1184⟩,(R u7 Z1976 7),(R Z2641 u113 113),Z3353⟩⟩,⟨⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3620,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,⟨Z1505,Z4113,Z1505,Z1505⟩,Z2225,Z2832⟩,⟨⟨Z633,Z3827,Z633,Z633⟩,Z1616,Z2332,(R u121 Z3029 121)⟩,⟨⟨Z905,Z3973,Z905,Z905⟩,Z1847,Z2431,Z3245⟩,⟨⟨Z1354,(R Z4044 u84 84),Z1354,Z1354⟩,Z2019,Z2667,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
